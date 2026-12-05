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
public import Papers.arxiv_2507_17956.Safegcd

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed62 Representation, Length-Shrinking Optimization, and Subroutines

This module formalizes the 5-limb base-`2^62` signed integer representation `Signed62`, the
length-shrinking optimization of Figure 11 (Section 7.1), and the core arithmetic subroutines
called inside `secp256k1_modinv64_var` (Figure 14): `updateDe62`, `updateFg62Var`, `isZeroSigned62`,
and `normalize62`.

## Main definitions

* `isZeroSigned62`: limb-wise zero test matching Figure 14 (lines 644–651).
* `shrinkCond`, `shrinkSigned62Step`: faithful `BitVec 64` model of the Figure 11 length-shrinking
  optimization (`secp256k1_modinv64_var`, Section 7.1).
* `updateDe62`: modular update `(d, e) ↦ 2⁻⁶² · t · (d, e) (mod m)` using `modinfo.modulusInv62`.
* `updateFg62Var`: variable-length update `(f, g) ↦ 2⁻⁶² · t · (f, g)`.
* `normalize62`: sign-conditional normalization from `(-2m, m)` into `[0, m)`.

## Main results

* `evalSigned62_bounds_of_canonical`, `evalSigned62_ofInt`, `isCanonical_ofInt`,
  `signed62_eq_ofInt_of_canonical`: soundness and uniqueness of canonical `Signed62` encodings.
* `shrinkCond_eq_zero_iff`, `shrinkSigned62Step_spec`: exact preservation of value, canonical
  form, and asymmetric two's-complement range under Figure 11 length shrinking.
* `updateDe62_spec`, `updateFg62Var_spec`, `normalize62_spec`: full functional and range
  specifications of the Figure 14 subroutines, applying the Section 7.1 "close call" theorem
  (`divstepN_preserves_twos_complement_range`) to rule out signed top-limb overflow.
-/

public section

namespace Papers.arxiv_2507_17956

private theorem toInt_ofInt_eq {x : ℤ} (hlo : -(2 ^ 63 : ℤ) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

private theorem toInt_bounds (x : BitVec 64) : -(2 ^ 63 : ℤ) ≤ x.toInt ∧ x.toInt < 2 ^ 63 :=
  ⟨by simpa using x.le_toInt, by simpa using x.toInt_lt⟩

private theorem bv_eq_of_toInt_eq {x y : BitVec 64} (h : x.toInt = y.toInt) : x = y := by
  have hx := BitVec.ofInt_toInt (x := x)
  have hy := BitVec.ofInt_toInt (x := y)
  rw [← hx, ← hy, h]

private theorem two_mul_pow256_lt_pow311 : (2 : ℤ) * (2 ^ 256 : ℤ) < (2 ^ (63 + 62 * 4) : ℤ) := by
  have h1 : (2 : ℤ) * (2 ^ 256 : ℤ) = (2 ^ 257 : ℤ) := (pow_succ' 2 256).symm
  rw [h1]
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem pow256_lt_pow311 : (2 ^ 256 : ℤ) < (2 ^ (63 + 62 * 4) : ℤ) :=
  pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem range_pow311_of_pow256 {x : ℤ} (hlo : -(2 ^ 256 : ℤ) ≤ x) (hhi : x < 2 ^ 256) :
    -(2 ^ (63 + 62 * (5 - 1)) : ℤ) ≤ x ∧ x < (2 ^ (63 + 62 * (5 - 1)) : ℤ) :=
  ⟨le_trans (neg_le_neg (le_of_lt pow256_lt_pow311)) hlo, lt_trans hhi pow256_lt_pow311⟩

private theorem range_pow311_of_two_pow256 {x : ℤ}
    (hlo : -(2 * (2 ^ 256 : ℤ)) ≤ x) (hhi : x < 2 * (2 ^ 256 : ℤ)) :
    -(2 ^ (63 + 62 * 4) : ℤ) ≤ x ∧ x < (2 ^ (63 + 62 * 4) : ℤ) :=
  ⟨le_trans (neg_le_neg (le_of_lt two_mul_pow256_lt_pow311)) hlo,
    lt_trans hhi two_mul_pow256_lt_pow311⟩

private theorem int_ediv_mul_eq (x a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    x / (a * b) = (x / a) / b := by
  set q1 := x / a
  set r1 := x % a
  set q2 := q1 / b
  set r2 := q1 % b
  have hr1_0 : 0 ≤ r1 := Int.emod_nonneg x (ne_of_gt ha)
  have hr1_1 : r1 < a := Int.emod_lt_of_pos x ha
  have hr2_0 : 0 ≤ r2 := Int.emod_nonneg q1 (ne_of_gt hb)
  have hr2_1 : r2 < b := Int.emod_lt_of_pos q1 hb
  have hx1 : r1 + a * q1 = x := by simpa [mul_comm] using Int.emod_add_mul_ediv x a
  have hq1 : r2 + b * q2 = q1 := by simpa [mul_comm] using Int.emod_add_mul_ediv q1 b
  have hx : x = (a * b) * q2 + (a * r2 + r1) := by
    calc x = r1 + a * q1 := hx1.symm
      _ = r1 + a * (r2 + b * q2) := by rw [← hq1]
      _ = (a * b) * q2 + (a * r2 + r1) := by ring
  have hrem0 : 0 ≤ a * r2 + r1 := by nlinarith
  have hrem1 : a * r2 + r1 < a * b := by
    have : a * r2 ≤ a * (b - 1) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt ha)
    nlinarith
  rw [hx, Int.mul_add_ediv_left _ _ (by positivity : a * b ≠ 0),
    Int.ediv_eq_zero_of_lt hrem0 hrem1, add_zero]

/-! ### Canonical `Signed62` Representation API -/

private theorem evalSigned62_eq_sum {n : ℕ} (hn : n ≤ 5) (x : Signed62) :
    evalSigned62 n x =
      ∑ k ∈ Finset.range n,
        (if h : k < 5 then (x.v ⟨k, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk5 : k < 5 := by omega
    rw [evalSigned62_succ hk5, ih (by omega), Finset.sum_range_succ]
    simp only [hk5, ↓reduceDIte]

private theorem sum_low_limbs_bounds {len : ℕ} {x : Signed62}
    (hcan : x.IsCanonical len) :
    0 ≤ evalSigned62 (len - 1) x ∧ evalSigned62 (len - 1) x < ((2 ^ 62 : ℤ) ^ (len - 1)) := by
  obtain ⟨hlen1, hlen5, hlow⟩ := hcan
  have hgen : ∀ m : ℕ, m ≤ len - 1 →
      0 ≤ evalSigned62 m x ∧ evalSigned62 m x < ((2 ^ 62 : ℤ) ^ m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < len - 1 := by omega
      have hk5 : k < 5 := by omega
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      obtain ⟨hkl, hkh⟩ := hlow k hk_lt hk5
      rw [evalSigned62_succ hk5]
      have hpow : (0 : ℤ) < (2 ^ 62 : ℤ) ^ k := by positivity
      have hmul_lo : 0 ≤ (x.v ⟨k, hk5⟩).toInt * (2 ^ 62 : ℤ) ^ k :=
        mul_nonneg hkl (le_of_lt hpow)
      have hmul_hi : (x.v ⟨k, hk5⟩).toInt * (2 ^ 62 : ℤ) ^ k ≤
          (2 ^ 62 - 1) * (2 ^ 62 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hpow)
      constructor
      · linarith
      · calc evalSigned62 k x + (x.v ⟨k, hk5⟩).toInt * (2 ^ 62 : ℤ) ^ k
            < (2 ^ 62 : ℤ) ^ k + (2 ^ 62 - 1) * (2 ^ 62 : ℤ) ^ k := by linarith
          _ = (2 ^ 62 : ℤ) ^ (k + 1) := by ring
  exact hgen (len - 1) le_rfl

/-- Exact split of `evalSigned62 len x` into bottom `len - 1` limbs plus top limb. -/
theorem evalSigned62_split {len : ℕ} (hlen1 : 1 ≤ len) (hlen5 : len ≤ 5) (x : Signed62) :
    evalSigned62 len x =
      evalSigned62 (len - 1) x +
        (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) := by
  have hlen : len = (len - 1) + 1 := by omega
  conv_lhs => rw [hlen]
  exact evalSigned62_succ (by omega) x

private theorem pow_63_add_62 (m : ℕ) :
    (2 ^ (63 + 62 * m) : ℤ) = (2 ^ 63 : ℤ) * ((2 ^ 62 : ℤ) ^ m) := by
  rw [pow_add, pow_mul]

/-- Any canonical `len`-limb `Signed62` represents an integer in the asymmetric two's-complement
interval `[-2^(63 + 62*(len - 1)), 2^(63 + 62*(len - 1)))` (Section 7.1, line 408). -/
theorem evalSigned62_bounds_of_canonical {len : ℕ} {x : Signed62} (hcan : x.IsCanonical len) :
    -(2 ^ (63 + 62 * (len - 1)) : ℤ) ≤ evalSigned62 len x ∧
    evalSigned62 len x < (2 ^ (63 + 62 * (len - 1)) : ℤ) := by
  have hlen1 := hcan.one_le
  have hlen5 := hcan.le_five
  obtain ⟨hlow0, hlow1⟩ := sum_low_limbs_bounds hcan
  obtain ⟨htop0, htop1⟩ := toInt_bounds (x.v ⟨len - 1, by omega⟩)
  rw [evalSigned62_split hlen1 hlen5, pow_63_add_62]
  have hpow : (0 : ℤ) < (2 ^ 62 : ℤ) ^ (len - 1) := by positivity
  have hlo : -(2 ^ 63 : ℤ) * ((2 ^ 62 : ℤ) ^ (len - 1)) ≤
      (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) :=
    mul_le_mul_of_nonneg_right htop0 (le_of_lt hpow)
  have hhi : (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) ≤
      (2 ^ 63 - 1) * ((2 ^ 62 : ℤ) ^ (len - 1)) :=
    mul_le_mul_of_nonneg_right (by omega) (le_of_lt hpow)
  constructor <;> nlinarith

/-- `Signed62.ofInt len x` is always canonical for `1 ≤ len ≤ 5`. -/
theorem isCanonical_ofInt {len : ℕ} (hlen1 : 1 ≤ len) (hlen5 : len ≤ 5) (x : ℤ) :
    (Signed62.ofInt len x).IsCanonical len := by
  refine ⟨hlen1, hlen5, fun k hk hk5 => ?_⟩
  rw [Signed62.ofInt_v_lt (k := ⟨k, hk5⟩) (show k + 1 < len by omega)]
  have hlo : 0 ≤ (x / ((2 ^ 62 : ℤ) ^ k)) % (2 ^ 62 : ℤ) :=
    Int.emod_nonneg _ (by norm_num)
  have hhi : (x / ((2 ^ 62 : ℤ) ^ k)) % (2 ^ 62 : ℤ) < (2 ^ 62 : ℤ) :=
    Int.emod_lt_of_pos _ (by norm_num)
  have h63 : (2 ^ 62 : ℤ) < 2 ^ 63 := by norm_num
  rw [toInt_ofInt_eq (by linarith) (by linarith)]
  exact ⟨hlo, hhi⟩

private theorem base_decomp (B : ℤ) (hB : 0 < B) (x : ℤ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, ((x / B ^ k) % B) * B ^ k) + (x / B ^ n) * B ^ n = x
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_assoc]
    have hdiv : x / B ^ (n + 1) = (x / B ^ n) / B := by
      rw [pow_succ]
      exact int_ediv_mul_eq x (B ^ n) B (pow_pos hB n) hB
    have hmod : (x / B ^ n) % B + B * ((x / B ^ n) / B) = x / B ^ n := by
      have h1 := Int.emod_add_mul_ediv (x / B ^ n) B
      simpa [mul_comm] using h1
    have hcomb : ((x / B ^ n) % B) * B ^ n + (x / B ^ (n + 1)) * B ^ (n + 1) =
        (x / B ^ n) * B ^ n := by
      rw [hdiv, pow_succ]
      calc ((x / B ^ n) % B) * B ^ n + (x / B ^ n / B) * (B ^ n * B)
          = ((x / B ^ n) % B + B * (x / B ^ n / B)) * B ^ n := by ring
        _ = (x / B ^ n) * B ^ n := by rw [hmod]
    rw [hcomb]
    exact base_decomp B hB x n

/-- Soundness of `Signed62.ofInt len x`: for any `x` in the asymmetric two's-complement range
`[-2^(63 + 62*(len - 1)), 2^(63 + 62*(len - 1)))`, `evalSigned62 len (Signed62.ofInt len x) = x`. -/
theorem evalSigned62_ofInt {len : ℕ} (hlen1 : 1 ≤ len) (hlen5 : len ≤ 5) {x : ℤ}
    (hlo : -(2 ^ (63 + 62 * (len - 1)) : ℤ) ≤ x) (hhi : x < (2 ^ (63 + 62 * (len - 1)) : ℤ)) :
    evalSigned62 len (Signed62.ofInt len x) = x := by
  rw [evalSigned62_split hlen1 hlen5]
  have hlow_sum : evalSigned62 (len - 1) (Signed62.ofInt len x) =
      ∑ k ∈ Finset.range (len - 1),
        ((x / ((2 ^ 62 : ℤ) ^ k)) % (2 ^ 62 : ℤ)) * ((2 ^ 62 : ℤ) ^ k) := by
    rw [evalSigned62_eq_sum (by omega)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk5 : k < 5 := by omega
    simp only [hk5, ↓reduceDIte]
    rw [Signed62.ofInt_v_lt (k := ⟨k, hk5⟩) (show k + 1 < len by omega)]
    have h0 : 0 ≤ (x / ((2 ^ 62 : ℤ) ^ k)) % (2 ^ 62 : ℤ) := Int.emod_nonneg _ (by norm_num)
    have h1 : (x / ((2 ^ 62 : ℤ) ^ k)) % (2 ^ 62 : ℤ) < (2 ^ 62 : ℤ) :=
      Int.emod_lt_of_pos _ (by norm_num)
    have h63 : (2 ^ 62 : ℤ) < 2 ^ 63 := by norm_num
    rw [toInt_ofInt_eq (by linarith) (by linarith)]
  have htop_val : ((Signed62.ofInt len x).v ⟨len - 1, by omega⟩).toInt =
      x / ((2 ^ 62 : ℤ) ^ (len - 1)) := by
    rw [Signed62.ofInt_v_eq (k := ⟨len - 1, by omega⟩) (show len - 1 + 1 = len by omega)]
    rw [pow_63_add_62] at hlo hhi
    have hB : (0 : ℤ) < (2 ^ 62 : ℤ) ^ (len - 1) := by positivity
    have hd_lo : -(2 ^ 63 : ℤ) ≤ x / ((2 ^ 62 : ℤ) ^ (len - 1)) := by
      have h1 : (-(2 ^ 63 : ℤ)) * ((2 ^ 62 : ℤ) ^ (len - 1)) ≤ x := by linarith
      exact (Int.le_ediv_iff_mul_le hB).mpr h1
    have hd_hi : x / ((2 ^ 62 : ℤ) ^ (len - 1)) < (2 ^ 63 : ℤ) :=
      Int.ediv_lt_of_lt_mul hB (by linarith)
    exact toInt_ofInt_eq hd_lo hd_hi
  rw [hlow_sum, htop_val]
  exact base_decomp (2 ^ 62 : ℤ) (by norm_num) x (len - 1)

/-- Uniqueness of canonical `len`-limb representations on the bottom `len` limbs. -/
theorem signed62_limb_eq_ofInt {len : ℕ} {x : Signed62} (hcan : x.IsCanonical len)
    {k : ℕ} (hk : k < len) (hk5 : k < 5) :
    x.v ⟨k, hk5⟩ = (Signed62.ofInt len (evalSigned62 len x)).v ⟨k, hk5⟩ := by
  obtain ⟨hlen1, hlen5, hlow⟩ := hcan
  have hlow_decomp : ∀ m : ℕ, m ≤ len - 1 →
      evalSigned62 len x = evalSigned62 m x +
        ((2 ^ 62 : ℤ) ^ m) *
          (∑ j ∈ Finset.range (len - m),
            (if h : m + j < 5 then (x.v ⟨m + j, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ j)) := by
    intro m hm
    rw [evalSigned62_eq_sum hlen5, evalSigned62_eq_sum (by omega)]
    have hsplit : len = m + (len - m) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  have hdiv_step : ∀ m : ℕ, m ≤ len - 1 →
      evalSigned62 len x / ((2 ^ 62 : ℤ) ^ m) =
        ∑ j ∈ Finset.range (len - m),
          (if h : m + j < 5 then (x.v ⟨m + j, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ j) := by
    intro m hm
    have hm_low : 0 ≤ evalSigned62 m x ∧ evalSigned62 m x < ((2 ^ 62 : ℤ) ^ m) := by
      have hgen : ∀ r : ℕ, r ≤ len - 1 →
          0 ≤ evalSigned62 r x ∧ evalSigned62 r x < ((2 ^ 62 : ℤ) ^ r) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r' ih =>
          have hr'5 : r' < 5 := by omega
          obtain ⟨h0, h1⟩ := ih (by omega)
          obtain ⟨hl, hh⟩ := hlow r' (by omega) hr'5
          rw [evalSigned62_succ hr'5]
          have hpow : (0 : ℤ) < (2 ^ 62 : ℤ) ^ r' := by positivity
          have hmul : (x.v ⟨r', hr'5⟩).toInt * (2 ^ 62 : ℤ) ^ r' ≤
              (2 ^ 62 - 1) * (2 ^ 62 : ℤ) ^ r' :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt hpow)
          constructor
          · nlinarith
          · calc evalSigned62 r' x + (x.v ⟨r', hr'5⟩).toInt * (2 ^ 62 : ℤ) ^ r'
                < (2 ^ 62 : ℤ) ^ r' + (2 ^ 62 - 1) * (2 ^ 62 : ℤ) ^ r' := by linarith
              _ = (2 ^ 62 : ℤ) ^ (r' + 1) := by ring
      exact hgen m hm
    rw [hlow_decomp m hm, Int.add_mul_ediv_left _ _ (by positivity : ((2 ^ 62 : ℤ) ^ m) ≠ 0),
      Int.ediv_eq_zero_of_lt hm_low.1 hm_low.2, zero_add]
  apply bv_eq_of_toInt_eq
  by_cases hlt : k + 1 < len
  · rw [Signed62.ofInt_v_lt (k := ⟨k, hk5⟩) hlt]
    have hdk := hdiv_step k (by omega)
    have hsplit : len - k = 1 + (len - k - 1) := by omega
    have hrem : evalSigned62 len x / ((2 ^ 62 : ℤ) ^ k) % (2 ^ 62 : ℤ) =
        (x.v ⟨k, hk5⟩).toInt := by
      rw [hdk, hsplit, Finset.sum_range_add, Finset.sum_range_one]
      simp only [add_zero, pow_zero, mul_one, hk5, ↓reduceDIte]
      have hfactor : ∑ j ∈ Finset.range (len - k - 1),
          (if h : k + (1 + j) < 5 then (x.v ⟨k + (1 + j), h⟩).toInt else 0) *
            (2 ^ 62 : ℤ) ^ (1 + j) =
          (2 ^ 62 : ℤ) * ∑ j ∈ Finset.range (len - k - 1),
            (if h : k + (1 + j) < 5 then (x.v ⟨k + (1 + j), h⟩).toInt else 0) *
              (2 ^ 62 : ℤ) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, pow_one]; ring
      rw [hfactor, Int.add_mul_emod_self_left]
      obtain ⟨h0, h1⟩ := hlow k (by omega) hk5
      exact Int.emod_eq_of_lt h0 h1
    rw [hrem]
    obtain ⟨h0, h1⟩ := hlow k (by omega) hk5
    have h63 : (2 ^ 62 : ℤ) < 2 ^ 63 := by norm_num
    exact (toInt_ofInt_eq (by linarith) (by linarith)).symm
  · have heq : k + 1 = len := by omega
    rw [Signed62.ofInt_v_eq (k := ⟨k, hk5⟩) heq]
    have hdk := hdiv_step k (by omega)
    have hsub : len - k = 1 := by omega
    rw [hsub, Finset.sum_range_one] at hdk
    simp only [add_zero, pow_zero, mul_one, hk5, ↓reduceDIte] at hdk
    rw [hdk]
    obtain ⟨hlo, hhi⟩ := toInt_bounds (x.v ⟨k, hk5⟩)
    exact (toInt_ofInt_eq hlo hhi).symm

/-- Every canonical 5-limb `Signed62` equals `Signed62.ofInt 5 (evalSigned62 5 x)`. -/
theorem signed62_eq_ofInt_of_canonical {x : Signed62} (hcan : x.IsCanonical 5) :
    x = Signed62.ofInt 5 (evalSigned62 5 x) := by
  apply Signed62.ext
  funext k
  exact signed62_limb_eq_ofInt hcan k.isLt k.isLt

/-- Sign characterization of canonical `Signed62` integers: `evalSigned62 len x < 0` if and only
if the top limb `x.v ⟨len - 1, _⟩` is negative as a signed 64-bit integer. -/
theorem evalSigned62_neg_iff_top_neg {len : ℕ} {x : Signed62} (hcan : x.IsCanonical len) :
    evalSigned62 len x < 0 ↔
      (x.v ⟨len - 1, by have := hcan.one_le; have := hcan.le_five; omega⟩).toInt < 0 := by
  have hlen1 := hcan.one_le
  have hlen5 := hcan.le_five
  obtain ⟨hlow0, hlow1⟩ := sum_low_limbs_bounds hcan
  rw [evalSigned62_split hlen1 hlen5]
  have hpow : (0 : ℤ) < (2 ^ 62 : ℤ) ^ (len - 1) := by positivity
  constructor
  · intro hneg
    by_contra hnn
    push Not at hnn
    have hmul : 0 ≤ (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) :=
      mul_nonneg hnn (le_of_lt hpow)
    linarith
  · intro htop
    have hle : (x.v ⟨len - 1, by omega⟩).toInt ≤ -1 := by omega
    have hmul : (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) ≤
        -((2 ^ 62 : ℤ) ^ (len - 1)) := by
      calc (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1))
          ≤ (-1) * ((2 ^ 62 : ℤ) ^ (len - 1)) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hpow)
        _ = -((2 ^ 62 : ℤ) ^ (len - 1)) := by ring
    linarith

/-- The bottom limb `x.v 0` is congruent to `evalSigned62 len x` modulo `2^62`. -/
theorem signed62_v0_modEq {len : ℕ} (hlen1 : 1 ≤ len) (hlen5 : len ≤ 5) (x : Signed62) :
    (x.v 0).toInt ≡ evalSigned62 len x [ZMOD (2 ^ 62 : ℤ)] := by
  rw [evalSigned62_eq_sum hlen5]
  have hsplit : len = 1 + (len - 1) := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_add, Finset.sum_range_one]
  simp only [pow_zero, mul_one, show (0 : ℕ) < 5 by norm_num, ↓reduceDIte]
  rw [Int.modEq_iff_dvd]
  have hfactor : ∑ k ∈ Finset.range (len - 1),
      (if h : 1 + k < 5 then (x.v ⟨1 + k, h⟩).toInt else 0) * (2 ^ 62 : ℤ) ^ (1 + k) =
      (2 ^ 62 : ℤ) * ∑ k ∈ Finset.range (len - 1),
        (if h : 1 + k < 5 then (x.v ⟨1 + k, h⟩).toInt else 0) * (2 ^ 62 : ℤ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add, pow_one]; ring
  rw [hfactor]
  refine ⟨∑ k ∈ Finset.range (len - 1),
    (if h : 1 + k < 5 then (x.v ⟨1 + k, h⟩).toInt else 0) * (2 ^ 62 : ℤ) ^ k, ?_⟩
  change (x.v 0).toInt + _ - (x.v 0).toInt = _
  ring

/-- `signed62Zero` is canonical of length 5 and evaluates to `0`. -/
theorem signed62Zero_spec : signed62Zero.IsCanonical 5 ∧ evalSigned62 5 signed62Zero = 0 := by
  rw [signed62Zero_eq]
  have h := range_pow311_of_pow256 (x := 0) (by norm_num) (by norm_num)
  exact ⟨isCanonical_ofInt (by norm_num) le_rfl 0,
    evalSigned62_ofInt (by norm_num) le_rfl h.1 h.2⟩

/-- `signed62One` is canonical of length 5 and evaluates to `1`. -/
theorem signed62One_spec : signed62One.IsCanonical 5 ∧ evalSigned62 5 signed62One = 1 := by
  rw [signed62One_eq]
  have h := range_pow311_of_pow256 (x := 1) (by norm_num) (by norm_num)
  exact ⟨isCanonical_ofInt (by norm_num) le_rfl 1,
    evalSigned62_ofInt (by norm_num) le_rfl h.1 h.2⟩

/-! ### Zero Test (Figure 14, Lines 644–651) -/

/-- Bitwise OR fold over limbs `j .. len - 1` matching Figure 14 (lines 647–649). -/
def orLimbs (x : Signed62) (j len : ℕ) (acc : BitVec 64) : BitVec 64 :=
  if h : j < len ∧ j < 5 then
    orLimbs x (j + 1) len (acc ||| x.v ⟨j, h.2⟩)
  else
    acc
termination_by 5 - j

/-- Faithful model of the zero check in `secp256k1_modinv64_var` (Figure 14, lines 644–651). -/
def isZeroSigned62 (len : ℕ) (x : Signed62) : Bool :=
  if x.v 0 == 0#64 then
    orLimbs x 1 len 0#64 == 0#64
  else
    false

private theorem bv_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
    · have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    · have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem orLimbs_eq_zero_iff (x : Signed62) (j len : ℕ) (acc : BitVec 64) (hlen5 : len ≤ 5) :
    orLimbs x j len acc = 0#64 ↔
      acc = 0#64 ∧ ∀ k, j ≤ k → k < len → (hk5 : k < 5) → x.v ⟨k, hk5⟩ = 0#64 := by
  unfold orLimbs
  split_ifs with h
  · rw [orLimbs_eq_zero_iff x (j + 1) len (acc ||| x.v ⟨j, h.2⟩) hlen5, bv_or_eq_zero_iff]
    constructor
    · rintro ⟨⟨ha, hj⟩, hrest⟩
      refine ⟨ha, fun k hjk hkl hk5 => ?_⟩
      by_cases hkeq : k = j
      · subst hkeq; exact hj
      · exact hrest k (by omega) hkl hk5
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall j le_rfl h.1 h.2⟩, fun k hjk hkl hk5 => hall k (by omega) hkl hk5⟩
  · constructor
    · intro ha
      exact ⟨ha, fun k hjk hkl hk5 => by omega⟩
    · exact fun h0 => h0.1
termination_by 5 - j

/-- For any canonical `len`-limb `Signed62`, `isZeroSigned62 len x = true` if and only if
`evalSigned62 len x = 0` (Figure 14, lines 644–651). -/
theorem isZeroSigned62_iff {len : ℕ} {x : Signed62} (hcan : x.IsCanonical len) :
    isZeroSigned62 len x = true ↔ evalSigned62 len x = 0 := by
  have hlen1 := hcan.one_le
  have hlen5 := hcan.le_five
  have hlow := hcan.low_bounds
  have hall_iff : isZeroSigned62 len x = true ↔
      ∀ k, (hk : k < len) → (hk5 : k < 5) → x.v ⟨k, hk5⟩ = 0#64 := by
    unfold isZeroSigned62
    by_cases h0 : x.v 0 = 0#64
    · simp only [beq_iff_eq, h0, ↓reduceIte, orLimbs_eq_zero_iff x 1 len 0#64 hlen5,
        true_and]
      constructor
      · intro hrest k hk hk5
        by_cases hk0 : k = 0
        · subst hk0; exact h0
        · exact hrest k (by omega) hk hk5
      · intro hall k hk1 hk hk5
        exact hall k hk hk5
    · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      exact h0 (hall 0 (by omega) (by norm_num))
  rw [hall_iff]
  constructor
  · intro hall
    rw [evalSigned62_eq_sum hlen5]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hk5 : k < 5 := by omega
    simp only [hk5, ↓reduceDIte]
    rw [hall k hk hk5]
    simp
  · intro heval
    have hsplit := evalSigned62_split hlen1 hlen5 x
    obtain ⟨hlow0, hlow1⟩ := sum_low_limbs_bounds hcan
    have hpow : (0 : ℤ) < (2 ^ 62 : ℤ) ^ (len - 1) := by positivity
    have htop0 : (x.v ⟨len - 1, by omega⟩).toInt = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : (x.v ⟨len - 1, by omega⟩).toInt ≤ -1 := by omega
        have hmul : (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) ≤
            -((2 ^ 62 : ℤ) ^ (len - 1)) := by nlinarith
        linarith
      · have hge : 1 ≤ (x.v ⟨len - 1, by omega⟩).toInt := by omega
        have hmul : ((2 ^ 62 : ℤ) ^ (len - 1)) ≤
            (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) := by nlinarith
        linarith
    have hlow_zero : evalSigned62 (len - 1) x = 0 := by
      rw [heval, htop0, zero_mul, add_zero] at hsplit
      exact hsplit.symm
    intro k hk hk5
    apply bv_eq_of_toInt_eq
    simp only [BitVec.toInt_zero]
    by_cases hktop : k = len - 1
    · subst hktop; exact htop0
    · have hklt : k < len - 1 := by omega
      rw [evalSigned62_eq_sum (by omega)] at hlow_zero
      have hterm0 : (if h : k < 5 then (x.v ⟨k, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ k) = 0 := by
        have hnn : ∀ i ∈ Finset.range (len - 1),
            0 ≤ (if h : i < 5 then (x.v ⟨i, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ i) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hi5 : i < 5 := by omega
          simp only [hi5, ↓reduceDIte]
          exact mul_nonneg (hlow i hi hi5).1 (by positivity)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hlow_zero k (Finset.mem_range.mpr hklt)
      simp only [hk5, ↓reduceDIte] at hterm0
      have hpk : ((2 ^ 62 : ℤ) ^ k) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hterm0).resolve_right hpk

/-! ### Figure 11: Signed62 Length-Shrinking Optimization (Section 7.1) -/

/-- Condition word `cond` computed in Figure 11 (lines 389–393): zero if and only if `2 ≤ len ≤ 5`
and the top limbs `f.v[len - 1]` and `g.v[len - 1]` each equal `0` or `-1`. -/
def shrinkCond (len : ℕ) (f g : Signed62) : BitVec 64 :=
  if h : 1 ≤ len ∧ len ≤ 5 then
    let fn := f.v ⟨len - 1, by omega⟩
    let gn := g.v ⟨len - 1, by omega⟩
    let c0 := (BitVec.ofInt 64 ((len : ℤ) - 2)).sshiftRight 63
    let c1 := c0 ||| (fn ^^^ (fn.sshiftRight 63))
    c1 ||| (gn ^^^ (gn.sshiftRight 63))
  else
    BitVec.allOnes 64

/-- One application of the Figure 11 length-shrinking optimization (lines 388–400):
when `shrinkCond len f g = 0#64`, propagates the top limb sign into limb `len - 2` and decrements
`len`. -/
def shrinkSigned62Step (len : ℕ) (f g : Signed62) : ℕ × Signed62 × Signed62 :=
  if h : 2 ≤ len ∧ len ≤ 5 ∧ shrinkCond len f g = 0#64 then
    let fn := f.v ⟨len - 1, by omega⟩
    let gn := g.v ⟨len - 1, by omega⟩
    let idx : Fin 5 := ⟨len - 2, by omega⟩
    let f' : Signed62 := ⟨Function.update f.v idx (f.v idx ||| (fn <<< 62))⟩
    let g' : Signed62 := ⟨Function.update g.v idx (g.v idx ||| (gn <<< 62))⟩
    (len - 1, f', g')
  else
    (len, f, g)

private theorem sshiftRight_63_eq (x : BitVec 64) :
    x.sshiftRight 63 = if x.toInt < 0 then BitVec.allOnes 64 else 0#64 := by
  have hmsb : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.msb_eq_toInt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have h1 : (if 63 + i < 64 then x.getLsbD (63 + i) else x.msb) = x.msb := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show (63 + 0 : ℕ) < 64 by norm_num, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last]
    · have hge : ¬ (63 + i < 64) := by omega
      simp only [hge, ↓reduceIte]
  rw [h1, hmsb]
  have hnot : ¬ (64 ≤ i) := by omega
  split_ifs with hlt
  · simp only [hlt, decide_true, BitVec.getLsbD_allOnes, hi, hnot, decide_false, Bool.not_false,
      Bool.and_self]
  · simp only [hlt, decide_false, BitVec.getLsbD_zero, Bool.and_false]

private theorem xor_sshiftRight_63_eq_zero_iff (x : BitVec 64) :
    (x ^^^ (x.sshiftRight 63)) = 0#64 ↔ x.toInt = 0 ∨ x.toInt = -1 := by
  rw [sshiftRight_63_eq]
  have hxor : ∀ y : BitVec 64, (x ^^^ y) = 0#64 ↔ x = y := by
    intro y
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp [hx, hy] at hi ⊢
    · rintro rfl
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp
  split_ifs with hneg
  · rw [hxor]
    constructor
    · intro hx; right; rw [hx]; rfl
    · rintro (h0 | h1)
      · omega
      · apply bv_eq_of_toInt_eq; rw [h1]; rfl
  · rw [hxor]
    constructor
    · intro hx; left; rw [hx]; rfl
    · rintro (h0 | h1)
      · apply bv_eq_of_toInt_eq; rw [h0]; rfl
      · omega

/-- Exact characterization of the Figure 11 shrink condition: `shrinkCond len f g = 0#64` if and
only if `2 ≤ len ≤ 5` and the top limbs of `f` and `g` both lie in `{0, -1}`. -/
theorem shrinkCond_eq_zero_iff (len : ℕ) (f g : Signed62) :
    shrinkCond len f g = 0#64 ↔
      ∃ (h2 : 2 ≤ len) (h5 : len ≤ 5),
        ((f.v ⟨len - 1, by omega⟩).toInt = 0 ∨ (f.v ⟨len - 1, by omega⟩).toInt = -1) ∧
        ((g.v ⟨len - 1, by omega⟩).toInt = 0 ∨ (g.v ⟨len - 1, by omega⟩).toInt = -1) := by
  unfold shrinkCond
  split_ifs with h
  · dsimp only
    rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff,
      xor_sshiftRight_63_eq_zero_iff, xor_sshiftRight_63_eq_zero_iff,
      sshiftRight_63_eq]
    have htoInt : (BitVec.ofInt 64 ((len : ℤ) - 2)).toInt = (len : ℤ) - 2 :=
      toInt_ofInt_eq (by omega) (by omega)
    rw [htoInt]
    constructor
    · rintro ⟨⟨hc0, hf⟩, hg⟩
      have h2 : 2 ≤ len := by
        by_contra hlt
        have hneg : (len : ℤ) - 2 < 0 := by omega
        simp only [hneg, ↓reduceIte] at hc0
        have hne : BitVec.allOnes 64 ≠ 0#64 := by decide
        exact hne hc0
      exact ⟨h2, h.2, hf, hg⟩
    · rintro ⟨h2, _, hf, hg⟩
      have hnn : ¬ ((len : ℤ) - 2 < 0) := by omega
      simp only [hnn, ↓reduceIte]
      exact ⟨⟨trivial, hf⟩, hg⟩
  · constructor
    · intro h0
      have hne : BitVec.allOnes 64 ≠ 0#64 := by decide
      exact False.elim (hne h0)
    · rintro ⟨h2, h5, _⟩
      omega

private theorem or_sign_shift62_toInt {lo top : BitVec 64}
    (hlo0 : 0 ≤ lo.toInt) (hlo1 : lo.toInt < 2 ^ 62)
    (htop : top.toInt = 0 ∨ top.toInt = -1) :
    (lo ||| (top <<< 62)).toInt = lo.toInt + top.toInt * 2 ^ 62 ∧
    -(2 ^ 62 : ℤ) ≤ (lo ||| (top <<< 62)).toInt ∧
    (lo ||| (top <<< 62)).toInt < 2 ^ 62 := by
  have hlo_nat : (lo.toNat : ℤ) = lo.toInt := by
    have hlt63 : lo.toInt < 2 ^ 63 := by linarith [show (2 ^ 62 : ℤ) < 2 ^ 63 by norm_num]
    rw [BitVec.toInt_eq_toNat_cond] at hlo0 hlt63 ⊢
    split_ifs at hlo0 hlt63 ⊢ with h
    · rfl
    · omega
  rcases htop with h0 | h1
  · have ht0 : top = 0#64 := bv_eq_of_toInt_eq (by simpa using h0)
    rw [h0, ht0]
    have hsh : (0#64 : BitVec 64) <<< 62 = 0#64 := rfl
    rw [hsh, BitVec.or_zero]
    refine ⟨by ring, by linarith [show (0 : ℤ) ≤ 2 ^ 62 by norm_num], hlo1⟩
  · have ht1 : top = BitVec.allOnes 64 := bv_eq_of_toInt_eq (by rw [h1]; rfl)
    rw [h1, ht1]
    have hnat : (lo ||| (BitVec.allOnes 64 <<< 62)).toNat = lo.toNat + 3 * 2 ^ 62 := by
      have hlo_lt : lo.toNat < 2 ^ 62 := by omega
      have hmask : (BitVec.allOnes 64 <<< 62).toNat = 3 * 2 ^ 62 := by decide
      rw [BitVec.toNat_or, hmask]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      by_cases hk : k < 62
      · have hdvd : 2 ^ k ∣ 2 ^ 62 := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨q, hq⟩
        have hq_even : 2 ∣ q := by
          have : 2 ^ (k + 1) ∣ 2 ^ 62 := Nat.pow_dvd_pow 2 (by omega)
          rcases this with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have h1 : 2 ^ k * q = 2 ^ k * (2 * r) := by
            calc 2 ^ k * q = 2 ^ 62 := hq.symm
              _ = 2 ^ (k + 1) * r := hr
              _ = 2 ^ k * (2 * r) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
        rcases hq_even with ⟨r, rfl⟩
        have h3 : 3 * 2 ^ 62 = 2 ^ k * (6 * r) := by rw [hq]; ring
        rw [h3, Nat.add_mul_div_left _ _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]
        have h6 : (6 * r) % 2 = 0 := by omega
        have hadd : (lo.toNat / 2 ^ k + 6 * r) % 2 = (lo.toNat / 2 ^ k) % 2 := by omega
        simp [h6, hadd]
      · have hlo_div : lo.toNat / 2 ^ k = 0 := by
          apply Nat.div_eq_of_lt
          calc lo.toNat < 2 ^ 62 := hlo_lt
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        by_cases hk62 : k = 62
        · subst hk62
          have h1 : (lo.toNat + 3 * 2 ^ 62) / 2 ^ 62 = 3 := by omega
          have h2 : (3 * 2 ^ 62) / 2 ^ 62 = 3 := by omega
          rw [hlo_div, h1, h2]
          rfl
        · by_cases hk63 : k = 63
          · subst hk63
            have h1 : (lo.toNat + 3 * 2 ^ 62) / 2 ^ 63 = 1 := by omega
            have h2 : (3 * 2 ^ 62) / 2 ^ 63 = 1 := by omega
            rw [hlo_div, h1, h2]
            rfl
          · have hge64 : 64 ≤ k := by omega
            have hlt1 : lo.toNat + 3 * 2 ^ 62 < 2 ^ k := by
              calc lo.toNat + 3 * 2 ^ 62 < 2 ^ 64 := by omega
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge64
            have hlt2 : 3 * 2 ^ 62 < 2 ^ k := by omega
            rw [hlo_div, Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
            simp
    have hres : (lo ||| (BitVec.allOnes 64 <<< 62)).toInt = lo.toInt - 2 ^ 62 := by
      rw [BitVec.toInt_eq_toNat_cond, hnat]
      have hnot : ¬ (2 * (lo.toNat + 3 * 2 ^ 62) < 2 ^ 64) := by omega
      simp only [hnot, ↓reduceIte]
      push_cast
      linarith
    rw [hres]
    refine ⟨by ring, by linarith, by linarith⟩

/-- Full specification of the Figure 11 length-shrinking optimization (`shrinkSigned62Step`):
it preserves canonical form, preserves exact integer values of both `f` and `g`, and ensures
the shrunk values remain inside the canonical two's-complement range of the new length `len'`. -/
theorem shrinkSigned62Step_spec {len : ℕ} {f g : Signed62}
    (hf : f.IsCanonical len) (hg : g.IsCanonical len) :
    let res := shrinkSigned62Step len f g
    1 ≤ res.1 ∧ res.1 ≤ len ∧ res.1 ≤ 5 ∧
    res.2.1.IsCanonical res.1 ∧ res.2.2.IsCanonical res.1 ∧
    evalSigned62 res.1 res.2.1 = evalSigned62 len f ∧
    evalSigned62 res.1 res.2.2 = evalSigned62 len g ∧
    -(2 ^ (63 + 62 * (res.1 - 1)) : ℤ) ≤ evalSigned62 res.1 res.2.1 ∧
    evalSigned62 res.1 res.2.1 < (2 ^ (63 + 62 * (res.1 - 1)) : ℤ) ∧
    -(2 ^ (63 + 62 * (res.1 - 1)) : ℤ) ≤ evalSigned62 res.1 res.2.2 ∧
    evalSigned62 res.1 res.2.2 < (2 ^ (63 + 62 * (res.1 - 1)) : ℤ) := by
  unfold shrinkSigned62Step
  split_ifs with h
  · dsimp only
    obtain ⟨h2, h5, hcond⟩ := h
    obtain ⟨_, _, hf_top, hg_top⟩ := (shrinkCond_eq_zero_iff len f g).mp hcond
    have hstep_one : ∀ (x : Signed62) (hx : x.IsCanonical len)
        (htop : (x.v ⟨len - 1, by omega⟩).toInt = 0 ∨ (x.v ⟨len - 1, by omega⟩).toInt = -1),
        let idx : Fin 5 := ⟨len - 2, by omega⟩
        let x' : Signed62 :=
          ⟨Function.update x.v idx (x.v idx ||| (x.v ⟨len - 1, by omega⟩ <<< 62))⟩
        x'.IsCanonical (len - 1) ∧ evalSigned62 (len - 1) x' = evalSigned62 len x := by
      intro x hx htop idx x'
      obtain ⟨_, _, hxlow⟩ := hx
      have hidx_can := hxlow (len - 2) (by omega) (by omega)
      obtain ⟨hcomb, _, _⟩ := or_sign_shift62_toInt hidx_can.1 hidx_can.2 htop
      have hcan' : x'.IsCanonical (len - 1) := by
        refine ⟨by omega, by omega, fun k hk hk5 => ?_⟩
        have hne : (⟨k, hk5⟩ : Fin 5) ≠ idx := by
          intro heq; have := congrArg Fin.val heq; dsimp only [idx] at this; omega
        change 0 ≤ (Function.update x.v idx _ ⟨k, hk5⟩).toInt ∧
          (Function.update x.v idx _ ⟨k, hk5⟩).toInt < 2 ^ 62
        rw [Function.update_of_ne hne]
        exact hxlow k (by omega) hk5
      have heval' : evalSigned62 (len - 1) x' = evalSigned62 len x := by
        have hlen1_eq : len - 1 = (len - 2) + 1 := by omega
        have hbot : evalSigned62 (len - 2) x' = evalSigned62 (len - 2) x := by
          apply evalSigned62_congr
          intro k hk hk5
          have hne : (⟨k, hk5⟩ : Fin 5) ≠ idx := by
            intro heq; have := congrArg Fin.val heq; dsimp only [idx] at this; omega
          change Function.update x.v idx _ ⟨k, hk5⟩ = x.v ⟨k, hk5⟩
          rw [Function.update_of_ne hne]
        have hlhs : evalSigned62 (len - 1) x' =
            evalSigned62 (len - 2) x' +
              (x'.v idx).toInt * ((2 ^ 62 : ℤ) ^ (len - 2)) := by
          conv_lhs => rw [hlen1_eq]
          exact evalSigned62_succ (by omega) x'
        have hrhs : evalSigned62 len x =
            evalSigned62 (len - 2) x +
              (x.v idx).toInt * ((2 ^ 62 : ℤ) ^ (len - 2)) +
              (x.v ⟨len - 1, by omega⟩).toInt * ((2 ^ 62 : ℤ) ^ (len - 1)) := by
          rw [evalSigned62_split (by omega) h5]
          have h1 : evalSigned62 (len - 1) x =
              evalSigned62 (len - 2) x + (x.v idx).toInt * ((2 ^ 62 : ℤ) ^ (len - 2)) := by
            rw [hlen1_eq]
            exact evalSigned62_succ (by omega) x
          rw [h1]
        have hupd : x'.v idx = x.v idx ||| (x.v ⟨len - 1, by omega⟩ <<< 62) := by
          change Function.update x.v idx _ idx = _
          exact Function.update_self idx _ x.v
        have hpow_eq : ((2 ^ 62 : ℤ) ^ (len - 1)) = (2 ^ 62 : ℤ) * ((2 ^ 62 : ℤ) ^ (len - 2)) := by
          rw [hlen1_eq, pow_succ']
        rw [hlhs, hrhs, hbot, hupd, hcomb, hpow_eq]
        dsimp only [idx]
        ring
      exact ⟨hcan', heval'⟩
    obtain ⟨hf_can', hf_eval'⟩ := hstep_one f hf hf_top
    obtain ⟨hg_can', hg_eval'⟩ := hstep_one g hg hg_top
    obtain ⟨hfb0, hfb1⟩ := evalSigned62_bounds_of_canonical hf_can'
    obtain ⟨hgb0, hgb1⟩ := evalSigned62_bounds_of_canonical hg_can'
    exact ⟨by omega, by omega, by omega, hf_can', hg_can', hf_eval', hg_eval',
      hfb0, hfb1, hgb0, hgb1⟩
  · obtain ⟨hfb0, hfb1⟩ := evalSigned62_bounds_of_canonical hf
    obtain ⟨hgb0, hgb1⟩ := evalSigned62_bounds_of_canonical hg
    exact ⟨hf.one_le, le_rfl, hf.le_five, hf, hg, rfl, rfl, hfb0, hfb1, hgb0, hgb1⟩

/-! ### Subroutines of `secp256k1_modinv64_var` (Figure 14) -/

/-- Faithful model of `secp256k1_modinv64_update_de_62` (Figure 14, line 634): computes the
5-limb signed62 pair `(d', e')` satisfying `2^62 · d' ≡ u·d + v·e (mod m)` and
`2^62 · e' ≡ q·d + r·e (mod m)` with `d', e' ∈ (-2m, m)` using `modinfo.modulusInv62`. -/
def updateDe62 (d e : Signed62) (t : Trans2x2) (modinfo : Modinfo) : Signed62 × Signed62 :=
  let dVal := evalSigned62 5 d
  let eVal := evalSigned62 5 e
  let mVal := evalSigned62 5 modinfo.modulus
  let inv62 : ℤ := (modinfo.modulusInv62.toNat : ℤ)
  let sd : ℤ := if (d.v 4).toInt < 0 then 1 else 0
  let se : ℤ := if (e.v 4).toInt < 0 then 1 else 0
  let md0 : ℤ := t.u * sd + t.v * se
  let me0 : ℤ := t.q * sd + t.r * se
  let cd0 : ℤ := t.u * (d.v 0).toInt + t.v * (e.v 0).toInt + md0 * (modinfo.modulus.v 0).toInt
  let ce0 : ℤ := t.q * (d.v 0).toInt + t.r * (e.v 0).toInt + me0 * (modinfo.modulus.v 0).toInt
  let kd : ℤ := (inv62 * cd0) % (2 ^ 62 : ℤ)
  let ke : ℤ := (inv62 * ce0) % (2 ^ 62 : ℤ)
  let md : ℤ := md0 - kd
  let me : ℤ := me0 - ke
  (Signed62.ofInt 5 ((t.u * dVal + t.v * eVal + md * mVal) / (2 ^ 62 : ℤ)),
   Signed62.ofInt 5 ((t.q * dVal + t.r * eVal + me * mVal) / (2 ^ 62 : ℤ)))

private theorem updateDe62_row_spec {a b dVal eVal mVal inv62 d0 e0 m0 sd se : ℤ}
    (hm0 : 0 < mVal) (hm256 : mVal < 2 ^ 256)
    (hl1 : |a| + |b| ≤ 2 ^ 62)
    (hdlo : -2 * mVal < dVal) (hdhi : dVal < mVal)
    (helo : -2 * mVal < eVal) (hehi : eVal < mVal)
    (hsd : sd = if dVal < 0 then 1 else 0)
    (hse : se = if eVal < 0 then 1 else 0)
    (hd0 : d0 ≡ dVal [ZMOD (2 ^ 62 : ℤ)])
    (he0 : e0 ≡ eVal [ZMOD (2 ^ 62 : ℤ)])
    (hm0_mod : m0 ≡ mVal [ZMOD (2 ^ 62 : ℤ)])
    (hinv : mVal * inv62 ≡ 1 [ZMOD (2 ^ 62 : ℤ)]) :
    let m0c := a * sd + b * se
    let c0 := a * d0 + b * e0 + m0c * m0
    let k := (inv62 * c0) % (2 ^ 62 : ℤ)
    let mc := m0c - k
    let out := (a * dVal + b * eVal + mc * mVal) / (2 ^ 62 : ℤ)
    (2 ^ 62 : ℤ) * out = a * dVal + b * eVal + mc * mVal ∧
    (2 ^ 62 : ℤ) * out ≡ a * dVal + b * eVal [ZMOD mVal] ∧
    -2 * mVal < out ∧ out < mVal ∧
    -(2 ^ (63 + 62 * 4) : ℤ) ≤ out ∧ out < (2 ^ (63 + 62 * 4) : ℤ) := by
  intro m0c c0 k mc out
  have hnum_mod : a * dVal + b * eVal + m0c * mVal ≡ c0 [ZMOD (2 ^ 62 : ℤ)] := by
    have h1 := Int.ModEq.mul_left a hd0.symm
    have h2 := Int.ModEq.mul_left b he0.symm
    have h3 := Int.ModEq.mul_left m0c hm0_mod.symm
    exact (h1.add h2).add h3
  have hk_mod : k ≡ inv62 * c0 [ZMOD (2 ^ 62 : ℤ)] := Int.mod_modEq _ _
  have hdiv62 : (2 ^ 62 : ℤ) ∣ (a * dVal + b * eVal + mc * mVal) := by
    have hkm : k * mVal ≡ c0 [ZMOD (2 ^ 62 : ℤ)] := by
      calc k * mVal ≡ (inv62 * c0) * mVal [ZMOD (2 ^ 62 : ℤ)] := Int.ModEq.mul_right mVal hk_mod
        _ = c0 * (mVal * inv62) := by ring
        _ ≡ c0 * 1 [ZMOD (2 ^ 62 : ℤ)] := Int.ModEq.mul_left c0 hinv
        _ = c0 := mul_one _
    have hsub : a * dVal + b * eVal + mc * mVal ≡ 0 [ZMOD (2 ^ 62 : ℤ)] := by
      have heq : a * dVal + b * eVal + mc * mVal =
          (a * dVal + b * eVal + m0c * mVal) - k * mVal := by dsimp only [mc]; ring
      rw [heq]
      simpa using hnum_mod.sub hkm
    rw [Int.modEq_zero_iff_dvd] at hsub
    exact hsub
  have hexact : (2 ^ 62 : ℤ) * out = a * dVal + b * eVal + mc * mVal := by
    rcases hdiv62 with ⟨q, hq⟩
    have : out = q := by
      dsimp only [out]; rw [hq]; exact Int.mul_ediv_cancel_left q (by positivity)
    rw [this, hq]
  have hmodm : (2 ^ 62 : ℤ) * out ≡ a * dVal + b * eVal [ZMOD mVal] := by
    rw [hexact, Int.modEq_iff_dvd]
    exact ⟨-mc, by ring⟩
  set dAdj := dVal + sd * mVal
  set eAdj := eVal + se * mVal
  have hdAdj : |dAdj| < mVal := by
    rw [abs_lt]
    dsimp only [dAdj]; rw [hsd]
    split_ifs <;> constructor <;> linarith
  have heAdj : |eAdj| < mVal := by
    rw [abs_lt]
    dsimp only [eAdj]; rw [hse]
    split_ifs <;> constructor <;> linarith
  have hcomb_eq : a * dVal + b * eVal + m0c * mVal = a * dAdj + b * eAdj := by
    dsimp only [m0c, dAdj, eAdj]; ring
  have hlin_abs : |a * dAdj + b * eAdj| < (2 ^ 62 : ℤ) * mVal := by
    have htri : |a * dAdj + b * eAdj| ≤ |a| * |dAdj| + |b| * |eAdj| := by
      calc |a * dAdj + b * eAdj| ≤ |a * dAdj| + |b * eAdj| := abs_add_le _ _
        _ = |a| * |dAdj| + |b| * |eAdj| := by rw [abs_mul, abs_mul]
    by_cases hab0 : a = 0 ∧ b = 0
    · rcases hab0 with ⟨rfl, rfl⟩
      simp only [zero_mul, add_zero, abs_zero]
      positivity
    · by_cases ha0 : a = 0
      · subst ha0
        have hbpos : 0 < |b| := abs_pos.mpr (fun hb => hab0 ⟨rfl, hb⟩)
        have h1 : |b| * |eAdj| < |b| * mVal := mul_lt_mul_of_pos_left heAdj hbpos
        have h2 : |b| ≤ 2 ^ 62 := by simpa using hl1
        have h3 : |b| * mVal ≤ 2 ^ 62 * mVal := mul_le_mul_of_nonneg_right h2 (le_of_lt hm0)
        simp only [zero_mul, zero_add, abs_zero] at htri ⊢
        linarith
      · have hapos : 0 < |a| := abs_pos.mpr ha0
        have h1 : |a| * |dAdj| < |a| * mVal := mul_lt_mul_of_pos_left hdAdj hapos
        have h2 : |b| * |eAdj| ≤ |b| * mVal :=
          mul_le_mul_of_nonneg_left (le_of_lt heAdj) (abs_nonneg _)
        have h3 : (|a| + |b|) * mVal ≤ 2 ^ 62 * mVal :=
          mul_le_mul_of_nonneg_right hl1 (le_of_lt hm0)
        nlinarith
  have hlin_bounds := abs_lt.mp hlin_abs
  have hk0 : 0 ≤ k := Int.emod_nonneg _ (by norm_num)
  have hk1 : k < 2 ^ 62 := Int.emod_lt_of_pos _ (by norm_num)
  have htot_eq : (2 ^ 62 : ℤ) * out = (a * dAdj + b * eAdj) - k * mVal := by
    rw [hexact]; dsimp only [mc]; linarith [hcomb_eq]
  have hout_lo : -2 * mVal < out := by
    have hmul_lo : (2 ^ 62 : ℤ) * (-2 * mVal) < (2 ^ 62 : ℤ) * out := by
      rw [htot_eq]
      have hkm_le : k * mVal ≤ (2 ^ 62 - 1) * mVal :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hm0)
      nlinarith
    nlinarith
  have hout_hi : out < mVal := by
    have hmul_hi : (2 ^ 62 : ℤ) * out < (2 ^ 62 : ℤ) * mVal := by
      rw [htot_eq]
      have hkm_nn : 0 ≤ k * mVal := mul_nonneg hk0 (le_of_lt hm0)
      nlinarith
    nlinarith
  have hbnd := range_pow311_of_two_pow256 (x := out) (by linarith) (by linarith)
  exact ⟨hexact, hmodm, hout_lo, hout_hi, hbnd.1, hbnd.2⟩

/-- Specification of `updateDe62`: preserves canonical 5-limb form, maintains `d', e' ∈ (-2m, m)`,
satisfies the modular linear recurrence `2^62 · (d', e') ≡ t · (d, e) (mod m)`, and preserves
`d' = 0` when `d = 0` and `t.v = 0` (used for the `x = 0` case in Footnote 4). -/
theorem updateDe62_spec {d e : Signed62} {t : Trans2x2} {m : ℤ}
    (hm_odd : Odd m) (hm0 : 0 < m) (hm256 : m < 2 ^ 256)
    (hd_can : d.IsCanonical 5) (he_can : e.IsCanonical 5)
    (hl1_uv : |t.u| + |t.v| ≤ 2 ^ 62) (hl1_qr : |t.q| + |t.r| ≤ 2 ^ 62)
    (hdlo : -2 * m < evalSigned62 5 d) (hdhi : evalSigned62 5 d < m)
    (helo : -2 * m < evalSigned62 5 e) (hehi : evalSigned62 5 e < m) :
    let res := updateDe62 d e t (makeModinfo m)
    res.1.IsCanonical 5 ∧ res.2.IsCanonical 5 ∧
    -2 * m < evalSigned62 5 res.1 ∧ evalSigned62 5 res.1 < m ∧
    -2 * m < evalSigned62 5 res.2 ∧ evalSigned62 5 res.2 < m ∧
    (2 ^ 62 : ℤ) * evalSigned62 5 res.1 ≡
      t.u * evalSigned62 5 d + t.v * evalSigned62 5 e [ZMOD m] ∧
    (2 ^ 62 : ℤ) * evalSigned62 5 res.2 ≡
      t.q * evalSigned62 5 d + t.r * evalSigned62 5 e [ZMOD m] ∧
    (evalSigned62 5 d = 0 → t.v = 0 → evalSigned62 5 res.1 = 0) := by
  have hm_bnd := range_pow311_of_pow256 (x := m) (by linarith) hm256
  have hm_eval : evalSigned62 5 (makeModinfo m).modulus = m := by
    rw [makeModinfo_modulus]
    exact evalSigned62_ofInt (by norm_num) le_rfl hm_bnd.1 hm_bnd.2
  have hinv_nat : m * ((makeModinfo m).modulusInv62.toNat : ℤ) ≡ 1 [ZMOD (2 ^ 62 : ℤ)] :=
    makeModinfo_inv62_spec hm_odd
  have hsd : (if (d.v 4).toInt < 0 then (1 : ℤ) else 0) =
      if evalSigned62 5 d < 0 then 1 else 0 := by
    simp [evalSigned62_neg_iff_top_neg hd_can]
  have hse : (if (e.v 4).toInt < 0 then (1 : ℤ) else 0) =
      if evalSigned62 5 e < 0 then 1 else 0 := by
    simp [evalSigned62_neg_iff_top_neg he_can]
  have hd0 : (d.v 0).toInt ≡ evalSigned62 5 d [ZMOD (2 ^ 62 : ℤ)] :=
    signed62_v0_modEq (by norm_num) le_rfl d
  have he0 : (e.v 0).toInt ≡ evalSigned62 5 e [ZMOD (2 ^ 62 : ℤ)] :=
    signed62_v0_modEq (by norm_num) le_rfl e
  have hm0_mod : ((makeModinfo m).modulus.v 0).toInt ≡ m [ZMOD (2 ^ 62 : ℤ)] :=
    (signed62_v0_modEq (by norm_num) le_rfl (makeModinfo m).modulus).trans (by rw [hm_eval])
  obtain ⟨_, hd_mod, hd_lo, hd_hi, hd_b0, hd_b1⟩ := updateDe62_row_spec hm0 hm256 hl1_uv
    hdlo hdhi helo hehi hsd hse hd0 he0 hm0_mod hinv_nat
  obtain ⟨_, he_mod, he_lo, he_hi, he_b0, he_b1⟩ := updateDe62_row_spec hm0 hm256 hl1_qr
    hdlo hdhi helo hehi hsd hse hd0 he0 hm0_mod hinv_nat
  have hd_can' : (updateDe62 d e t (makeModinfo m)).1.IsCanonical 5 :=
    isCanonical_ofInt (by norm_num) le_rfl _
  have he_can' : (updateDe62 d e t (makeModinfo m)).2.IsCanonical 5 :=
    isCanonical_ofInt (by norm_num) le_rfl _
  have hd_ev : evalSigned62 5 (updateDe62 d e t (makeModinfo m)).1 =
      (t.u * evalSigned62 5 d + t.v * evalSigned62 5 e +
        ((t.u * (if (d.v 4).toInt < 0 then 1 else 0) +
          t.v * (if (e.v 4).toInt < 0 then 1 else 0)) -
          (((makeModinfo m).modulusInv62.toNat : ℤ) *
            (t.u * (d.v 0).toInt + t.v * (e.v 0).toInt +
              (t.u * (if (d.v 4).toInt < 0 then 1 else 0) +
                t.v * (if (e.v 4).toInt < 0 then 1 else 0)) *
                ((makeModinfo m).modulus.v 0).toInt)) % (2 ^ 62 : ℤ)) * m) / (2 ^ 62 : ℤ) := by
    unfold updateDe62
    dsimp only
    rw [hm_eval]
    exact evalSigned62_ofInt (by norm_num) le_rfl hd_b0 hd_b1
  have he_ev : evalSigned62 5 (updateDe62 d e t (makeModinfo m)).2 =
      (t.q * evalSigned62 5 d + t.r * evalSigned62 5 e +
        ((t.q * (if (d.v 4).toInt < 0 then 1 else 0) +
          t.r * (if (e.v 4).toInt < 0 then 1 else 0)) -
          (((makeModinfo m).modulusInv62.toNat : ℤ) *
            (t.q * (d.v 0).toInt + t.r * (e.v 0).toInt +
              (t.q * (if (d.v 4).toInt < 0 then 1 else 0) +
                t.r * (if (e.v 4).toInt < 0 then 1 else 0)) *
                ((makeModinfo m).modulus.v 0).toInt)) % (2 ^ 62 : ℤ)) * m) / (2 ^ 62 : ℤ) := by
    unfold updateDe62
    dsimp only
    rw [hm_eval]
    exact evalSigned62_ofInt (by norm_num) le_rfl he_b0 he_b1
  refine ⟨hd_can', he_can', hd_ev ▸ hd_lo, hd_ev ▸ hd_hi, he_ev ▸ he_lo, he_ev ▸ he_hi,
    hd_ev ▸ hd_mod, he_ev ▸ he_mod, ?_⟩
  intro hd_zero hv_zero
  have hd_eq0 : d = Signed62.ofInt 5 0 := by
    rw [signed62_eq_ofInt_of_canonical hd_can, hd_zero]
  have hdv0 : (d.v 0).toInt = 0 := by
    rw [hd_eq0, Signed62.ofInt_v_lt (k := 0) (by norm_num)]
    simp
  have hdv4 : (d.v 4).toInt = 0 := by
    rw [hd_eq0, Signed62.ofInt_v_eq (k := 4) (by norm_num)]
    simp
  rw [hd_ev, hd_zero, hv_zero, hdv0, hdv4]
  simp

/-- Variable-length update `secp256k1_modinv64_update_fg_62_var` (Figure 14, line 642):
computes `(Signed62.ofInt len ((u·f + v·g) / 2^62), Signed62.ofInt len ((q·f + r·g) / 2^62))`. -/
def updateFg62Var (len : ℕ) (f g : Signed62) (t : Trans2x2) : Signed62 × Signed62 :=
  let fVal := evalSigned62 len f
  let gVal := evalSigned62 len g
  (Signed62.ofInt len ((t.u * fVal + t.v * gVal) / (2 ^ 62 : ℤ)),
   Signed62.ofInt len ((t.q * fVal + t.r * gVal) / (2 ^ 62 : ℤ)))

/-- Specification of `updateFg62Var` combining `transN_apply` with the Section 7.1 "close call"
theorem (`divstepN_preserves_twos_complement_range`): when `t = transN 62 st` for a canonical
`len`-limb pair `(f, g)`, the updated `len`-limb pair never overflows its signed top limb and
equals `((divstepN 62 st).f, (divstepN 62 st).g)`. -/
theorem updateFg62Var_spec {len : ℕ} {f g : Signed62} {st : DivstepState}
    (hf_can : f.IsCanonical len) (hg_can : g.IsCanonical len)
    (hf_val : st.f = evalSigned62 len f) (hg_val : st.g = evalSigned62 len g)
    (hf_odd : Odd st.f) :
    let res := updateFg62Var len f g (transN 62 st)
    res.1.IsCanonical len ∧ res.2.IsCanonical len ∧
    evalSigned62 len res.1 = (divstepN 62 st).f ∧
    evalSigned62 len res.2 = (divstepN 62 st).g := by
  have hlen1 := hf_can.one_le
  have hlen5 := hf_can.le_five
  obtain ⟨hflo, hfhi⟩ := evalSigned62_bounds_of_canonical hf_can
  obtain ⟨hglo, hghi⟩ := evalSigned62_bounds_of_canonical hg_can
  have hM : (0 : ℤ) < (2 ^ (63 + 62 * (len - 1)) : ℤ) := by positivity
  obtain ⟨hflo', hfhi', hglo', hghi'⟩ :=
    divstepN_preserves_twos_complement_range 62 hM hf_odd
      (hf_val ▸ hflo) (hf_val ▸ hfhi) (hg_val ▸ hglo) (hg_val ▸ hghi)
  obtain ⟨happ_f, happ_g⟩ := transN_apply 62 hf_odd
  have hdiv_f : ((transN 62 st).u * evalSigned62 len f + (transN 62 st).v * evalSigned62 len g) /
      (2 ^ 62 : ℤ) = (divstepN 62 st).f := by
    rw [← hf_val, ← hg_val, happ_f]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hdiv_g : ((transN 62 st).q * evalSigned62 len f + (transN 62 st).r * evalSigned62 len g) /
      (2 ^ 62 : ℤ) = (divstepN 62 st).g := by
    rw [← hf_val, ← hg_val, happ_g]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  unfold updateFg62Var
  dsimp only
  rw [hdiv_f, hdiv_g]
  exact ⟨isCanonical_ofInt hlen1 hlen5 _, isCanonical_ofInt hlen1 hlen5 _,
    evalSigned62_ofInt hlen1 hlen5 hflo' hfhi',
    evalSigned62_ofInt hlen1 hlen5 hglo' hghi'⟩

/-- Faithful model of `secp256k1_modinv64_normalize_62` (Figure 14, line 687): normalizes
`d ∈ (-2m, m)` with sign word `sign = f.v[len - 1]` into `[0, m)`. -/
def normalize62 (d : Signed62) (sign : BitVec 64) (modinfo : Modinfo) : Signed62 :=
  let mVal := evalSigned62 5 modinfo.modulus
  let d0 := evalSigned62 5 d
  let d1 := if d0 < 0 then d0 + mVal else d0
  let d2 := if sign.toInt < 0 then -d1 else d1
  let d3 := if d2 < 0 then d2 + mVal else d2
  Signed62.ofInt 5 d3

/-- Specification of `normalize62`: maps any `d ∈ (-2m, m)` (`0 < m < 2^256`) to a canonical
5-limb representation in `[0, m)` congruent to `±d` modulo `m` according to the sign of `sign`,
and sends `0` to `0`. -/
theorem normalize62_spec {d : Signed62} {sign : BitVec 64} {m : ℤ}
    (hm0 : 0 < m) (hm256 : m < 2 ^ 256)
    (hdlo : -2 * m < evalSigned62 5 d) (hdhi : evalSigned62 5 d < m) :
    let out := normalize62 d sign (makeModinfo m)
    out.IsCanonical 5 ∧
    0 ≤ evalSigned62 5 out ∧ evalSigned62 5 out < m ∧
    evalSigned62 5 out ≡
      (if sign.toInt < 0 then -evalSigned62 5 d else evalSigned62 5 d) [ZMOD m] ∧
    (evalSigned62 5 d = 0 → evalSigned62 5 out = 0) := by
  have hm_bnd := range_pow311_of_pow256 (x := m) (by linarith) hm256
  have hm_eval : evalSigned62 5 (makeModinfo m).modulus = m := by
    rw [makeModinfo_modulus]
    exact evalSigned62_ofInt (by norm_num) le_rfl hm_bnd.1 hm_bnd.2
  set d0 := evalSigned62 5 d
  set d1 := if d0 < 0 then d0 + m else d0
  set d2 := if sign.toInt < 0 then -d1 else d1
  set d3 := if d2 < 0 then d2 + m else d2
  have hd1_range : -m < d1 ∧ d1 < m := by
    dsimp only [d1]; split_ifs <;> constructor <;> linarith
  have hd1_mod : d1 ≡ d0 [ZMOD m] := by
    dsimp only [d1]; split_ifs
    · rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    · exact Int.ModEq.refl _
  have hd2_range : -m < d2 ∧ d2 < m := by
    dsimp only [d2]; split_ifs <;> constructor <;> linarith
  have hd2_mod : d2 ≡ (if sign.toInt < 0 then -d0 else d0) [ZMOD m] := by
    dsimp only [d2]; split_ifs
    · exact hd1_mod.neg
    · exact hd1_mod
  have hd3_range : 0 ≤ d3 ∧ d3 < m := by
    dsimp only [d3]; split_ifs <;> constructor <;> linarith
  have hd3_mod : d3 ≡ (if sign.toInt < 0 then -d0 else d0) [ZMOD m] := by
    have hstep : d3 ≡ d2 [ZMOD m] := by
      dsimp only [d3]; split_ifs
      · rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      · exact Int.ModEq.refl _
    exact hstep.trans hd2_mod
  have hout_eq : normalize62 d sign (makeModinfo m) = Signed62.ofInt 5 d3 := by
    unfold normalize62; dsimp only; rw [hm_eval]
  have hd3_bnd := range_pow311_of_pow256 (x := d3) (by linarith) (by linarith)
  have hout_eval : evalSigned62 5 (normalize62 d sign (makeModinfo m)) = d3 := by
    rw [hout_eq]
    exact evalSigned62_ofInt (by norm_num) le_rfl hd3_bnd.1 hd3_bnd.2
  refine ⟨hout_eq ▸ isCanonical_ofInt (by norm_num) le_rfl d3,
    hout_eval ▸ hd3_range.1, hout_eval ▸ hd3_range.2, hout_eval ▸ hd3_mod, ?_⟩
  intro hd0_zero
  rw [hout_eval]
  simp only [d3, d2, d1, hd0_zero]
  split_ifs <;> omega

end Papers.arxiv_2507_17956
