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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Formal Verification of the Safegcd Implementation

This module defines the core mathematical and algorithmic structures for the Lean 4 formalization
of *Formal Verification of the Safegcd Implementation* (`arXiv:2507.17956`) by Russell O'Connor
and Andrew Poelstra.

## Main definitions

* `DivstepState`: state `(delta, f, g)` of the Bernstein–Yang safegcd algorithm (Figure 1), with
  `eta := -delta` matching `libsecp256k1` (Section 6.1, Appendix B).
* `divstep`, `divstepN`: single and iterated safegcd divstep transitions (Figure 1).
* `Trans2x2`, `stepTrans`, `transN`: 2×2 transition matrices batching `n` divsteps (Sections 4,
  6.1, 7.1, Appendix B).
* `modInv`: canonical modular inverse in `[0, m)` with `modInv 0 m = 0` (Figure 10, Footnote 5).
* `ctz64`: count-trailing-zeros on 64-bit words `BitVec 64` (Appendix B, Figure 13).
* `Signed62`, `evalSigned62`, `Signed62.IsCanonical`, `Signed62.ofInt`, `Modinfo`,
  `makeModinfo`: the 5-limb base-`2^62` signed integer representation and modulus metadata used in
  `libsecp256k1`'s `secp256k1_modinv64_var` (Sections 4, 7, 7.1, Figures 10, 11, 14).
-/

public section

namespace Papers.arxiv_2507_17956

/-- State of the high-level Bernstein–Yang safegcd algorithm (Figure 1). -/
@[ext]
structure DivstepState where
  /-- Auxiliary counter `δ` controlling swaps (`η = -δ` in `libsecp256k1`). -/
  delta : ℤ
  /-- Odd integer value `f`. -/
  f : ℤ
  /-- Integer value `g` being reduced toward `0`. -/
  g : ℤ
  deriving DecidableEq, Repr

namespace DivstepState

/-- The negated counter `η = -δ` used in `libsecp256k1`'s `modinv64_impl.h` (Appendix B). -/
def eta (s : DivstepState) : ℤ := -s.delta

/-- `eta` is the negation of `delta`. -/
@[simp]
theorem eta_eq (s : DivstepState) : s.eta = -s.delta := by
  unfold eta; rfl

end DivstepState

/-- Single iteration of the Bernstein–Yang safegcd algorithm (Figure 1). -/
def divstep (s : DivstepState) : DivstepState :=
  if 0 < s.delta ∧ s.g % 2 = 1 then
    ⟨1 - s.delta, s.g, (s.g - s.f) / 2⟩
  else if s.g % 2 = 1 then
    ⟨1 + s.delta, s.f, (s.g + s.f) / 2⟩
  else
    ⟨1 + s.delta, s.f, s.g / 2⟩

/-- Evaluation of `divstep` in the swap branch (`δ > 0` and `g` odd). -/
theorem divstep_of_pos_odd {s : DivstepState} (hd : 0 < s.delta) (hg : Odd s.g) :
    divstep s = ⟨1 - s.delta, s.g, (s.g - s.f) / 2⟩ := by
  have hmod : s.g % 2 = 1 := Int.odd_iff.mp hg
  simp only [divstep, hd, hmod, and_self, ↓reduceIte]

/-- Evaluation of `divstep` in the add branch (`δ ≤ 0` and `g` odd). -/
theorem divstep_of_nonpos_odd {s : DivstepState} (hd : s.delta ≤ 0) (hg : Odd s.g) :
    divstep s = ⟨1 + s.delta, s.f, (s.g + s.f) / 2⟩ := by
  have hmod : s.g % 2 = 1 := Int.odd_iff.mp hg
  have hnd : ¬ (0 < s.delta) := by omega
  simp only [divstep, hnd, false_and, ↓reduceIte, hmod]

/-- Evaluation of `divstep` in the even branch (`g` even). -/
theorem divstep_of_even {s : DivstepState} (hg : Even s.g) :
    divstep s = ⟨1 + s.delta, s.f, s.g / 2⟩ := by
  have hmod : s.g % 2 = 0 := Int.even_iff.mp hg
  have hne : s.g % 2 ≠ 1 := by omega
  simp only [divstep, hne, and_false, ↓reduceIte]

/-- `n` iterations of `divstep`. -/
def divstepN : ℕ → DivstepState → DivstepState
  | 0, s => s
  | n + 1, s => divstep (divstepN n s)

/-- Zero iterations leave the state unchanged. -/
@[simp]
theorem divstepN_zero (s : DivstepState) : divstepN 0 s = s := by
  unfold divstepN; rfl

/-- `n + 1` iterations apply `divstep` after `n` iterations. -/
@[simp]
theorem divstepN_succ (n : ℕ) (s : DivstepState) :
    divstepN (n + 1) s = divstep (divstepN n s) := by
  rw [divstepN]

/-- Composition law for iterated divsteps. -/
theorem divstepN_add (m n : ℕ) (s : DivstepState) :
    divstepN (m + n) s = divstepN n (divstepN m s) := by
  induction n with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, divstepN_succ, ih, divstepN_succ]

/-- One iteration equals `divstep`. -/
theorem divstepN_one (s : DivstepState) : divstepN 1 s = divstep s := by
  rw [divstepN_succ, divstepN_zero]

/-- Shifted successor rule for iterated divsteps. -/
theorem divstepN_succ' (n : ℕ) (s : DivstepState) :
    divstepN (n + 1) s = divstepN n (divstep s) := by
  rw [Nat.add_comm, divstepN_add, divstepN_one]

/-- Integer 2×2 transition matrix `[[u, v], [q, r]]` for batched divsteps (Sections 4, 6.1, 7.1). -/
@[ext]
structure Trans2x2 where
  /-- Top-left entry `u`. -/
  u : ℤ
  /-- Top-right entry `v`. -/
  v : ℤ
  /-- Bottom-left entry `q`. -/
  q : ℤ
  /-- Bottom-right entry `r`. -/
  r : ℤ
  deriving DecidableEq, Repr

namespace Trans2x2

/-- Identity 2×2 transition matrix. -/
@[expose, simps]
def one : Trans2x2 := ⟨1, 0, 0, 1⟩

/-- Matrix product of two 2×2 transition matrices. -/
@[expose, simps]
def mul (a b : Trans2x2) : Trans2x2 :=
  ⟨a.u * b.u + a.v * b.q, a.u * b.v + a.v * b.r,
   a.q * b.u + a.r * b.q, a.q * b.v + a.r * b.r⟩

/-- Determinant `u * r - v * q` of a 2×2 transition matrix (Appendix B, Figure 13). -/
def det (t : Trans2x2) : ℤ := t.u * t.r - t.v * t.q

/-- Determinant formula. -/
theorem det_eq (t : Trans2x2) : t.det = t.u * t.r - t.v * t.q := by
  unfold det; rfl

/-- Left identity for `Trans2x2.mul`. -/
@[simp]
theorem one_mul (t : Trans2x2) : mul one t = t := by
  ext <;> simp [mul, one]

/-- Right identity for `Trans2x2.mul`. -/
@[simp]
theorem mul_one (t : Trans2x2) : mul t one = t := by
  ext <;> simp [mul, one]

/-- Associativity of `Trans2x2.mul`. -/
theorem mul_assoc (a b c : Trans2x2) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul] <;> ring

/-- Determinant of the identity transition matrix is `1`. -/
@[simp]
theorem det_one : one.det = 1 := by
  simp [det, one]

/-- Multiplicativity of the 2×2 determinant. -/
@[simp]
theorem det_mul (a b : Trans2x2) : (mul a b).det = a.det * b.det := by
  simp only [det, mul]
  ring

end Trans2x2

/-- Single-step scaled transition matrix satisfying `2 * (f', g') = stepTrans s * (f, g)`. -/
def stepTrans (s : DivstepState) : Trans2x2 :=
  if 0 < s.delta ∧ s.g % 2 = 1 then
    ⟨0, 2, -1, 1⟩
  else if s.g % 2 = 1 then
    ⟨2, 0, 1, 1⟩
  else
    ⟨2, 0, 0, 1⟩

/-- Single-step matrix in the swap branch (`δ > 0` and `g` odd). -/
theorem stepTrans_of_pos_odd {s : DivstepState} (hd : 0 < s.delta) (hg : Odd s.g) :
    stepTrans s = ⟨0, 2, -1, 1⟩ := by
  have hmod : s.g % 2 = 1 := Int.odd_iff.mp hg
  simp only [stepTrans, hd, hmod, and_self, ↓reduceIte]

/-- Single-step matrix in the add branch (`δ ≤ 0` and `g` odd). -/
theorem stepTrans_of_nonpos_odd {s : DivstepState} (hd : s.delta ≤ 0) (hg : Odd s.g) :
    stepTrans s = ⟨2, 0, 1, 1⟩ := by
  have hmod : s.g % 2 = 1 := Int.odd_iff.mp hg
  have hnd : ¬ (0 < s.delta) := by omega
  simp only [stepTrans, hnd, false_and, ↓reduceIte, hmod]

/-- Single-step matrix in the even branch (`g` even). -/
theorem stepTrans_of_even {s : DivstepState} (hg : Even s.g) :
    stepTrans s = ⟨2, 0, 0, 1⟩ := by
  have hmod : s.g % 2 = 0 := Int.even_iff.mp hg
  have hne : s.g % 2 ≠ 1 := by omega
  simp only [stepTrans, hne, and_false, ↓reduceIte]

/-- Aggregate transition matrix for `n` divsteps starting from `s` (Figure 9 `transN`). -/
def transN : ℕ → DivstepState → Trans2x2
  | 0, _ => Trans2x2.one
  | n + 1, s => Trans2x2.mul (stepTrans (divstepN n s)) (transN n s)

/-- Zero-step transition matrix is the identity. -/
@[simp]
theorem transN_zero (s : DivstepState) : transN 0 s = Trans2x2.one := by
  unfold transN; rfl

/-- Step recurrence for `transN`. -/
@[simp]
theorem transN_succ (n : ℕ) (s : DivstepState) :
    transN (n + 1) s = Trans2x2.mul (stepTrans (divstepN n s)) (transN n s) := by
  rw [transN]

/-- One-step transition matrix equals `stepTrans`. -/
theorem transN_one (s : DivstepState) : transN 1 s = stepTrans s := by
  rw [transN_succ, transN_zero, Trans2x2.mul_one, divstepN_zero]

/-- Composition law for batched transition matrices. -/
theorem transN_add (m n : ℕ) (s : DivstepState) :
    transN (m + n) s = Trans2x2.mul (transN n (divstepN m s)) (transN m s) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, transN_succ, ih, divstepN_add, transN_succ, Trans2x2.mul_assoc]

/-- Canonical modular inverse in `[0, m)` with `modInv 0 m = 0` (Figure 10, Footnote 5). -/
def modInv (x m : ℤ) : ℤ :=
  if m ≤ 1 then 0 else (((x : ZMod m.toNat)⁻¹).val : ℤ)

/-- `modInv 0 m = 0` for all `m` (Footnote 5). -/
@[simp]
theorem modInv_zero (m : ℤ) : modInv 0 m = 0 := by
  unfold modInv
  split_ifs with hm
  · rfl
  · simp only [Int.cast_zero, ZMod.inv_zero, ZMod.val_zero, Nat.cast_zero]

/-- `modInv x m` is always nonnegative. -/
theorem modInv_nonneg (x m : ℤ) : 0 ≤ modInv x m := by
  unfold modInv
  split_ifs
  · exact le_rfl
  · exact Int.natCast_nonneg _

/-- For `1 < m`, `modInv x m < m`. -/
theorem modInv_lt {m : ℤ} (hm : 1 < m) (x : ℤ) : modInv x m < m := by
  have hm0 : ¬ m ≤ 1 := by omega
  have : NeZero m.toNat := ⟨by omega⟩
  unfold modInv
  simp only [hm0, ↓reduceIte]
  have hlt : ((x : ZMod m.toNat)⁻¹).val < m.toNat := ZMod.val_lt _
  omega

/-- For `1 < m` and `gcd x m = 1`, `modInv x m` is a multiplicative inverse of `x` modulo `m`. -/
theorem modInv_mul_modEq {x m : ℤ} (hm : 1 < m) (hgcd : Int.gcd x m = 1) :
    modInv x m * x ≡ 1 [ZMOD m] := by
  have hm0 : ¬ m ≤ 1 := by omega
  have : NeZero m.toNat := ⟨by omega⟩
  unfold modInv
  simp only [hm0, ↓reduceIte]
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hgoal : (((((x : ZMod m.toNat)⁻¹).val : ℤ) * x : ℤ) : ZMod m.toNat) =
      ((1 : ℤ) : ZMod m.toNat) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hcop : Nat.Coprime (x : ZMod m.toNat).val m.toNat := by
      have h1 : Int.gcd x (m.toNat : ℤ) = 1 := by rwa [hm_eq]
      have hnn : 0 ≤ x % (m.toNat : ℤ) := Int.emod_nonneg x (by omega)
      have hlt : x % (m.toNat : ℤ) < m.toNat := Int.emod_lt_of_pos x (by omega)
      have h2 : (x % (m.toNat : ℤ)).toNat = (x : ZMod m.toNat).val := by
        have hcast : ((x % (m.toNat : ℤ) : ℤ) : ZMod m.toNat) = (x : ZMod m.toNat) :=
          ZMod.intCast_mod x m.toNat
        have hval : (((x % (m.toNat : ℤ)).toNat : ℕ) : ZMod m.toNat).val =
            (x % (m.toNat : ℤ)).toNat := ZMod.val_natCast_of_lt (by omega)
        rw [← hval]
        congr 1
        rw [← hcast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      rw [← h2, Nat.Coprime]
      have hgcd_mod : Int.gcd (x % (m.toNat : ℤ)) (m.toNat : ℤ) = Int.gcd x (m.toNat : ℤ) :=
        Int.gcd_emod x (m.toNat : ℤ)
      have hnat : Nat.gcd (x % (m.toNat : ℤ)).toNat m.toNat =
          Int.gcd (x % (m.toNat : ℤ)) (m.toNat : ℤ) := by
        rw [Int.gcd]
        congr 1; omega
      omega
    rw [mul_comm]
    exact (ZMod.mul_inv_eq_gcd (x : ZMod m.toNat)).trans (by rw [hcop.gcd_eq_one, Nat.cast_one])
  rw [← hm_eq]
  exact (ZMod.intCast_eq_intCast_iff _ _ m.toNat).mp hgoal

/-- Uniqueness of the canonical modular inverse in `[0, m)`. -/
theorem eq_modInv_of_modEq {x y m : ℤ} (hm : 1 < m) (hgcd : Int.gcd x m = 1)
    (hy0 : 0 ≤ y) (hym : y < m) (hinv : y * x ≡ 1 [ZMOD m]) :
    y = modInv x m := by
  have h1 : modInv x m * x ≡ 1 [ZMOD m] := modInv_mul_modEq hm hgcd
  have h2 : y ≡ modInv x m [ZMOD m] := by
    calc y = y * 1 := (mul_one y).symm
      _ ≡ y * (modInv x m * x) [ZMOD m] := Int.ModEq.mul_left y h1.symm
      _ = modInv x m * (y * x) := by ring
      _ ≡ modInv x m * 1 [ZMOD m] := Int.ModEq.mul_left (modInv x m) hinv
      _ = modInv x m := mul_one _
  have hlo : 0 ≤ modInv x m := modInv_nonneg x m
  have hhi : modInv x m < m := modInv_lt hm x
  have hmod : y % m = modInv x m % m := h2
  rw [Int.emod_eq_of_lt hy0 hym, Int.emod_eq_of_lt hlo hhi] at hmod
  exact hmod

/-- Helper scanning for the least set bit of `x : BitVec 64` starting from index `k`. -/
private def ctz64Loop (k : ℕ) (x : BitVec 64) : ℕ :=
  if h : k < 64 then
    if x.getLsbD k then k else ctz64Loop (k + 1) x
  else
    64
termination_by 64 - k

/-- Count trailing zero bits of a 64-bit word (returning `64` for `0`). -/
def ctz64 (x : BitVec 64) : ℕ := ctz64Loop 0 x

private theorem ctz64Loop_le (k : ℕ) (x : BitVec 64) : ctz64Loop k x ≤ 64 := by
  unfold ctz64Loop
  split_ifs with h1 h2
  · omega
  · exact ctz64Loop_le (k + 1) x
  · exact le_rfl
termination_by 64 - k

private theorem ctz64Loop_getLsbD_false (k : ℕ) (x : BitVec 64) {j : ℕ}
    (hjk : k ≤ j) (hj : j < ctz64Loop k x) : x.getLsbD j = false := by
  unfold ctz64Loop at hj
  split_ifs at hj with h1 h2
  · omega
  · by_cases hjeq : j = k
    · subst hjeq
      simpa using h2
    · exact ctz64Loop_getLsbD_false (k + 1) x (by omega) hj
  · omega
termination_by 64 - k

private theorem ctz64Loop_getLsbD_true (k : ℕ) (x : BitVec 64)
    (hlt : ctz64Loop k x < 64) : x.getLsbD (ctz64Loop k x) = true := by
  unfold ctz64Loop at hlt ⊢
  split_ifs at hlt ⊢ with h1 h2
  · exact h2
  · exact ctz64Loop_getLsbD_true (k + 1) x hlt
  · omega
termination_by 64 - k

private theorem ctz64Loop_le_of_getLsbD (k : ℕ) (x : BitVec 64) {i : ℕ}
    (hki : k ≤ i) (hi : i < 64) (hbit : x.getLsbD i = true) : ctz64Loop k x ≤ i := by
  unfold ctz64Loop
  split_ifs with h1 h2
  · exact hki
  · have hne : k ≠ i := fun h => by subst h; simp [hbit] at h2
    exact ctz64Loop_le_of_getLsbD (k + 1) x (by omega) hi hbit
  · omega
termination_by 64 - k

/-- `ctz64 x` is at most `64`. -/
theorem ctz64_le (x : BitVec 64) : ctz64 x ≤ 64 :=
  ctz64Loop_le 0 x

/-- Every bit strictly below `ctz64 x` is `false`. -/
theorem getLsbD_of_lt_ctz64 {x : BitVec 64} {j : ℕ} (hj : j < ctz64 x) :
    x.getLsbD j = false :=
  ctz64Loop_getLsbD_false 0 x (Nat.zero_le j) hj

/-- If `ctz64 x < 64`, bit `ctz64 x` is `true`. -/
theorem getLsbD_ctz64_of_lt {x : BitVec 64} (hlt : ctz64 x < 64) :
    x.getLsbD (ctz64 x) = true :=
  ctz64Loop_getLsbD_true 0 x hlt

/-- If bit `i < 64` of `x` is `true`, then `ctz64 x ≤ i`. -/
theorem ctz64_le_of_getLsbD {x : BitVec 64} {i : ℕ} (hi : i < 64) (hbit : x.getLsbD i = true) :
    ctz64 x ≤ i :=
  ctz64Loop_le_of_getLsbD 0 x (Nat.zero_le i) hi hbit

/-- Exact characterization of `ctz64 x = k` for `k < 64`. -/
theorem ctz64_eq_iff {x : BitVec 64} {k : ℕ} (hk : k < 64) :
    ctz64 x = k ↔ (∀ j < k, x.getLsbD j = false) ∧ x.getLsbD k = true := by
  constructor
  · intro heq
    rw [← heq]
    exact ⟨fun _ hj => getLsbD_of_lt_ctz64 hj, getLsbD_ctz64_of_lt (x := x) (by omega)⟩
  · rintro ⟨hfalse, htrue⟩
    have hle : ctz64 x ≤ k := ctz64_le_of_getLsbD hk htrue
    by_contra hne
    have hlt : ctz64 x < k := by omega
    have h1 := hfalse (ctz64 x) hlt
    have h2 := getLsbD_ctz64_of_lt (x := x) (by omega)
    simp [h1] at h2

/-- Sentinel-capped trailing zeros `ctz64 (g ||| (allOnes 64 <<< i))` (Figure 13, line 546) is
bounded above by `i` whenever `i < 64`. -/
theorem ctz64_or_sentinel_le (g : BitVec 64) {i : ℕ} (hi : i < 64) :
    ctz64 (g ||| (BitVec.allOnes 64 <<< i)) ≤ i := by
  apply ctz64_le_of_getLsbD hi
  simp [hi]

/-- Every bit of `g` below the sentinel-capped trailing zero count is `false`. -/
theorem getLsbD_of_lt_ctz64_or_sentinel (g : BitVec 64) {i j : ℕ}
    (hj : j < ctz64 (g ||| (BitVec.allOnes 64 <<< i))) : g.getLsbD j = false := by
  have h := getLsbD_of_lt_ctz64 hj
  simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
  exact h.1

/-- When the sentinel-capped trailing zero count is strictly below `i`,
that bit of `g` is `true`. -/
theorem getLsbD_ctz64_or_sentinel_of_lt (g : BitVec 64) {i : ℕ} (hi : i < 64)
    (hlt : ctz64 (g ||| (BitVec.allOnes 64 <<< i)) < i) :
    g.getLsbD (ctz64 (g ||| (BitVec.allOnes 64 <<< i))) = true := by
  have h := getLsbD_ctz64_of_lt (x := g ||| (BitVec.allOnes 64 <<< i)) (by omega)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Bool.or_eq_true] at h
  rcases h with hg | hs
  · exact hg
  · simp only [hlt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true] at hs

/-- Five-limb base-`2^62` signed integer representation `secp256k1_modinv64_signed62`
(Sections 4, 7, 7.1, Figures 10, 11, 14). -/
@[ext]
structure Signed62 where
  /-- Five signed 64-bit limbs in little-endian base-`2^62` order. -/
  v : Fin 5 → BitVec 64
  deriving DecidableEq

/-- Integer value represented by the bottom `len` limbs (`len ≤ 5`) of a `Signed62`. -/
def evalSigned62 (len : ℕ) (x : Signed62) : ℤ :=
  ∑ k ∈ Finset.range len,
    (if h : k < 5 then (x.v ⟨k, h⟩).toInt else 0) * ((2 ^ 62 : ℤ) ^ k)

/-- Base value `evalSigned62 0 x = 0`. -/
@[simp]
theorem evalSigned62_zero_len (x : Signed62) : evalSigned62 0 x = 0 := by
  unfold evalSigned62; simp

/-- Step equation for `evalSigned62` on the bottom `n + 1` limbs (`n < 5`). -/
theorem evalSigned62_succ {n : ℕ} (hn : n < 5) (x : Signed62) :
    evalSigned62 (n + 1) x = evalSigned62 n x + (x.v ⟨n, hn⟩).toInt * ((2 ^ 62 : ℤ) ^ n) := by
  unfold evalSigned62
  rw [Finset.sum_range_succ]
  simp only [hn, ↓reduceDIte]

/-- `evalSigned62 len` depends only on the bottom `len` limbs. -/
theorem evalSigned62_congr {len : ℕ} {x y : Signed62}
    (h : ∀ k : ℕ, k < len → (hk5 : k < 5) → x.v ⟨k, hk5⟩ = y.v ⟨k, hk5⟩) :
    evalSigned62 len x = evalSigned62 len y := by
  unfold evalSigned62
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  split_ifs with hk5
  · rw [h k hk hk5]
  · rfl

/-- A `Signed62` is canonical of length `len` (`1 ≤ len ≤ 5`) when limbs `0 .. len - 2` lie in
`[0, 2^62)` and the top limb `len - 1` is any signed 64-bit integer. -/
structure Signed62.IsCanonical (len : ℕ) (x : Signed62) : Prop where
  /-- Length is at least `1`. -/
  one_le : 1 ≤ len
  /-- Length is at most `5`. -/
  le_five : len ≤ 5
  /-- Every non-top limb lies in `[0, 2^62)`. -/
  low_bounds : ∀ k : ℕ, k < len - 1 → (hk5 : k < 5) →
    0 ≤ (x.v ⟨k, hk5⟩).toInt ∧ (x.v ⟨k, hk5⟩).toInt < 2 ^ 62

/-- Canonical `len`-limb signed62 representation `Signed62.reprn len x` (Figure 10). -/
def Signed62.ofInt (len : ℕ) (x : ℤ) : Signed62 :=
  ⟨fun k =>
    if k.1 + 1 < len then
      BitVec.ofInt 64 ((x / ((2 ^ 62 : ℤ) ^ k.1)) % (2 ^ 62 : ℤ))
    else if k.1 + 1 = len then
      BitVec.ofInt 64 (x / ((2 ^ 62 : ℤ) ^ k.1))
    else
      0⟩

/-- Non-top limbs of `Signed62.ofInt len x`. -/
theorem Signed62.ofInt_v_lt {len : ℕ} {x : ℤ} {k : Fin 5} (h : k.1 + 1 < len) :
    (Signed62.ofInt len x).v k = BitVec.ofInt 64 ((x / ((2 ^ 62 : ℤ) ^ k.1)) % (2 ^ 62 : ℤ)) := by
  unfold Signed62.ofInt
  simp only [h, ↓reduceIte]

/-- Top limb of `Signed62.ofInt len x`. -/
theorem Signed62.ofInt_v_eq {len : ℕ} {x : ℤ} {k : Fin 5} (h : k.1 + 1 = len) :
    (Signed62.ofInt len x).v k = BitVec.ofInt 64 (x / ((2 ^ 62 : ℤ) ^ k.1)) := by
  unfold Signed62.ofInt
  have hlt : ¬ (k.1 + 1 < len) := by omega
  simp only [hlt, ↓reduceIte]
  simp only [h, ↓reduceIte]

/-- Unused limbs above `len - 1` of `Signed62.ofInt len x` are `0`. -/
theorem Signed62.ofInt_v_gt {len : ℕ} {x : ℤ} {k : Fin 5} (h : len < k.1 + 1) :
    (Signed62.ofInt len x).v k = 0#64 := by
  unfold Signed62.ofInt
  have hlt : ¬ (k.1 + 1 < len) := by omega
  have hne : k.1 + 1 ≠ len := by omega
  simp only [hlt, hne, ↓reduceIte]
  rfl

/-- The canonical 5-limb signed62 representation of `0` (`{{0, 0, 0, 0, 0}}`, Figure 14). -/
def signed62Zero : Signed62 := Signed62.ofInt 5 0

/-- `signed62Zero` equals `Signed62.ofInt 5 0`. -/
theorem signed62Zero_eq : signed62Zero = Signed62.ofInt 5 0 := by
  unfold signed62Zero; rfl

/-- The canonical 5-limb signed62 constant `SECP256K1_SIGNED62_ONE` (`{{1, 0, 0, 0, 0}}`,
Figure 10, Figure 14). -/
def signed62One : Signed62 := Signed62.ofInt 5 1

/-- `signed62One` equals `Signed62.ofInt 5 1`. -/
theorem signed62One_eq : signed62One = Signed62.ofInt 5 1 := by
  unfold signed62One; rfl

/-- Modulus metadata `secp256k1_modinv64_modinfo` containing the canonical 5-limb modulus and
its inverse modulo `2^62` (Figure 10, Figure 14). -/
@[ext]
structure Modinfo where
  /-- Canonical 5-limb signed62 representation of the odd modulus `m`. -/
  modulus : Signed62
  /-- Inverse of `m` modulo `2^62`, stored in a 64-bit word. -/
  modulusInv62 : BitVec 64
  deriving DecidableEq

/-- Canonical construction `make_modinfo m` for a modulus `m` (Figure 10). -/
def makeModinfo (m : ℤ) : Modinfo :=
  ⟨Signed62.ofInt 5 m, BitVec.ofInt 64 (modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ))⟩

/-- `makeModinfo m` stores `Signed62.ofInt 5 m` as its modulus. -/
@[simp]
theorem makeModinfo_modulus (m : ℤ) : (makeModinfo m).modulus = Signed62.ofInt 5 m := by
  unfold makeModinfo; rfl

/-- For odd `m`, `(makeModinfo m).modulusInv62` satisfies `m * m_inv ≡ 1 [ZMOD 2^62]`. -/
theorem makeModinfo_inv62_spec {m : ℤ} (hm : Odd m) :
    m * ((makeModinfo m).modulusInv62.toNat : ℤ) ≡ 1 [ZMOD (2 ^ 62 : ℤ)] := by
  have hM : (1 : ℤ) < 2 ^ 62 := by norm_num
  have hgcd_m : Int.gcd m (2 ^ 62 : ℤ) = 1 := by
    have hmod2 : m.natAbs % 2 = 1 := by
      rcases hm with ⟨k, rfl⟩
      omega
    have hcop2 : Nat.Coprime m.natAbs 2 := by
      rw [Nat.coprime_two_right]
      exact Nat.odd_iff.mpr hmod2
    have hcop62 : Nat.Coprime m.natAbs (2 ^ 62) := hcop2.pow_right 62
    have hnat : Int.gcd m (2 ^ 62 : ℤ) = Nat.gcd m.natAbs (2 ^ 62) := by
      rw [Int.gcd]
      rfl
    rw [hnat]
    exact hcop62.gcd_eq_one
  have hgcd_mod : Int.gcd (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) = 1 := by
    rw [Int.gcd_emod]
    exact hgcd_m
  have hinv := modInv_mul_modEq hM hgcd_mod
  have hnn : 0 ≤ modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) := modInv_nonneg _ _
  have hlt : modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) < 2 ^ 62 := modInv_lt hM _
  have htoNat : ((makeModinfo m).modulusInv62.toNat : ℤ) =
      modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) := by
    change ((BitVec.ofInt 64 (modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ))).toNat : ℤ) = _
    rw [BitVec.toNat_ofInt]
    have hlt64 : modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) < ((2 ^ 64 : ℕ) : ℤ) := by
      calc modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) < (2 ^ 62 : ℤ) := hlt
        _ < ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    rw [Int.emod_eq_of_lt hnn hlt64, Int.toNat_of_nonneg hnn]
  rw [htoNat]
  calc m * modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ)
      ≡ (m % (2 ^ 62 : ℤ)) * modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) [ZMOD (2 ^ 62 : ℤ)] :=
        Int.ModEq.mul_right _ (Int.mod_modEq m _).symm
    _ = modInv (m % (2 ^ 62 : ℤ)) (2 ^ 62 : ℤ) * (m % (2 ^ 62 : ℤ)) := mul_comm _ _
    _ ≡ 1 [ZMOD (2 ^ 62 : ℤ)] := hinv

end Papers.arxiv_2507_17956
