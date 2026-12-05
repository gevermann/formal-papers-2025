module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchToDecisionDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Read-Only Query-Bit Reader for Catalytic Search-to-Decision

Provides the shared parameter functions, `InputWeightSpec` abstraction (covering both unweighted
search and input-weighted minimum-weight search), catalytic block decoding (`readCatNat`), and the
verified read-only `CatalyticOracleQueryMachine` (`searchQMachine`) answering bit queries for all
six weight-query modes used in `SearchToDecisionCLP` and `SearchToDecision`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Bit-Arithmetic & Catalytic Block Decoding Helpers -/

section BitArithmetic

/-- Reads a `b`-bit little-endian natural number from `τ` starting at offset `off`. -/
@[expose] def readCatNat {cLen : ℕ} (τ : Fin cLen → Bool) (off b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if h : off + i < cLen then (if τ ⟨off + i, h⟩ then 2 ^ i else 0) else 0

theorem readCatNat_eq {cLen : ℕ} (τ : Fin cLen → Bool) (off b : ℕ) :
    readCatNat τ off b = ∑ i ∈ Finset.range b,
      if h : off + i < cLen then (if τ ⟨off + i, h⟩ then 2 ^ i else 0) else 0 := rfl

theorem readCatNat_zero {cLen : ℕ} (τ : Fin cLen → Bool) (off : ℕ) :
    readCatNat τ off 0 = 0 := rfl

theorem readCatNat_succ {cLen : ℕ} (τ : Fin cLen → Bool) (off b : ℕ) :
    readCatNat τ off (b + 1) =
      readCatNat τ off b +
        if h : off + b < cLen then (if τ ⟨off + b, h⟩ then 2 ^ b else 0) else 0 := by
  unfold readCatNat; exact Finset.sum_range_succ _ b

theorem readCatNat_lt {cLen : ℕ} (τ : Fin cLen → Bool) (off b : ℕ) :
    readCatNat τ off b < 2 ^ b := by
  induction b with
  | zero => simp [readCatNat]
  | succ b ih =>
    rw [readCatNat_succ, pow_succ]
    split_ifs <;> omega

theorem readCatNat_congr {cLen : ℕ} {τ₁ τ₂ : Fin cLen → Bool} {off₁ off₂ b : ℕ}
    (h1 : off₁ + b ≤ cLen) (h2 : off₂ + b ≤ cLen)
    (heq : ∀ i (hi : i < b), τ₁ ⟨off₁ + i, by omega⟩ = τ₂ ⟨off₂ + i, by omega⟩) :
    readCatNat τ₁ off₁ b = readCatNat τ₂ off₂ b := by
  unfold readCatNat
  refine Finset.sum_congr rfl fun i hi => ?_
  have hib : i < b := Finset.mem_range.mp hi
  have hl1 : off₁ + i < cLen := by omega
  have hl2 : off₂ + i < cLen := by omega
  simp only [hl1, hl2, ↓reduceDIte, heq i hib]

theorem testBit_readCatNat {cLen : ℕ} (τ : Fin cLen → Bool) (off b i : ℕ) (hi : i < b)
    (hbound : off + b ≤ cLen) :
    Nat.testBit (readCatNat τ off b) i = τ ⟨off + i, by omega⟩ := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [readCatNat_succ]
    have hlt : off + b < cLen := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases hbi : i < b
    · have hdvd : 2 ^ (i + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
      have hdiv : (readCatNat τ off b + if τ ⟨off + b, hlt⟩ then 2 ^ b else 0) / 2 ^ i =
          readCatNat τ off b / 2 ^ i +
            if τ ⟨off + b, hlt⟩ then 2 ^ (b - i) else 0 := by
        cases τ ⟨off + b, hlt⟩
        · simp
        · simp only [↓reduceIte]
          have hpow : 2 ^ b = 2 ^ (b - i) * 2 ^ i := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have heven : (if τ ⟨off + b, hlt⟩ then 2 ^ (b - i) else 0) % 2 = 0 := by
        cases τ ⟨off + b, hlt⟩
        · simp
        · simp only [↓reduceIte]
          obtain ⟨d, hd⟩ : ∃ d, b - i = d + 1 := ⟨b - i - 1, by omega⟩
          rw [hd, pow_succ]; omega
      have hmod : (readCatNat τ off b / 2 ^ i +
            if τ ⟨off + b, hlt⟩ then 2 ^ (b - i) else 0) % 2 =
          readCatNat τ off b / 2 ^ i % 2 := by omega
      rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih hbi (by omega)
    · have hieq : i = b := by omega
      subst hieq
      have hsmall : readCatNat τ off i < 2 ^ i := readCatNat_lt τ off i
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hbit : τ ⟨off + i, hlt⟩
      · simp [Nat.div_eq_of_lt hsmall]
      · simp only [↓reduceIte]
        have hdiv : (readCatNat τ off i + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hsmall]
        simp [hdiv]

/-- Predicate that all bits of `v` strictly below `k` are `true` (carry into bit `k` of `v + 1`).
-/
@[expose] def allOnesBelow (v k : ℕ) : Bool :=
  decide (∀ r < k, Nat.testBit v r = true)

theorem allOnesBelow_zero (v : ℕ) : allOnesBelow v 0 = true := by
  simp [allOnesBelow]

theorem allOnesBelow_succ (v k : ℕ) :
    allOnesBelow v (k + 1) = (allOnesBelow v k && Nat.testBit v k) := by
  unfold allOnesBelow
  by_cases h1 : ∀ r < k, Nat.testBit v r = true <;> by_cases h2 : Nat.testBit v k = true
  · have hall : ∀ r < k + 1, Nat.testBit v r = true := fun r hr => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · exact h1 r hlt
      · exact h2
    rw [decide_eq_true hall, decide_eq_true h1, h2]; rfl
  · have hnot : ¬ ∀ r < k + 1, Nat.testBit v r = true :=
      fun hall => h2 (hall k (Nat.lt_succ_self k))
    rw [decide_eq_false hnot, decide_eq_true h1, Bool.eq_false_iff.mpr h2]; rfl
  · have hnot : ¬ ∀ r < k + 1, Nat.testBit v r = true :=
      fun hall => h1 fun r hr => hall r (by omega)
    rw [decide_eq_false hnot, decide_eq_false h1]; rfl
  · have hnot : ¬ ∀ r < k + 1, Nat.testBit v r = true :=
      fun hall => h1 fun r hr => hall r (by omega)
    rw [decide_eq_false hnot, decide_eq_false h1]; rfl

theorem allOnesBelow_iff_mod (v k : ℕ) :
    allOnesBelow v k = true ↔ v % 2 ^ k = 2 ^ k - 1 := by
  induction k with
  | zero => simp [allOnesBelow_zero, Nat.mod_one]
  | succ k ih =>
    rw [allOnesBelow_succ, Bool.and_eq_true, ih]
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hsplit : v % 2 ^ (k + 1) = v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hlt1 : v % 2 ^ k < 2 ^ k := Nat.mod_lt v hpow
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hsplit, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem testBit_add_one (v bit : ℕ) :
    Nat.testBit (v + 1) bit = xor (Nat.testBit v bit) (allOnesBelow v bit) := by
  have hpow : 0 < 2 ^ bit := Nat.two_pow_pos bit
  have hdm := Nat.div_add_mod v (2 ^ bit)
  have hmlt : v % 2 ^ bit < 2 ^ bit := Nat.mod_lt v hpow
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases hc : allOnesBelow v bit with
  | true =>
    have hmod : v % 2 ^ bit = 2 ^ bit - 1 := (allOnesBelow_iff_mod v bit).mp hc
    have hv1 : v + 1 = 2 ^ bit * (v / 2 ^ bit + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    have hdiv : (v + 1) / 2 ^ bit = v / 2 ^ bit + 1 := by
      rw [hv1, Nat.mul_div_right _ hpow]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ bit) with h0 | h1
    · simp [show (v / 2 ^ bit + 1) % 2 = 1 by omega, h0]
    · simp [show (v / 2 ^ bit + 1) % 2 = 0 by omega, h1]
  | false =>
    have hne : v % 2 ^ bit ≠ 2 ^ bit - 1 := fun h => by
      have := (allOnesBelow_iff_mod v bit).mpr h; rw [hc] at this; cases this
    have hlt1 : v % 2 ^ bit + 1 < 2 ^ bit := by omega
    have hv1 : v + 1 = 2 ^ bit * (v / 2 ^ bit) + (v % 2 ^ bit + 1) := by omega
    have hdiv : (v + 1) / 2 ^ bit = v / 2 ^ bit := by
      rw [hv1, Nat.mul_add_div hpow, Nat.div_eq_of_lt hlt1, add_zero]
    simp [hdiv]

theorem div_two_iterate (v k : ℕ) : (fun a : ℕ => a / 2)^[k] v = v / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← pow_succ]

theorem testBit_combined_low {w v bShift bit : ℕ} (hbit : bit < bShift) :
    Nat.testBit (w * 2 ^ bShift + v) bit = Nat.testBit v bit := by
  have hpow : 2 ^ bShift = 2 ^ (bShift - bit) * 2 ^ bit := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv : (w * 2 ^ bShift + v) / 2 ^ bit = w * 2 ^ (bShift - bit) + v / 2 ^ bit := by
    rw [hpow, ← Nat.mul_assoc, mul_comm (w * 2 ^ (bShift - bit)),
      Nat.mul_add_div (Nat.two_pow_pos bit)]
  obtain ⟨d, hd⟩ : ∃ d, bShift - bit = d + 1 := ⟨bShift - bit - 1, by omega⟩
  have heven : (w * 2 ^ (bShift - bit)) % 2 = 0 := by
    rw [hd, pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  simp only [show (w * 2 ^ (bShift - bit) + v / 2 ^ bit) % 2 = v / 2 ^ bit % 2 by omega]

theorem testBit_combined_high {w v bShift bit : ℕ} (hv : v < 2 ^ bShift) (hbit : bShift ≤ bit) :
    Nat.testBit (w * 2 ^ bShift + v) bit = Nat.testBit w (bit - bShift) := by
  have hpow : 2 ^ bit = 2 ^ bShift * 2 ^ (bit - bShift) := by
    rw [← pow_add, Nat.add_sub_cancel' hbit]
  have hdiv1 : (w * 2 ^ bShift + v) / 2 ^ bShift = w := by
    rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos bShift), Nat.div_eq_of_lt hv, add_zero]
  have hdiv2 : (w * 2 ^ bShift + v) / 2 ^ bit = w / 2 ^ (bit - bShift) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv2]

theorem testBit_two_pow (e bit : ℕ) : Nat.testBit (2 ^ e) bit = decide (bit = e) := by
  by_cases h : bit = e
  · subst h
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_self (Nat.two_pow_pos bit)]
    simp
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hpow : 2 ^ e = 2 ^ (e - bit) * 2 ^ bit := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [Nat.testBit_eq_decide_div_mod_eq, hpow, Nat.mul_div_cancel _ (Nat.two_pow_pos bit)]
      obtain ⟨d, hd⟩ : ∃ d, e - bit = d + 1 := ⟨e - bit - 1, by omega⟩
      rw [hd, pow_succ]
      simp [h, show 2 ^ d * 2 % 2 = 0 by omega]
    · have hlt2 : 2 ^ e < 2 ^ bit := Nat.pow_lt_pow_right (by omega) hgt
      rw [Nat.testBit_lt_two_pow hlt2]
      simp [h]

theorem testBit_prefix_weight {w c bIn bIdx bit : ℕ} (hw : w < 2 ^ bIn) (hc : c ≤ 2) :
    Nat.testBit (w + c * 2 ^ (bIn + bIdx)) bit =
      if bit < bIn then Nat.testBit w bit
      else if bit = bIn + bIdx then decide (c = 1)
      else if bit = bIn + bIdx + 1 then decide (c = 2)
      else false := by
  have hw2 : w < 2 ^ (bIn + bIdx) :=
    lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  rw [add_comm]
  by_cases h1 : bit < bIn
  · simp only [h1, ↓reduceIte]
    exact testBit_combined_low (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bit < bIn + bIdx
    · have hne1 : bit ≠ bIn + bIdx := by omega
      have hne2 : bit ≠ bIn + bIdx + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      rw [testBit_combined_low h2]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [testBit_combined_high hw2 (by omega)]
      by_cases h3 : bit = bIn + bIdx
      · subst h3
        simp only [↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide
      · simp only [h3, ↓reduceIte]
        by_cases h4 : bit = bIn + bIdx + 1
        · subst h4
          simp only [↓reduceIte, Nat.add_sub_cancel_left]
          rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide
        · simp only [h4, ↓reduceIte]
          have hge2 : 2 ≤ bit - (bIn + bIdx) := by omega
          have hlt4 : c < 2 ^ (bit - (bIn + bIdx)) :=
            lt_of_le_of_lt hc (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
              (Nat.pow_le_pow_right (by omega) hge2))
          exact Nat.testBit_lt_two_pow hlt4

end BitArithmetic

/-! ### 2. `InputWeightSpec` & Monotone Bit-Width Parameters -/

section SearchParams

/-- Specification of input-provided non-negative element weights `wIn x : Fin (mFn n) → ℕ` whose
bits are logspace-addressable inside `enc x`. Use `InputWeightSpec.zero` for unweighted search. -/
structure InputWeightSpec (α : Type) (enc : α ↪ List Bool) (mFn bInFn : ℕ → ℕ) where
  /-- Input weight of element `e : Fin (mFn n)` on instance `x`. -/
  wIn : ∀ x : α, Fin (mFn (enc x).length) → ℕ
  /-- Every input weight fits in `bInFn n` bits. -/
  wIn_lt : ∀ x e, wIn x e < 2 ^ bInFn (enc x).length
  /-- Logspace address map `(n, e, bit) ↦ some p` when `(enc x)[p] = Nat.testBit (wIn x e) bit`,
  or `none` when bit `bit` is guaranteed `false`. -/
  bitPos : ℕ × ℕ × ℕ → Option ℕ
  /-- Space computability of `bitPos` in linear space. -/
  bitPos_inSpace : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
    (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)
  /-- Correctness of `bitPos`. -/
  bitPos_spec : ∀ (x : α) (e : Fin (mFn (enc x).length)) (bit : ℕ),
    bit < bInFn (enc x).length →
    match bitPos ((enc x).length, e.val, bit) with
    | some p => ∃ hp : p < (enc x).length, (enc x)[p] = Nat.testBit (wIn x e) bit
    | none => Nat.testBit (wIn x e) bit = false

/-- Zero input weight specification (`bInFn = 0`) for unweighted search (`thm:srch`). -/
def InputWeightSpec.zero (α : Type) (enc : α ↪ List Bool) (mFn : ℕ → ℕ) :
    InputWeightSpec α enc mFn (fun _ => 0) where
  wIn _ _ := 0
  wIn_lt _ _ := by simp
  bitPos _ := none
  bitPos_inSpace := budget_const none
  bitPos_spec _ _ _ h := by omega

/-- Index bit width `bIdx = Nat.log2 (m + 1) + 1`, satisfying `m + 1 < 2 ^ bIdx`. -/
@[expose] def srchBIdx (m : ℕ) : ℕ := Nat.log2 (m + 1) + 1

/-- Catalytic weight bit width per element `bCat = bIdx + 1`. -/
@[expose] def srchBCat (m : ℕ) : ℕ := srchBIdx m + 1

/-- Catalytic shift `bShift = bCat + bIdx + 1`, satisfying `m * 2 ^ bCat < 2 ^ bShift`. -/
@[expose] def srchBShift (m : ℕ) : ℕ := srchBCat m + srchBIdx m + 1

/-- High-weight exponent `eHi = bIdx + bIn + bShift`, so `Mhi = 2 ^ eHi > W(y)` for all `y`. -/
@[expose] def srchEHi (m bIn : ℕ) : ℕ := srchBIdx m + bIn + srchBShift m

/-- Query weight and threshold bit width `bW = eHi + 1`, so `Mhi < 2 ^ bW`. -/
@[expose] def srchBFn (m bIn : ℕ) : ℕ := srchEHi m bIn + 1

/-- Catalytic block length in bits `m * bCat`. -/
@[expose] def srchBlockLen (m : ℕ) : ℕ := m * srchBCat m

/-- Position of virtual scratch RAM bit `blk` (MSB `bIdx` of slot `m - 1` of block `blk`). -/
@[expose] def srchVramPos (m blk : ℕ) : ℕ :=
  blk * srchBlockLen m + (m - 1) * srchBCat m + srchBIdx m

theorem srchBIdx_eq (m : ℕ) : srchBIdx m = Nat.log2 (m + 1) + 1 := rfl
theorem srchBCat_eq (m : ℕ) : srchBCat m = srchBIdx m + 1 := rfl
theorem srchBShift_eq (m : ℕ) : srchBShift m = srchBCat m + srchBIdx m + 1 := rfl
theorem srchEHi_eq (m bIn : ℕ) : srchEHi m bIn = srchBIdx m + bIn + srchBShift m := rfl
theorem srchBFn_eq (m bIn : ℕ) : srchBFn m bIn = srchEHi m bIn + 1 := rfl
theorem srchBlockLen_eq (m : ℕ) : srchBlockLen m = m * srchBCat m := rfl
theorem srchVramPos_eq (m blk : ℕ) :
    srchVramPos m blk = blk * srchBlockLen m + (m - 1) * srchBCat m + srchBIdx m := rfl

theorem srchBIdx_mono : Monotone srchBIdx := fun _ _ h =>
  Nat.add_le_add_right (ComputableInSpace.nat_log2_mono (by omega)) 1

theorem srchBCat_mono : Monotone srchBCat := fun _ _ h =>
  Nat.add_le_add_right (srchBIdx_mono h) 1

theorem srchBShift_mono : Monotone srchBShift := fun _ _ h =>
  Nat.add_le_add_right (Nat.add_le_add (srchBCat_mono h) (srchBIdx_mono h)) 1

theorem srchBFn_mono {mFn bInFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn) :
    Monotone (fun n => srchBFn (mFn n) (bInFn n)) := fun _ _ h => by
  dsimp only; unfold srchBFn srchEHi
  have h1 := srchBIdx_mono (hm h)
  have h2 := hb h
  have h3 := srchBShift_mono (hm h)
  omega

theorem succ_lt_two_pow_srchBIdx (m : ℕ) : m + 1 < 2 ^ srchBIdx m := by
  unfold srchBIdx
  have := Nat.lt_log2_self (n := m + 1)
  have hpos : m + 1 ≠ 0 := Nat.succ_ne_zero m
  exact (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)

theorem lt_two_pow_srchBIdx (m : ℕ) : m < 2 ^ srchBIdx m :=
  lt_trans (Nat.lt_succ_self m) (succ_lt_two_pow_srchBIdx m)

theorem mul_two_pow_bCat_lt_bShift (m : ℕ) : m * 2 ^ srchBCat m < 2 ^ srchBShift m := by
  have hm := lt_two_pow_srchBIdx m
  have h1 : m * 2 ^ srchBCat m < 2 ^ srchBIdx m * 2 ^ srchBCat m :=
    Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
  rw [← pow_add] at h1
  refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) ?_)
  unfold srchBShift; omega

theorem two_pow_bCat_lt_bShift (m : ℕ) : 2 ^ srchBCat m < 2 ^ srchBShift m := by
  refine Nat.pow_lt_pow_right (by omega) ?_
  unfold srchBShift srchBIdx; omega

theorem combinedWeight_lt_two_pow {m bIn : ℕ} {wIn vCat : Fin m → ℕ}
    (hw : ∀ e, wIn e < 2 ^ bIn) (hv : ∀ e, vCat e < 2 ^ srchBCat m) (e : Fin m) :
    combinedWeight wIn vCat (2 ^ srchBShift m) e < 2 ^ (bIn + srchBShift m) := by
  dsimp only [combinedWeight_eq]
  have h1 : wIn e ≤ 2 ^ bIn - 1 := Nat.le_sub_one_of_lt (hw e)
  have h2 : vCat e + 1 ≤ 2 ^ srchBCat m := hv e
  have h3 := two_pow_bCat_lt_bShift m
  have hmul : wIn e * 2 ^ srchBShift m ≤ (2 ^ bIn - 1) * 2 ^ srchBShift m :=
    Nat.mul_le_mul_right _ h1
  have hpow : 2 ^ (bIn + srchBShift m) = (2 ^ bIn - 1) * 2 ^ srchBShift m + 2 ^ srchBShift m := by
    have h1' : 1 ≤ 2 ^ bIn := Nat.one_le_two_pow
    conv_lhs => rw [pow_add, show 2 ^ bIn = (2 ^ bIn - 1) + 1 by omega, Nat.add_mul, one_mul]
  omega

theorem subsetWeight_combined_lt_Mhi {m bIn : ℕ} {wIn vCat : Fin m → ℕ}
    (hw : ∀ e, wIn e < 2 ^ bIn) (hv : ∀ e, vCat e < 2 ^ srchBCat m) (y : Fin m → Bool) :
    subsetWeight (combinedWeight wIn vCat (2 ^ srchBShift m)) y < 2 ^ srchEHi m bIn := by
  have hle := subsetWeight_le_mul (fun e => Nat.le_of_lt (combinedWeight_lt_two_pow hw hv e)) y
  have hm := lt_two_pow_srchBIdx m
  have h1 : m * 2 ^ (bIn + srchBShift m) < 2 ^ srchBIdx m * 2 ^ (bIn + srchBShift m) :=
    Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
  rw [← pow_add, show srchBIdx m + (bIn + srchBShift m) = srchEHi m bIn by
    unfold srchEHi; omega] at h1
  omega

theorem srchVramPos_lt {m blk N : ℕ} (hm : 0 < m) (hblk : blk < N) :
    srchVramPos m blk < N * srchBlockLen m := by
  unfold srchVramPos srchBlockLen srchBCat
  set k := srchBIdx m
  have h1 : (m - 1) * (k + 1) + k < m * (k + 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have h2 : blk * (m * (k + 1)) + m * (k + 1) ≤ N * (m * (k + 1)) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hblk
  omega

end SearchParams

/-! ### 3. Read-Only Query-Bit Reader (`searchQMachine`) -/

section QueryReader

/-- Query parameters passed by an outer catalytic search machine to `searchQInit`. -/
structure SearchQParams where
  /-- Input length `n = (enc x).length`. -/
  n : ℕ
  /-- Witness length `m = mFn n`. -/
  m : ℕ
  /-- Input weight bit width `bIn = bInFn n`. -/
  bIn : ℕ
  /-- Catalytic block index `blk`. -/
  blk : ℕ
  /-- `1` iff block `blk` is currently compressed (slot `m - 1` swapped with `modIdx`). -/
  isComp : ℕ
  /-- Query mode: `0`=unmodified, `1`=set `modIdx` to `w0+1`, `2`=set `modIdx` to `0`,
  `3`=set `modIdx` to `Mhi`, `4`=pure `wIn`, `5`=prefix-fixing at `j = modIdx`. -/
  modKind : ℕ
  /-- Target coordinate `e` (or prefix index `j` in mode `5`). -/
  modIdx : ℕ
  /-- Minimum weight `w0` used in mode `1` (`w0 + 1`). -/
  w0 : ℕ
  /-- Query threshold `thr`. -/
  thr : ℕ
  deriving DecidableEq

/-- Fixed-length `List ℕ` serialization of `SearchQParams`. -/
@[expose] def SearchQParams.toList (p : SearchQParams) : List ℕ :=
  [p.n, p.m, p.bIn, p.blk, p.isComp, p.modKind, p.modIdx, p.w0, p.thr]

/-- Prefix-free binary encoding of `SearchQParams`. -/
@[expose] def encSearchQParams : SearchQParams ↪ List Bool where
  toFun p := encList encNat p.toList
  inj' a b h := by
    have hl := (encList encNat).injective h
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    simp only [SearchQParams.toList, List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
    rfl

/-- State of the 5-mode read-only query-bit reader `searchQMachine`:
- `mode = 0`: halted with output `if hasOut = 1 then some (carry = 1) else none`
- `mode = 1`: issue `readInput addr`, halt with `some (rep.getD false)`
- `mode = 2`: carry-scan `rem` catalytic bits from `addr`, then if `readLast = 1` read bit at
  `addr + rem` and XOR with `carry`, else halt with `some (carry = 1)`
- `mode = 3`: divide `acc` by 2 for `rem` `nop` steps, then halt with `some (acc % 2 = 1)`
- `mode = 4`: issue `readCat addr`, halt with `some (!(rep.getD false))`. -/
structure SearchQSt where
  /-- Current virtual query-reader decoding mode. -/
  mode : ℕ
  /-- Target bit index requested on the virtual weighted query. -/
  addr : ℕ
  /-- Remaining bit offset inside the current query field. -/
  rem : ℕ
  /-- Carry or framing flag during bit extraction. -/
  carry : ℕ
  /-- Most recently read bit from the underlying tape. -/
  readLast : ℕ
  /-- Decoded bit or integer accumulator. -/
  acc : ℕ
  deriving DecidableEq

/-- Fixed-length `List ℕ` serialization of `SearchQSt`. -/
@[expose] def SearchQSt.toList (r : SearchQSt) : List ℕ :=
  [r.mode, r.addr, r.rem, r.carry, r.readLast, r.acc]

/-- Prefix-free binary encoding of `SearchQSt`. -/
@[expose] def encSearchQSt : SearchQSt ↪ List Bool where
  toFun r := encList encNat r.toList
  inj' a b h := by
    have hl := (encList encNat).injective h
    rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
    simp only [SearchQSt.toList, List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
    rfl

/-- Halted reader state returning `none` (past end of query). -/
@[expose] def SearchQSt.haltNone : SearchQSt := ⟨0, 0, 0, 0, 0, 0⟩

/-- Halted reader state returning `some b`. -/
@[expose] def SearchQSt.haltSome (b : Bool) : SearchQSt := ⟨0, 0, 0, if b then 1 else 0, 1, 0⟩

/-- Initialize `SearchQSt` to read bit `pos` of the virtual weighted query specified by `p`. -/
@[expose] def searchQInit (bitPos : ℕ × ℕ × ℕ → Option ℕ) (arg : SearchQParams × ℕ) : SearchQSt :=
  let p := arg.1
  let pos := arg.2
  let bIdx := srchBIdx p.m
  let bCat := srchBCat p.m
  let bShift := srchBShift p.m
  let eHi := srchEHi p.m p.bIn
  let bW := srchBFn p.m p.bIn
  if pos < p.n then
    ⟨1, pos, 0, 0, 0, 0⟩
  else if pos < p.n + p.m * bW then
    let e := (pos - p.n) / bW
    let bit := (pos - p.n) % bW
    if p.modKind = 4 then
      if bit < p.bIn then
        match bitPos (p.n, e, bit) with
        | some addr => ⟨1, addr, 0, 0, 0, 0⟩
        | none => SearchQSt.haltSome false
      else SearchQSt.haltSome false
    else if p.modKind = 5 then
      if bit < p.bIn then
        match bitPos (p.n, e, bit) with
        | some addr => ⟨1, addr, 0, 0, 0, 0⟩
        | none => SearchQSt.haltSome false
      else if bit = p.bIn + bIdx then
        SearchQSt.haltSome (decide (p.modIdx < e))
      else if bit = p.bIn + bIdx + 1 then
        if e < p.modIdx then ⟨4, srchVramPos p.m e, 0, 0, 0, 0⟩
        else SearchQSt.haltSome false
      else SearchQSt.haltSome false
    else if p.modKind = 1 ∧ e = p.modIdx then
      ⟨3, 0, bit, 0, 0, p.w0 + 1⟩
    else if p.modKind = 2 ∧ e = p.modIdx then
      SearchQSt.haltSome false
    else if p.modKind = 3 ∧ e = p.modIdx then
      SearchQSt.haltSome (decide (bit = eHi))
    else
      let slot := if p.isComp = 1 ∧ e = p.m - 1 then p.modIdx else e
      let base := p.blk * srchBlockLen p.m + slot * bCat
      if bit < bCat then ⟨2, base, bit, 1, 1, 0⟩
      else if bit = bCat then ⟨2, base, bCat, 1, 0, 0⟩
      else if bit < bShift then SearchQSt.haltSome false
      else if bit < bShift + p.bIn then
        match bitPos (p.n, e, bit - bShift) with
        | some addr => ⟨1, addr, 0, 0, 0, 0⟩
        | none => SearchQSt.haltSome false
      else SearchQSt.haltSome false
  else if pos < p.n + p.m * bW + bW then
    ⟨3, 0, pos - p.n - p.m * bW, 0, 0, p.thr⟩
  else
    SearchQSt.haltNone

/-- Read-only `CatalyticOracleQueryMachine` executing `SearchQSt`. -/
@[expose] def searchQMachine : CatalyticOracleQueryMachine SearchQSt where
  init := SearchQSt.haltNone
  action r :=
    if r.mode = 1 then .readInput r.addr
    else if r.mode = 2 then
      if 0 < r.rem ∨ r.readLast = 1 then .readCat r.addr else .nop
    else if r.mode = 4 then .readCat r.addr
    else .nop
  next arg :=
    let r := arg.1
    let rep := arg.2
    if r.mode = 1 then SearchQSt.haltSome (rep.getD false)
    else if r.mode = 2 then
      if 0 < r.rem then
        let c' := if r.carry = 1 ∧ rep.getD false = true then 1 else 0
        ⟨2, r.addr + 1, r.rem - 1, c', r.readLast, 0⟩
      else if r.readLast = 1 then
        SearchQSt.haltSome (xor (rep.getD false) (decide (r.carry = 1)))
      else
        SearchQSt.haltSome (decide (r.carry = 1))
    else if r.mode = 3 then
      if 0 < r.rem then ⟨3, 0, r.rem - 1, 0, 0, r.acc / 2⟩
      else SearchQSt.haltSome (decide (r.acc % 2 = 1))
    else if r.mode = 4 then
      SearchQSt.haltSome (!(rep.getD false))
    else r
  halted r := decide (r.mode = 0)

/-- Decoded output bit from a halted `SearchQSt`. -/
@[expose] def searchQOut (r : SearchQSt) : Option Bool :=
  if r.readLast = 1 then some (decide (r.carry = 1)) else none

/-! ### 4. Semantic Query Word & Exact `QReaderSpec` -/

theorem searchQInit_zero_of_m_zero (bitPos : ℕ × ℕ × ℕ → Option ℕ) (p : SearchQParams)
    (hm : p.m = 0) (hb : p.bIn = 0) (hthr : p.thr = 0) :
    searchQInit bitPos (p, 0) = if 0 < p.n then ⟨1, 0, 0, 0, 0, 0⟩ else ⟨3, 0, 0, 0, 0, 0⟩ := by
  unfold searchQInit; by_cases h0 : 0 < p.n <;> simp only [hm, hb, hthr, zero_mul, add_zero, h0,
    show 0 < p.n + srchBFn 0 0 from Nat.add_pos_right _ (Nat.succ_pos _), ↓reduceIte, Nat.zero_sub]

/-- Element weight vector defined by `p : SearchQParams` on catalytic tape `τ` and input weights
`wIn`. -/
@[expose] def searchQueryWeight {m cLen : ℕ} (wIn : Fin m → ℕ) (p : SearchQParams)
    (τ : Fin cLen → Bool) (e : Fin m) : ℕ :=
  let bIdx := srchBIdx m
  let bCat := srchBCat m
  let bShift := srchBShift m
  let eHi := srchEHi m p.bIn
  if p.modKind = 4 then wIn e
  else if p.modKind = 5 then
    let c : ℕ :=
      if p.modIdx < e.val then 1
      else if e.val < p.modIdx then
        let vp := srchVramPos m e.val
        if h : vp < cLen then if τ ⟨vp, h⟩ then 0 else 2 else 2
      else 0
    wIn e + c * 2 ^ (p.bIn + bIdx)
  else if p.modKind = 1 ∧ e.val = p.modIdx then p.w0 + 1
  else if p.modKind = 2 ∧ e.val = p.modIdx then 0
  else if p.modKind = 3 ∧ e.val = p.modIdx then 2 ^ eHi
  else
    let slot := if p.isComp = 1 ∧ e.val = m - 1 then p.modIdx else e.val
    let v := readCatNat τ (p.blk * srchBlockLen m + slot * bCat) bCat
    combinedWeight wIn (fun _ => v) (2 ^ bShift) e

theorem searchQueryWeight_eq {m cLen : ℕ} (wIn : Fin m → ℕ) (p : SearchQParams)
    (τ : Fin cLen → Bool) (e : Fin m) :
    searchQueryWeight wIn p τ e =
      if p.modKind = 4 then wIn e
      else if p.modKind = 5 then
        let c := if p.modIdx < e.val then 1 else if e.val < p.modIdx then
          if h : srchVramPos m e.val < cLen then if τ ⟨srchVramPos m e.val, h⟩ then 0 else 2
          else 2 else 0
        wIn e + c * 2 ^ (p.bIn + srchBIdx m)
      else if p.modKind = 1 ∧ e.val = p.modIdx then p.w0 + 1
      else if p.modKind = 2 ∧ e.val = p.modIdx then 0
      else if p.modKind = 3 ∧ e.val = p.modIdx then 2 ^ srchEHi m p.bIn
      else combinedWeight wIn (fun _ => readCatNat τ (p.blk * srchBlockLen m +
        (if p.isComp = 1 ∧ e.val = m - 1 then p.modIdx else e.val) * srchBCat m)
        (srchBCat m)) (2 ^ srchBShift m) e := rfl

/-- Validity invariants on `SearchQParams` guaranteeing every weight and threshold fits in
`srchBFn m bIn` bits and every catalytic address is `< cLen`. -/
@[expose] def SearchQParams.Valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (x : α) (cLen : ℕ) (p : SearchQParams) : Prop :=
  let n := (enc x).length
  let m := mFn n
  let bIn := bInFn n
  p.n = n ∧ p.m = m ∧ p.bIn = bIn ∧
  p.w0 + 1 < 2 ^ srchBFn m bIn ∧
  p.thr < 2 ^ srchBFn m bIn ∧
  (p.modKind = 5 → p.modIdx ≤ m ∧ m * srchBlockLen m ≤ cLen) ∧
  (p.modKind ≠ 4 → p.modKind ≠ 5 →
    (p.blk + 1) * srchBlockLen m ≤ cLen ∧ (p.isComp = 1 → p.modIdx < m))

theorem SearchQParams.valid_iff {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    {x : α} {cLen : ℕ} {p : SearchQParams} : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x
      cLen ↔ let n := (enc x).length; let m := mFn n; let bIn := bInFn n; p.n = n ∧ p.m = m ∧
      p.bIn = bIn ∧ p.w0 + 1 < 2 ^ srchBFn m bIn ∧ p.thr < 2 ^ srchBFn m bIn ∧
      (p.modKind = 5 → p.modIdx ≤ m ∧ m * srchBlockLen m ≤ cLen) ∧ (p.modKind ≠ 4 → p.modKind ≠ 5 →
        (p.blk + 1) * srchBlockLen m ≤ cLen ∧ (p.isComp = 1 → p.modIdx < m)) := Iff.rfl

/-- Build the `WeightedQuery` corresponding to valid `p : SearchQParams` on catalytic tape `τ`. -/
@[expose] def searchQueryOf {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (p : SearchQParams) (τ : Fin cLen → Bool) (hv : p.Valid (enc := enc) (mFn := mFn)
      (bInFn := bInFn) x cLen) :
    WeightedQuery α enc mFn (fun n => srchBFn (mFn n) (bInFn n))
      (fun n => srchBFn (mFn n) (bInFn n)) where
  inst := x
  weights := searchQueryWeight (wSpec.wIn x) p τ
  threshold := p.thr
  weights_lt e := by
    obtain ⟨_, hm, hb, hw0, _, _, _⟩ := hv
    unfold searchQueryWeight
    by_cases h4 : p.modKind = 4
    · simp only [h4, ↓reduceIte]
      have := wSpec.wIn_lt x e
      refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) ?_)
      unfold srchBFn srchEHi; omega
    · simp only [h4, ↓reduceIte]
      by_cases h5 : p.modKind = 5
      · simp only [h5, ↓reduceIte]
        set c := if p.modIdx < e.val then 1
          else if e.val < p.modIdx then
            let vp := srchVramPos (mFn (enc x).length) e.val
            if h : vp < cLen then if τ ⟨vp, h⟩ then 0 else 2 else 2
          else 0
        have hc : c ≤ 2 := by dsimp [c]; split_ifs <;> omega
        have hw := wSpec.wIn_lt x e
        have hstep : wSpec.wIn x e + c * 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length))
            < 4 * 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)) := by
          have hw2 : wSpec.wIn x e < 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)) :=
            lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
          have hcm : c * 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)) ≤
              2 * 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)) :=
            Nat.mul_le_mul_right _ hc
          omega
        have h4eq : 4 * 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)) =
            2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length) + 2) := by
          rw [pow_add (2 : ℕ) _ 2, pow_two]; ring
        rw [hb]; rw [h4eq] at hstep
        refine lt_of_lt_of_le hstep (Nat.pow_le_pow_right (by omega) ?_)
        unfold srchBFn srchEHi srchBShift srchBCat srchBIdx; omega
      · simp only [h5, ↓reduceIte]
        by_cases h1 : p.modKind = 1 ∧ e.val = p.modIdx
        · simp only [h1]; exact hw0
        · simp only [h1, ↓reduceIte]
          by_cases h2 : p.modKind = 2 ∧ e.val = p.modIdx
          · simp only [h2]; exact Nat.two_pow_pos _
          · simp only [h2, ↓reduceIte]
            by_cases h3 : p.modKind = 3 ∧ e.val = p.modIdx
            · simp only [h3, hb]
              exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
            · simp only [h3, ↓reduceIte]
              have hcb := combinedWeight_lt_two_pow (wSpec.wIn_lt x)
                (fun e' => readCatNat_lt τ
                  (p.blk * srchBlockLen (mFn (enc x).length) +
                    (if p.isComp = 1 ∧ e'.val = mFn (enc x).length - 1 then p.modIdx else e'.val) *
                      srchBCat (mFn (enc x).length))
                  (srchBCat (mFn (enc x).length))) e
              refine lt_of_lt_of_le hcb (Nat.pow_le_pow_right (by omega) ?_)
              unfold srchBFn srchEHi; omega
  threshold_lt := by
    obtain ⟨_, _, _, _, hthr, _, _⟩ := hv
    exact hthr

/-- Virtual query bitstring for `p : SearchQParams` (returns `[]` when invalid). -/
@[expose] noncomputable def searchQWord {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (p : SearchQParams) (τ : Fin cLen → Bool) : List Bool :=
  let _ := Classical.propDecidable
  if hv : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen then
    encWeightedQueryFun enc mFn (fun n => srchBFn (mFn n) (bInFn n))
      (fun n => srchBFn (mFn n) (bInFn n)) (searchQueryOf wSpec x p τ hv)
  else []

theorem searchQWord_of_valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ} (p : SearchQParams)
    (τ : Fin cLen → Bool) (hv : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    searchQWord wSpec x p τ = encWeightedQueryFun enc mFn (fun n => srchBFn (mFn n) (bInFn n))
      (fun n => srchBFn (mFn n) (bInFn n)) (searchQueryOf wSpec x p τ hv) := by
  unfold searchQWord; exact dite_eq_left hv

theorem searchQWord_of_not_valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ} (p : SearchQParams)
    (τ : Fin cLen → Bool) (hv : ¬ p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    searchQWord wSpec x p τ = [] := by
  unfold searchQWord; exact dite_eq_right hv

theorem mem_weightedDecisionLang_searchQueryOf {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (p : SearchQParams) (τ : Fin cLen → Bool)
    (hv : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    searchQueryOf wSpec x p τ hv ∈ WeightedDecisionLang enc mFn (fun n => srchBFn (mFn n) (bInFn n))
      (fun n => srchBFn (mFn n) (bInFn n)) R ↔
      ∃ y : Fin (mFn (enc x).length) → Bool,
        R (x, List.ofFn y) ∧ subsetWeight (searchQueryWeight (wSpec.wIn x) p τ) y ≤ p.thr := Iff.rfl

/-- Exact step simulation of mode 2 (catalytic carry-scan). -/
private theorem searchQMachine_run_mode2 {cLen : ℕ} (input : List Bool) (τ : Fin cLen → Bool)
    (addr : ℕ) (readLast : ℕ) (k : ℕ) (hk : addr + k ≤ cLen) :
    ∀ j ≤ k,
      (searchQMachine.step ∅ input)^[j] ⟨⟨2, addr, k, 1, readLast, 0⟩, τ, [], []⟩ =
        ⟨⟨2, addr + j, k - j,
          if allOnesBelow (readCatNat τ addr k) j then 1 else 0, readLast, 0⟩, τ, [], []⟩ := by
  intro j hj
  induction j with
  | zero => simp [allOnesBelow_zero]
  | succ j ih =>
    have hstep := ih (by omega)
    rw [Function.iterate_succ_apply', hstep]
    unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
    have hrem : 0 < k - j := by omega
    have haddr : addr + j < cLen := by omega
    simp only [show ¬ (2 : ℕ) = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by omega, hrem, true_or, execCatOpSem_eq, haddr, ↓reduceDIte,
      Option.getD_some, show k - j - 1 = k - (j + 1) by omega,
      show addr + j + 1 = addr + (j + 1) by omega]
    congr 1; congr 1
    rw [allOnesBelow_succ]
    have htb : Nat.testBit (readCatNat τ addr k) j = τ ⟨addr + j, haddr⟩ :=
      testBit_readCatNat τ addr k j (by omega) hk
    rw [htb]
    cases allOnesBelow (readCatNat τ addr k) j <;> cases τ ⟨addr + j, haddr⟩ <;> simp

/-- Exact step simulation of mode 3 (divide-by-2 loop). -/
private theorem searchQMachine_run_mode3 {cLen : ℕ} (input : List Bool) (τ : Fin cLen → Bool)
    (v k : ℕ) :
    ∀ j ≤ k,
      (searchQMachine.step ∅ input)^[j] ⟨⟨3, 0, k, 0, 0, v⟩, τ, [], []⟩ =
        ⟨⟨3, 0, k - j, 0, 0, v / 2 ^ j⟩, τ, [], []⟩ := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
    have hrem : 0 < k - j := by omega
    simp only [show ¬ (3 : ℕ) = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 4 by omega,
      hrem, execCatOpSem_eq, show k - j - 1 = k - (j + 1) by omega,
      Nat.div_div_eq_div_mul, ← pow_succ]

private theorem length_encSearchQSt_le (r : SearchQSt) (B : ℕ)
    (h1 : r.mode ≤ B) (h2 : r.addr ≤ B) (h3 : r.rem ≤ B)
    (h4 : r.carry ≤ B) (h5 : r.readLast ≤ B) (h6 : r.acc ≤ B) :
    (encSearchQSt r).length ≤ 12 * (Nat.log2 B + 1) + 6 := by
  have hle : ∀ u, u ≤ B → (encNat u).length ≤ Nat.log2 B + 1 := fun u hu =>
    length_encNat_le_log2 hu
  have hl1 := hle r.mode h1; have hl2 := hle r.addr h2; have hl3 := hle r.rem h3
  have hl4 := hle r.carry h4; have hl5 := hle r.readLast h5; have hl6 := hle r.acc h6
  change (encList encNat [r.mode, r.addr, r.rem, r.carry, r.readLast, r.acc]).length ≤ _
  simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Exact bit-reader correctness for `searchQInit` + `searchQMachine` + `searchQOut` on any valid
`SearchQParams`. -/
theorem searchQMachine_spec_of_valid {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (p : SearchQParams) (τ : Fin cLen → Bool)
    (hv : p.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) (pos : ℕ) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) 4)
    ∃ tq ≤ bW + 1,
      let qRun := fun j => (searchQMachine.step ∅ (enc x))^[j]
        ⟨searchQInit wSpec.bitPos (p, pos), τ, [], []⟩
      searchQMachine.halted (qRun tq).state = true ∧
      (∀ j < tq, searchQMachine.halted (qRun j).state = false) ∧
      searchQOut (qRun tq).state = (searchQWord wSpec x p τ)[pos]? ∧
      (∀ j ≤ tq, (encSearchQSt (qRun j).state).length ≤ 12 * (Nat.log2 Bmax + 1) + 6) ∧
      (∀ j < tq, (searchQMachine.action (qRun j).state).IsReadOnly ∧
        (searchQMachine.action (qRun j).state).scanPos ≤ max n cLen ∧
        (∀ a, searchQMachine.action (qRun j).state = .readCat a → a < cLen)) := by
  dsimp only
  set n := (enc x).length with hn_def
  set m := mFn n with hm_def
  set bIn := bInFn n with hbIn_def
  set bW := srchBFn m bIn with hbW_def
  set Bmax := max (max n cLen) (max (2 ^ bW) 4)
  have hv0 := hv
  obtain ⟨hn, hm, hbIn, hw0, hthr, h5v, h03v⟩ := hv
  simp only [← hn_def, ← hm_def, ← hbIn_def, ← hbW_def] at hn hm hbIn hw0 hthr h5v h03v
  have hbW_pos : 0 < bW := Nat.succ_pos _
  have hB_n : n ≤ Bmax := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_c : cLen ≤ Bmax := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_w : 2 ^ bW ≤ Bmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_4 : 4 ≤ Bmax := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_bW : bW ≤ Bmax := (Nat.lt_two_pow_self.le).trans hB_w
  -- Helper: finish immediately when `searchQInit = SearchQSt.haltSome b` or `haltNone`.
  have hHalt0 : ∀ (b : Bool),
      (searchQWord wSpec x p τ)[pos]? = some b →
      ∃ tq ≤ bW + 1,
        let qRun := fun j => (searchQMachine.step ∅ (enc x))^[j] ⟨SearchQSt.haltSome b, τ, [], []⟩
        searchQMachine.halted (qRun tq).state = true ∧
        (∀ j < tq, searchQMachine.halted (qRun j).state = false) ∧
        searchQOut (qRun tq).state = (searchQWord wSpec x p τ)[pos]? ∧
        (∀ j ≤ tq, (encSearchQSt (qRun j).state).length ≤ 12 * (Nat.log2 Bmax + 1) + 6) ∧
        (∀ j < tq, (searchQMachine.action (qRun j).state).IsReadOnly ∧
          (searchQMachine.action (qRun j).state).scanPos ≤ max n cLen ∧
          (∀ a, searchQMachine.action (qRun j).state = .readCat a → a < cLen)) := by
    intro b hb
    refine ⟨0, Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_, fun j hj => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [hb]; cases b <;> rfl
    · rw [Nat.le_zero.mp hj]; dsimp only [Function.iterate_zero_apply, SearchQSt.haltSome]
      refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) ?_ (by dsimp; omega) (by dsimp; omega)
      dsimp only; split_ifs <;> omega
  -- Helper: 1-step `readInput addr`.
  have hMode1 : ∀ (addr : ℕ) (haddr : addr < n),
      (searchQWord wSpec x p τ)[pos]? = some ((enc x)[addr]'haddr) →
      ∃ tq ≤ bW + 1,
        let qRun := fun j => (searchQMachine.step ∅ (enc x))^[j]
          ⟨⟨1, addr, 0, 0, 0, 0⟩, τ, [], []⟩
        searchQMachine.halted (qRun tq).state = true ∧
        (∀ j < tq, searchQMachine.halted (qRun j).state = false) ∧
        searchQOut (qRun tq).state = (searchQWord wSpec x p τ)[pos]? ∧
        (∀ j ≤ tq, (encSearchQSt (qRun j).state).length ≤ 12 * (Nat.log2 Bmax + 1) + 6) ∧
        (∀ j < tq, (searchQMachine.action (qRun j).state).IsReadOnly ∧
          (searchQMachine.action (qRun j).state).scanPos ≤ max n cLen ∧
          (∀ a, searchQMachine.action (qRun j).state = .readCat a → a < cLen)) := by
    intro addr haddr hbit
    have hstep1 : searchQMachine.step ∅ (enc x) ⟨⟨1, addr, 0, 0, 0, 0⟩, τ, [], []⟩ =
        ⟨SearchQSt.haltSome ((enc x)[addr]'haddr), τ, [], []⟩ := by
      unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      simp [execCatOpSem_eq, List.getElem?_eq_getElem haddr]
    refine ⟨1, by omega, by dsimp only; rw [Function.iterate_one, hstep1]; rfl,
      fun j hj => by dsimp only; rw [Nat.lt_one_iff.mp hj]; rfl, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · dsimp only; rw [Function.iterate_one, hstep1, hbit]
      cases (enc x)[addr]'haddr <;> rfl
    · dsimp only
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [Function.iterate_zero_apply]
        exact length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)
      · rw [Function.iterate_one, hstep1]
        dsimp only [SearchQSt.haltSome]
        refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) ?_ (by dsimp; omega)
          (by dsimp; omega)
        dsimp only; split_ifs <;> omega
    · rw [Nat.lt_one_iff.mp hj]
      refine ⟨by simp [searchQMachine, CatOp.IsReadOnly_eq], ?_, fun a ha => by
        simp [searchQMachine] at ha⟩
      simp only [Function.iterate_zero_apply, searchQMachine, ↓reduceIte, CatOp.scanPos_eq]
      exact (le_of_lt haddr).trans (le_max_left _ _)
  -- Helper: `(k + 1)`-step divide-by-2 loop (mode 3).
  have hMode3 : ∀ (v k : ℕ), v < 2 ^ bW → k < bW →
      (searchQWord wSpec x p τ)[pos]? = some (Nat.testBit v k) →
      ∃ tq ≤ bW + 1,
        let qRun := fun j => (searchQMachine.step ∅ (enc x))^[j]
          ⟨⟨3, 0, k, 0, 0, v⟩, τ, [], []⟩
        searchQMachine.halted (qRun tq).state = true ∧
        (∀ j < tq, searchQMachine.halted (qRun j).state = false) ∧
        searchQOut (qRun tq).state = (searchQWord wSpec x p τ)[pos]? ∧
        (∀ j ≤ tq, (encSearchQSt (qRun j).state).length ≤ 12 * (Nat.log2 Bmax + 1) + 6) ∧
        (∀ j < tq, (searchQMachine.action (qRun j).state).IsReadOnly ∧
          (searchQMachine.action (qRun j).state).scanPos ≤ max n cLen ∧
          (∀ a, searchQMachine.action (qRun j).state = .readCat a → a < cLen)) := by
    intro v k hv_lt hk_lt hbit
    have hrk := searchQMachine_run_mode3 (enc x) τ v k k le_rfl
    rw [Nat.sub_self] at hrk
    have hfin : (searchQMachine.step ∅ (enc x))^[k + 1] ⟨⟨3, 0, k, 0, 0, v⟩, τ, [], []⟩ =
        ⟨SearchQSt.haltSome (Nat.testBit v k), τ, [], []⟩ := by
      rw [Function.iterate_succ_apply', hrk]
      unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      simp [execCatOpSem_eq, Nat.testBit_eq_decide_div_mod_eq]
    refine ⟨k + 1, by omega, by dsimp only; rw [hfin]; rfl, fun j hj => ?_, ?_, fun j hj => ?_,
      fun j hj => ?_⟩
    · dsimp only; rw [searchQMachine_run_mode3 (enc x) τ v k j (by omega)]; rfl
    · dsimp only; rw [hfin, hbit]; cases Nat.testBit v k <;> rfl
    · dsimp only
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · rw [searchQMachine_run_mode3 (enc x) τ v k j (by omega)]
        have hdle : v / 2 ^ j ≤ Bmax := (Nat.div_le_self _ _).trans (hv_lt.le.trans hB_w)
        exact length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega)
          (by dsimp; omega) hdle
      · rw [hfin]; dsimp only [SearchQSt.haltSome]
        refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) ?_ (by dsimp; omega)
          (by dsimp; omega)
        dsimp only; split_ifs <;> omega
    · dsimp only; rw [searchQMachine_run_mode3 (enc x) τ v k j (by omega)]
      refine ⟨by simp [searchQMachine, CatOp.IsReadOnly_eq],
        by simp [searchQMachine, CatOp.scanPos_eq], fun a ha => by simp [searchQMachine] at ha⟩
  -- Unfold `searchQWord` at `pos` using `getElem?_encWeightedQueryFun`.
  have hqword : (searchQWord wSpec x p τ)[pos]? =
      (encWeightedQueryFun enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) (searchQueryOf wSpec x p τ hv0))[pos]? := by
    rw [searchQWord_of_valid (hv := hv0)]
  have hn' : p.n = n := hn
  have hm' : p.m = m := hm
  have hbIn' : p.bIn = bIn := hbIn
  have hbW' : srchBFn m bIn = bW := rfl
  unfold searchQInit
  dsimp only
  simp only [hn', hm', hbIn', hbW']
  -- Case split on the 4 regions of `pos`:
  by_cases h1 : pos < n
  · simp only [h1, ↓reduceIte]
    exact hMode1 pos h1 (by
      rw [hqword, getElem?_encWeightedQueryFun]
      simp only [searchQueryOf, ← hn_def, h1, ↓reduceDIte])
  · simp only [h1, ↓reduceIte]
    by_cases h2 : pos < n + m * bW
    · simp only [h2, ↓reduceIte]
      set eVal := (pos - n) / bW
      set bit := (pos - n) % bW
      have he_lt : eVal < m := Nat.div_lt_of_lt_mul (mul_comm m bW ▸ (by omega))
      have hbit_lt : bit < bW := Nat.mod_lt _ hbW_pos
      let e : Fin m := ⟨eVal, he_lt⟩
      have htarget : (searchQWord wSpec x p τ)[pos]? =
          some (Nat.testBit (searchQueryWeight (wSpec.wIn x) p τ e) bit) := by
        rw [hqword, getElem?_encWeightedQueryFun]
        simp only [searchQueryOf, ← hn_def, ← hm_def, ← hbIn_def, ← hbW_def,
          h1, h2, hbW_pos, ↓reduceDIte, ↓reduceIte]
        rfl
      -- Subcase `modKind = 4`: pure `wIn`.
      by_cases hm4 : p.modKind = 4
      · simp only [hm4, ↓reduceIte]
        have hW4 : searchQueryWeight (wSpec.wIn x) p τ e = wSpec.wIn x e := by
          unfold searchQueryWeight; simp [hm4]
        rw [hW4] at htarget
        by_cases hbi : bit < bIn
        · simp only [hbi, ↓reduceIte]
          have hspec := wSpec.bitPos_spec x e bit hbi
          cases hbp : wSpec.bitPos (n, eVal, bit) with
          | none =>
            rw [hbp] at hspec; rw [hspec] at htarget
            exact hHalt0 false htarget
          | some addr =>
            rw [hbp] at hspec; obtain ⟨haddr, heq⟩ := hspec
            rw [← heq] at htarget
            exact hMode1 addr haddr htarget
        · simp only [hbi, ↓reduceIte]
          have hf : Nat.testBit (wSpec.wIn x e) bit = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (wSpec.wIn_lt x e)
              (Nat.pow_le_pow_right (by omega) (by rw [← hn_def, ← hbIn_def]; omega)))
          rw [hf] at htarget
          exact hHalt0 false htarget
      · simp only [hm4, ↓reduceIte]
        -- Subcase `modKind = 5`: prefix-fixing weight.
        by_cases hm5 : p.modKind = 5
        · simp only [hm5, ↓reduceIte]
          obtain ⟨hmod_le, hcat_m⟩ := h5v hm5
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => Nat.not_lt_zero _ (h0 ▸ he_lt)
          have hvp_lt : srchVramPos m eVal < cLen :=
            lt_of_lt_of_le (srchVramPos_lt hm_pos he_lt) hcat_m
          set c : ℕ :=
            if p.modIdx < eVal then 1
            else if eVal < p.modIdx then
              if τ ⟨srchVramPos m eVal, hvp_lt⟩ then 0 else 2
            else 0
          have hc_le : c ≤ 2 := by dsimp [c]; split_ifs <;> omega
          have hW5 : searchQueryWeight (wSpec.wIn x) p τ e =
              wSpec.wIn x e + c * 2 ^ (bIn + srchBIdx m) := by
            unfold searchQueryWeight
            simp [hm5, ← hn_def, ← hm_def, hbIn, e, hvp_lt, c]
          rw [hW5, testBit_prefix_weight (wSpec.wIn_lt x e) hc_le] at htarget
          simp only [← hn_def, ← hbIn_def] at htarget
          by_cases hbi : bit < bIn
          · simp only [hbi, ↓reduceIte] at htarget ⊢
            have hspec := wSpec.bitPos_spec x e bit hbi
            cases hbp : wSpec.bitPos (n, eVal, bit) with
            | none => rw [hbp] at hspec; rw [hspec] at htarget; exact hHalt0 false htarget
            | some addr =>
              rw [hbp] at hspec; obtain ⟨haddr, heq⟩ := hspec
              rw [← heq] at htarget; exact hMode1 addr haddr htarget
          · simp only [hbi, ↓reduceIte] at htarget ⊢
            by_cases hb1 : bit = bIn + srchBIdx m
            · simp only [hb1, ↓reduceIte] at htarget ⊢
              have hc1 : decide (c = 1) = decide (p.modIdx < eVal) := by
                dsimp [c]; split_ifs <;> simp_all
              rw [hc1] at htarget; exact hHalt0 _ htarget
            · simp only [hb1, ↓reduceIte] at htarget ⊢
              by_cases hb2 : bit = bIn + srchBIdx m + 1
              · simp only [hb2, ↓reduceIte] at htarget ⊢
                by_cases hel : eVal < p.modIdx
                · simp only [hel, ↓reduceIte]
                  have hc2 : decide (c = 2) = !(τ ⟨srchVramPos m eVal, hvp_lt⟩) := by
                    dsimp [c]
                    have hngt : ¬ p.modIdx < eVal := by omega
                    simp only [hngt, hel, ↓reduceIte]
                    cases τ ⟨srchVramPos m eVal, hvp_lt⟩ <;> rfl
                  rw [hc2] at htarget
                  have hstep1 : searchQMachine.step ∅ (enc x)
                      ⟨⟨4, srchVramPos m eVal, 0, 0, 0, 0⟩, τ, [], []⟩ =
                      ⟨SearchQSt.haltSome (!(τ ⟨srchVramPos m eVal, hvp_lt⟩)), τ, [], []⟩ := by
                    unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
                    simp [execCatOpSem_eq, hvp_lt]
                  refine ⟨1, by omega, by rw [Function.iterate_one, hstep1]; rfl,
                    fun j hj => by rw [Nat.lt_one_iff.mp hj]; rfl, ?_, fun j hj => ?_,
                    fun j hj => ?_⟩
                  · rw [Function.iterate_one, hstep1, htarget]
                    cases !(τ ⟨srchVramPos m eVal, hvp_lt⟩) <;> rfl
                  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
                    · simp only [Function.iterate_zero_apply]
                      exact length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
                    · rw [Function.iterate_one, hstep1]; dsimp only [SearchQSt.haltSome]
                      refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                        (by dsimp; omega) ?_
                        (by dsimp; omega) (by dsimp; omega)
                      dsimp only; split_ifs <;> omega
                  · rw [Nat.lt_one_iff.mp hj]
                    refine ⟨by simp [searchQMachine, CatOp.IsReadOnly_eq], ?_, fun a ha => ?_⟩
                    · simp only [Function.iterate_zero_apply, searchQMachine, ↓reduceIte,
                        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, CatOp.scanPos_eq]
                      exact (le_of_lt hvp_lt).trans (le_max_right _ _)
                    · simp only [Function.iterate_zero_apply, searchQMachine, ↓reduceIte,
                        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
                        CatOp.readCat.injEq] at ha
                      exact ha ▸ hvp_lt
                · simp only [hel, ↓reduceIte]
                  have hc2 : decide (c = 2) = false := by
                    dsimp [c]; split_ifs <;> simp_all
                  rw [hc2] at htarget; exact hHalt0 false htarget
              · simp only [hb2, ↓reduceIte] at htarget ⊢
                exact hHalt0 false htarget
        · simp only [hm5, ↓reduceIte]
          -- Modes `0, 1, 2, 3`: catalytic block `blk`.
          obtain ⟨hblk_c, hcomp_lt⟩ := h03v hm4 hm5
          by_cases hm1 : p.modKind = 1 ∧ eVal = p.modIdx
          · simp only [hm1]
            have hW1 : searchQueryWeight (wSpec.wIn x) p τ e = p.w0 + 1 := by
              unfold searchQueryWeight; simp [hm1.1, hm1.2, e]
            rw [hW1] at htarget
            exact hMode3 (p.w0 + 1) bit hw0 hbit_lt htarget
          · simp only [hm1, ↓reduceIte]
            by_cases hm2 : p.modKind = 2 ∧ eVal = p.modIdx
            · simp only [hm2]
              have hW2 : searchQueryWeight (wSpec.wIn x) p τ e = 0 := by
                unfold searchQueryWeight; simp [hm2.1, hm2.2, e]
              rw [hW2, Nat.zero_testBit] at htarget
              exact hHalt0 false htarget
            · simp only [hm2, ↓reduceIte]
              by_cases hm3 : p.modKind = 3 ∧ eVal = p.modIdx
              · simp only [hm3]
                have hW3 : searchQueryWeight (wSpec.wIn x) p τ e = 2 ^ srchEHi m bIn := by
                  unfold searchQueryWeight
                  simp [hm3.1, hm3.2, e, hbIn, ← hn_def, ← hm_def]
                rw [hW3, testBit_two_pow] at htarget
                exact hHalt0 _ htarget
              · simp only [hm3, ↓reduceIte]
                set slot := if p.isComp = 1 ∧ eVal = m - 1 then p.modIdx else eVal
                have hslot_lt : slot < m := by
                  dsimp [slot]; split_ifs with hc
                  · exact hcomp_lt hc.1
                  · exact he_lt
                set base := p.blk * srchBlockLen m + slot * srchBCat m
                have hbase_le : base + srchBCat m ≤ cLen := by
                  have h1 : (slot + 1) * srchBCat m ≤ m * srchBCat m :=
                    Nat.mul_le_mul_right _ hslot_lt
                  have h2 : p.blk * srchBlockLen m + srchBlockLen m ≤ cLen := by
                    simpa [Nat.succ_mul] using hblk_c
                  dsimp [base]; unfold srchBlockLen at h2 ⊢
                  rw [Nat.add_mul, one_mul] at h1; omega
                set v := readCatNat τ base (srchBCat m)
                have hv_lt : v < 2 ^ srchBCat m := readCatNat_lt τ base (srchBCat m)
                have hv1_lt : v + 1 < 2 ^ srchBShift m :=
                  lt_of_le_of_lt hv_lt (two_pow_bCat_lt_bShift m)
                have hW0 : searchQueryWeight (wSpec.wIn x) p τ e =
                    wSpec.wIn x e * 2 ^ srchBShift m + (v + 1) := by
                  unfold searchQueryWeight; dsimp only [combinedWeight_eq]
                  simp only [hm4, hm5, hm1, hm2, hm3, ↓reduceIte, e, slot, base, v,
                    ← hn_def, ← hm_def]
                rw [hW0] at htarget
                -- Sub-split on `bit` vs `bCat`, `bShift`, `bShift + bIn`:
                by_cases hbc : bit < srchBCat m
                · simp only [hbc, ↓reduceIte]
                  have hbit_lt_sh : bit < srchBShift m := by unfold srchBShift; omega
                  rw [testBit_combined_low hbit_lt_sh, testBit_add_one] at htarget
                  have hall_eq : allOnesBelow (readCatNat τ base bit) bit =
                      allOnesBelow v bit := by
                    unfold allOnesBelow
                    refine decide_eq_decide.mpr
                      (forall_congr' fun r => imp_congr_right fun hr => ?_)
                    rw [testBit_readCatNat τ base bit r hr (by omega),
                      testBit_readCatNat τ base (srchBCat m) r (by omega) hbase_le]
                  have htb_v : Nat.testBit v bit = τ ⟨base + bit, by omega⟩ :=
                    testBit_readCatNat τ base (srchBCat m) bit hbc hbase_le
                  have hrm := searchQMachine_run_mode2 (enc x) τ base 1 bit (by omega) bit le_rfl
                  rw [Nat.sub_self, hall_eq] at hrm
                  have hfin : (searchQMachine.step ∅ (enc x))^[bit + 1]
                      ⟨⟨2, base, bit, 1, 1, 0⟩, τ, [], []⟩ =
                      ⟨SearchQSt.haltSome (xor (Nat.testBit v bit) (allOnesBelow v bit)),
                        τ, [], []⟩ := by
                    rw [Function.iterate_succ_apply', hrm]
                    unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
                    simp only [show ¬ (2 : ℕ) = 0 by omega, decide_false, Bool.false_eq_true,
                      ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, Nat.lt_irrefl, false_or,
                      execCatOpSem_eq, show base + bit < cLen by omega, ↓reduceDIte,
                      Option.getD_some, htb_v]
                    cases allOnesBelow v bit <;> simp
                  refine ⟨bit + 1, by omega, by rw [hfin]; rfl, fun j hj => ?_, ?_,
                    fun j hj => ?_, fun j hj => ?_⟩
                  · rw [searchQMachine_run_mode2 (enc x) τ base 1 bit (by omega) j (by omega)]; rfl
                  · rw [hfin, htarget]
                    cases xor (Nat.testBit v bit) (allOnesBelow v bit) <;> rfl
                  · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
                    · rw [searchQMachine_run_mode2 (enc x) τ base 1 bit (by omega) j (by omega)]
                      refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                        (by dsimp; omega) ?_
                        (by dsimp; omega) (by dsimp; omega)
                      dsimp only; split_ifs <;> omega
                    · rw [hfin]; dsimp only [SearchQSt.haltSome]
                      refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                        (by dsimp; omega) ?_
                        (by dsimp; omega) (by dsimp; omega)
                      dsimp only; split_ifs <;> omega
                  · rw [searchQMachine_run_mode2 (enc x) τ base 1 bit (by omega) j (by omega)]
                    refine ⟨by simp [searchQMachine, CatOp.IsReadOnly_eq], ?_, fun a ha => ?_⟩
                    · simp only [searchQMachine, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
                        or_true, CatOp.scanPos_eq]
                      exact (by omega : base + j ≤ cLen).trans (le_max_right _ _)
                    · simp only [searchQMachine, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
                        or_true, CatOp.readCat.injEq] at ha
                      omega
                · simp only [hbc, ↓reduceIte]
                  by_cases hbeq : bit = srchBCat m
                  · simp only [hbeq, ↓reduceIte]
                    have hbit_lt_sh : srchBCat m < srchBShift m := by unfold srchBShift; omega
                    rw [hbeq, testBit_combined_low hbit_lt_sh, testBit_add_one,
                      Nat.testBit_lt_two_pow hv_lt, Bool.false_xor] at htarget
                    have hrm := searchQMachine_run_mode2 (enc x) τ base 0 (srchBCat m) (by omega)
                      (srchBCat m) le_rfl
                    rw [Nat.sub_self] at hrm
                    change (searchQMachine.step ∅ (enc x))^[srchBCat m] _ =
                      ⟨⟨2, base + srchBCat m, 0, if allOnesBelow v (srchBCat m) then 1 else 0,
                        0, 0⟩, τ, [], []⟩ at hrm
                    have hfin : (searchQMachine.step ∅ (enc x))^[srchBCat m + 1]
                        ⟨⟨2, base, srchBCat m, 1, 0, 0⟩, τ, [], []⟩ =
                        ⟨SearchQSt.haltSome (allOnesBelow v (srchBCat m)), τ, [], []⟩ := by
                      rw [Function.iterate_succ_apply', hrm]
                      unfold searchQMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
                      simp only [show ¬ (2 : ℕ) = 0 by omega, decide_false, Bool.false_eq_true,
                        ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, Nat.lt_irrefl, show (0 : ℕ) ≠ 1 by
                        omega, or_self, execCatOpSem_eq]
                      cases allOnesBelow v (srchBCat m) <;> simp
                    refine ⟨srchBCat m + 1, by omega, by rw [hfin]; rfl,
                      fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
                    · rw [searchQMachine_run_mode2 (enc x) τ base 0 (srchBCat m) (by omega) j
                        (by omega)]; rfl
                    · rw [hfin, htarget]; cases allOnesBelow v (srchBCat m) <;> rfl
                    · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
                      · rw [searchQMachine_run_mode2 (enc x) τ base 0 (srchBCat m) (by omega) j
                          (by omega)]
                        refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                          (by dsimp; omega) ?_
                          (by dsimp; omega) (by dsimp; omega)
                        dsimp only; split_ifs <;> omega
                      · rw [hfin]; dsimp only [SearchQSt.haltSome]
                        refine length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega)
                          (by dsimp; omega) ?_
                          (by dsimp; omega) (by dsimp; omega)
                        dsimp only; split_ifs <;> omega
                    · rw [searchQMachine_run_mode2 (enc x) τ base 0 (srchBCat m) (by omega) j
                        (by omega)]
                      by_cases hjlt : j < srchBCat m
                      · have hpos : 0 < srchBCat m - j := by omega
                        refine ⟨by simp [searchQMachine, hpos, CatOp.IsReadOnly_eq], ?_,
                          fun a ha => ?_⟩
                        · simp only [searchQMachine, show (2 : ℕ) ≠ 1 by omega, hpos, true_or,
                            ↓reduceIte, CatOp.scanPos_eq]
                          exact (by omega : base + j ≤ cLen).trans (le_max_right _ _)
                        · simp only [searchQMachine, show (2 : ℕ) ≠ 1 by omega, hpos, true_or,
                            ↓reduceIte, CatOp.readCat.injEq] at ha
                          omega
                      · have hjeq : j = srchBCat m := by omega
                        subst hjeq
                        refine ⟨by simp [searchQMachine, CatOp.IsReadOnly_eq],
                          by simp [searchQMachine, CatOp.scanPos_eq],
                          fun a ha => by simp [searchQMachine] at ha⟩
                  · simp only [hbeq, ↓reduceIte]
                    by_cases hbsh : bit < srchBShift m
                    · simp only [hbsh, ↓reduceIte]
                      have hv1_lt_bit : v + 1 < 2 ^ bit :=
                        lt_of_le_of_lt hv_lt (Nat.pow_lt_pow_right (by omega) (by omega))
                      rw [testBit_combined_low hbsh, Nat.testBit_lt_two_pow hv1_lt_bit] at htarget
                      exact hHalt0 false htarget
                    · simp only [hbsh, ↓reduceIte]
                      rw [testBit_combined_high hv1_lt (by omega)] at htarget
                      by_cases hbi : bit < srchBShift m + bIn
                      · simp only [hbi, ↓reduceIte]
                        have hspec := wSpec.bitPos_spec x e (bit - srchBShift m)
                          (by rw [← hn_def, ← hbIn_def]; omega)
                        cases hbp : wSpec.bitPos (n, eVal, bit - srchBShift m) with
                        | none =>
                          rw [hbp] at hspec; rw [hspec] at htarget; exact hHalt0 false htarget
                        | some addr =>
                          rw [hbp] at hspec; obtain ⟨haddr, heq⟩ := hspec
                          rw [← heq] at htarget; exact hMode1 addr haddr htarget
                      · simp only [hbi, ↓reduceIte]
                        have hf : Nat.testBit (wSpec.wIn x e) (bit - srchBShift m) = false :=
                          Nat.testBit_lt_two_pow (lt_of_lt_of_le (wSpec.wIn_lt x e)
                            (Nat.pow_le_pow_right (by omega)
                              (by rw [← hn_def, ← hbIn_def]; omega)))
                        rw [hf] at htarget
                        exact hHalt0 false htarget
    · simp only [h2, ↓reduceIte]
      by_cases h3 : pos < n + m * bW + bW
      · simp only [h3, ↓reduceIte]
        have htarget : (searchQWord wSpec x p τ)[pos]? =
            some (Nat.testBit p.thr (pos - n - m * bW)) := by
          rw [hqword, getElem?_encWeightedQueryFun]
          simp only [searchQueryOf, ← hn_def, ← hm_def, ← hbIn_def, ← hbW_def,
            h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        exact hMode3 p.thr (pos - n - m * bW) hthr (by omega) htarget
      · simp only [h3, ↓reduceIte]
        have htarget : (searchQWord wSpec x p τ)[pos]? = none := by
          rw [hqword, getElem?_encWeightedQueryFun]
          simp only [searchQueryOf, ← hn_def, ← hm_def, ← hbIn_def, ← hbW_def,
            h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        refine ⟨0, Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
          by rw [htarget]; rfl, fun j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        rw [Nat.le_zero.mp hj]; dsimp only [Function.iterate_zero_apply, SearchQSt.haltNone]
        exact length_encSearchQSt_le _ Bmax (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)

/-! ### 5. `ComputableInSpace` for `searchQInit`, `searchQMachine`, and `searchQOut` -/

private theorem budget_searchQSt_mk {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f0 f1 f2 f3 f4 f5 : α → ℕ}
    (h0 : ComputableInSpace f0 encIn encNat Bs) (h1 : ComputableInSpace f1 encIn encNat Bs)
    (h2 : ComputableInSpace f2 encIn encNat Bs) (h3 : ComputableInSpace f3 encIn encNat Bs)
    (h4 : ComputableInSpace f4 encIn encNat Bs) (h5 : ComputableInSpace f5 encIn encNat Bs) :
    ComputableInSpace (fun x => SearchQSt.mk (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x))
      encIn encSearchQSt Bs := by
  have hl := ComputableInSpace.budget_listOfFn (enc := encNat) (m := 6)
    (fun i => match i.val with
      | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | _ => f5)
    (fun ⟨i, hi⟩ => by
      match i, hi with
      | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
      | 3, _ => exact h3 | 4, _ => exact h4 | 5, _ => exact h5)
  exact hl.of_enc_eq fun x => by
    change encList encNat [f0 x, f1 x, f2 x, f3 x, f4 x, f5 x] = _
    rfl

private theorem budget_searchQSt_field {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {g : α → SearchQSt} (hg : ComputableInSpace g encIn encSearchQSt Bs) :
    ComputableInSpace (fun x => (g x).mode) encIn encNat Bs ∧
    ComputableInSpace (fun x => (g x).addr) encIn encNat Bs ∧
    ComputableInSpace (fun x => (g x).rem) encIn encNat Bs ∧
    ComputableInSpace (fun x => (g x).carry) encIn encNat Bs ∧
    ComputableInSpace (fun x => (g x).readLast) encIn encNat Bs ∧
    ComputableInSpace (fun x => (g x).acc) encIn encNat Bs := by
  have hlist : ComputableInSpace (fun x => (g x).toList) encIn (encList encNat) Bs :=
    hg.of_enc_eq fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ComputableInSpace.budget_getD_const 0 0 hlist).of_enc_eq fun _ => rfl
  · exact (ComputableInSpace.budget_getD_const 0 1 hlist).of_enc_eq fun _ => rfl
  · exact (ComputableInSpace.budget_getD_const 0 2 hlist).of_enc_eq fun _ => rfl
  · exact (ComputableInSpace.budget_getD_const 0 3 hlist).of_enc_eq fun _ => rfl
  · exact (ComputableInSpace.budget_getD_const 0 4 hlist).of_enc_eq fun _ => rfl
  · exact (ComputableInSpace.budget_getD_const 0 5 hlist).of_enc_eq fun _ => rfl

private theorem budget_searchQSt_haltSome {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {b : α → Bool} (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => SearchQSt.haltSome (b x)) encIn encSearchQSt Bs :=
  budget_searchQSt_mk (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_ite hb (budget_const 1) (budget_const 0)) (budget_const 1) (budget_const 0)

theorem searchQInit_inSpace {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)) :
    ComputableInSpace (searchQInit bitPos) (encPair encSearchQParams encNat) encSearchQSt
      (fun a => (encPair encSearchQParams encNat a).length) := by
  let encA := encPair encSearchQParams encNat
  let Bs : SearchQParams × ℕ → ℕ := fun a => (encA a).length
  have hp := ComputableInSpace.fst encSearchQParams encNat
  have hpos := ComputableInSpace.snd encSearchQParams encNat
  have hpl : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.toList) encA (encList encNat) Bs :=
    hp.of_enc_eq fun _ => rfl
  have hn : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.n) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 0 hpl).of_enc_eq fun _ => rfl
  have hm : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.m) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 1 hpl).of_enc_eq fun _ => rfl
  have hbIn : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.bIn) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 2 hpl).of_enc_eq fun _ => rfl
  have hblk : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.blk) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 3 hpl).of_enc_eq fun _ => rfl
  have hisC : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.isComp) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 4 hpl).of_enc_eq fun _ => rfl
  have hmk : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.modKind) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 5 hpl).of_enc_eq fun _ => rfl
  have hmi : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.modIdx) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 6 hpl).of_enc_eq fun _ => rfl
  have hw0 : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.w0) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 7 hpl).of_enc_eq fun _ => rfl
  have hthr : ComputableInSpace (fun a : SearchQParams × ℕ => a.1.thr) encA encNat Bs :=
    (ComputableInSpace.budget_getD_const 0 8 hpl).of_enc_eq fun _ => rfl
  have hbIdx := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc hm))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx hbIn) hbShift
  have hbW := budget_natSucc heHi
  have hblkLen := budget_natMul hm hbCat
  have hmbW := budget_natMul hm hbW
  have hnmW := budget_natAdd hn hmbW
  have htot := budget_natAdd hnmW hbW
  have hsub := budget_natSub hpos hn
  have he := budget_natDiv hsub hbW
  have hbit := budget_natMod hsub hbW
  have hreadBitPos : ∀ (bArg : SearchQParams × ℕ → ℕ),
      ComputableInSpace bArg encA encNat Bs →
      ComputableInSpace (fun a =>
        match bitPos (a.1.n, (a.2 - a.1.n) / srchBFn a.1.m a.1.bIn, bArg a) with
        | some addr => SearchQSt.mk 1 addr 0 0 0 0
        | none => SearchQSt.haltSome false)
        encA encSearchQSt Bs := fun bArg hbArg => by
    have ho := budget_comp_linear hbp (budget_prod hn (budget_prod he hbArg))
    refine (budget_ite (budget_optionIsSome ho)
      (budget_searchQSt_mk (budget_const 1) (budget_optionGetD 0 ho) (budget_const 0)
        (budget_const 0) (budget_const 0) (budget_const 0))
      (budget_const (SearchQSt.haltSome false))).of_enc_eq fun a => ?_
    dsimp only [srchBFn, srchEHi, srchBShift, srchBCat, srchBIdx]
    cases bitPos (a.1.n, (a.2 - a.1.n) / ((Nat.log2 (a.1.m + 1) + 1 + a.1.bIn +
        (Nat.log2 (a.1.m + 1) + 1 + 1 + (Nat.log2 (a.1.m + 1) + 1) + 1)) + 1), bArg a) <;> rfl
  have hbr4 := budget_ite (budget_natLt hbit hbIn) (hreadBitPos _ hbit)
    (budget_const (SearchQSt.haltSome false))
  have hvram := budget_natAdd (budget_natAdd (budget_natMul he hblkLen)
    (budget_natMul (budget_natPred hm) hbCat)) hbIdx
  have hbr5 := budget_ite (budget_natLt hbit hbIn) (hreadBitPos _ hbit)
    (budget_ite (budget_natEq hbit (budget_natAdd hbIn hbIdx))
      (budget_searchQSt_haltSome (budget_natLt hmi he))
      (budget_ite (budget_natEq hbit (budget_natSucc (budget_natAdd hbIn hbIdx)))
        (budget_ite (budget_natLt he hmi)
          (budget_searchQSt_mk (budget_const 4) hvram (budget_const 0) (budget_const 0)
            (budget_const 0) (budget_const 0))
          (budget_const (SearchQSt.haltSome false)))
        (budget_const (SearchQSt.haltSome false))))
  have hslot := budget_ite
    (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natEq hisC (budget_const 1)) (budget_natEq he (budget_natPred hm))))
    hmi he
  have hbase := budget_natAdd (budget_natMul hblk hblkLen) (budget_natMul hslot hbCat)
  have hbrCat := budget_ite (budget_natLt hbit hbCat)
    (budget_searchQSt_mk (budget_const 2) hbase hbit (budget_const 1) (budget_const 1)
      (budget_const 0))
    (budget_ite (budget_natEq hbit hbCat)
      (budget_searchQSt_mk (budget_const 2) hbase hbCat (budget_const 1) (budget_const 0)
        (budget_const 0))
      (budget_ite (budget_natLt hbit hbShift)
        (budget_const (SearchQSt.haltSome false))
        (budget_ite (budget_natLt hbit (budget_natAdd hbShift hbIn))
          (hreadBitPos _ (budget_natSub hbit hbShift))
          (budget_const (SearchQSt.haltSome false)))))
  have heEq := budget_natEq he hmi
  have hmk1 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
    (budget_prod (budget_natEq hmk (budget_const 1)) heEq)
  have hmk2 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
    (budget_prod (budget_natEq hmk (budget_const 2)) heEq)
  have hmk3 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
    (budget_prod (budget_natEq hmk (budget_const 3)) heEq)
  have hbrMid := budget_ite (budget_natEq hmk (budget_const 4)) hbr4
    (budget_ite (budget_natEq hmk (budget_const 5)) hbr5
      (budget_ite hmk1
        (budget_searchQSt_mk (budget_const 3) (budget_const 0) hbit (budget_const 0)
          (budget_const 0) (budget_natSucc hw0))
        (budget_ite hmk2 (budget_const (SearchQSt.haltSome false))
          (budget_ite hmk3 (budget_searchQSt_haltSome (budget_natEq hbit heHi)) hbrCat))))
  have hfull := budget_ite (budget_natLt hpos hn)
    (budget_searchQSt_mk (budget_const 1) hpos (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0))
    (budget_ite (budget_natLt hpos hnmW) hbrMid
      (budget_ite (budget_natLt hpos htot)
        (budget_searchQSt_mk (budget_const 3) (budget_const 0) (budget_natSub hsub hmbW)
          (budget_const 0) (budget_const 0) hthr)
        (budget_const SearchQSt.haltNone)))
  exact hfull.of_enc_eq fun a => by
    unfold searchQInit srchVramPos srchBlockLen srchBFn srchEHi srchBShift srchBCat srchBIdx
    simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem searchQMachine_parts_inSpace :
    ComputableInSpace searchQMachine.action encSearchQSt encCatOp
      (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace searchQMachine.next (encPair encSearchQSt (encOption encBool)) encSearchQSt
      (fun p => (encPair encSearchQSt (encOption encBool) p).length) ∧
    ComputableInSpace searchQMachine.halted encSearchQSt encBool
      (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace searchQOut encSearchQSt (encOption encBool)
      (fun r => (encSearchQSt r).length) := by
  let Bs1 : SearchQSt → ℕ := fun r => (encSearchQSt r).length
  have hid1 : ComputableInSpace (id : SearchQSt → SearchQSt) encSearchQSt encSearchQSt Bs1 :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  obtain ⟨hm1, ha1, hr1, hc1, hl1, _⟩ := budget_searchQSt_field hid1
  have hact : ComputableInSpace searchQMachine.action encSearchQSt encCatOp Bs1 := by
    have hcond2 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natLt (budget_const 0) hr1) (budget_natEq hl1 (budget_const 1)))
    exact (budget_ite (budget_natEq hm1 (budget_const 1))
      (ComputableInSpace.budget_catOp_readInput ha1)
      (budget_ite (budget_natEq hm1 (budget_const 2))
        (budget_ite hcond2 (ComputableInSpace.budget_catOp_readCat ha1)
          ComputableInSpace.budget_catOp_nop)
        (budget_ite (budget_natEq hm1 (budget_const 4))
          (ComputableInSpace.budget_catOp_readCat ha1)
          ComputableInSpace.budget_catOp_nop))).of_enc_eq fun r => by
      unfold searchQMachine; simp only [id_eq, Bool.or_eq_true, decide_eq_true_eq]
  have hhalt : ComputableInSpace searchQMachine.halted encSearchQSt encBool Bs1 :=
    (budget_natEq hm1 (budget_const 0)).of_enc_eq fun _ => rfl
  have hout : ComputableInSpace searchQOut encSearchQSt (encOption encBool) Bs1 :=
    (budget_ite (budget_natEq hl1 (budget_const 1))
      (budget_optionSome (budget_natEq hc1 (budget_const 1)))
      (budget_const none)).of_enc_eq fun _ => by
        unfold searchQOut; simp only [id_eq, decide_eq_true_eq]
  let enc2 := encPair encSearchQSt (encOption encBool)
  let Bs2 : SearchQSt × Option Bool → ℕ := fun p => (enc2 p).length
  have hrSt := ComputableInSpace.fst encSearchQSt (encOption encBool)
  have hrep := ComputableInSpace.snd encSearchQSt (encOption encBool)
  have hrb := budget_optionGetD false hrep
  obtain ⟨hm2, ha2, hr2, hc2, hl2, hacc2⟩ := budget_searchQSt_field hrSt
  have hnxt : ComputableInSpace searchQMachine.next enc2 encSearchQSt Bs2 := by
    have hc' := budget_ite
      (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
        (budget_prod (budget_natEq hc2 (budget_const 1)) hrb))
      (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
    have hxor := budget_finite (encC := encBool) (fun q : Bool × Bool => xor q.1 q.2)
      (budget_prod hrb (budget_natEq hc2 (budget_const 1)))
    have hbr2 := budget_ite (budget_natLt (budget_const 0) hr2)
      (budget_searchQSt_mk (budget_const 2) (budget_natSucc ha2) (budget_natPred hr2)
        hc' hl2 (budget_const 0))
      (budget_ite (budget_natEq hl2 (budget_const 1))
        (budget_searchQSt_haltSome hxor)
        (budget_searchQSt_haltSome (budget_natEq hc2 (budget_const 1))))
    have hbr3 := budget_ite (budget_natLt (budget_const 0) hr2)
      (budget_searchQSt_mk (budget_const 3) (budget_const 0) (budget_natPred hr2)
        (budget_const 0) (budget_const 0) (budget_natDiv hacc2 (budget_const 2)))
      (budget_searchQSt_haltSome (budget_natEq (budget_natMod hacc2 (budget_const 2))
        (budget_const 1)))
    have hbr4 := budget_searchQSt_haltSome (budget_finite (encC := encBool) Bool.not hrb)
    exact (budget_ite (budget_natEq hm2 (budget_const 1)) (budget_searchQSt_haltSome hrb)
      (budget_ite (budget_natEq hm2 (budget_const 2)) hbr2
        (budget_ite (budget_natEq hm2 (budget_const 3)) hbr3
          (budget_ite (budget_natEq hm2 (budget_const 4)) hbr4 hrSt)))).of_enc_eq fun ⟨r, rep⟩ => by
      unfold searchQMachine; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hact, hnxt, hhalt, hout⟩

end QueryReader

end Papers.arxiv_2512_09374
