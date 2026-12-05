module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Smaller and More Flexible Cuckoo Filters", arXiv:2505.05847,
   https://arxiv.org/abs/2505.05847. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Parallel SWAR Search and Lookup Correctness

This module formalizes the bit-parallel (SWAR) empty-slot search, fingerprint lookup, worked
examples, and 64-bit register packing bounds from Schmitz, Zentgraf, and Rahmann, *Smaller and
More Flexible Cuckoo Filters* (`arXiv:2505.05847`, Section 4.3 and Section 5.3).

## Main definitions

- `Papers.arxiv_2505_05847.packSlots`, `loMask`, `hiMask`, `emptyMask`, `cttz`: packed `l`-slot
  window register, slot boundary masks, SWAR empty-slot detector `(x - lo) & (~x) & hi`, and
  trailing-zero count (`main.tex:529-534`).
- `Papers.arxiv_2505_05847.exactEmptyMask`: borrow-free SWAR mask marking every empty slot
  independently.
- `Papers.arxiv_2505_05847.encodeWindowSlot`: `C | W..W | F..F` slot bit layout
  (`main.tex:558-561`).

## Main results

- `Papers.arxiv_2505_05847.emptyMask_ne_zero_iff` and `cttz_emptyMask_div`: for any `l ≥ 1`,
  `q ≥ 2`, `l * q ≤ W`, and packed `q`-bit slots, `emptyMask ≠ 0` iff at least one slot is zero,
  and `cttz (emptyMask x) / q` equals the exact index of the rightmost (least-index) empty slot
  (`main.tex:531-533`).
- `Papers.arxiv_2505_05847.emptyMask_borrow_counterexample`: concrete valid Cuckoo-filter
  counterexample to the per-slot prose claim at `main.tex:531` when slot 0 is empty and slot 1
  holds `1` (borrow propagation sets slot 1's high bit), together with `exactEmptyMask_getLsbD_iff`
  proving exact per-slot characterization for the borrow-free repair.
- `Papers.arxiv_2505_05847.lookup_emptyMask_ne_zero_iff`, `cttz_lookup_div`,
  `encodeWindowSlot_ne_zero`: soundness and exactness of XOR-based bit-parallel fingerprint lookup
  (`main.tex:550-564`).
- `Papers.arxiv_2505_05847.worked_example_empty_slot`, `worked_example_lookup`: verification of
  the paper's two bit-parallel tables (`main.tex:538-547`, `main.tex:558-564`).
- `Papers.arxiv_2505_05847.register_fit_l4`, `register_fit_l2`: 64-bit register packing and
  byte-alignment thresholds (`main.tex:737-741`, `main.tex:829`).
-/

namespace Papers.arxiv_2505_05847

public section

/-! ### Packed Multi-Slot Window Representation and SWAR Masks (§4.3) -/

/-- Pack `l` slots of `q` bits each into the low `l * q` bits of a `W`-bit unsigned register
(`main.tex:529`). -/
@[expose] def packSlots {l q : ℕ} (W : ℕ) (slots : Fin l → BitVec q) : BitVec W :=
  BitVec.ofNat W (∑ j : Fin l, (slots j).toNat * 2 ^ (j.val * q))

/-- Precomputed mask `lo` with `1` in the least significant bit of each of the `l` `q`-bit slots
(`main.tex:530`). -/
@[expose] def loMask (l q W : ℕ) : BitVec W :=
  BitVec.ofNat W (∑ j : Fin l, 2 ^ (j.val * q))

/-- Precomputed mask `hi = lo << (q - 1)` with `1` in the most significant bit of each of the `l`
`q`-bit slots (`main.tex:530`). -/
@[expose] def hiMask (l q W : ℕ) : BitVec W :=
  loMask l q W <<< (q - 1)

/-- SWAR empty-slot detection word `e := (x - lo) & (~x) & hi` (`main.tex:531`). -/
@[expose] def emptyMask (l q W : ℕ) (x : BitVec W) : BitVec W :=
  (x - loMask l q W) &&& (~~~x) &&& hiMask l q W

/-- Borrow-free SWAR empty-slot mask `~((x | hi) - lo) & (~x) & hi`, whose `1`-bits mark every
empty slot independently without cross-slot borrow propagation. -/
@[expose] def exactEmptyMask (l q W : ℕ) (x : BitVec W) : BitVec W :=
  (~~~((x ||| hiMask l q W) - loMask l q W)) &&& (~~~x) &&& hiMask l q W

/-- Count trailing zeros (`cttz`) of a `W`-bit vector: the least bit index `b < W` with bit `b`
equal to `true`, or `W` if the vector is zero (`main.tex:532`). -/
@[expose] def cttz {W : ℕ} (e : BitVec W) : ℕ :=
  ((List.range W).find? fun b ↦ e.getLsbD b).getD W

/-- Four-element slot tuple constructor indexed by `Fin 4` (slot 0 = least significant). -/
@[expose] def slots4 {α : Type*} (s0 s1 s2 s3 : α) : Fin 4 → α
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3

/-! ### Helper Lemmas on Positional Base-`2^q` Sums and `cttz` -/

private theorem sum_slots_lt_pow {l q : ℕ} (f : Fin l → ℕ) (hf : ∀ j : Fin l, f j < 2 ^ q) :
    ∑ j : Fin l, f j * 2 ^ (j.val * q) < 2 ^ (l * q) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    have hlast : f (Fin.last n) + 1 ≤ 2 ^ q := hf (Fin.last n)
    have hmul : (f (Fin.last n) + 1) * 2 ^ (n * q) ≤ 2 ^ q * 2 ^ (n * q) :=
      Nat.mul_le_mul_right _ hlast
    have hpow : 2 ^ q * 2 ^ (n * q) = 2 ^ ((n + 1) * q) := by
      rw [← pow_add]
      congr 1
      ring
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∑ i : Fin n, f i.castSucc * 2 ^ (i.val * q)) + f (Fin.last n) * 2 ^ (n * q)
        < 2 ^ (n * q) + f (Fin.last n) * 2 ^ (n * q) := Nat.add_lt_add_right hprev _
      _ = (f (Fin.last n) + 1) * 2 ^ (n * q) := by ring
      _ ≤ 2 ^ ((n + 1) * q) := hpow ▸ hmul

private theorem testBit_sum_slots {l q : ℕ} (hq : 1 ≤ q) (f : Fin l → ℕ)
    (hf : ∀ j : Fin l, f j < 2 ^ q) (b : ℕ) :
    (∑ j : Fin l, f j * 2 ^ (j.val * q)).testBit b =
      if h : b / q < l then (f ⟨b / q, h⟩).testBit (b % q) else false := by
  induction l generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : ∑ i : Fin n, f i.castSucc * 2 ^ (i.val * q) < 2 ^ (n * q) :=
      sum_slots_lt_pow (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    rw [Nat.add_comm, mul_comm (f (Fin.last n)),
      Nat.testBit_two_pow_mul_add _ hprev]
    by_cases hlt : b < n * q
    · have hdiv_lt : b / q < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      have hdiv_lt' : b / q < n + 1 := by omega
      simp only [hlt, ↓reduceIte, ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc) b,
        hdiv_lt, hdiv_lt', ↓reduceDIte]
      rfl
    · simp only [hlt, ↓reduceIte]
      have hge : n * q ≤ b := not_lt.mp hlt
      by_cases hlt2 : b < (n + 1) * q
      · have hdiv_eq : b / q = n := by
          apply Nat.div_eq_of_lt_le
          · exact hge
          · simpa [Nat.succ_mul] using hlt2
        have hmod_eq : b - n * q = b % q := by
          have hdm := Nat.div_add_mod b q
          rw [hdiv_eq] at hdm
          rw [mul_comm] at hge ⊢
          omega
        have hdiv_lt' : b / q < n + 1 := by omega
        simp only [hdiv_lt', ↓reduceDIte, hmod_eq]
        have hfin : (⟨b / q, hdiv_lt'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hdiv_eq
        rw [hfin]
      · have hge2 : (n + 1) * q ≤ b := not_lt.mp hlt2
        have hdiv_ge : ¬ (b / q < n + 1) := by
          rw [not_lt]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr hge2
        simp only [hdiv_ge, ↓reduceDIte]
        apply Nat.testBit_lt_two_pow
        have hsub : q ≤ b - n * q := by
          have : (n + 1) * q = n * q + q := by ring
          omega
        exact lt_of_lt_of_le (hf (Fin.last n)) (Nat.pow_le_pow_right (by decide) hsub)

private theorem packSlots_toNat {l q W : ℕ} (hW : l * q ≤ W) (slots : Fin l → BitVec q) :
    (packSlots W slots).toNat = ∑ j : Fin l, (slots j).toNat * 2 ^ (j.val * q) := by
  simp only [packSlots, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (sum_slots_lt_pow (fun j ↦ (slots j).toNat) (fun j ↦ (slots j).isLt))
    (Nat.pow_le_pow_right (by decide) hW)

private theorem loMask_toNat {l q W : ℕ} (hq : 1 ≤ q) (hW : l * q ≤ W) :
    (loMask l q W).toNat = ∑ j : Fin l, 2 ^ (j.val * q) := by
  simp only [loMask, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
  have hsum := sum_slots_lt_pow (l := l) (q := q) (fun _ ↦ 1) (fun _ ↦ h1)
  simp only [one_mul] at hsum
  exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide) hW)

private theorem packSlots_getLsbD {l q W : ℕ} (hq : 1 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) (b : ℕ) :
    (packSlots W slots).getLsbD b =
      if h : b / q < l then (slots ⟨b / q, h⟩).getLsbD (b % q) else false := by
  rw [← BitVec.testBit_toNat, packSlots_toNat hW,
    testBit_sum_slots hq (fun j ↦ (slots j).toNat) (fun j ↦ (slots j).isLt) b]
  split_ifs with h
  · rw [BitVec.testBit_toNat]
  · rfl

private theorem hiMask_toNat {l q W : ℕ} (hq : 1 ≤ q) (hW : l * q ≤ W) :
    (hiMask l q W).toNat = ∑ j : Fin l, 2 ^ (q - 1) * 2 ^ (j.val * q) := by
  simp only [hiMask, BitVec.toNat_shiftLeft, loMask_toNat hq hW]
  have hshift : (∑ j : Fin l, 2 ^ (j.val * q)) <<< (q - 1) =
      ∑ j : Fin l, 2 ^ (q - 1) * 2 ^ (j.val * q) := by
    rw [Nat.shiftLeft_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift]
  apply Nat.mod_eq_of_lt
  have hlt : 2 ^ (q - 1) < 2 ^ q := Nat.pow_lt_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le (sum_slots_lt_pow (fun _ ↦ 2 ^ (q - 1)) (fun _ ↦ hlt))
    (Nat.pow_le_pow_right (by decide) hW)

private theorem hiMask_getLsbD {l q W : ℕ} (hq : 1 ≤ q) (hW : l * q ≤ W) (b : ℕ) :
    (hiMask l q W).getLsbD b = true ↔ ∃ j : Fin l, b = j.val * q + (q - 1) := by
  rw [← BitVec.testBit_toNat, hiMask_toNat hq hW]
  have hlt : 2 ^ (q - 1) < 2 ^ q := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [testBit_sum_slots hq (fun _ ↦ 2 ^ (q - 1)) (fun _ ↦ hlt) b]
  constructor
  · intro h
    split_ifs at h with hdiv
    · rw [Nat.testBit_two_pow, decide_eq_true_iff] at h
      refine ⟨⟨b / q, hdiv⟩, ?_⟩
      have hdm := Nat.div_add_mod b q
      rw [← h] at hdm
      simp only
      rw [mul_comm] at hdm
      omega
  · rintro ⟨j, rfl⟩
    have hdiv : (j.val * q + (q - 1)) / q = j.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (j.val * q + (q - 1)) % q = q - 1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hltj : (j.val * q + (q - 1)) / q < l := by rw [hdiv]; exact j.isLt
    simp only [hltj, ↓reduceDIte, hmod, Nat.testBit_two_pow, decide_true]

/-- If `b < W` is the least index where `e.getLsbD b = true`, then `cttz e = b`. -/
theorem cttz_eq_of_least {W : ℕ} {e : BitVec W} {b : ℕ} (hb : b < W)
    (htrue : e.getLsbD b = true) (hleast : ∀ b' < b, e.getLsbD b' = false) :
    cttz e = b := by
  unfold cttz
  cases hfind : (List.range W).find? (fun k ↦ e.getLsbD k) with
  | none =>
    exfalso
    have hfalse := List.find?_eq_none.mp hfind b (List.mem_range.mpr hb)
    simp [htrue] at hfalse
  | some k =>
    simp only [Option.getD_some]
    have hk_true : e.getLsbD k = true := List.find?_some hfind
    have hk_le : k ≤ b := by
      by_contra hgt
      have hlt : b < k := not_le.mp hgt
      have hcontra := List.find?_eq_some_iff_append.mp hfind
      rcases hcontra with ⟨_, l₁, l₂, hrange, hprev⟩
      have hlen : l₁.length = k := by
        have hlt_len : l₁.length < (List.range W).length := by
          rw [hrange]; simp
        have h1 : (List.range W)[l₁.length]'hlt_len = k := by
          simp [hrange]
        rw [List.getElem_range hlt_len] at h1
        exact h1
      have hb_in_l₁ : b ∈ l₁ := by
        have hblen : b < (List.range W).length := by simpa using hb
        have h1 : (List.range W)[b]'hblen = l₁[b]'(by omega) := by
          simp [hrange, List.getElem_append_left (by omega : b < l₁.length)]
        rw [List.getElem_range hblen] at h1
        rw [h1]
        exact List.getElem_mem _
      have hb_false := hprev b hb_in_l₁
      simp [htrue] at hb_false
    have hb_le : b ≤ k := by
      by_contra hlt
      have hk_false := hleast k (not_le.mp hlt)
      rw [hk_false] at hk_true
      cases hk_true
    omega

/-! ### Soundness and Exactness of SWAR Empty-Slot Search (§4.3) -/

private theorem bitvec_msb_false_lt_half {q : ℕ} (hq : 1 ≤ q) (v : BitVec q)
    (hmsb : v.getLsbD (q - 1) = false) :
    v.toNat < 2 ^ (q - 1) := by
  have hlt_q : v.toNat < 2 ^ q := v.isLt
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    cases q with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  set d := v.toNat / 2 ^ (q - 1)
  have hdiv_lt2 : d < 2 := by
    dsimp only [d]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have hmod_ne : d % 2 ≠ 1 := by
    intro h1
    have ht : v.toNat.testBit (q - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_true h1
    rw [BitVec.testBit_toNat] at ht
    rw [ht] at hmsb
    cases hmsb
  have hdiv_zero : d = 0 := by
    match hd : d with
    | 0 => rfl
    | 1 => exact absurd rfl hmod_ne
    | n + 2 => omega
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hdiv_zero

private theorem emptyMask_of_all_ne_zero {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) (hne : ∀ j : Fin l, slots j ≠ 0) :
    emptyMask l q W (packSlots W slots) = 0 := by
  have hq1 : 1 ≤ q := by omega
  have hpos : ∀ j : Fin l, 1 ≤ (slots j).toNat := by
    intro j
    have hnz : (slots j).toNat ≠ 0 := by
      intro hz
      exact hne j (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega
  let decSlots : Fin l → BitVec q := fun j ↦ BitVec.ofNat q ((slots j).toNat - 1)
  have hdec_toNat : ∀ j : Fin l, (decSlots j).toNat = (slots j).toNat - 1 := by
    intro j
    simp only [decSlots, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := (slots j).isLt; omega)
  have hsub_eq : packSlots W slots - loMask l q W = packSlots W decSlots := by
    have hadd :
        (packSlots W decSlots).toNat + (loMask l q W).toNat = (packSlots W slots).toNat := by
      rw [packSlots_toNat hW, loMask_toNat hq1 hW, packSlots_toNat hW, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdec_toNat j]
      have hj := hpos j
      have : ((slots j).toNat - 1) * 2 ^ (j.val * q) + 2 ^ (j.val * q) =
          ((slots j).toNat - 1 + 1) * 2 ^ (j.val * q) := by ring
      rw [this, Nat.sub_add_cancel hj]
    have hadd_bv : packSlots W decSlots + loMask l q W = packSlots W slots := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hadd, Nat.mod_eq_of_lt (packSlots W slots).isLt]
    rw [← hadd_bv]
    exact add_sub_cancel_right (packSlots W decSlots) (loMask l q W)
  apply BitVec.eq_of_getLsbD_eq
  intro b _
  simp only [emptyMask, BitVec.getLsbD_and, BitVec.getLsbD_not, hsub_eq]
  by_cases hhi : (hiMask l q W).getLsbD b = true
  · rcases (hiMask_getLsbD hq1 hW b).mp hhi with ⟨j, rfl⟩
    have hdiv : (j.val * q + (q - 1)) / q = j.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (j.val * q + (q - 1)) % q = q - 1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hltj : (j.val * q + (q - 1)) / q < l := by rw [hdiv]; exact j.isLt
    have hfin : (⟨(j.val * q + (q - 1)) / q, hltj⟩ : Fin l) = j := Fin.ext hdiv
    rw [packSlots_getLsbD hq1 hW decSlots, packSlots_getLsbD hq1 hW slots]
    simp only [hltj, ↓reduceDIte, hfin, hmod]
    by_cases hmsb : (slots j).getLsbD (q - 1) = true
    · simp [hmsb]
    · have hmsb_f : (slots j).getLsbD (q - 1) = false := Bool.eq_false_iff.mpr hmsb
      have hlt_half : (slots j).toNat < 2 ^ (q - 1) := bitvec_msb_false_lt_half hq1 _ hmsb_f
      have hdec_lt : (decSlots j).toNat < 2 ^ (q - 1) := by
        rw [hdec_toNat j]
        omega
      have hdec_msb : (decSlots j).getLsbD (q - 1) = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow hdec_lt
      simp [hdec_msb]
  · have hhi_f : (hiMask l q W).getLsbD b = false := Bool.eq_false_iff.mpr hhi
    simp [hhi_f]

private theorem emptyMask_least_empty_slot {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) {j₀ : Fin l}
    (hempty : slots j₀ = 0) (hprev : ∀ j : Fin l, j.val < j₀.val → slots j ≠ 0) :
    (emptyMask l q W (packSlots W slots)).getLsbD (j₀.val * q + (q - 1)) = true ∧
      ∀ b < j₀.val * q + (q - 1), (emptyMask l q W (packSlots W slots)).getLsbD b = false := by
  have hq1 : 1 ≤ q := by omega
  let M : ℕ := (j₀.val + 1) * q
  have hMW : M ≤ W := by
    have : j₀.val + 1 ≤ l := j₀.isLt
    calc M = (j₀.val + 1) * q := rfl
      _ ≤ l * q := Nat.mul_le_mul_right q this
      _ ≤ W := hW
  let prefixSlots : Fin (j₀.val + 1) → BitVec q := fun j ↦
    if hlt : j.val < j₀.val then BitVec.ofNat q ((slots ⟨j.val, by omega⟩).toNat - 1)
    else BitVec.ofNat q (2 ^ q - 1)
  have hpref_toNat : ∀ j : Fin (j₀.val + 1),
      (prefixSlots j).toNat =
        if j.val < j₀.val then (slots ⟨j.val, by omega⟩).toNat - 1 else 2 ^ q - 1 := by
    intro j
    by_cases hlt : j.val < j₀.val
    · simp only [prefixSlots, hlt, ↓reduceDIte, ↓reduceIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := (slots ⟨j.val, by omega⟩).isLt; omega)
    · simp only [prefixSlots, hlt, ↓reduceDIte, ↓reduceIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos q; omega)
  have hpos_prev : ∀ j : Fin l, j.val < j₀.val → 1 ≤ (slots j).toNat := by
    intro j hj
    have hnz : (slots j).toNat ≠ 0 := by
      intro hz
      exact hprev j hj (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega
  have hsub_mod : (packSlots W slots - loMask l q W).toNat % 2 ^ M =
      (packSlots M prefixSlots).toNat := by
    have hadd_mod : ((packSlots M prefixSlots).toNat + (loMask l q W).toNat) % 2 ^ M =
        (packSlots W slots).toNat % 2 ^ M := by
      have hsplit_x : (packSlots W slots).toNat % 2 ^ M =
          ∑ j : Fin (j₀.val + 1), (slots ⟨j.val, by omega⟩).toNat * 2 ^ (j.val * q) := by
        rw [packSlots_toNat hW]
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_mod_two_pow,
          testBit_sum_slots hq1 (fun j ↦ (slots j).toNat) (fun j ↦ (slots j).isLt) b,
          testBit_sum_slots hq1 (fun j : Fin (j₀.val + 1) ↦ (slots ⟨j.val, by omega⟩).toNat)
            (fun j ↦ (slots ⟨j.val, by omega⟩).isLt) b]
        by_cases hb : b < M
        · have hdiv : b / q < j₀.val + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hb
          have hdiv' : b / q < l := by omega
          simp [hb, hdiv, hdiv']
        · have hdiv : ¬ (b / q < j₀.val + 1) := by
            rw [not_lt]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (not_lt.mp hb)
          simp [hb, hdiv]
      have hsplit_lo : (loMask l q W).toNat % 2 ^ M =
          ∑ j : Fin (j₀.val + 1), 2 ^ (j.val * q) := by
        rw [loMask_toNat hq1 hW]
        apply Nat.eq_of_testBit_eq
        intro b
        have h1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
        have hlo1 := testBit_sum_slots (l := l) (q := q) hq1 (fun _ ↦ 1) (fun _ ↦ h1) b
        have hlo2 := testBit_sum_slots (l := j₀.val + 1) (q := q) hq1 (fun _ ↦ 1) (fun _ ↦ h1) b
        simp only [one_mul] at hlo1 hlo2
        rw [Nat.testBit_mod_two_pow, hlo1, hlo2]
        by_cases hb : b < M
        · have hdiv : b / q < j₀.val + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hb
          have hdiv' : b / q < l := by omega
          simp [hb, hdiv, hdiv']
        · have hdiv : ¬ (b / q < j₀.val + 1) := by
            rw [not_lt]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (not_lt.mp hb)
          simp [hb, hdiv]
      rw [Nat.add_mod, hsplit_lo, Nat.mod_eq_of_lt (packSlots M prefixSlots).isLt,
        hsplit_x, packSlots_toNat (le_refl M)]
      have hsum_eq :
          (∑ j : Fin (j₀.val + 1), (prefixSlots j).toNat * 2 ^ (j.val * q)) +
            (∑ j : Fin (j₀.val + 1), 2 ^ (j.val * q)) =
          (∑ j : Fin (j₀.val + 1), (slots ⟨j.val, by omega⟩).toNat * 2 ^ (j.val * q)) + 2 ^ M := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hlast_slot : (slots ⟨j₀.val, by omega⟩).toNat = 0 := by
          have hfin : (⟨j₀.val, by omega⟩ : Fin l) = j₀ := Fin.ext rfl
          rw [hfin, hempty]
          rfl
        have hlast_pref : (prefixSlots (Fin.last j₀.val)).toNat = 2 ^ q - 1 := by
          rw [hpref_toNat]
          simp
        have hhead :
            (∑ i : Fin j₀.val, (prefixSlots i.castSucc).toNat * 2 ^ (i.val * q)) +
              (∑ i : Fin j₀.val, 2 ^ (i.val * q)) =
            ∑ i : Fin j₀.val, (slots ⟨i.val, by omega⟩).toNat * 2 ^ (i.val * q) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpref_toNat i.castSucc]
          simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]
          have hpi := hpos_prev ⟨i.val, by omega⟩ i.isLt
          have : ((slots ⟨i.val, by omega⟩).toNat - 1) * 2 ^ (i.val * q) + 2 ^ (i.val * q) =
              ((slots ⟨i.val, by omega⟩).toNat - 1 + 1) * 2 ^ (i.val * q) := by ring
          rw [this, Nat.sub_add_cancel hpi]
        have htail : (2 ^ q - 1) * 2 ^ (j₀.val * q) + 2 ^ (j₀.val * q) = 2 ^ M := by
          have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
          have h2 : (2 ^ q - 1) * 2 ^ (j₀.val * q) + 2 ^ (j₀.val * q) =
              (2 ^ q - 1 + 1) * 2 ^ (j₀.val * q) := by ring
          rw [h2, Nat.sub_add_cancel h1, ← pow_add]
          congr 1
          dsimp only [M]
          ring
        rw [hlast_slot, zero_mul, Nat.add_zero, hlast_pref]
        linarith
      rw [hsum_eq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (sum_slots_lt_pow
        (fun j : Fin (j₀.val + 1) ↦ (slots ⟨j.val, by omega⟩).toNat)
        (fun j ↦ (slots ⟨j.val, by omega⟩).isLt))
    have hdvd : 2 ^ M ∣ 2 ^ W := Nat.pow_dvd_pow 2 hMW
    have hsub_add : ((packSlots W slots - loMask l q W).toNat + (loMask l q W).toNat) % 2 ^ M =
        (packSlots W slots).toNat % 2 ^ M := by
      have hbv : (packSlots W slots - loMask l q W) + loMask l q W = packSlots W slots :=
        sub_add_cancel (packSlots W slots) (loMask l q W)
      have hWmod := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_add] at hWmod
      calc ((packSlots W slots - loMask l q W).toNat + (loMask l q W).toNat) % 2 ^ M
          = (((packSlots W slots - loMask l q W).toNat + (loMask l q W).toNat) % 2 ^ W) % 2 ^ M :=
            (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (packSlots W slots).toNat % 2 ^ M := by rw [hWmod]
    have hcong :
        (packSlots W slots - loMask l q W).toNat + (loMask l q W).toNat ≡
          (packSlots M prefixSlots).toNat + (loMask l q W).toNat [MOD 2 ^ M] := by
      change ((packSlots W slots - loMask l q W).toNat + (loMask l q W).toNat) % 2 ^ M =
        ((packSlots M prefixSlots).toNat + (loMask l q W).toNat) % 2 ^ M
      rw [hsub_add, hadd_mod]
    have hcancel : (packSlots W slots - loMask l q W).toNat ≡
        (packSlots M prefixSlots).toNat [MOD 2 ^ M] :=
      Nat.ModEq.add_right_cancel' (loMask l q W).toNat hcong
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (packSlots M prefixSlots).isLt] using hcancel
  have hsub_bit : ∀ b < M, (packSlots W slots - loMask l q W).getLsbD b =
      (packSlots M prefixSlots).getLsbD b := by
    intro b hb
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ← hsub_mod, Nat.testBit_mod_two_pow,
      decide_eq_true hb, Bool.true_and]
  constructor
  · have hbM : j₀.val * q + (q - 1) < M := by dsimp only [M]; ring_nf; omega
    have hbW : j₀.val * q + (q - 1) < W := lt_of_lt_of_le hbM hMW
    have hdiv : (j₀.val * q + (q - 1)) / q = j₀.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (j₀.val * q + (q - 1)) % q = q - 1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hhi : (hiMask l q W).getLsbD (j₀.val * q + (q - 1)) = true :=
      (hiMask_getLsbD hq1 hW _).mpr ⟨j₀, rfl⟩
    have hx_bit : (packSlots W slots).getLsbD (j₀.val * q + (q - 1)) = false := by
      rw [packSlots_getLsbD hq1 hW slots]
      have hltl : (j₀.val * q + (q - 1)) / q < l := by rw [hdiv]; exact j₀.isLt
      simp only [hltl, ↓reduceDIte]
      have hfin : (⟨(j₀.val * q + (q - 1)) / q, hltl⟩ : Fin l) = j₀ := Fin.ext hdiv
      rw [hfin, hempty]
      simp
    have hsub_true :
        (packSlots W slots - loMask l q W).getLsbD (j₀.val * q + (q - 1)) = true := by
      rw [hsub_bit _ hbM, packSlots_getLsbD hq1 (le_refl M) prefixSlots]
      have hltj : (j₀.val * q + (q - 1)) / q < j₀.val + 1 := by rw [hdiv]; omega
      simp only [hltj, ↓reduceDIte, hmod, ← BitVec.testBit_toNat, hpref_toNat]
      simp only [hdiv, lt_self_iff_false, ↓reduceIte, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      omega
    simp only [emptyMask, BitVec.getLsbD_and, BitVec.getLsbD_not, hsub_true, hx_bit, hhi, hbW,
      decide_true, Bool.not_false, Bool.and_true]
  · intro b hb
    have hbM : b < M := by dsimp only [M]; ring_nf; omega
    simp only [emptyMask, BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases hhi : (hiMask l q W).getLsbD b = true
    · rcases (hiMask_getLsbD hq1 hW b).mp hhi with ⟨j, rfl⟩
      have hj_lt : j.val < j₀.val := by
        by_contra hge
        have h1 : j₀.val * q ≤ j.val * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        omega
      have hdiv : (j.val * q + (q - 1)) / q = j.val := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (j.val * q + (q - 1)) % q = q - 1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hltl : (j.val * q + (q - 1)) / q < l := by rw [hdiv]; exact j.isLt
      have hltp : (j.val * q + (q - 1)) / q < j₀.val + 1 := by rw [hdiv]; omega
      have hfinl : (⟨(j.val * q + (q - 1)) / q, hltl⟩ : Fin l) = j := Fin.ext hdiv
      rw [hsub_bit _ hbM, packSlots_getLsbD hq1 (le_refl M) prefixSlots,
        packSlots_getLsbD hq1 hW slots]
      simp only [hltp, hltl, ↓reduceDIte, hfinl, hmod]
      by_cases hmsb : (slots j).getLsbD (q - 1) = true
      · simp [hmsb]
      · have hmsb_f : (slots j).getLsbD (q - 1) = false := Bool.eq_false_iff.mpr hmsb
        have hlt_half : (slots j).toNat < 2 ^ (q - 1) := bitvec_msb_false_lt_half hq1 _ hmsb_f
        have hpref_msb : (prefixSlots ⟨(j.val * q + (q - 1)) / q, hltp⟩).getLsbD (q - 1) = false :=
          by
          rw [← BitVec.testBit_toNat, hpref_toNat]
          simp only [hdiv, hj_lt, ↓reduceIte]
          have hfinj : (⟨j.val, by omega⟩ : Fin l) = j := Fin.ext rfl
          rw [hfinj]
          exact Nat.testBit_lt_two_pow (by omega)
        simp [hpref_msb]
    · have hhi_f : (hiMask l q W).getLsbD b = false := Bool.eq_false_iff.mpr hhi
      simp [hhi_f]

/-- Existence soundness of the SWAR empty-slot detector (`main.tex:531-532`): for any `q ≥ 2`,
`l * q ≤ W`, and packed `q`-bit slots, `(x - lo) & (~x) & hi ≠ 0` if and only if at least one slot
in the window is empty (`0`). -/
theorem emptyMask_ne_zero_iff {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) :
    emptyMask l q W (packSlots W slots) ≠ 0 ↔ ∃ j : Fin l, slots j = 0 := by
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    exact hne (emptyMask_of_all_ne_zero hq hW slots hnone)
  · rintro ⟨j, hj⟩
    classical
    have hex : ∃ n : ℕ, ∃ h : n < l, slots ⟨n, h⟩ = 0 := ⟨j.val, j.isLt, hj⟩
    let n₀ := Nat.find hex
    have hn₀ : ∃ h : n₀ < l, slots ⟨n₀, h⟩ = 0 := Nat.find_spec hex
    rcases hn₀ with ⟨hn₀_lt, hn₀_eq⟩
    let j₀ : Fin l := ⟨n₀, hn₀_lt⟩
    have hprev : ∀ j' : Fin l, j'.val < j₀.val → slots j' ≠ 0 := by
      intro j' hj' hzero
      exact Nat.find_min hex hj' ⟨j'.isLt, hzero⟩
    have ⟨htrue, _⟩ := emptyMask_least_empty_slot hq hW slots (j₀ := j₀) hn₀_eq hprev
    intro hzero
    rw [hzero] at htrue
    simp at htrue

/-- Exactness of the `cttz(e) / q` empty-slot index computation (`main.tex:532-533`): if `j₀` is
the rightmost (least-index) empty slot in `slots`, then `cttz (emptyMask l q W x) = j₀ * q + q - 1`
and `cttz (emptyMask l q W x) / q = j₀`. -/
theorem cttz_emptyMask_div {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) {j₀ : Fin l}
    (hempty : slots j₀ = 0) (hprev : ∀ j : Fin l, j.val < j₀.val → slots j ≠ 0) :
    cttz (emptyMask l q W (packSlots W slots)) = j₀.val * q + (q - 1) ∧
      cttz (emptyMask l q W (packSlots W slots)) / q = j₀.val := by
  have ⟨htrue, hleast⟩ := emptyMask_least_empty_slot hq hW slots hempty hprev
  have hbW : j₀.val * q + (q - 1) < W := by
    have h1 : (j₀.val + 1) * q ≤ l * q := Nat.mul_le_mul_right q j₀.isLt
    have h2 : (j₀.val + 1) * q = j₀.val * q + q := by ring
    omega
  have hcttz : cttz (emptyMask l q W (packSlots W slots)) = j₀.val * q + (q - 1) :=
    cttz_eq_of_least hbW htrue hleast
  refine ⟨hcttz, ?_⟩
  rw [hcttz, mul_comm j₀.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
    Nat.add_zero]

/-! ### Case-1 Formalization Note: Borrow Counterexample & Borrow-Free Exact Mask (§4.3) -/

private theorem packSlots4_8 (s0 s1 s2 s3 : BitVec 8) :
    packSlots 32 (slots4 s0 s1 s2 s3) =
      BitVec.ofNat 32 (s0.toNat + s1.toNat * 256 + s2.toNat * 65536 + s3.toNat * 16777216) := by
  simp [packSlots, slots4, Fin.sum_univ_four]

private theorem loMask4_8 : loMask 4 8 32 = 0x01010101#32 := by
  simp only [loMask, Fin.sum_univ_four]
  decide

/-- Formalization note counterexample (`main.tex:531`, `arXiv:2505.05847`): in a $(2, 4)$ windowed
Cuckoo filter with `8`-bit slots (`k = 5, q = 8`), when slot `0` is empty (`0x00`) and slot `1`
holds a valid occupied entry `(choice = 0, offset = 0, fp = 1)` (`0x01`), the borrow out of slot
`0` into slot `1` causes bit `15` (the high bit of slot `1`) of `e = (x - lo) & (~x) & hi` to be
`1` even though slot `1` is non-empty. (Sentence 2's `e ≠ 0` and `cttz(e) / q = 0` remain exact.)
-/
theorem emptyMask_borrow_counterexample :
    let slots := slots4 0x00#8 0x01#8 0xE6#8 0x8F#8
    slots 1 ≠ 0#8 ∧
      (emptyMask 4 8 32 (packSlots 32 slots)).getLsbD (1 * 8 + 7) = true ∧
      cttz (emptyMask 4 8 32 (packSlots 32 slots)) / 8 = 0 := by
  simp only [emptyMask, hiMask, packSlots4_8, loMask4_8]
  decide

/-- Borrow-free SWAR repair: `exactEmptyMask l q W x = ~((x | hi) - lo) & (~x) & hi` sets bit
`j * q + (q - 1)` to `true` if and only if slot `j` is empty (`0`), with zero cross-slot borrow
interference for every slot `j ∈ Fin l`. -/
theorem exactEmptyMask_getLsbD_iff {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots : Fin l → BitVec q) (j : Fin l) :
    (exactEmptyMask l q W (packSlots W slots)).getLsbD (j.val * q + (q - 1)) = true ↔
      slots j = 0 := by
  have hq1 : 1 ≤ q := by omega
  have hbW : j.val * q + (q - 1) < W := by
    have h1 : (j.val + 1) * q ≤ l * q := Nat.mul_le_mul_right q j.isLt
    have h2 : (j.val + 1) * q = j.val * q + q := by ring
    omega
  let hiSlots : Fin l → BitVec q := fun i ↦ slots i ||| BitVec.ofNat q (2 ^ (q - 1))
  let decHiSlots : Fin l → BitVec q := fun i ↦ BitVec.ofNat q ((hiSlots i).toNat - 1)
  have hhi_msb : ∀ i : Fin l, 2 ^ (q - 1) ≤ (hiSlots i).toNat := by
    intro i
    have hbit : (hiSlots i).getLsbD (q - 1) = true := by
      simp only [hiSlots, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      have hlt : q - 1 < q := by omega
      simp [hlt]
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at hbit
    have hdiv_pos : 1 ≤ (hiSlots i).toNat / 2 ^ (q - 1) := by
      rcases Nat.eq_zero_or_pos ((hiSlots i).toNat / 2 ^ (q - 1)) with hz | hpos
      · rw [hz] at hbit; simp at hbit
      · exact hpos
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hdiv_pos |>.trans' (by simp)
  have hpack_or : packSlots W slots ||| hiMask l q W = packSlots W hiSlots := by
    apply BitVec.eq_of_getLsbD_eq
    intro b _
    rw [BitVec.getLsbD_or, packSlots_getLsbD hq1 hW slots, packSlots_getLsbD hq1 hW hiSlots]
    by_cases hdiv : b / q < l
    · simp only [hdiv, ↓reduceDIte, hiSlots, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow]
      congr 1
      have hmod_lt : b % q < q := Nat.mod_lt b (by omega)
      simp only [hmod_lt, decide_true, Bool.true_and]
      by_cases hmod : q - 1 = b % q
      · rw [decide_eq_true hmod]
        exact (hiMask_getLsbD hq1 hW b).mpr ⟨⟨b / q, hdiv⟩, by
          have hdm := Nat.div_add_mod b q
          rw [← hmod] at hdm
          simp only
          rw [mul_comm] at hdm
          omega⟩
      · rw [decide_eq_false hmod]
        apply Bool.eq_false_iff.mpr
        intro htrue
        rcases (hiMask_getLsbD hq1 hW b).mp htrue with ⟨i, rfl⟩
        have hm : (i.val * q + (q - 1)) % q = q - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hmod hm.symm
    · simp only [hdiv, ↓reduceDIte, Bool.false_or]
      apply Bool.eq_false_iff.mpr
      intro htrue
      rcases (hiMask_getLsbD hq1 hW b).mp htrue with ⟨i, rfl⟩
      have hd : (i.val * q + (q - 1)) / q = i.val := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hd] at hdiv
      exact hdiv i.isLt
  have hdec_toNat : ∀ i : Fin l, (decHiSlots i).toNat = (hiSlots i).toNat - 1 := by
    intro i
    simp only [decHiSlots, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := (hiSlots i).isLt; omega)
  have hsub_eq : packSlots W hiSlots - loMask l q W = packSlots W decHiSlots := by
    have hadd : (packSlots W decHiSlots).toNat + (loMask l q W).toNat =
        (packSlots W hiSlots).toNat := by
      rw [packSlots_toNat hW, loMask_toNat hq1 hW, packSlots_toNat hW, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdec_toNat i]
      have hpos : 1 ≤ (hiSlots i).toNat := le_trans (Nat.one_le_pow _ 2 (by decide)) (hhi_msb i)
      have : ((hiSlots i).toNat - 1) * 2 ^ (i.val * q) + 2 ^ (i.val * q) =
          ((hiSlots i).toNat - 1 + 1) * 2 ^ (i.val * q) := by ring
      rw [this, Nat.sub_add_cancel hpos]
    have hadd_bv : packSlots W decHiSlots + loMask l q W = packSlots W hiSlots := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hadd, Nat.mod_eq_of_lt (packSlots W hiSlots).isLt]
    rw [← hadd_bv]
    exact add_sub_cancel_right (packSlots W decHiSlots) (loMask l q W)
  have hdiv : (j.val * q + (q - 1)) / q = j.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (j.val * q + (q - 1)) % q = q - 1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hltl : (j.val * q + (q - 1)) / q < l := by rw [hdiv]; exact j.isLt
  have hfin : (⟨(j.val * q + (q - 1)) / q, hltl⟩ : Fin l) = j := Fin.ext hdiv
  have hhi_j : (hiMask l q W).getLsbD (j.val * q + (q - 1)) = true :=
    (hiMask_getLsbD hq1 hW _).mpr ⟨j, rfl⟩
  simp only [exactEmptyMask, hpack_or, hsub_eq, BitVec.getLsbD_and, BitVec.getLsbD_not, hhi_j,
    hbW, decide_true, Bool.true_and, Bool.and_true]
  rw [packSlots_getLsbD hq1 hW decHiSlots, packSlots_getLsbD hq1 hW slots]
  simp only [hltl, ↓reduceDIte, hfin, hmod]
  constructor
  · intro hboth
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hboth
    rcases hboth with ⟨hdec_f, hs_f⟩
    have hdec_lt : (decHiSlots j).toNat < 2 ^ (q - 1) := bitvec_msb_false_lt_half hq1 _ hdec_f
    rw [hdec_toNat j] at hdec_lt
    have hhi_eq : (hiSlots j).toNat = 2 ^ (q - 1) := by
      have hge := hhi_msb j
      omega
    have hhi_bv : hiSlots j = BitVec.ofNat q (2 ^ (q - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hhi_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (slots j).getLsbD i = (0#q).getLsbD i
    rw [BitVec.getLsbD_zero]
    by_cases heq : i = q - 1
    · subst heq; exact hs_f
    · have hbit := congrArg (fun v : BitVec q ↦ v.getLsbD i) hhi_bv
      simp only [hiSlots, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_two_pow,
        hi, decide_true, Bool.true_and] at hbit
      have hne : q - 1 ≠ i := fun h ↦ heq h.symm
      rw [decide_eq_false hne, Bool.or_false] at hbit
      exact hbit
  · intro hzero
    rw [hzero]
    have hhi_zero : (hiSlots j).toNat = 2 ^ (q - 1) := by
      have hor : hiSlots j = BitVec.ofNat q (2 ^ (q - 1)) := by
        simp [hiSlots, hzero]
      rw [hor, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
    have hdec_f : (decHiSlots j).getLsbD (q - 1) = false := by
      rw [← BitVec.testBit_toNat, hdec_toNat j, hhi_zero]
      exact Nat.testBit_lt_two_pow (by have := Nat.two_pow_pos (q - 1); omega)
    simp [hdec_f]

/-! ### Bit-Parallel Fingerprint Lookup via XOR (`main.tex:550-566`) -/

/-- Packing commutes with bitwise XOR across all `l` `q`-bit slots (`main.tex:553`). -/
theorem packSlots_xor {l q W : ℕ} (hq : 1 ≤ q) (hW : l * q ≤ W)
    (slots targets : Fin l → BitVec q) :
    packSlots W slots ^^^ packSlots W targets = packSlots W (fun j ↦ slots j ^^^ targets j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b _
  rw [BitVec.getLsbD_xor, packSlots_getLsbD hq hW slots, packSlots_getLsbD hq hW targets,
    packSlots_getLsbD hq hW (fun j ↦ slots j ^^^ targets j)]
  split_ifs with h
  · simp [BitVec.getLsbD_xor]
  · rfl

/-- Bit-parallel fingerprint lookup existence soundness (`main.tex:550-554`): applying `emptyMask`
to `x ^^^ y` produces a nonzero word if and only if at least one slot `j` satisfies
`slots j = targets j`. -/
theorem lookup_emptyMask_ne_zero_iff {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots targets : Fin l → BitVec q) :
    emptyMask l q W (packSlots W slots ^^^ packSlots W targets) ≠ 0 ↔
      ∃ j : Fin l, slots j = targets j := by
  rw [packSlots_xor (by omega) hW, emptyMask_ne_zero_iff hq hW]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, BitVec.xor_eq_zero_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [hj]⟩

/-- Bit-parallel fingerprint lookup exact slot index (`main.tex:553-554`): when `j₀` is the least
slot matching `targets`, `cttz (emptyMask l q W (x ^^^ y)) / q = j₀`. -/
theorem cttz_lookup_div {l q W : ℕ} (hq : 2 ≤ q) (hW : l * q ≤ W)
    (slots targets : Fin l → BitVec q) {j₀ : Fin l}
    (hmatch : slots j₀ = targets j₀)
    (hprev : ∀ j : Fin l, j.val < j₀.val → slots j ≠ targets j) :
    cttz (emptyMask l q W (packSlots W slots ^^^ packSlots W targets)) / q = j₀.val := by
  rw [packSlots_xor (by omega) hW]
  have hempty : slots j₀ ^^^ targets j₀ = 0 := by simp [hmatch]
  have hprev' : ∀ j : Fin l, j.val < j₀.val → slots j ^^^ targets j ≠ 0 := by
    intro j hj h0
    exact hprev j hj (BitVec.xor_eq_zero_iff.mp h0)
  exact (cttz_emptyMask_div hq hW (fun j ↦ slots j ^^^ targets j) hempty hprev').2

/-- Slot bit layout `C | W..W | F..F` encoding choice bit, `m`-bit window offset, and `k`-bit
fingerprint into a `(1 + m + k)`-bit word (`main.tex:560`). -/
@[expose] def encodeWindowSlot (m k : ℕ) (choice : Bool) (offset : BitVec m) (fp : BitVec k) :
    BitVec (1 + m + k) :=
  BitVec.ofNat (1 + m + k)
    ((if choice then 2 ^ (m + k) else 0) + offset.toNat * 2 ^ k + fp.toNat)

/-- Any slot carrying a nonzero fingerprint (`fp ≠ 0`, §4.2) encodes to a nonzero slot word, so an
empty slot `0` can never falsely match a valid lookup target (`main.tex:513-517`,
`main.tex:550-564`). -/
theorem encodeWindowSlot_ne_zero {m k : ℕ} (choice : Bool) (offset : BitVec m) {fp : BitVec k}
    (hfp : fp ≠ 0) :
    encodeWindowSlot m k choice offset fp ≠ 0 := by
  intro hzero
  have hval := congrArg BitVec.toNat hzero
  simp only [encodeWindowSlot, BitVec.toNat_ofNat] at hval
  have hzero_nat : (0 : BitVec (1 + m + k)).toNat = 0 := rfl
  rw [hzero_nat] at hval
  have hbound : (if choice then 2 ^ (m + k) else 0) + offset.toNat * 2 ^ k + fp.toNat <
      2 ^ (1 + m + k) := by
    have hoff : offset.toNat + 1 ≤ 2 ^ m := offset.isLt
    have hfp_lt : fp.toNat < 2 ^ k := fp.isLt
    have hmul : offset.toNat * 2 ^ k + fp.toNat < 2 ^ (m + k) := by
      calc offset.toNat * 2 ^ k + fp.toNat
          < offset.toNat * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hfp_lt _
        _ = (offset.toNat + 1) * 2 ^ k := by ring
        _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hoff
        _ = 2 ^ (m + k) := (pow_add 2 m k).symm
    have hpow : 2 ^ (1 + m + k) = 2 ^ (m + k) + 2 ^ (m + k) := by
      have : 1 + m + k = (m + k) + 1 := by omega
      rw [this, pow_succ]
      ring
    cases choice <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;> omega
  rw [Nat.mod_eq_of_lt hbound] at hval
  have hfp0 : fp.toNat = 0 := by omega
  exact hfp (BitVec.eq_of_toNat_eq (by simpa using hfp0))

/-! ### Worked Examples & 64-Bit Register Packing Bounds (§4.3, §5.3, §6) -/

/-- Verification of Worked Example 1 (`main.tex:538-547`): window
`x = 10001111|00000000|11100110|00000000` has `e = 00000000|10000000|00000000|10000000`,
`cttz(e) = 7`, identifying empty slot `0`. -/
theorem worked_example_empty_slot :
    let slots := slots4 0x00#8 0xE6#8 0x00#8 0x8F#8
    let x := packSlots 32 slots
    let e := emptyMask 4 8 32 x
    x = 0x8F00E600#32 ∧
      loMask 4 8 32 = 0x01010101#32 ∧
      hiMask 4 8 32 = 0x80808080#32 ∧
      x - loMask 4 8 32 = 0x8DFFE4FF#32 ∧
      e = 0x00800080#32 ∧
      cttz e = 7 ∧
      cttz e / 8 = 0 := by
  simp only [emptyMask, hiMask, packSlots4_8, loMask4_8]
  decide

/-- Verification of Worked Example 2 (`main.tex:558-564`): looking up 5-bit fingerprint `11100`
(`0x1C`) at choice `1` with offset bits decreasing across slots `0..3` produces
`y = 10011100|10111100|11011100|11111100`, `x ^ y = 00010011|10111100|00000000|11111100`, and
`cttz(e) / 8 = 1`, finding the fingerprint in slot `1`. -/
theorem worked_example_lookup :
    let fp : BitVec 5 := 0b11100#5
    let targets := slots4
      (encodeWindowSlot 2 5 true 0b11#2 fp)
      (encodeWindowSlot 2 5 true 0b10#2 fp)
      (encodeWindowSlot 2 5 true 0b01#2 fp)
      (encodeWindowSlot 2 5 true 0b00#2 fp)
    let slots := slots4 0x00#8 0xDC#8 0x00#8 0x8F#8
    let y := packSlots 32 targets
    let x := packSlots 32 slots
    let e := emptyMask 4 8 32 (x ^^^ y)
    y = 0x9CBCDCFC#32 ∧
      x = 0x8F00DC00#32 ∧
      x ^^^ y = 0x13BC00FC#32 ∧
      cttz e = 15 ∧
      cttz e / 8 = 1 := by
  simp only [emptyMask, hiMask, packSlots4_8, loMask4_8, encodeWindowSlot]
  decide

/-- 64-bit register packing and byte-alignment thresholds for `l = 4` (`q = k + 3` bits/slot,
`main.tex:737-741`): a 4-slot window fits in one 64-bit word iff `k ≤ 13`, and the slot width is
byte-aligned (`8 ∣ k + 3`) within this range iff `k ∈ {5, 13}`. -/
theorem register_fit_l4 (k : ℕ) :
    (4 * (k + 3) ≤ 64 ↔ k ≤ 13) ∧
      (k ≤ 13 ∧ 8 ∣ (k + 3) ↔ k = 5 ∨ k = 13) := by
  omega

/-- 64-bit register packing and byte-alignment thresholds for `l = 2` (`q = k + 2` bits/slot,
`main.tex:740-741`, `main.tex:829`): both windows (`4` slots total) fit in one 64-bit word iff
`k ≤ 14`, and the slot width is byte-aligned (`8 ∣ k + 2`) within this range iff `k ∈ {6, 14}`. -/
theorem register_fit_l2 (k : ℕ) :
    (4 * (k + 2) ≤ 64 ↔ k ≤ 14) ∧
      (k ≤ 14 ∧ 8 ∣ (k + 2) ↔ k = 6 ∨ k = 14) := by
  omega

end

end Papers.arxiv_2505_05847
