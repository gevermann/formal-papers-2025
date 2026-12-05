module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Binary Encodings, Bit Length `|i|_bin`, and Hamming Weight `Δ(k)`

This module provides the binary-representation helpers used throughout the formalization of
Lennart Binkowski and Marvin Schwiering, *"Quantum Fisher-Yates shuffle: Unifying methods for
generating uniform superpositions of permutations"* (`arXiv:2504.17965`), built on top of
`Cslib.BitString`.

## Main definitions

* `Papers.arxiv_2504_17965.numBits`: binary length `|i|_bin = Nat.size i`.
* `Papers.arxiv_2504_17965.natToBits`: `w`-bit LSB-first binary encoding of `k : ℕ`.
* `Papers.arxiv_2504_17965.hammingWeight`: Hamming weight `Δ(k)` of `k : ℕ`.
* `Papers.arxiv_2504_17965.setBitPositions`: strictly increasing list `s_0 < … < s_{Δ(m)-1}` of
  set bit positions of `m : ℕ`.

## Main results

* `Papers.arxiv_2504_17965.numBits_eq_log_two_add_one`: `|i|_bin = ⌊log₂ i⌋ + 1` for `i ≥ 1`
  (`main.tex:369`).
* `Papers.arxiv_2504_17965.numBits_pred_eq_clog`: `|n - 1|_bin = ⌈log₂ n⌉` for `n ≥ 1`
  (`main.tex:440`).
* `Papers.arxiv_2504_17965.hammingWeight_le_numBits`: `Δ(k) ≤ |k|_bin` (`main.tex:648`).
* `Papers.arxiv_2504_17965.sum_two_pow_setBitPositions`: `∑_{p ∈ setBitPositions m} 2^p = m`.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.BitString Finset

/-- Binary length `|i|_bin = Nat.size i`. Equals `⌊log₂ i⌋ + 1` for `i ≥ 1` (`main.tex:369`) and
`⌈log₂ n⌉` at `i = n - 1` for `n ≥ 1` (`main.tex:440`). -/
@[expose] def numBits (i : ℕ) : ℕ :=
  Nat.size i

/-- For `i ≥ 1`, `numBits i = Nat.log 2 i + 1`. -/
theorem numBits_eq_log_two_add_one {i : ℕ} (hi : 1 ≤ i) :
    numBits i = Nat.log 2 i + 1 :=
  Nat.size_eq_log_two_add_one (by omega)

/-- Every `i : ℕ` satisfies `i < 2 ^ numBits i`. -/
theorem lt_two_pow_numBits (i : ℕ) : i < 2 ^ numBits i :=
  Nat.lt_size_self i

/-- For `n ≥ 1`, `|n - 1|_bin = ⌈log₂ n⌉` (`main.tex:440`). -/
theorem numBits_pred_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    numBits (n - 1) = Nat.clog 2 n := by
  by_cases h1 : n = 1
  · subst h1
    simp [numBits]
  · have h2 : 2 ≤ n := by omega
    rw [numBits_eq_log_two_add_one (by omega)]
    have hlog := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - 1)
    have hle := Nat.pow_log_le_self (b := 2) (x := n - 1) (by omega)
    have hc1 : Nat.clog 2 n ≤ Nat.log 2 (n - 1) + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      omega
    have hc2 : Nat.log 2 (n - 1) + 1 ≤ Nat.clog 2 n := by
      by_contra hlt
      push Not at hlt
      have hle' : Nat.clog 2 n ≤ Nat.log 2 (n - 1) := by omega
      have hpow : 2 ^ Nat.clog 2 n ≤ 2 ^ Nat.log 2 (n - 1) :=
        Nat.pow_le_pow_right (by decide) hle'
      have hnc : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      omega
    omega

/-- Monotonicity of `numBits`. -/
theorem numBits_mono {a b : ℕ} (h : a ≤ b) : numBits a ≤ numBits b :=
  Nat.size_le_size h

/-- For `i < n`, `numBits i ≤ ⌈log₂ n⌉`. -/
theorem numBits_le_clog {i n : ℕ} (hi : i < n) : numBits i ≤ Nat.clog 2 n := by
  calc
    numBits i ≤ numBits (n - 1) := numBits_mono (by omega)
    _ = Nat.clog 2 n := numBits_pred_eq_clog (by omega)

/-- `w`-qubit LSB-first binary encoding of `k : ℕ`. -/
@[expose] def natToBits (w k : ℕ) : Fin w → Bool :=
  fun b ↦ k.testBit b.val

/-- Evaluation of `natToBits w k` at bit index `b`. -/
theorem natToBits_testBit (w k : ℕ) (b : Fin w) : natToBits w k b = k.testBit b.val := by
  rfl

/-- `natToBits w 0` is the all-`false` bitstring. -/
@[simp]
theorem natToBits_zero (w : ℕ) : natToBits w 0 = fun _ ↦ false := by
  funext b
  simp [natToBits]

/-- `natToBits w k` agrees with `(Cslib.BitString.equivFin w).symm ⟨k, hk⟩` whenever `k < 2 ^ w`. -/
theorem natToBits_eq_equivFin_symm {w k : ℕ} (hk : k < 2 ^ w) :
    natToBits w k = (Cslib.BitString.equivFin w).symm ⟨k, hk⟩ := by
  funext b
  rw [Cslib.BitString.equivFin_symm_apply]
  rfl

/-- `natToBits (Nat.clog 2 n) k.val` agrees with `Cslib.BitString.indexBits k`. -/
theorem natToBits_eq_indexBits {n : ℕ} (k : Fin n) :
    natToBits (Nat.clog 2 n) k.val = Cslib.BitString.indexBits k := by
  have hk : k.val < 2 ^ Nat.clog 2 n :=
    lt_of_lt_of_le k.isLt (Nat.le_pow_clog (by decide) n)
  rw [natToBits_eq_equivFin_symm hk]
  rfl

/-- `natToBits w` is injective on `{0, …, 2^w - 1}`. -/
theorem natToBits_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : natToBits w a = natToBits w b) : a = b := by
  rw [natToBits_eq_equivFin_symm ha, natToBits_eq_equivFin_symm hb] at h
  exact congrArg Fin.val ((Cslib.BitString.equivFin w).symm.injective h)

/-- Bits at positions `≥ w` vanish when `k < 2 ^ w`. -/
theorem testBit_eq_false_of_lt_pow {k w b : ℕ} (hk : k < 2 ^ w) (hb : w ≤ b) :
    k.testBit b = false := by
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hb)

/-- For `k ≥ 1`, bit `Nat.log 2 k` of `k` is `true`. -/
theorem testBit_log_two_self {k : ℕ} (hk : 1 ≤ k) :
    k.testBit (Nat.log 2 k) = true := by
  have hle : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self (b := 2) (by omega)
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (b := 2) (by decide) k
  have hdiv_ge : 1 ≤ k / 2 ^ Nat.log 2 k :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hle)
  have hdiv_lt : k / 2 ^ Nat.log 2 k < 2 := by
    refine Nat.div_lt_of_lt_mul ?_
    simpa [pow_succ, mul_comm] using hlt
  have hdiv : k / 2 ^ Nat.log 2 k = 1 := by omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rfl

/-- The Hamming weight `Δ(k)` of `k : ℕ`, defined via `Cslib.BitString.weight`. -/
def hammingWeight (k : ℕ) : ℕ :=
  Cslib.BitString.weight (natToBits (numBits k) k)

/-- `hammingWeight 0 = 0`. -/
@[simp]
theorem hammingWeight_zero : hammingWeight 0 = 0 := by
  rw [hammingWeight, Cslib.BitString.weight_eq_sum_toNat]
  simp [numBits]

/-- `hammingWeight 1 = 1`. -/
@[simp]
theorem hammingWeight_one : hammingWeight 1 = 1 := by
  rw [hammingWeight, Cslib.BitString.weight_eq_sum_toNat]
  change ∑ i : Fin 1, (Nat.testBit 1 i.val).toNat = 1
  simp

/-- For any `w` with `k < 2 ^ w`, `hammingWeight k` equals
`Cslib.BitString.weight (natToBits w k)`. -/
theorem hammingWeight_eq_weight_natToBits {w k : ℕ} (hk : k < 2 ^ w) :
    hammingWeight k = Cslib.BitString.weight (natToBits w k) := by
  have hle : numBits k ≤ w := by
    rw [numBits, Nat.size_le]
    exact hk
  rw [hammingWeight, Cslib.BitString.weight_eq_sum_toNat, Cslib.BitString.weight_eq_sum_toNat]
  simp only [natToBits]
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ (k.testBit b).toNat) (numBits k)]
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ (k.testBit b).toNat) w]
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro b _ hb
  have hge : numBits k ≤ b := by
    simp only [Finset.mem_range, not_lt] at hb
    exact hb
  rw [testBit_eq_false_of_lt_pow (lt_two_pow_numBits k) hge]
  rfl

/-- `Δ(k) ≤ |k|_bin` (`main.tex:648`). -/
theorem hammingWeight_le_numBits (k : ℕ) : hammingWeight k ≤ numBits k := by
  simpa [hammingWeight] using Cslib.BitString.weight_le_length (natToBits (numBits k) k)

/-- For `k ≥ 1`, `hammingWeight k ≥ 1`. -/
theorem hammingWeight_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ hammingWeight k := by
  have htop : k.testBit (Nat.log 2 k) = true := testBit_log_two_self hk
  have hlt : Nat.log 2 k < numBits k := by
    rw [numBits_eq_log_two_add_one hk]
    omega
  rw [hammingWeight, Cslib.BitString.weight_eq_sum_toNat]
  let idx : Fin (numBits k) := ⟨Nat.log 2 k, hlt⟩
  have hterm : 1 ≤ (natToBits (numBits k) k idx).toNat := by
    simp [idx, natToBits, htop]
  exact le_trans hterm
    (Finset.single_le_sum (f := fun i : Fin (numBits k) ↦ (natToBits (numBits k) k i).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx))

/-- Strictly increasing list `s_0 < … < s_{Δ(m) - 1}` of set bit positions of `m : ℕ`. -/
def setBitPositions (m : ℕ) : List ℕ :=
  (List.range (numBits m)).filter (fun b ↦ m.testBit b)

/-- Membership in `setBitPositions m` is equivalent to `m.testBit b = true`. -/
theorem mem_setBitPositions {m b : ℕ} :
    b ∈ setBitPositions m ↔ m.testBit b = true := by
  simp only [setBitPositions, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro htb
  by_contra hlt
  have hge : numBits m ≤ b := by omega
  rw [testBit_eq_false_of_lt_pow (lt_two_pow_numBits m) hge] at htb
  exact Bool.false_ne_true htb

/-- `setBitPositions m` is strictly increasing. -/
theorem setBitPositions_pairwise_lt (m : ℕ) :
    (setBitPositions m).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The length of `setBitPositions m` equals `hammingWeight m`. -/
theorem length_setBitPositions (m : ℕ) :
    (setBitPositions m).length = hammingWeight m := by
  rw [hammingWeight, Cslib.BitString.weight_eq_sum_toNat]
  simp only [natToBits]
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ (m.testBit b).toNat) (numBits m), setBitPositions]
  induction numBits m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    cases h : m.testBit k <;> simp [h]

/-- Helper: summing `2^b` over the filtered range `[0, w)` recovers `m` when `m < 2^w`. -/
private theorem sum_two_pow_filter_range (w m : ℕ) (hm : m < 2 ^ w) :
    (((List.range w).filter (fun b ↦ m.testBit b)).map (fun b ↦ 2 ^ b)).sum = m := by
  induction w generalizing m with
  | zero =>
    simp at hm
    simp [hm]
  | succ w ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
    have hlo : m % 2 ^ w < 2 ^ w := Nat.mod_lt m (Nat.two_pow_pos w)
    have hfilt :
        (List.range w).filter (fun b ↦ m.testBit b) =
          (List.range w).filter (fun b ↦ (m % 2 ^ w).testBit b) := by
      refine List.filter_congr ?_
      intro b hb
      rw [List.mem_range] at hb
      rw [Nat.testBit_mod_two_pow]
      simp [hb]
    rw [hfilt, ih (m % 2 ^ w) hlo]
    have hdiv : m / 2 ^ w < 2 := by
      refine Nat.div_lt_of_lt_mul ?_
      simpa [pow_succ, mul_comm] using hm
    have h01 : m / 2 ^ w = 0 ∨ m / 2 ^ w = 1 := by
      have hge0 : 0 ≤ m / 2 ^ w := Nat.zero_le _
      omega
    have htb : m.testBit w = decide (m / 2 ^ w = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    have hmoddiv := Nat.mod_add_div m (2 ^ w)
    rcases h01 with h0 | h1
    · have htb0 : m.testBit w = false := by simp [htb, h0]
      simp only [List.filter_cons, List.filter_nil, htb0, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.sum_nil, add_zero]
      rw [h0, mul_zero, add_zero] at hmoddiv
      exact hmoddiv
    · have htb1 : m.testBit w = true := by simp [htb, h1]
      simp only [List.filter_cons, List.filter_nil, htb1, ↓reduceIte, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1, mul_one] at hmoddiv
      exact hmoddiv

/-- The powers of two at `setBitPositions m` sum back to `m`. -/
theorem sum_two_pow_setBitPositions (m : ℕ) :
    ((setBitPositions m).map (fun b ↦ 2 ^ b)).sum = m :=
  sum_two_pow_filter_range (numBits m) m (lt_two_pow_numBits m)

/-- For a power of two `2 ^ r`, `setBitPositions (2 ^ r) = [r]`. -/
theorem setBitPositions_two_pow (r : ℕ) : setBitPositions (2 ^ r) = [r] := by
  have hlog : Nat.log 2 (2 ^ r) = r := Nat.log_pow (by decide) r
  have hnb : numBits (2 ^ r) = r + 1 := by
    rw [numBits_eq_log_two_add_one Nat.one_le_two_pow, hlog]
  rw [setBitPositions, hnb, List.range_succ, List.filter_append]
  have hpre : (List.range r).filter (fun b ↦ (2 ^ r).testBit b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    rw [List.mem_range] at hb
    rw [Nat.testBit_two_pow]
    simp [Nat.ne_of_gt hb]
  rw [hpre]
  simp [Nat.testBit_two_pow]

/-- `hammingWeight (2 ^ r) = 1`. -/
@[simp]
theorem hammingWeight_two_pow (r : ℕ) : hammingWeight (2 ^ r) = 1 := by
  rw [← length_setBitPositions, setBitPositions_two_pow]
  rfl

/-- Every element of a non-decreasing list is at most its last element. -/
private theorem le_getLast_of_pairwise_le :
    ∀ (l : List ℕ) (_ : l.Pairwise (· ≤ ·)) {x : ℕ} (_ : x ∈ l) (hne : l ≠ []),
      x ≤ l.getLast hne
  | [], _, _, hx, _ => nomatch hx
  | [a], _, x, hx, _ => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_refl x
  | a :: b :: rest, h, x, hx, _ => by
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    simp only [List.getLast_cons (List.cons_ne_nil b rest)]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hhead _ (List.getLast_mem (List.cons_ne_nil b rest))
    · exact le_getLast_of_pairwise_le (b :: rest) htail hx' (List.cons_ne_nil b rest)

/-- For `m ≥ 1`, the last element of `setBitPositions m` is `Nat.log 2 m`. -/
theorem getLast_setBitPositions {m : ℕ} (hm : 1 ≤ m) (hne : setBitPositions m ≠ []) :
    (setBitPositions m).getLast hne = Nat.log 2 m := by
  have hmem : Nat.log 2 m ∈ setBitPositions m := by
    rw [mem_setBitPositions]
    exact testBit_log_two_self hm
  have hlast_mem : (setBitPositions m).getLast hne ∈ setBitPositions m :=
    List.getLast_mem hne
  have hle1 : (setBitPositions m).getLast hne ≤ Nat.log 2 m := by
    have hlt : (setBitPositions m).getLast hne < numBits m := by
      have := hlast_mem
      simp only [setBitPositions, List.mem_filter, List.mem_range] at this
      exact this.1
    rw [numBits_eq_log_two_add_one hm] at hlt
    omega
  have hle2 : Nat.log 2 m ≤ (setBitPositions m).getLast hne :=
    le_getLast_of_pairwise_le _ ((setBitPositions_pairwise_lt m).imp le_of_lt) hmem hne
  omega

/-- Every element of `setBitPositions m` is strictly less than `numBits m`. -/
theorem lt_numBits_of_mem_setBitPositions {m b : ℕ} (hb : b ∈ setBitPositions m) :
    b < numBits m := by
  simp only [setBitPositions, List.mem_filter, List.mem_range] at hb
  exact hb.1

/-- `m` is a power of two iff `setBitPositions m` has length `1` (equivalently
`hammingWeight m = 1`). -/
theorem hammingWeight_eq_one_iff_exists_two_pow {m : ℕ} :
    hammingWeight m = 1 ↔ ∃ r : ℕ, m = 2 ^ r := by
  constructor
  · intro h
    have hlen : (setBitPositions m).length = 1 := by rw [length_setBitPositions, h]
    match hlist : setBitPositions m with
    | [] => simp [hlist] at hlen
    | [r] =>
      refine ⟨r, ?_⟩
      have hsum := sum_two_pow_setBitPositions m
      rw [hlist] at hsum
      simpa using hsum.symm
    | _ :: _ :: _ => simp [hlist] at hlen
  · rintro ⟨r, rfl⟩
    exact hammingWeight_two_pow r

end Papers.arxiv_2504_17965
