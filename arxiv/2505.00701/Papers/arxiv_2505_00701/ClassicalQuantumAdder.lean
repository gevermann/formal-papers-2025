module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.CarryPrefixTree
public import Papers.arxiv_2505_00701.DraperAdders
public import Papers.arxiv_2505_00701.LinearApproxQFT

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Carry Arithmetic and Log-Depth Sublinear-Ancilla Classical-Quantum Adder

This module proves the block bit-slicing and bitwise-complement carry-invariance arithmetic
underlying Takahashi–Kunihiro blocked quantum adders, constructs the parallel bitwise-NOT layer
`notSliceLayer`, and builds the explicit `ArityBounded 2` log-depth, sublinear-ancilla
classical-quantum adder `classicalQuantumAdderCircuit n L r` used in Theorem 4 (`cor:rand-qft`)
of `arXiv:2505.00701`.

## Main definitions

* `Papers.arxiv_2505_00701.blockGPFunc`: block generate/propagate pairs for `n`-bit addition
  with block size `L`.
* `Papers.arxiv_2505_00701.notSliceLayer`: depth-`≤ 1` parallel bitwise-NOT layer on a
  contiguous slice of wires.
* `Papers.arxiv_2505_00701.blockedAdderAncillas`: ancilla count `0` if `n ≤ L` else
  `prefixCarryWires (Nat.clog 2 (numBlocks n L)) ≤ 12 * numBlocks n L`.
* `Papers.arxiv_2505_00701.classicalQuantumAdderCircuit`: explicit `ArityBounded 2` circuit on
  `n + blockedAdderAncillas n L` qubits implementing `|b, 0⟩ ↦ |(b + r) mod 2^n, 0⟩`.

## Main results

* `Papers.arxiv_2505_00701.carrySeq_blockGPFunc_bitwiseNot`: bitwise-complement carry
  invariance for clean ancilla uncomputation.
* `Papers.arxiv_2505_00701.eval_classicalQuantumAdderCircuit_ket`,
  `Papers.arxiv_2505_00701.depth_classicalQuantumAdderCircuit_le`,
  `Papers.arxiv_2505_00701.gateCount_classicalQuantumAdderCircuit_le`: exactness and
  `O(L + log(n / L))` depth, `O(n L)` gates, `O(n / L)` ancillas.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum

/-! ### Block Bit-Slicing and Bitwise-Complement Carry Uncomputation Arithmetic -/

section BlockArithmetic

/-- Bitwise complement flips `bitsToNatLittle b` to `2^n - 1 - bitsToNatLittle b`. -/
theorem bitsToNatLittle_not {n : ℕ} (b : Fin n → Bool) :
    bitsToNatLittle (fun i => !(b i)) = 2 ^ n - 1 - bitsToNatLittle b := by
  induction n with
  | zero => simp [bitsToNatLittle_eq_sum]
  | succ n ih =>
    rw [bitsToNatLittle_succ, bitsToNatLittle_succ, ih (fun i => b i.succ), pow_succ']
    have hlt : bitsToNatLittle (fun i : Fin n => b i.succ) < 2 ^ n := bitsToNatLittle_lt _
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    cases b 0 <;> simp <;> omega

/-- Splitting `bitsToNatLittle b` at offset `o ≤ n` into low `o` bits and high `n - o` bits. -/
private theorem bitsToNatLittle_split {n o : ℕ} (ho : o ≤ n) (b : Fin n → Bool) :
    bitsToNatLittle b =
      bitsToNatLittle (fun i : Fin o => b ⟨i.val, by omega⟩) +
        2 ^ o * bitsToNatLittle (fun j : Fin (n - o) => b ⟨o + j.val, by omega⟩) := by
  let b' : Fin (o + (n - o)) → Bool := fun i => b ⟨i.val, by omega⟩
  have heq : bitsToNatLittle b = bitsToNatLittle b' := by
    rw [bitsToNatLittle_eq_sum, bitsToNatLittle_eq_sum]
    refine Fintype.sum_equiv (finCongr (by omega : n = o + (n - o))) _ _ fun i => ?_
    simp [b']
  rw [heq, bitsToNatLittle_add]
  congr 1

/-- Low `k` bits of `b` decode to `bitsToNatLittle b % 2^k`. -/
theorem bitsToNatLittle_prefix {n k : ℕ} (hk : k ≤ n) (b : Fin n → Bool) :
    bitsToNatLittle (fun i : Fin k => b ⟨i.val, by omega⟩) = bitsToNatLittle b % 2 ^ k := by
  have hsp := bitsToNatLittle_split hk b
  have hlt : bitsToNatLittle (fun i : Fin k => b ⟨i.val, by omega⟩) < 2 ^ k := bitsToNatLittle_lt _
  rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- High `n - o` bits of `b` decode to `bitsToNatLittle b / 2^o`. -/
theorem bitsToNatLittle_suffix {n o : ℕ} (ho : o ≤ n) (b : Fin n → Bool) :
    bitsToNatLittle (fun j : Fin (n - o) => b ⟨o + j.val, by omega⟩) =
      bitsToNatLittle b / 2 ^ o := by
  have hsp := bitsToNatLittle_split ho b
  have hlt : bitsToNatLittle (fun i : Fin o => b ⟨i.val, by omega⟩) < 2 ^ o := bitsToNatLittle_lt _
  have hpos : 0 < 2 ^ o := by positivity
  rw [hsp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

/-- Slice `[o, o + s)` of `b` decodes to `(bitsToNatLittle b / 2^o) % 2^s`. -/
theorem bitsToNatLittle_slice {n o s : ℕ} (h : o + s ≤ n) (b : Fin n → Bool) :
    bitsToNatLittle (fun i : Fin s => b ⟨o + i.val, by omega⟩) =
      (bitsToNatLittle b / 2 ^ o) % 2 ^ s := by
  rw [← bitsToNatLittle_suffix (by omega : o ≤ n) b]
  have hpre := bitsToNatLittle_prefix (n := n - o) (k := s) (by omega)
    (fun j : Fin (n - o) => b ⟨o + j.val, by omega⟩)
  simpa using hpre

/-- Block `(g_j, p_j)` sequence for adding natural numbers `a_nat` and `b_nat` in blocks of
size `L` across `n` bits (padded with `(false, false)` for `j ≥ numBlocks n L`). -/
def blockGPFunc (n L a_nat b_nat : ℕ) (j : ℕ) : Bool × Bool :=
  if j < numBlocks n L then
    let o := blockOffset n L j
    let s := blockSize n L j
    let aj := (a_nat / 2 ^ o) % 2 ^ s
    let bj := (b_nat / 2 ^ o) % 2 ^ s
    (decide (2 ^ s ≤ aj + bj), decide (aj + bj = 2 ^ s - 1))
  else (false, false)

/-- Value of `blockGPFunc` on a valid block `j < numBlocks n L`. -/
theorem blockGPFunc_of_lt {n L a_nat b_nat j : ℕ} (hj : j < numBlocks n L) :
    blockGPFunc n L a_nat b_nat j =
      (decide (2 ^ blockSize n L j ≤
          (a_nat / 2 ^ blockOffset n L j) % 2 ^ blockSize n L j +
            (b_nat / 2 ^ blockOffset n L j) % 2 ^ blockSize n L j),
        decide ((a_nat / 2 ^ blockOffset n L j) % 2 ^ blockSize n L j +
            (b_nat / 2 ^ blockOffset n L j) % 2 ^ blockSize n L j =
          2 ^ blockSize n L j - 1)) := by
  unfold blockGPFunc; rw [ite_eq_left hj]

/-- Value of `blockGPFunc` beyond the last block (`numBlocks n L ≤ j`). -/
theorem blockGPFunc_of_ge {n L a_nat b_nat j : ℕ} (hj : numBlocks n L ≤ j) :
    blockGPFunc n L a_nat b_nat j = (false, false) := by
  unfold blockGPFunc; rw [ite_eq_right (by omega)]

theorem blockGPFunc_mutex (n L a_nat b_nat j : ℕ) :
    !((blockGPFunc n L a_nat b_nat j).1 && (blockGPFunc n L a_nat b_nat j).2) = true := by
  unfold blockGPFunc
  split_ifs with h
  · dsimp only
    have h1 : 1 ≤ 2 ^ blockSize n L j := Nat.one_le_pow _ 2 (by norm_num)
    by_cases hge : 2 ^ blockSize n L j ≤
        a_nat / 2 ^ blockOffset n L j % 2 ^ blockSize n L j +
        b_nat / 2 ^ blockOffset n L j % 2 ^ blockSize n L j
    · have hne : a_nat / 2 ^ blockOffset n L j % 2 ^ blockSize n L j +
          b_nat / 2 ^ blockOffset n L j % 2 ^ blockSize n L j ≠ 2 ^ blockSize n L j - 1 := by
        omega
      simp only [decide_eq_true hge, decide_eq_false hne]; rfl
    · simp only [decide_eq_false hge]; rfl
  · rfl

/-- Helper: `x % 2^(o + s) = x % 2^o + 2^o * ((x / 2^o) % 2^s)`. -/
private theorem mod_two_pow_add (x o s : ℕ) :
    x % 2 ^ (o + s) = x % 2 ^ o + 2 ^ o * ((x / 2 ^ o) % 2 ^ s) := by
  have h1 : x = x % 2 ^ o + 2 ^ o * (x / 2 ^ o) := (Nat.mod_add_div x (2 ^ o)).symm
  have h2 : x / 2 ^ o = (x / 2 ^ o) % 2 ^ s + 2 ^ s * ((x / 2 ^ o) / 2 ^ s) :=
    (Nat.mod_add_div (x / 2 ^ o) (2 ^ s)).symm
  have hlt : x % 2 ^ o + 2 ^ o * ((x / 2 ^ o) % 2 ^ s) < 2 ^ (o + s) := by
    have hlo : x % 2 ^ o < 2 ^ o := Nat.mod_lt x (by positivity)
    have hhi : (x / 2 ^ o) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
    rw [pow_add]
    have hmul : 2 ^ o * ((x / 2 ^ o) % 2 ^ s + 1) ≤ 2 ^ o * 2 ^ s :=
      Nat.mul_le_mul_left _ (by omega)
    linarith
  have h3 : x = (x % 2 ^ o + 2 ^ o * ((x / 2 ^ o) % 2 ^ s)) +
      2 ^ (o + s) * ((x / 2 ^ o) / 2 ^ s) := by
    conv_lhs => rw [h1, h2]
    rw [pow_add]; ring
  conv_lhs => rw [h3]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `carrySeq (blockGPFunc n L a b) j` equals the exact carry out of the low `blockOffset n L j`
bits for every `j ≤ numBlocks n L`. -/
theorem carrySeq_blockGPFunc (n L a_nat b_nat : ℕ) :
    ∀ j ≤ numBlocks n L,
      carrySeq (blockGPFunc n L a_nat b_nat) j =
        decide (2 ^ blockOffset n L j ≤
          a_nat % 2 ^ blockOffset n L j + b_nat % 2 ^ blockOffset n L j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [carrySeq_zero, blockOffset_eq_min, Nat.mod_one]
  | succ j ih =>
    intro hj
    have hjlt : j < numBlocks n L := by omega
    rw [carrySeq_succ, ih (by omega)]
    unfold blockGPFunc
    rw [ite_eq_left hjlt]
    dsimp only
    set o := blockOffset n L j
    set s := blockSize n L j
    have hoff : blockOffset n L (j + 1) = o + s := (blockOffset_add_blockSize n L j).symm
    rw [hoff, mod_two_pow_add a_nat o s, mod_two_pow_add b_nat o s]
    set al := a_nat % 2 ^ o
    set bl := b_nat % 2 ^ o
    set ah := (a_nat / 2 ^ o) % 2 ^ s
    set bh := (b_nat / 2 ^ o) % 2 ^ s
    have hal : al < 2 ^ o := Nat.mod_lt a_nat (by positivity)
    have hbl : bl < 2 ^ o := Nat.mod_lt b_nat (by positivity)
    have hpow_o : 1 ≤ 2 ^ o := Nat.one_le_pow o 2 (by norm_num)
    have hpow_s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
    have hpow_os : 2 ^ (o + s) = 2 ^ o * 2 ^ s := pow_add 2 o s
    rw [hpow_os]
    by_cases hc : 2 ^ o ≤ al + bl
    · have hsum_lo : al + bl < 2 * 2 ^ o := by omega
      by_cases hge : 2 ^ s ≤ ah + bh
      · have htot : 2 ^ o * 2 ^ s ≤ al + 2 ^ o * ah + (bl + 2 ^ o * bh) := by
          have : 2 ^ o * 2 ^ s ≤ 2 ^ o * (ah + bh) := Nat.mul_le_mul_left _ hge
          linarith
        simp [hc, hge, htot]
      · by_cases heq : ah + bh = 2 ^ s - 1
        · have htot : 2 ^ o * 2 ^ s ≤ al + 2 ^ o * ah + (bl + 2 ^ o * bh) := by
            have : 2 ^ o * (ah + bh) + 2 ^ o = 2 ^ o * 2 ^ s := by
              rw [heq]; have : 2 ^ s - 1 + 1 = 2 ^ s := by omega
              nlinarith
            linarith
          simp [hc, heq, htot]
        · have hlt : ah + bh + 1 < 2 ^ s := by omega
          have htot : ¬2 ^ o * 2 ^ s ≤ al + 2 ^ o * ah + (bl + 2 ^ o * bh) := by
            have h1 : 2 ^ o * (ah + bh) + 2 * 2 ^ o ≤ 2 ^ o * 2 ^ s := by
              have : ah + bh + 2 ≤ 2 ^ s := by omega
              have hle := Nat.mul_le_mul_left (2 ^ o) this
              linarith
            linarith
          simp [hc, hge, heq, htot]
    · by_cases hge : 2 ^ s ≤ ah + bh
      · have htot : 2 ^ o * 2 ^ s ≤ al + 2 ^ o * ah + (bl + 2 ^ o * bh) := by
          have : 2 ^ o * 2 ^ s ≤ 2 ^ o * (ah + bh) := Nat.mul_le_mul_left _ hge
          linarith
        simp [hc, hge, htot]
      · have htot : ¬2 ^ o * 2 ^ s ≤ al + 2 ^ o * ah + (bl + 2 ^ o * bh) := by
          have h1 : 2 ^ o * (ah + bh) + 2 ^ o ≤ 2 ^ o * 2 ^ s := by
            have : ah + bh + 1 ≤ 2 ^ s := by omega
            have hle := Nat.mul_le_mul_left (2 ^ o) this
            linarith
          linarith
        simp [hc, hge, htot]

/-- Beyond `numBlocks n L`, `carrySeq (blockGPFunc n L a b)` is identically `false`. -/
theorem carrySeq_blockGPFunc_gt (n L a_nat b_nat : ℕ) {j : ℕ} (hj : numBlocks n L < j) :
    carrySeq (blockGPFunc n L a_nat b_nat) j = false := by
  cases j with
  | zero => omega
  | succ k =>
    have hk : ¬k < numBlocks n L := by omega
    simp [carrySeq_succ, blockGPFunc, hk]

/-- **Bitwise-complement carry invariance**:
for `b' = (a + b) % 2^n` and `bbar = 2^n - 1 - b'`, adding `a` to `bbar` produces the exact
same carry out of every prefix of length `o ≤ n` as adding `a` to `b`. -/
theorem carry_bitwiseNot_add_eq {n o a b : ℕ} (ho : o ≤ n) :
    let b' := (a + b) % 2 ^ n
    let bbar := 2 ^ n - 1 - b'
    decide (2 ^ o ≤ a % 2 ^ o + bbar % 2 ^ o) = decide (2 ^ o ≤ a % 2 ^ o + b % 2 ^ o) := by
  dsimp only
  set N := 2 ^ n
  set M := 2 ^ o
  have hMpos : 0 < M := by positivity
  have hNpos : 0 < N := by positivity
  have hdvd : M ∣ N := Nat.pow_dvd_pow 2 ho
  set b' := (a + b) % N
  have hb'_lt : b' < N := Nat.mod_lt _ hNpos
  set bbar := N - 1 - b'
  have hb'_mod : b' % M = (a % M + b % M) % M := by
    rw [show b' % M = (a + b) % M from Nat.mod_mod_of_dvd (a + b) hdvd, Nat.add_mod]
  have hbbar_mod : bbar % M = M - 1 - b' % M := by
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq; omega
      · exact hp
    have hb'div : b' = M * (b' / M) + b' % M := (Nat.div_add_mod b' M).symm
    have hbm_lt : b' % M < M := Nat.mod_lt _ hMpos
    have hq_gt : b' / M < q := by
      have : M * (b' / M) < M * q := by rw [← hq]; omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le M)
    have hdecomp : bbar = (M - 1 - b' % M) + M * (q - 1 - b' / M) := by
      have h1 : M * (q - 1 - b' / M) + M * (b' / M) + M = N := by
        rw [hq]; have : (q - 1 - b' / M) + (b' / M) + 1 = q := by omega
        nlinarith
      omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have haM : a % M < M := Nat.mod_lt a hMpos
  have hbM : b % M < M := Nat.mod_lt b hMpos
  rw [hbbar_mod, hb'_mod]
  by_cases hge : M ≤ a % M + b % M
  · have hmod : (a % M + b % M) % M = a % M + b % M - M := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hge2 : M ≤ a % M + (M - 1 - (a % M + b % M - M)) := by omega
    rw [decide_eq_true hge2, decide_eq_true hge]
  · have hmod : (a % M + b % M) % M = a % M + b % M := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hlt2 : ¬M ≤ a % M + (M - 1 - (a % M + b % M)) := by omega
    rw [decide_eq_false hlt2, decide_eq_false hge]

/-- Consequently, `carrySeq (blockGPFunc n L a bbar) j = carrySeq (blockGPFunc n L a b) j` for
every index `j : ℕ`. -/
theorem carrySeq_blockGPFunc_bitwiseNot (n L a b j : ℕ) :
    carrySeq (blockGPFunc n L a (2 ^ n - 1 - (a + b) % 2 ^ n)) j =
      carrySeq (blockGPFunc n L a b) j := by
  by_cases hj : j ≤ numBlocks n L
  · rw [carrySeq_blockGPFunc n L _ _ j hj, carrySeq_blockGPFunc n L _ _ j hj]
    exact carry_bitwiseNot_add_eq (blockOffset_le n L j)
  · rw [carrySeq_blockGPFunc_gt n L _ _ (by omega), carrySeq_blockGPFunc_gt n L _ _ (by omega)]

/-- Block addition formula: adding block `j` of `a`, block `j` of `b`, and the carry-in at offset
`o` modulo `2^s` equals block `j` of `(a + b) % 2^n`. -/
theorem block_add_with_carry_eq {n o s : ℕ} (h : o + s ≤ n) (a b : ℕ) :
    ((b / 2 ^ o) % 2 ^ s + (a / 2 ^ o) % 2 ^ s +
        if decide (2 ^ o ≤ a % 2 ^ o + b % 2 ^ o) then 1 else 0) % 2 ^ s =
      (((a + b) % 2 ^ n) / 2 ^ o) % 2 ^ s := by
  have hpos_o : 0 < 2 ^ o := by positivity
  have hpos_s : 0 < 2 ^ s := by positivity
  have hdiv_sum : (a + b) / 2 ^ o =
      a / 2 ^ o + b / 2 ^ o + if decide (2 ^ o ≤ a % 2 ^ o + b % 2 ^ o) then 1 else 0 := by
    have ha := (Nat.div_add_mod a (2 ^ o)).symm
    have hb := (Nat.div_add_mod b (2 ^ o)).symm
    have hal : a % 2 ^ o < 2 ^ o := Nat.mod_lt a hpos_o
    have hbl : b % 2 ^ o < 2 ^ o := Nat.mod_lt b hpos_o
    have hsum : a + b = (a % 2 ^ o + b % 2 ^ o) + 2 ^ o * (a / 2 ^ o + b / 2 ^ o) := by linarith
    rw [hsum, Nat.add_mul_div_left _ _ hpos_o]
    by_cases hc : 2 ^ o ≤ a % 2 ^ o + b % 2 ^ o
    · have hq : (a % 2 ^ o + b % 2 ^ o) / 2 ^ o = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hc, hq]; omega
    · have hq : (a % 2 ^ o + b % 2 ^ o) / 2 ^ o = 0 := Nat.div_eq_of_lt (by omega)
      simp [hc, hq]
  have hmod_n : (((a + b) % 2 ^ n) / 2 ^ o) % 2 ^ s = ((a + b) / 2 ^ o) % 2 ^ s := by
    have hdvd : 2 ^ (o + s) ∣ 2 ^ n := Nat.pow_dvd_pow 2 h
    have hmod_os : ((a + b) % 2 ^ n) % 2 ^ (o + s) = (a + b) % 2 ^ (o + s) :=
      Nat.mod_mod_of_dvd (a + b) hdvd
    have h1 := mod_two_pow_add ((a + b) % 2 ^ n) o s
    have h2 := mod_two_pow_add (a + b) o s
    have hlo : ((a + b) % 2 ^ n) % 2 ^ o = (a + b) % 2 ^ o :=
      Nat.mod_mod_of_dvd (a + b) (Nat.pow_dvd_pow 2 (by omega))
    rw [hmod_os, hlo] at h1
    have hmul : 2 ^ o * (((a + b) % 2 ^ n) / 2 ^ o % 2 ^ s) =
        2 ^ o * ((a + b) / 2 ^ o % 2 ^ s) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos_o hmul
  rw [hmod_n, hdiv_sum]
  conv_rhs => rw [Nat.add_mod, Nat.add_mod (a / 2 ^ o) (b / 2 ^ o)]
  conv_lhs => rw [Nat.add_mod, Nat.add_mod ((b / 2 ^ o) % 2 ^ s)]
  simp [add_comm]

/-- Helper: every block `j < numBlocks n L` (with `1 ≤ L`) has `1 ≤ blockSize n L j ≤ L`. -/
theorem blockSize_pos_and_le {n L j : ℕ} (hL : 1 ≤ L) (hj : j < numBlocks n L) :
    1 ≤ blockSize n L j ∧ blockSize n L j ≤ L := by
  rw [numBlocks_eq_div] at hj
  rw [blockSize_eq_sub]
  have hjm : j * L < n := by
    have h1 : j + 1 ≤ (n + L - 1) / L := hj
    have h2 := Nat.mul_le_mul_right L h1
    have h3 : (n + L - 1) / L * L ≤ n + L - 1 := Nat.div_mul_le_self _ _
    have h4 : (j + 1) * L = j * L + L := by ring
    omega
  rw [show (j + 1) * L = j * L + L by ring]
  constructor <;> omega

/-- Sum of `blockSize n L j` over `j : Fin (numBlocks n L)` equals `n` when `1 ≤ L`. -/
theorem sum_blockSize_eq {n L : ℕ} (hL : 1 ≤ L) :
    ((List.finRange (numBlocks n L)).map fun j => blockSize n L j.val).sum = n := by
  have hgen : ∀ k : ℕ, ((List.finRange k).map fun j => blockSize n L j.val).sum =
      blockOffset n L k := by
    intro k
    induction k with
    | zero => simp [blockOffset_eq_min]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_map]
      have h1 : ((List.finRange k).map
          ((fun j : Fin (k + 1) => blockSize n L j.val) ∘ Fin.castSucc)).sum =
          ((List.finRange k).map fun j : Fin k => blockSize n L j.val).sum := rfl
      rw [h1, ih, Fin.val_last, blockOffset_add_blockSize]
  rw [hgen, blockOffset_numBlocks hL]

/-- `numBlocks n L ≤ n` whenever `1 ≤ L`. -/
theorem numBlocks_le_n {n L : ℕ} (hL : 1 ≤ L) : numBlocks n L ≤ n := by
  have hsum := sum_blockSize_eq (n := n) hL
  have hle : ((List.finRange (numBlocks n L)).map fun _ => 1).sum ≤
      ((List.finRange (numBlocks n L)).map fun j => blockSize n L j.val).sum := by
    refine List.sum_le_sum fun j _ => (blockSize_pos_and_le hL j.isLt).1
  rw [sum_map_const_finRange, mul_one, hsum] at hle
  exact hle

/-- Sum of `(blockSize n L j + 1)^2` over all blocks is at most `4 * L * n` (for `1 ≤ L`). -/
theorem sum_blockSize_add_one_sq_le {n L : ℕ} (hL : 1 ≤ L) :
    ((List.finRange (numBlocks n L)).map fun j =>
      (blockSize n L j.val + 1) * (blockSize n L j.val + 1)).sum ≤ 4 * L * n := by
  have hle : ((List.finRange (numBlocks n L)).map fun j =>
        (blockSize n L j.val + 1) * (blockSize n L j.val + 1)).sum ≤
      ((List.finRange (numBlocks n L)).map fun j => 4 * L * blockSize n L j.val).sum := by
    refine List.sum_le_sum fun j _ => ?_
    obtain ⟨h1, h2⟩ := blockSize_pos_and_le hL j.isLt
    nlinarith
  rw [List.sum_map_mul_left, sum_blockSize_eq hL] at hle
  exact hle

/-- Every wire `i < n` belongs to a unique block `j < numBlocks n L` (`1 ≤ L`). -/
theorem exists_block_of_lt {n L i : ℕ} (hL : 1 ≤ L) (hi : i < n) :
    ∃ j : Fin (numBlocks n L), blockOffset n L j.val ≤ i ∧
      i < blockOffset n L j.val + blockSize n L j.val := by
  have hlt : i / L < numBlocks n L := by
    rw [numBlocks_eq_div]
    have h0 : 0 < L := by omega
    rw [Nat.lt_div_iff_mul_lt h0]
    have hmul := Nat.div_mul_le_self i L
    have hmod := Nat.div_add_mod i L
    have hmlt := Nat.mod_lt i h0
    have hcomm : (i / L + 1) * L = L * (i / L) + L := by ring
    omega
  refine ⟨⟨i / L, hlt⟩, ?_, ?_⟩
  · rw [blockOffset_eq_min]
    have hmul := Nat.div_mul_le_self i L
    exact min_le_of_left_le hmul
  · rw [blockOffset_add_blockSize, blockOffset_eq_min]
    dsimp only
    refine lt_min ?_ hi
    have hmod := Nat.div_add_mod i L
    have hmlt := Nat.mod_lt i (by omega : 0 < L)
    have hcomm : (i / L + 1) * L = L * (i / L) + L := by ring
    omega

/-- Distinct blocks `j₁ ≠ j₂` have disjoint wire intervals `[blockOffset j, blockOffset (j+1))`. -/
theorem block_interval_disjoint {n L : ℕ} {j₁ j₂ : Fin (numBlocks n L)} (hne : j₁ ≠ j₂)
    {i₁ : Fin (blockSize n L j₁.val)} {i₂ : Fin (blockSize n L j₂.val)} :
    blockOffset n L j₁.val + i₁.val ≠ blockOffset n L j₂.val + i₂.val := by
  have h1 := i₁.isLt; have h2 := i₂.isLt
  have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  have hmono : ∀ a b : ℕ, a ≤ b → blockOffset n L a ≤ blockOffset n L b := fun a b hab =>
    min_le_min (Nat.mul_le_mul_right L hab) le_rfl
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hle : blockOffset n L (j₁.val + 1) ≤ blockOffset n L j₂.val := hmono _ _ hlt
    rw [← blockOffset_add_blockSize] at hle
    omega
  · have hle : blockOffset n L (j₂.val + 1) ≤ blockOffset n L j₁.val := hmono _ _ hgt
    rw [← blockOffset_add_blockSize] at hle
    omega

/-- Helper: `2 ^ Nat.clog 2 B ≤ 2 * B` for all `B ≥ 2`. -/
theorem two_pow_clog_le_two_mul {B : ℕ} (hB : 2 ≤ B) : 2 ^ Nat.clog 2 B ≤ 2 * B := by
  set d := Nat.clog 2 B
  have hd1 : 1 ≤ d := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlt : 2 ^ (d - 1) < B := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  omega

/-- Helper: wire-cast equivalence for `LayeredCircuit` along an equality `m = k`. -/
def castCircuit {m k : ℕ} (h : m = k) (C : LayeredCircuit m) : LayeredCircuit k :=
  h ▸ C

/-- Casting a circuit along `rfl` is the identity. -/
theorem castCircuit_rfl {n : ℕ} (C : LayeredCircuit n) : castCircuit rfl C = C := by rfl

theorem depth_castCircuit {m k : ℕ} (h : m = k) (C : LayeredCircuit m) :
    (castCircuit h C).depth = C.depth := by subst h; rfl

theorem gateCount_castCircuit {m k : ℕ} (h : m = k) (C : LayeredCircuit m) :
    (castCircuit h C).gateCount = C.gateCount := by subst h; rfl

theorem arityBounded_castCircuit {m k a : ℕ} (h : m = k) {C : LayeredCircuit m}
    (hb : C.ArityBounded a) : (castCircuit h C).ArityBounded a := by subst h; exact hb

end BlockArithmetic

/-! ### Parallel Bitwise-NOT Layer on a Contiguous Register Slice -/

section NotSliceLayer

/-- Depth-`≤ 1` layer applying `Gate.not` in parallel to wires `[off, off + n)` of `Fin total`. -/
noncomputable def notSliceLayer {total : ℕ} (off n : ℕ) (h : off + n ≤ total) :
    LayeredCircuit total :=
  let Cs : List (LayeredCircuit total) :=
    (List.finRange n).map fun i =>
      singlePlacedGate (wireSingle ⟨off + i.val, by omega⟩) Gate.not
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp fun {i₁ i₂} hne => ?_
    refine fun L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂ a b heq => ?_
    simp only [singlePlacedGate_layers, List.mem_singleton] at hL₁ hL₂
    subst hL₁; subst hL₂
    simp only [List.mem_singleton] at hg₁ hg₂
    subst hg₁; subst hg₂
    simp only [wireSingle_apply] at heq
    have hv := congrArg Fin.val heq; dsimp at hv
    exact hne (Fin.ext (by omega))
  LayeredCircuit.parallelList Cs hdisj

theorem depth_notSliceLayer_le {total : ℕ} (off n : ℕ) (h : off + n ≤ total) :
    (notSliceLayer off n h).depth ≤ 1 := by
  unfold notSliceLayer
  refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
  simp only [List.mem_map] at hC
  obtain ⟨i, _, rfl⟩ := hC
  exact le_rfl

theorem gateCount_notSliceLayer {total : ℕ} (off n : ℕ) (h : off + n ≤ total) :
    (notSliceLayer off n h).gateCount = n := by
  unfold notSliceLayer
  rw [LayeredCircuit.gateCount_parallelList, List.map_map]
  have hconst : ((List.finRange n).map
      (LayeredCircuit.gateCount ∘ fun i : Fin n =>
        singlePlacedGate (wireSingle (⟨off + i.val, by have := i.isLt; omega⟩ : Fin total))
          Gate.not)).sum =
      ((List.finRange n).map fun _ => 1).sum := by
    congr 1
  rw [hconst, sum_map_const_finRange, mul_one]

theorem arityBounded_notSliceLayer {total : ℕ} (off n : ℕ) (h : off + n ≤ total) :
    (notSliceLayer off n h).ArityBounded 2 := by
  unfold notSliceLayer
  refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
  simp only [List.mem_map] at hC
  obtain ⟨i, _, rfl⟩ := hC
  exact arityBounded_singlePlacedGate _ _ (by decide)

theorem eval_notSliceLayer_ket {total : ℕ} (off n : ℕ) (h : off + n ≤ total)
    (st : Fin total → Bool) :
    (notSliceLayer off n h).eval (ket st) =
      ket (fun j => if off ≤ j.val ∧ j.val < off + n then !(st j) else st j) := by
  unfold notSliceLayer
  let mod (i : Fin n) (j : Fin total) : Prop := j = ⟨off + i.val, by have := i.isLt; omega⟩
  have hmod_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∀ j, mod i₁ j → ¬mod i₂ j := by
    rintro i₁ i₂ hne j rfl heq
    have hv := congrArg Fin.val heq; dsimp at hv
    exact hne (Fin.ext (by omega))
  let target (j : Fin total) : Bool := !(st j)
  rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj st target]
  · congr 1; funext j
    by_cases hmem : off ≤ j.val ∧ j.val < off + n
    · have hex : ∃ i : Fin n, mod i j :=
        ⟨⟨j.val - off, by omega⟩, Fin.ext (by dsimp; omega)⟩
      simp [hex, hmem, target]
    · have hno : ¬∃ i : Fin n, mod i j := by
        rintro ⟨i, rfl⟩
        have hi := i.isLt
        exact hmem ⟨by dsimp; omega, by dsimp; omega⟩
      simp [hno, hmem]
  · intro i s _ hown
    rw [eval_singlePlacedGate, eval_place_not_ket]
    congr 1; funext j
    by_cases hj : j = ⟨off + i.val, by have := i.isLt; omega⟩
    · subst hj
      rw [Function.update_self, ite_eq_left (show mod i ⟨off + i.val, by have := i.isLt; omega⟩
        from rfl), hown _ rfl]
    · rw [Function.update_of_ne hj, ite_eq_right (show ¬mod i j from hj)]

end NotSliceLayer

/-! ### Ancilla Count and Log-Depth Classical-Quantum Adder -/

section ClassicalQuantumAdder

/-- Number of ancilla qubits used by the blocked quantum adders for `n`-bit numbers with block
size `L`: `0` when `n ≤ L` (direct Draper adder), and `prefixCarryWires ⌈log₂ ⌈n / L⌉⌉`
(`≤ 12 * ⌈n / L⌉`) when `L < n`. -/
@[expose] def blockedAdderAncillas (n L : ℕ) : ℕ :=
  if n ≤ L ∨ L = 0 then 0 else prefixCarryWires (Nat.clog 2 (numBlocks n L))

/-- Conditional formula for `blockedAdderAncillas`. -/
theorem blockedAdderAncillas_eq_ite (n L : ℕ) :
    blockedAdderAncillas n L =
      if n ≤ L ∨ L = 0 then 0 else prefixCarryWires (Nat.clog 2 (numBlocks n L)) := by rfl

/-- Upper bound `blockedAdderAncillas n L ≤ 12 * numBlocks n L` for all `n, L`. -/
theorem blockedAdderAncillas_le (n L : ℕ) :
    blockedAdderAncillas n L ≤ 12 * numBlocks n L := by
  unfold blockedAdderAncillas
  split_ifs with h
  · exact Nat.zero_le _
  · push Not at h
    have hB2 : 2 ≤ numBlocks n L := by
      rw [numBlocks_eq_div]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]
      omega
    have hpow := two_pow_clog_le_two_mul hB2
    have hW := prefixCarryWires_le (Nat.clog 2 (numBlocks n L))
    omega

/-- `blockedAdderAncillas n L = 0` when `n ≤ L`. -/
theorem blockedAdderAncillas_eq_zero_of_le {n L : ℕ} (h : n ≤ L) :
    blockedAdderAncillas n L = 0 := by
  unfold blockedAdderAncillas
  rw [ite_eq_left (Or.inl h)]

/-- Embedding of block `j`'s `(b_j, g_j, p_j)` (`s_j + 2` wires) into `n + prefixCarryWires d`. -/
private def cqGPEmb (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    Fin (blockSize n L j.val + 2) ↪ Fin (n + prefixCarryWires d) where
  toFun i :=
    ⟨if i.val < blockSize n L j.val then blockOffset n L j.val + i.val
     else if i.val = blockSize n L j.val then n + 2 * j.val
     else n + 2 * j.val + 1, by
      have h1 := blockOffset_add_blockSize_le n L j.val
      have hj := j.isLt
      rw [prefixCarryWires_eq_add]
      split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := blockOffset_add_blockSize_le n L j.val
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem cqGPEmb_val (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L))
    (i : Fin (blockSize n L j.val + 2)) :
    (cqGPEmb n L d hd j i : ℕ) =
      if i.val < blockSize n L j.val then blockOffset n L j.val + i.val
      else if i.val = blockSize n L j.val then n + 2 * j.val
      else n + 2 * j.val + 1 := rfl

private theorem cqGPEmb_disjoint (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d)
    {j₁ j₂ : Fin (numBlocks n L)} (hne : j₁ ≠ j₂)
    (i₁ : Fin (blockSize n L j₁.val + 2)) (i₂ : Fin (blockSize n L j₂.val + 2)) :
    cqGPEmb n L d hd j₁ i₁ ≠ cqGPEmb n L d hd j₂ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  rw [cqGPEmb_val, cqGPEmb_val] at hv
  have h1 := blockOffset_add_blockSize_le n L j₁.val
  have h2 := blockOffset_add_blockSize_le n L j₂.val
  have hjne : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
  split_ifs at hv with ha hb hc hd'
  · exact block_interval_disjoint hne (i₁ := ⟨i₁.val, ha⟩) (i₂ := ⟨i₂.val, hb⟩) hv
  all_goals omega

/-- Parallel `(g_j, p_j)` computation stage for classical-quantum addition. -/
private noncomputable def cqGPStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ) :
    LayeredCircuit (n + prefixCarryWires d) :=
  let Cs : List (LayeredCircuit (n + prefixCarryWires d)) :=
    (List.finRange (numBlocks n L)).map fun j =>
      (blockConstGPCircuit (blockSize n L j.val)
        ((r % 2 ^ n) / 2 ^ blockOffset n L j.val)).mapWires (cqGPEmb n L d hd j)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun {_ _} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (cqGPEmb_disjoint n L d hd hne) _ _
  LayeredCircuit.parallelList Cs hdisj

/-- Embedding of `(carry_j, b_j)` (`1 + s_j` wires) into `n + prefixCarryWires d`. -/
private def cqAddEmb (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    Fin (1 + blockSize n L j.val) ↪ Fin (n + prefixCarryWires d) where
  toFun i :=
    ⟨if i.val = 0 then n + 2 * 2 ^ d + j.val
     else blockOffset n L j.val + (i.val - 1), by
      have h1 := blockOffset_add_blockSize_le n L j.val
      have hj := j.isLt; have hi := i.isLt
      rw [prefixCarryWires_eq_add]
      split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := blockOffset_add_blockSize_le n L j.val
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem cqAddEmb_val (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L))
    (i : Fin (1 + blockSize n L j.val)) :
    (cqAddEmb n L d hd j i : ℕ) =
      if i.val = 0 then n + 2 * 2 ^ d + j.val
      else blockOffset n L j.val + (i.val - 1) := rfl

private theorem cqAddEmb_disjoint (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d)
    {j₁ j₂ : Fin (numBlocks n L)} (hne : j₁ ≠ j₂)
    (i₁ : Fin (1 + blockSize n L j₁.val)) (i₂ : Fin (1 + blockSize n L j₂.val)) :
    cqAddEmb n L d hd j₁ i₁ ≠ cqAddEmb n L d hd j₂ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  rw [cqAddEmb_val, cqAddEmb_val] at hv
  have h1 := blockOffset_add_blockSize_le n L j₁.val
  have h2 := blockOffset_add_blockSize_le n L j₂.val
  have hjne : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
  have hi1 := i₁.isLt; have hi2 := i₂.isLt
  split_ifs at hv with ha hb
  · omega
  · omega
  · omega
  · exact block_interval_disjoint hne (i₁ := ⟨i₁.val - 1, by omega⟩)
      (i₂ := ⟨i₂.val - 1, by omega⟩) hv

/-- Parallel block-addition stage with carry-in for classical-quantum addition. -/
private noncomputable def cqAddStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ) :
    LayeredCircuit (n + prefixCarryWires d) :=
  let Cs : List (LayeredCircuit (n + prefixCarryWires d)) :=
    (List.finRange (numBlocks n L)).map fun j =>
      (draperQuantConstAddCircuit 1 (blockSize n L j.val)
        ((r % 2 ^ n) / 2 ^ blockOffset n L j.val)).mapWires (cqAddEmb n L d hd j)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun {_ _} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (cqAddEmb_disjoint n L d hd hne) _ _
  LayeredCircuit.parallelList Cs hdisj

/-- Self-inverse carry-computation stage on `n + prefixCarryWires d` wires. -/
private noncomputable def cqCarryStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ) :
    LayeredCircuit (n + prefixCarryWires d) :=
  LayeredCircuit.concat
    [ cqGPStage n L d hd r
    , (prefixCarryCircuit d).mapWires (rightBlockEmb n (prefixCarryWires d))
    , (cqGPStage n L d hd r).inv ]

/-- Blocked classical-quantum adder on `n + prefixCarryWires d` wires. -/
private noncomputable def cqBlockedCore (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ) :
    LayeredCircuit (n + prefixCarryWires d) :=
  LayeredCircuit.concat
    [ cqCarryStage n L d hd r
    , cqAddStage n L d hd r
    , notSliceLayer 0 n (by omega)
    , cqCarryStage n L d hd r
    , notSliceLayer 0 n (by omega) ]

/-- **Log-depth sublinear-ancilla classical-quantum adder** on `n + blockedAdderAncillas n L`
qubits: maps `|b, 0⟩ ↦ |(b + r) mod 2^n, 0⟩` (little-endian) with `ArityBounded 2`, depth
`O(L + log(n / L))`, `O(n L)` gates, and `≤ 12 * ⌈n / L⌉` ancillas (`0` when `n ≤ L`). -/
noncomputable def classicalQuantumAdderCircuit (n L r : ℕ) :
    LayeredCircuit (n + blockedAdderAncillas n L) :=
  if h : n ≤ L ∨ L = 0 then
    castCircuit (by simp [blockedAdderAncillas, h]) (draperConstAddCircuit n r)
  else
    let d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (numBlocks n L)
    castCircuit (by simp [blockedAdderAncillas, h, d]) (cqBlockedCore n L d hd r)

/-- Exact action of `cqGPStage` on `(b, 0, couts, 0)`. -/
private theorem eval_cqGPStage_ket {n L d : ℕ} (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ)
    (b : Fin n → Bool) (couts : Fin (2 ^ d) → Bool) :
    let aNat := r % 2 ^ n
    let init : Fin (n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then b ⟨i.val, h1⟩
      else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
        couts ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
      else false
    let out : Fin (n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then b ⟨i.val, h1⟩
      else if i.val < n + 2 * 2 ^ d then
        let rel := i.val - n
        if rel % 2 = 0 then (blockGPFunc n L aNat (bitsToNatLittle b) (rel / 2)).1
        else (blockGPFunc n L aNat (bitsToNatLittle b) (rel / 2)).2
      else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
        couts ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
      else false
    (cqGPStage n L d hd r).eval (ket init) = ket out := by
  dsimp only
  set aNat := r % 2 ^ n
  let init : Fin (n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then b ⟨i.val, h1⟩
    else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
      couts ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
    else false
  let mod (j : Fin (numBlocks n L)) (i : Fin (n + prefixCarryWires d)) : Prop :=
    i = cqGPEmb n L d hd j ⟨blockSize n L j.val, by omega⟩ ∨
      i = cqGPEmb n L d hd j ⟨blockSize n L j.val + 1, by omega⟩
  have hmod_disj : ∀ j₁ j₂ : Fin (numBlocks n L), j₁ ≠ j₂ → ∀ i, mod j₁ i → ¬mod j₂ i := by
    rintro j₁ j₂ hne i (rfl | rfl) (h | h)
    · exact cqGPEmb_disjoint n L d hd hne _ _ h
    · exact cqGPEmb_disjoint n L d hd hne _ _ h
    · exact cqGPEmb_disjoint n L d hd hne _ _ h
    · exact cqGPEmb_disjoint n L d hd hne _ _ h
  let target (i : Fin (n + prefixCarryWires d)) : Bool :=
    let rel := i.val - n
    if rel % 2 = 0 then (blockGPFunc n L aNat (bitsToNatLittle b) (rel / 2)).1
    else (blockGPFunc n L aNat (bitsToNatLittle b) (rel / 2)).2
  unfold cqGPStage
  rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj init target]
  · congr 1; funext i
    by_cases h1 : i.val < n
    · have hno : ¬∃ j, mod j i := by
        rintro ⟨j, rfl | rfl⟩
        · rw [cqGPEmb_val] at h1; simp at h1
        · rw [cqGPEmb_val] at h1; simp at h1; omega
      simp [hno, init, h1]
    · by_cases hgp : i.val < n + 2 * numBlocks n L
      · have hex : ∃ j : Fin (numBlocks n L), mod j i := by
          refine ⟨⟨(i.val - n) / 2, by omega⟩, ?_⟩
          by_cases hev : (i.val - n) % 2 = 0
          · left; exact Fin.ext (by rw [cqGPEmb_val]; simp; omega)
          · right; exact Fin.ext (by rw [cqGPEmb_val]; simp; omega)
        simp [hex, target, h1, show i.val < n + 2 * 2 ^ d by omega]
      · have hno : ¬∃ j, mod j i := by
          rintro ⟨j, rfl | rfl⟩
          · have := j.isLt; rw [cqGPEmb_val] at hgp; simp at hgp
          · have := j.isLt; rw [cqGPEmb_val] at hgp; simp at hgp; omega
        rw [ite_eq_right hno]
        by_cases hgp2 : i.val < n + 2 * 2 ^ d
        · simp only [init, h1, ↓reduceDIte, hgp2, ↓reduceIte,
            show ¬(n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d) by omega]
          have hgeB : ¬(i.val - n) / 2 < numBlocks n L := by omega
          simp [blockGPFunc, hgeB]
        · simp [init, h1, hgp2]
  · intro j st hbase hown
    have hos : blockOffset n L j.val + blockSize n L j.val ≤ n :=
      blockOffset_add_blockSize_le n L j.val
    let bj : Fin (blockSize n L j.val) → Bool :=
      fun k => b ⟨blockOffset n L j.val + k.val, by omega⟩
    have hbj_nat : bitsToNatLittle bj =
        (bitsToNatLittle b / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
      bitsToNatLittle_slice hos b
    have hcomp : st ∘ cqGPEmb n L d hd j = fun k : Fin (blockSize n L j.val + 2) =>
        if h : k.val < blockSize n L j.val then bj ⟨k.val, h⟩ else false := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k.val < blockSize n L j.val
      · have hv : (cqGPEmb n L d hd j k : ℕ) = blockOffset n L j.val + k.val := by
          rw [cqGPEmb_val, ite_eq_left hk]
        have hnot : ∀ j', ¬mod j' (cqGPEmb n L d hd j k) := fun j' h' => by
          rcases h' with h' | h'
          · have hvv := congrArg Fin.val h'; rw [hv, cqGPEmb_val] at hvv; simp at hvv; omega
          · have hvv := congrArg Fin.val h'; rw [hv, cqGPEmb_val] at hvv; simp at hvv; omega
        rw [hbase _ hnot, dite_eq_left hk]
        dsimp only [init]
        rw [dite_eq_left (by omega : (cqGPEmb n L d hd j k : ℕ) < n)]
        congr 1; exact Fin.ext hv
      · rw [dite_eq_right hk]
        by_cases hks : k.val = blockSize n L j.val
        · have hk' : k = ⟨blockSize n L j.val, by omega⟩ := Fin.ext hks
          rw [hk', hown _ (Or.inl rfl)]
          have hv : (cqGPEmb n L d hd j ⟨blockSize n L j.val, by omega⟩ : ℕ) = n + 2 * j.val := by
            rw [cqGPEmb_val]; simp
          dsimp only [init]
          rw [dite_eq_right (by omega), dite_eq_right (by have := j.isLt; omega)]
        · have hk' : k = ⟨blockSize n L j.val + 1, by omega⟩ :=
            Fin.ext (by have := k.isLt; dsimp; omega)
          rw [hk', hown _ (Or.inr rfl)]
          have hv : (cqGPEmb n L d hd j ⟨blockSize n L j.val + 1, by omega⟩ : ℕ) =
              n + 2 * j.val + 1 := by
            rw [cqGPEmb_val]; simp
          dsimp only [init]
          rw [dite_eq_right (by omega), dite_eq_right (by have := j.isLt; omega)]
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      exact eval_blockConstGPCircuit_ket (blockSize n L j.val)
        (aNat / 2 ^ blockOffset n L j.val) bj) ?_ ?_
    · intro i hi
      have hnot : ¬mod j i := by
        rintro (rfl | rfl)
        · exact hi ⟨⟨blockSize n L j.val, by omega⟩, rfl⟩
        · exact hi ⟨⟨blockSize n L j.val + 1, by omega⟩, rfl⟩
      simp [hnot]
    · funext k
      simp only [Function.comp_apply]
      by_cases hk : k.val < blockSize n L j.val
      · have hnot : ¬mod j (cqGPEmb n L d hd j k) := by
          rintro (h' | h')
          · have := congrArg Fin.val ((cqGPEmb n L d hd j).injective h'); dsimp at this; omega
          · have := congrArg Fin.val ((cqGPEmb n L d hd j).injective h'); dsimp at this; omega
        rw [ite_eq_right hnot, dite_eq_left hk]
        have hcompk := congrFun hcomp k
        simp only [Function.comp_apply, hk, ↓reduceDIte] at hcompk
        exact hcompk
      · by_cases hks : k.val = blockSize n L j.val
        · have hk' : k = ⟨blockSize n L j.val, by omega⟩ := Fin.ext hks
          rw [hk', ite_eq_left (Or.inl rfl)]
          have hv : (cqGPEmb n L d hd j ⟨blockSize n L j.val, by omega⟩ : ℕ) = n + 2 * j.val := by
            rw [cqGPEmb_val]; simp
          simp only [target, hv, show (n + 2 * j.val - n) % 2 = 0 by omega, ↓reduceIte,
            show (n + 2 * j.val - n) / 2 = j.val by omega, blockGPFunc, j.isLt, hbj_nat,
            show ¬blockSize n L j.val < blockSize n L j.val by omega, ↓reduceDIte]
          rw [add_comm]
        · have hk' : k = ⟨blockSize n L j.val + 1, by omega⟩ :=
            Fin.ext (by have := k.isLt; dsimp; omega)
          rw [hk', ite_eq_left (Or.inr rfl)]
          have hv : (cqGPEmb n L d hd j ⟨blockSize n L j.val + 1, by omega⟩ : ℕ) =
              n + 2 * j.val + 1 := by
            rw [cqGPEmb_val]; simp
          simp only [target, hv, show ¬(n + 2 * j.val + 1 - n) % 2 = 0 by omega, ↓reduceIte,
            show (n + 2 * j.val + 1 - n) / 2 = j.val by omega, blockGPFunc, j.isLt, hbj_nat,
            show ¬blockSize n L j.val + 1 < blockSize n L j.val by omega,
            show ¬blockSize n L j.val + 1 = blockSize n L j.val by omega, ↓reduceDIte]
          rw [add_comm]

/-- Exact action of `cqCarryStage`: XORs `carrySeq (blockGPFunc n L (r % 2^n) (little b))` into
`couts` while leaving `b` and all other ancillas untouched. -/
private theorem eval_cqCarryStage_ket {n L d : ℕ} (hd : numBlocks n L ≤ 2 ^ d) (r : ℕ)
    (b : Fin n → Bool) (couts : Fin (2 ^ d) → Bool) :
    let mkState (c : Fin (2 ^ d) → Bool) : Fin (n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then b ⟨i.val, h1⟩
      else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
        c ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
      else false
    (cqCarryStage n L d hd r).eval (ket (mkState couts)) =
      ket (mkState fun j =>
        couts j ^^ carrySeq (blockGPFunc n L (r % 2 ^ n) (bitsToNatLittle b)) j.val) := by
  dsimp only
  set gp := blockGPFunc n L (r % 2 ^ n) (bitsToNatLittle b)
  let mkState (c : Fin (2 ^ d) → Bool) : Fin (n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then b ⟨i.val, h1⟩
    else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
      c ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
    else false
  let withGP (c : Fin (2 ^ d) → Bool) : Fin (n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then b ⟨i.val, h1⟩
    else if i.val < n + 2 * 2 ^ d then
      let rel := i.val - n
      if rel % 2 = 0 then (gp (rel / 2)).1 else (gp (rel / 2)).2
    else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
      c ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
    else false
  let couts' : Fin (2 ^ d) → Bool := fun j => couts j ^^ carrySeq gp j.val
  have h1 : (cqGPStage n L d hd r).eval (ket (mkState couts)) = ket (withGP couts) :=
    eval_cqGPStage_ket hd r b couts
  have h2 : ((prefixCarryCircuit d).mapWires (rightBlockEmb n (prefixCarryWires d))).eval
      (ket (withGP couts)) = ket (withGP couts') := by
    have hcomp : withGP couts ∘ rightBlockEmb n (prefixCarryWires d) = fun i =>
        if i.val < 2 * 2 ^ d then
          if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
        else if h : i.val < 3 * 2 ^ d then couts ⟨i.val - 2 * 2 ^ d, by omega⟩
        else false := by
      funext i
      simp only [Function.comp_apply, withGP, rightBlockEmb_apply, Fin.val_natAdd,
        show ¬n + i.val < n by omega, ↓reduceDIte]
      by_cases hi1 : i.val < 2 * 2 ^ d
      · rw [ite_eq_left (by omega), ite_eq_left hi1]
        have hsub : n + i.val - n = i.val := by omega
        rw [hsub]
      · rw [ite_eq_right (by omega), ite_eq_right hi1]
        by_cases hi2 : i.val < 3 * 2 ^ d
        · rw [dite_eq_left (by omega), dite_eq_left hi2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right (by omega), dite_eq_right hi2]
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      exact eval_prefixCarryCircuit_ket d gp (fun j _ => blockGPFunc_mutex _ _ _ _ j) couts) ?_ ?_
    · intro j hj
      have hjlt : j.val < n := by
        by_contra hge
        have := j.isLt
        exact hj ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
      simp [withGP, hjlt]
    · funext i
      simp only [Function.comp_apply, withGP, rightBlockEmb_apply, Fin.val_natAdd,
        show ¬n + i.val < n by omega, ↓reduceDIte]
      by_cases hi1 : i.val < 2 * 2 ^ d
      · rw [ite_eq_left (by omega), ite_eq_left hi1]
        have hsub : n + i.val - n = i.val := by omega
        rw [hsub]
      · rw [ite_eq_right (by omega), ite_eq_right hi1]
        by_cases hi2 : i.val < 3 * 2 ^ d
        · rw [dite_eq_left (by omega), dite_eq_left hi2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right (by omega), dite_eq_right hi2]
  have h3 : (cqGPStage n L d hd r).inv.eval (ket (withGP couts')) = ket (mkState couts') :=
    eval_inv_ket_of_eval_ket _ (eval_cqGPStage_ket hd r b couts')
  unfold cqCarryStage
  simp only [eval_concat_cons, eval_concat_nil]
  rw [h1, h2, h3]

/-- Exact computational-basis action of `classicalQuantumAdderCircuit n L r`:
`|b, 0⟩ ↦ |(b + r) mod 2^n, 0⟩` (little-endian), leaving all ancillas cleanly in `|0⟩`. -/
theorem eval_classicalQuantumAdderCircuit_ket (n L r : ℕ) (b : Fin n → Bool) :
    (classicalQuantumAdderCircuit n L r).eval
        (ket (Fin.append b (fun _ : Fin (blockedAdderAncillas n L) => false))) =
      ket (Fin.append (natToBitsLittle n ((bitsToNatLittle b + r) % 2 ^ n))
        (fun _ : Fin (blockedAdderAncillas n L) => false)) := by
  unfold classicalQuantumAdderCircuit
  split_ifs with h
  · have hA : blockedAdderAncillas n L = 0 := by simp [blockedAdderAncillas, h]
    have hcast : ∀ (heq : n = n + blockedAdderAncillas n L),
        (castCircuit heq (draperConstAddCircuit n r)).eval
          (ket (Fin.append b (fun _ : Fin (blockedAdderAncillas n L) => false))) =
        ket (Fin.append (natToBitsLittle n ((bitsToNatLittle b + r) % 2 ^ n))
          (fun _ : Fin (blockedAdderAncillas n L) => false)) := by
      intro heq
      generalize hA' : blockedAdderAncillas n L = A at heq hA ⊢
      subst hA
      have hfin : ∀ u : Fin n → Bool,
          Fin.append u (fun _ : Fin 0 => false) = u := fun u => by
        funext i; exact Fin.append_left u _ i
      rw [hfin, hfin]
      exact eval_draperConstAddCircuit_ket n r b
    exact hcast _
  · push Not at h
    have hL : 1 ≤ L := by omega
    set d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (numBlocks n L)
    have hA : blockedAdderAncillas n L = prefixCarryWires d := by
      simp [blockedAdderAncillas, show ¬(n ≤ L ∨ L = 0) by omega, d]
    have hcast : ∀ (heq : n + prefixCarryWires d = n + blockedAdderAncillas n L),
        (castCircuit heq (cqBlockedCore n L d hd r)).eval
          (ket (Fin.append b (fun _ : Fin (blockedAdderAncillas n L) => false))) =
        ket (Fin.append (natToBitsLittle n ((bitsToNatLittle b + r) % 2 ^ n))
          (fun _ : Fin (blockedAdderAncillas n L) => false)) := by
      intro heq
      generalize hA' : blockedAdderAncillas n L = A at heq hA ⊢
      subst hA
      change (cqBlockedCore n L d hd r).eval
          (ket (Fin.append b (fun _ : Fin (prefixCarryWires d) => false))) =
        ket (Fin.append (natToBitsLittle n ((bitsToNatLittle b + r) % 2 ^ n))
          (fun _ : Fin (prefixCarryWires d) => false))
      set aNat := r % 2 ^ n
      set b' : Fin n → Bool := natToBitsLittle n ((bitsToNatLittle b + r) % 2 ^ n)
      set bbar : Fin n → Bool := fun i => !(b' i)
      have hb'_mod : (bitsToNatLittle b + r) % 2 ^ n = (aNat + bitsToNatLittle b) % 2 ^ n := by
        simp only [aNat, add_comm (bitsToNatLittle b), Nat.add_mod, Nat.mod_mod]
      have hb'_nat : bitsToNatLittle b' = (aNat + bitsToNatLittle b) % 2 ^ n := by
        rw [bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity)), hb'_mod]
      have hbbar_nat : bitsToNatLittle bbar = 2 ^ n - 1 - (aNat + bitsToNatLittle b) % 2 ^ n := by
        rw [bitsToNatLittle_not, hb'_nat]
      let mkState (u : Fin n → Bool) (c : Fin (2 ^ d) → Bool) :
          Fin (n + prefixCarryWires d) → Bool := fun i =>
        if h1 : i.val < n then u ⟨i.val, h1⟩
        else if h2 : n + 2 * 2 ^ d ≤ i.val ∧ i.val < n + 3 * 2 ^ d then
          c ⟨i.val - (n + 2 * 2 ^ d), by omega⟩
        else false
      have hmk0 : ∀ u : Fin n → Bool,
          Fin.append u (fun _ : Fin (prefixCarryWires d) => false) =
            mkState u (fun _ => false) := fun u => by
        funext i
        simp only [mkState]
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]
          have hci : i = Fin.castAdd (prefixCarryWires d) ⟨i.val, hi⟩ := Fin.ext rfl
          conv_lhs => rw [hci, Fin.append_left]
        · rw [dite_eq_right hi]
          have hci : i = Fin.natAdd n ⟨i.val - n, by have := i.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [hci, Fin.append_right]
          split_ifs <;> rfl
      let carries : Fin (2 ^ d) → Bool := fun j =>
        carrySeq (blockGPFunc n L aNat (bitsToNatLittle b)) j.val
      have hstep1 : (cqCarryStage n L d hd r).eval (ket (mkState b (fun _ => false))) =
          ket (mkState b carries) := by
        simpa only [Bool.false_xor] using eval_cqCarryStage_ket hd r b (fun _ => false)
      have hstep2 : (cqAddStage n L d hd r).eval (ket (mkState b carries)) =
          ket (mkState b' carries) := by
        unfold cqAddStage
        let mod (j : Fin (numBlocks n L)) (i : Fin (n + prefixCarryWires d)) : Prop :=
          blockOffset n L j.val ≤ i.val ∧ i.val < blockOffset n L j.val + blockSize n L j.val
        have hmod_disj : ∀ j₁ j₂ : Fin (numBlocks n L), j₁ ≠ j₂ → ∀ i, mod j₁ i → ¬mod j₂ i := by
          rintro j₁ j₂ hne i ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
          exact block_interval_disjoint hne
            (i₁ := ⟨i.val - blockOffset n L j₁.val, by omega⟩)
            (i₂ := ⟨i.val - blockOffset n L j₂.val, by omega⟩) (by dsimp; omega)
        let target (i : Fin (n + prefixCarryWires d)) : Bool :=
          if h1 : i.val < n then b' ⟨i.val, h1⟩ else false
        rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj (mkState b carries)
          target]
        · congr 1; funext i
          by_cases hi : i.val < n
          · obtain ⟨j, hj1, hj2⟩ := exists_block_of_lt hL hi
            have hex : ∃ j, mod j i := ⟨j, hj1, hj2⟩
            simp [hex, target, mkState, hi]
          · have hno : ¬∃ j, mod j i := by
              rintro ⟨j, _, h2⟩
              have := blockOffset_add_blockSize_le n L j.val
              omega
            simp [hno, mkState, hi]
        · intro j st hbase hown
          have hos : blockOffset n L j.val + blockSize n L j.val ≤ n :=
            blockOffset_add_blockSize_le n L j.val
          let cj : Bool := carries ⟨j.val, by have := j.isLt; omega⟩
          let bj : Fin (blockSize n L j.val) → Bool :=
            fun k => b ⟨blockOffset n L j.val + k.val, by omega⟩
          have hbj_nat : bitsToNatLittle bj =
              (bitsToNatLittle b / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
            bitsToNatLittle_slice hos b
          have hcj_eq : cj = decide (2 ^ blockOffset n L j.val ≤
              aNat % 2 ^ blockOffset n L j.val +
              bitsToNatLittle b % 2 ^ blockOffset n L j.val) :=
            carrySeq_blockGPFunc n L aNat (bitsToNatLittle b) j.val (by have := j.isLt; omega)
          have hcomp : st ∘ cqAddEmb n L d hd j = Fin.append (fun _ : Fin 1 => cj) bj := by
            funext k
            simp only [Function.comp_apply]
            by_cases hk0 : k.val = 0
            · have hv : (cqAddEmb n L d hd j k : ℕ) = n + 2 * 2 ^ d + j.val := by
                rw [cqAddEmb_val, ite_eq_left hk0]
              have hnot : ∀ j', ¬mod j' (cqAddEmb n L d hd j k) := fun j' ⟨_, h2⟩ => by
                have := blockOffset_add_blockSize_le n L j'.val; omega
              rw [hbase _ hnot]
              have hk' : k = Fin.castAdd (blockSize n L j.val) 0 := Fin.ext hk0
              conv_rhs => rw [hk', Fin.append_left]
              dsimp only [mkState]
              rw [dite_eq_right (by omega), dite_eq_left (by have := j.isLt; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            · have hv : (cqAddEmb n L d hd j k : ℕ) = blockOffset n L j.val + (k.val - 1) := by
                rw [cqAddEmb_val, ite_eq_right hk0]
              have hown_k : mod j (cqAddEmb n L d hd j k) := by
                have := k.isLt; exact ⟨by omega, by omega⟩
              rw [hown _ hown_k]
              have hk' : k = Fin.natAdd 1 ⟨k.val - 1, by have := k.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_rhs => rw [hk', Fin.append_right]
              dsimp only [mkState]
              rw [dite_eq_left (by have := k.isLt; omega)]
              congr 1; exact Fin.ext hv
          have hslice_b' : natToBitsLittle (blockSize n L j.val)
              ((bitsToNatLittle bj + bitsToNatLittle (fun _ : Fin 1 => cj) +
                  aNat / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val) =
              fun k : Fin (blockSize n L j.val) =>
                b' ⟨blockOffset n L j.val + k.val, by omega⟩ := by
            have heq_val :
                (bitsToNatLittle bj + bitsToNatLittle (fun _ : Fin 1 => cj) +
                    aNat / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val =
                bitsToNatLittle (fun k : Fin (blockSize n L j.val) =>
                  b' ⟨blockOffset n L j.val + k.val, by omega⟩) := by
              rw [bitsToNatLittle_slice hos b', hb'_nat, hbj_nat, bitsToNatLittle_one, hcj_eq]
              have hmod_r : ∀ x y z m : ℕ, (x % m + y + z) % m = (x % m + z % m + y) % m :=
                fun x y z m => by
                  rw [Nat.add_mod, Nat.add_mod (x % m + z % m), Nat.add_mod (x % m) y,
                    Nat.add_mod (x % m) (z % m)]
                  simp only [Nat.mod_mod]
                  rw [show (x % m + y % m) % m + z % m = (x % m + y % m) % m + z % m from rfl]
                  have h1 : ((x % m + y % m) % m + z % m) % m = (x % m + y % m + z % m) % m := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have h2 : ((x % m + z % m) % m + y % m) % m = (x % m + z % m + y % m) % m := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  rw [h1, h2]
                  congr 1; omega
              rw [hmod_r]
              exact block_add_with_carry_eq hos aNat (bitsToNatLittle b)
            rw [heq_val, natToBitsLittle_bitsToNatLittle]
          refine eval_mapWires_ket_single _ _ (by
            rw [hcomp, eval_draperQuantConstAddCircuit_ket, hslice_b']) ?_ ?_
          · intro i hi
            have hnot : ¬mod j i := by
              rintro ⟨h1a, h1b⟩
              exact hi ⟨⟨i.val - blockOffset n L j.val + 1, by omega⟩,
                Fin.ext (by rw [cqAddEmb_val]; simp; omega)⟩
            simp [hnot]
          · funext k
            simp only [Function.comp_apply]
            by_cases hk0 : k.val = 0
            · have hv : (cqAddEmb n L d hd j k : ℕ) = n + 2 * 2 ^ d + j.val := by
                rw [cqAddEmb_val, ite_eq_left hk0]
              have hnot : ¬mod j (cqAddEmb n L d hd j k) := fun ⟨_, h2⟩ => by omega
              rw [ite_eq_right hnot]
              have hck := congrFun hcomp k
              simp only [Function.comp_apply] at hck
              have hk' : k = Fin.castAdd (blockSize n L j.val) 0 := Fin.ext hk0
              conv_rhs => rw [hk', Fin.append_left]
              rw [hck, hk', Fin.append_left]
            · have hv : (cqAddEmb n L d hd j k : ℕ) = blockOffset n L j.val + (k.val - 1) := by
                rw [cqAddEmb_val, ite_eq_right hk0]
              have hown_k : mod j (cqAddEmb n L d hd j k) := by
                have := k.isLt; exact ⟨by omega, by omega⟩
              rw [ite_eq_left hown_k]
              have hk' : k = Fin.natAdd 1 ⟨k.val - 1, by have := k.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_rhs => rw [hk', Fin.append_right]
              dsimp only [target]
              rw [dite_eq_left (by have := k.isLt; omega)]
              congr 1; exact Fin.ext hv
      have hnot_act : ∀ (u : Fin n → Bool) (c : Fin (2 ^ d) → Bool),
          (notSliceLayer 0 n (by omega : 0 + n ≤ n + prefixCarryWires d)).eval
            (ket (mkState u c)) = ket (mkState (fun i => !(u i)) c) := fun u c => by
        rw [eval_notSliceLayer_ket]
        congr 1; funext i
        by_cases hi : i.val < n <;> simp [mkState, hi]
      have hstep3 := hnot_act b' carries
      have hstep4 : (cqCarryStage n L d hd r).eval (ket (mkState bbar carries)) =
          ket (mkState bbar (fun _ => false)) := by
        refine (eval_cqCarryStage_ket hd r bbar carries).trans ?_
        congr 1; funext i
        dsimp only [mkState]
        split_ifs with h1 h2
        · rfl
        · have hce : carrySeq (blockGPFunc n L (r % 2 ^ n) (bitsToNatLittle bbar))
              (i.val - (n + 2 * 2 ^ d)) = carries ⟨i.val - (n + 2 * 2 ^ d), by omega⟩ := by
            rw [hbbar_nat]; exact carrySeq_blockGPFunc_bitwiseNot n L aNat (bitsToNatLittle b) _
          rw [hce, Bool.xor_self]
        · rfl
      have hstep5 : (notSliceLayer 0 n (by omega : 0 + n ≤ n + prefixCarryWires d)).eval
          (ket (mkState bbar (fun _ => false))) = ket (mkState b' (fun _ => false)) := by
        refine (hnot_act bbar (fun _ => false)).trans ?_
        have hbb : (fun i => !(bbar i)) = b' := funext fun i => Bool.not_not (b' i)
        rw [hbb]
      rw [hmk0 b, hmk0 b']
      unfold cqBlockedCore
      simp only [eval_concat_cons, eval_concat_nil]
      rw [hstep1, hstep2, hstep3, hstep4, hstep5]
    exact hcast _

theorem depth_classicalQuantumAdderCircuit_le (n L r : ℕ) (hL : 1 ≤ L) :
    (classicalQuantumAdderCircuit n L r).depth ≤
      138 * L + 68 * Nat.clog 2 (numBlocks n L) + 100 := by
  unfold classicalQuantumAdderCircuit
  split_ifs with h
  · rw [depth_castCircuit, depth_draperConstAddCircuit]
    rcases h with hle | h0 <;> omega
  · push Not at h
    rw [depth_castCircuit]
    unfold cqBlockedCore cqCarryStage
    simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.depth_inv, LayeredCircuit.depth_mapWires]
    have hgp : (cqGPStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _) r).depth ≤ 32 * L + 21 := by
      unfold cqGPStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC; obtain ⟨j, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_blockConstGPCircuit]
      have hle := (blockSize_pos_and_le hL j.isLt).2
      omega
    have hadd : (cqAddStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _) r).depth ≤ 9 * L + 2 := by
      unfold cqAddStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC; obtain ⟨j, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_draperQuantConstAddCircuit]
      have hle := (blockSize_pos_and_le hL j.isLt).2
      omega
    have hp := depth_prefixCarryCircuit_le (Nat.clog 2 (numBlocks n L))
    have hn1 := depth_notSliceLayer_le
      (total := n + prefixCarryWires (Nat.clog 2 (numBlocks n L))) 0 n (by omega)
    omega

theorem gateCount_classicalQuantumAdderCircuit_le (n L r : ℕ) (hL : 1 ≤ L) :
    (classicalQuantumAdderCircuit n L r).gateCount ≤ 280 * n * L + 320 * n := by
  unfold classicalQuantumAdderCircuit
  split_ifs with h
  · rw [gateCount_castCircuit]
    have h1 := gateCount_draperConstAddCircuit_le n r
    rcases h with hle | h0
    · have hsq : n * n ≤ n * L := Nat.mul_le_mul_left n hle
      nlinarith
    · omega
  · push Not at h
    rw [gateCount_castCircuit]
    unfold cqBlockedCore cqCarryStage
    simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, LayeredCircuit.gateCount_mapWires,
      gateCount_notSliceLayer]
    have hsum_s := sum_blockSize_eq (n := n) hL
    have hsum_sq := sum_blockSize_add_one_sq_le (n := n) hL
    have hBn := numBlocks_le_n (n := n) hL
    have hgp : (cqGPStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _) r).gateCount ≤ 64 * (n * L) + 25 * n := by
      unfold cqGPStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hle : ((List.finRange (numBlocks n L)).map
            (LayeredCircuit.gateCount ∘ fun j =>
              (blockConstGPCircuit (blockSize n L j.val)
                ((r % 2 ^ n) / 2 ^ blockOffset n L j.val)).mapWires
                  (cqGPEmb n L (Nat.clog 2 (numBlocks n L))
                    (Nat.le_pow_clog (by decide : 1 < 2) _) j))).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            16 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              12 * (blockSize n L j.val + 1) + 1).sum := by
        refine List.sum_le_sum fun j _ => ?_
        simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
        exact gateCount_blockConstGPCircuit_le _ _
      have h1 : ((List.finRange (numBlocks n L)).map fun j =>
            16 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              12 * (blockSize n L j.val + 1) + 1).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            16 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1))).sum +
          ((List.finRange (numBlocks n L)).map fun j => 12 * blockSize n L j.val).sum +
          ((List.finRange (numBlocks n L)).map fun _ => 13).sum := by
        clear hle
        induction List.finRange (numBlocks n L) with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [List.sum_map_mul_left, List.sum_map_mul_left, hsum_s, sum_map_const_finRange] at h1
      nlinarith
    have hadd : (cqAddStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _) r).gateCount ≤ 16 * (n * L) + 4 * n := by
      unfold cqAddStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hle : ((List.finRange (numBlocks n L)).map
            (LayeredCircuit.gateCount ∘ fun j =>
              (draperQuantConstAddCircuit 1 (blockSize n L j.val)
                ((r % 2 ^ n) / 2 ^ blockOffset n L j.val)).mapWires
                  (cqAddEmb n L (Nat.clog 2 (numBlocks n L))
                    (Nat.le_pow_clog (by decide : 1 < 2) _) j))).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            4 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              4 * blockSize n L j.val).sum := by
        refine List.sum_le_sum fun j _ => ?_
        simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
        have hg := gateCount_draperQuantConstAddCircuit_le 1 (blockSize n L j.val)
          ((r % 2 ^ n) / 2 ^ blockOffset n L j.val)
        have hsq : blockSize n L j.val * blockSize n L j.val ≤
            (blockSize n L j.val + 1) * (blockSize n L j.val + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have h1 : ((List.finRange (numBlocks n L)).map fun j =>
            4 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              4 * blockSize n L j.val).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            4 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1))).sum +
          ((List.finRange (numBlocks n L)).map fun j => 4 * blockSize n L j.val).sum := by
        clear hle
        induction List.finRange (numBlocks n L) with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [List.sum_map_mul_left, List.sum_map_mul_left, hsum_s] at h1
      nlinarith
    have hp := gateCount_prefixCarryCircuit_le (Nat.clog 2 (numBlocks n L))
    have hB2 : 2 ≤ numBlocks n L := by
      rw [numBlocks_eq_div, Nat.le_div_iff_mul_le (by omega : 0 < L)]; omega
    have h2d := two_pow_clog_le_two_mul hB2
    nlinarith

theorem arityBounded_classicalQuantumAdderCircuit (n L r : ℕ) :
    (classicalQuantumAdderCircuit n L r).ArityBounded 2 := by
  unfold classicalQuantumAdderCircuit
  split_ifs with h
  · exact arityBounded_castCircuit _ (arityBounded_draperConstAddCircuit n r)
  · refine arityBounded_castCircuit _ ?_
    set d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) _
    unfold cqBlockedCore
    refine LayeredCircuit.arityBounded_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    have hgp_b : (cqGPStage n L d hd r).ArityBounded 2 := by
      unfold cqGPStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun D hD => ?_
      simp only [List.mem_map] at hD; obtain ⟨j, _, rfl⟩ := hD
      exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_blockConstGPCircuit _ _)
    have hcarry_b : (cqCarryStage n L d hd r).ArityBounded 2 := by
      unfold cqCarryStage
      refine LayeredCircuit.arityBounded_concat fun D hD => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl
      · exact hgp_b
      · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_prefixCarryCircuit d)
      · exact LayeredCircuit.arityBounded_inv hgp_b
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact hcarry_b
    · unfold cqAddStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun D hD => ?_
      simp only [List.mem_map] at hD; obtain ⟨j, _, rfl⟩ := hD
      exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantConstAddCircuit _ _ _)
    · exact arityBounded_notSliceLayer _ _ _
    · exact hcarry_b
    · exact arityBounded_notSliceLayer _ _ _

end ClassicalQuantumAdder

end Papers.arxiv_2505_00701
