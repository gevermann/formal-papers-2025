module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjie Yang, Pingzhi Fan, Zhiguo Ding,
   Jingqiu Gao, "Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
   Analysis", arXiv:2505.01728 (v1), https://arxiv.org/abs/2505.01728. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_01728/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# System Model for ALOHA-based URA with Index Modulation

This file formalizes Section II (Eqs. (1)–(8), Fig. 1, and Table I) of *Improved ALOHA-based
URA with Index Modulation: Efficient Decoding and Analysis* (`arXiv:2505.01728v1`).

## Main declarations

* `imBitLength`, `pilotCodewordLength`, `bpskDataLength`, `channelUseCount`,
  `transmissionRate`, `normalizedLoad`: system dimension parameters and rates from Eqs. (4)–(7)
  and Table I.
* `bitsToNat`, `natToBits`, `pilotIndex`: binary-vector/natural conversions and compressed-sensing
  pilot indexing from Eq. (1) and Eq. (12).
* `bpskMod`, `bpskDemod`: antipodal BPSK modulation and hard-decision demodulation from Eq. (2).
* `concatCodeword`: concatenation of the CS pilot and BPSK data symbols into a codeword of length
  `Lp + Lbd` from Eq. (3).
* `IsAccessPattern`, `accessPatternVec`, `accessPatternPool`, `imToAccessPattern`: $K$-sparse
  binary access pattern sequences of length $N_{\mathrm{slot}}$ and the canonical access pattern
  pool $\mathbf{H}$ from Eq. (5).
* `spreadSignal`, `encodeUserCodeword`, `encodeUserSignal`: Kronecker spreading
  $\mathbf{s}_u^{AP} \otimes \mathbf{c}_u$ via `Matrix.kronecker` (`⊗ₖ`) and `finProdFinEquiv`,
  and the full IM-URA single-user encoder from Eqs. (1)–(7).
* `mimoReceivedSignal`, `subSlotSlice`, `subSlotSlice_mimoReceivedSignal`: the MIMO uplink
  received signal matrix $\mathbf{Y} \in \mathbb{C}^{M \times N_{\mathrm{cu}}}$ and per-sub-slot
  slice decomposition $\mathbf{Y}_{n_s}$ from Eq. (8).
* `encodeUserSignal_injective`: injectivity of single-user encoding under distinct pilot codebook
  columns and distinct access patterns.

## Source correspondence

* Section II, Eqs. (1)–(8), Fig. 1, Table I of
  `arXiv:2505.01728v1`.

## Formalization Notes

* None in Section II; note that Eq. (6) writes $L_{bd} = L_{bs} - L_{bp} - L_{bI}$ while
  Section II text and Section VI / Table I write $L_{bd} = L_{bs} + 1 - L_{bp} - L_{bI}$ so
  that $L_p + L_{bd} = L_{bs} + 1$ with $L_p = L_{bp} + L_{bI}$. We formalize the consistent
  formula `bpskDataLength lbs lbp lbI = lbs + 1 - lbp - lbI` matching Table I.
-/

public section

namespace Papers.arxiv_2505_01728

open scoped Kronecker

/-! ### System Parameters and Index Modulation Capacity (Eqs. (4)–(7), Table I) -/

/-- Number of information bits conveyed by index modulation, defined as
`⌊log₂ (nSlot.choose k)⌋` (with `Nat.log 2 0 = 0`). -/
def imBitLength (nSlot k : ℕ) : ℕ :=
  Nat.log 2 (nSlot.choose k)

theorem imBitLength_def (nSlot k : ℕ) : imBitLength nSlot k = Nat.log 2 (nSlot.choose k) := by
  rfl

/-- Length of the compressed-sensing pilot segment `lbp + lbI`. -/
def pilotCodewordLength (lbp lbI : ℕ) : ℕ :=
  lbp + lbI

theorem pilotCodewordLength_def (lbp lbI : ℕ) : pilotCodewordLength lbp lbI = lbp + lbI := by
  rfl

/-- Length of the BPSK data segment `lbs + 1 - lbp - lbI`. -/
def bpskDataLength (lbs lbp lbI : ℕ) : ℕ :=
  lbs + 1 - lbp - lbI

theorem bpskDataLength_def (lbs lbp lbI : ℕ) :
    bpskDataLength lbs lbp lbI = lbs + 1 - lbp - lbI := by
  rfl

/-- Total channel use consumption `nSlot * (lbs + 1)`. -/
def channelUseCount (nSlot lbs : ℕ) : ℕ :=
  nSlot * (lbs + 1)

theorem channelUseCount_def (nSlot lbs : ℕ) :
    channelUseCount nSlot lbs = nSlot * (lbs + 1) := by
  rfl

/-- Effective system transmission rate `na * lbs / (nSlot * (lbs + 1))`. -/
noncomputable def transmissionRate (na lbs nSlot : ℕ) : ℝ :=
  (na * lbs : ℝ) / (nSlot * (lbs + 1) : ℝ)

theorem transmissionRate_def (na lbs nSlot : ℕ) :
    transmissionRate na lbs nSlot = (na * lbs : ℝ) / (nSlot * (lbs + 1) : ℝ) := by
  rfl

/-- Normalized user load per sub-slot `na / nSlot`. -/
noncomputable def normalizedLoad (na nSlot : ℕ) : ℝ :=
  (na : ℝ) / (nSlot : ℝ)

theorem normalizedLoad_def (na nSlot : ℕ) :
    normalizedLoad na nSlot = (na : ℝ) / (nSlot : ℝ) := by
  rfl

/-- `2 ^ imBitLength nSlot k ≤ C(nSlot, k)` whenever `1 ≤ C(nSlot, k)` (i.e., `k ≤ nSlot`). -/
theorem two_pow_imBitLength_le_choose {nSlot k : ℕ} (h : 1 ≤ nSlot.choose k) :
    2 ^ imBitLength nSlot k ≤ nSlot.choose k := by
  rw [imBitLength_def]
  exact Nat.pow_log_le_self 2 (Nat.ne_of_gt h)

/-- `C(nSlot, k) < 2 ^ (imBitLength nSlot k + 1)` whenever `1 ≤ C(nSlot, k)`. -/
theorem choose_lt_two_pow_imBitLength_succ {nSlot k : ℕ} (h : 1 ≤ nSlot.choose k) :
    nSlot.choose k < 2 ^ (imBitLength nSlot k + 1) := by
  rw [imBitLength_def, ← Nat.log_lt_iff_lt_pow Nat.one_lt_two (Nat.ne_of_gt h)]
  exact Nat.lt_succ_self _

/-- Sum of the CS pilot length and BPSK data length equals the codeword length `lbs + 1`. -/
theorem pilotCodewordLength_add_bpskDataLength {lbs lbp lbI : ℕ} (h : lbp + lbI ≤ lbs + 1) :
    pilotCodewordLength lbp lbI + bpskDataLength lbs lbp lbI = lbs + 1 := by
  rw [pilotCodewordLength_def, bpskDataLength_def]
  omega

/-- Concrete evaluation of `imBitLength` at `(nSlot, k) = (33, 2)`. -/
theorem imBitLength_table1 : imBitLength 33 2 = 9 := by
  rw [imBitLength_def]
  have h528 : (33).choose 2 = 528 := by
    rw [Nat.choose_two_right]
  rw [h528]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

/-- Concrete evaluation of `pilotCodewordLength` at `(lbp, lbI) = (14, 9)`. -/
theorem pilotCodewordLength_table1 : pilotCodewordLength 14 9 = 23 := by
  rw [pilotCodewordLength_def]

/-- Concrete evaluation of `bpskDataLength` at `(lbs, lbp, lbI) = (70, 14, 9)`. -/
theorem bpskDataLength_table1 : bpskDataLength 70 14 9 = 48 := by
  rw [bpskDataLength_def]

/-- Concrete evaluation of `channelUseCount` at `(nSlot, lbs) = (33, 70)`. -/
theorem channelUseCount_table1 : channelUseCount 33 70 = 2343 := by
  rw [channelUseCount_def]

/-! ### Binary-to-Natural and Natural-to-Binary Conversions (Eq. (1), Eq. (12)) -/

/-- Little-endian decimal conversion `dec(b)` of a binary vector `b : Fin L → Fin 2`. -/
def bitsToNat {L : ℕ} (b : Fin L → Fin 2) : ℕ :=
  ∑ i : Fin L, (b i).val * 2 ^ i.val

theorem bitsToNat_def {L : ℕ} (b : Fin L → Fin 2) :
    bitsToNat b = ∑ i : Fin L, (b i).val * 2 ^ i.val := by
  rfl

/-- Inverse binary representation `bin(n)` of length `L`. -/
def natToBits (L n : ℕ) : Fin L → Fin 2 :=
  fun i ↦ ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩

theorem natToBits_def (L n : ℕ) :
    natToBits L n = fun i ↦ ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem natToBits_apply (L n : ℕ) (i : Fin L) :
    natToBits L n i = ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
  rfl

private theorem bitsToNat_cons {L : ℕ} (x : Fin 2) (b : Fin L → Fin 2) :
    bitsToNat (Fin.cons x b) = x.val + 2 * bitsToNat b := by
  rw [bitsToNat_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one]
  congr 1
  rw [bitsToNat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.cons_succ, Fin.val_succ, pow_succ']
  ring

private theorem natToBits_zero_apply {L : ℕ} (n : ℕ) :
    (natToBits (L + 1) n 0).val = n % 2 := by
  simp [natToBits_apply]

private theorem natToBits_succ_apply {L : ℕ} (n : ℕ) (i : Fin L) :
    natToBits (L + 1) n i.succ = natToBits L (n / 2) i := by
  apply Fin.ext
  simp [natToBits_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- Every binary vector of length `L` converts to a natural number strictly less than `2 ^ L`. -/
theorem bitsToNat_lt_two_pow {L : ℕ} (b : Fin L → Fin 2) : bitsToNat b < 2 ^ L := by
  induction L with
  | zero =>
    rw [bitsToNat_def, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | succ L ih =>
    obtain ⟨x, tl, rfl⟩ := Fin.exists_cons b
    rw [bitsToNat_cons, pow_succ']
    have hx : x.val < 2 := x.isLt
    have htl := ih tl
    omega

/-- `natToBits L` is a left inverse to `bitsToNat` on binary vectors of length `L`. -/
theorem natToBits_bitsToNat {L : ℕ} (b : Fin L → Fin 2) :
    natToBits L (bitsToNat b) = b := by
  induction L with
  | zero =>
    ext i
    exact i.elim0
  | succ L ih =>
    obtain ⟨x, tl, rfl⟩ := Fin.exists_cons b
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [natToBits_zero_apply, bitsToNat_cons, Fin.cons_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt x.isLt]
    · rw [natToBits_succ_apply, bitsToNat_cons, Fin.cons_succ]
      have hdiv : (x.val + 2 * bitsToNat tl) / 2 = bitsToNat tl := by
        have hx : x.val < 2 := x.isLt
        omega
      rw [hdiv, ih tl]

/-- `bitsToNat` is a left inverse to `natToBits L` on naturals strictly below `2 ^ L`. -/
theorem bitsToNat_natToBits {L n : ℕ} (hn : n < 2 ^ L) :
    bitsToNat (natToBits L n) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    rw [bitsToNat_def, Finset.univ_eq_empty, Finset.sum_empty]
  | succ L ih =>
    have hdiv : n / 2 < 2 ^ L := by
      rw [pow_succ'] at hn
      omega
    have hcons : natToBits (L + 1) n =
        Fin.cons (natToBits (L + 1) n 0) (fun i ↦ natToBits (L + 1) n i.succ) :=
      (Fin.cons_self_tail (natToBits (L + 1) n)).symm
    rw [hcons, bitsToNat_cons]
    have htail : (fun i : Fin L ↦ natToBits (L + 1) n i.succ) = natToBits L (n / 2) :=
      funext (natToBits_succ_apply n)
    rw [htail, ih hdiv, natToBits_zero_apply]
    omega

/-- `bitsToNat` is injective on `Fin L → Fin 2`. -/
theorem bitsToNat_injective {L : ℕ} : Function.Injective (@bitsToNat L) := by
  intro b₁ b₂ h
  have h' := congrArg (natToBits L) h
  simpa [natToBits_bitsToNat] using h'

/-- 0-indexed compressed-sensing pilot index `⟨bitsToNat bp, ·⟩ : Fin (2 ^ Lbp)`. -/
def pilotIndex {Lbp : ℕ} (bp : Fin Lbp → Fin 2) : Fin (2 ^ Lbp) :=
  ⟨bitsToNat bp, bitsToNat_lt_two_pow bp⟩

theorem pilotIndex_def {Lbp : ℕ} (bp : Fin Lbp → Fin 2) :
    (pilotIndex bp : ℕ) = bitsToNat bp := by
  rfl

/-- `pilotIndex` is injective on pilot bit vectors of length `Lbp`. -/
theorem pilotIndex_injective {Lbp : ℕ} : Function.Injective (@pilotIndex Lbp) := by
  intro b₁ b₂ h
  apply bitsToNat_injective
  exact congrArg Fin.val h

/-! ### BPSK Modulation and Demodulation (Eq. (2)) -/

/-- Antipodal BPSK modulation mapping `b i` to `2 * b i - 1`. -/
def bpskMod {L : ℕ} (b : Fin L → Fin 2) : Fin L → ℝ :=
  fun i ↦ 2 * (b i : ℝ) - 1

theorem bpskMod_def {L : ℕ} (b : Fin L → Fin 2) :
    bpskMod b = fun i ↦ 2 * (b i : ℝ) - 1 := by
  rfl

@[simp]
theorem bpskMod_apply {L : ℕ} (b : Fin L → Fin 2) (i : Fin L) :
    bpskMod b i = 2 * (b i : ℝ) - 1 := by
  rfl

/-- Hard-decision BPSK demodulation mapping nonnegative symbols to `1` and negative symbols
to `0`. -/
noncomputable def bpskDemod {L : ℕ} (s : Fin L → ℝ) : Fin L → Fin 2 :=
  fun i ↦ if 0 ≤ s i then 1 else 0

theorem bpskDemod_def {L : ℕ} (s : Fin L → ℝ) :
    bpskDemod s = fun i ↦ if 0 ≤ s i then 1 else 0 := by
  rfl

@[simp]
theorem bpskDemod_apply {L : ℕ} (s : Fin L → ℝ) (i : Fin L) :
    bpskDemod s i = if 0 ≤ s i then 1 else 0 := by
  rfl

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  obtain ⟨v, hv⟩ := x
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

/-- Equivalence of the affine BPSK formula `2 * b - 1` with the sign-based conditional expression
`(if b = 1 then 1 else -1)`. -/
theorem bpskMod_eq_ite {L : ℕ} (b : Fin L → Fin 2) (i : Fin L) :
    bpskMod b i = if b i = 1 then 1 else -1 := by
  rw [bpskMod_apply]
  rcases fin_two_cases (b i) with h | h <;> rw [h] <;> norm_num

/-- Every BPSK modulated symbol belongs to `{+1, -1}`. -/
theorem bpskMod_mem_pm_one {L : ℕ} (b : Fin L → Fin 2) (i : Fin L) :
    bpskMod b i = 1 ∨ bpskMod b i = -1 := by
  rw [bpskMod_eq_ite]
  split_ifs <;> simp

/-- Every BPSK modulated symbol squares to `1`. -/
theorem bpskMod_sq_one {L : ℕ} (b : Fin L → Fin 2) (i : Fin L) :
    (bpskMod b i) ^ 2 = 1 := by
  rcases bpskMod_mem_pm_one b i with h | h <;> rw [h] <;> norm_num

/-- Hard-decision BPSK demodulation recovers the input bit vector exactly. -/
@[simp]
theorem bpskDemod_bpskMod {L : ℕ} (b : Fin L → Fin 2) :
    bpskDemod (bpskMod b) = b := by
  ext i
  rw [bpskDemod_apply, bpskMod_eq_ite]
  rcases fin_two_cases (b i) with h | h <;> rw [h] <;> norm_num

/-- `bpskMod` is injective on `Fin L → Fin 2`. -/
theorem bpskMod_injective {L : ℕ} : Function.Injective (@bpskMod L) := by
  intro b₁ b₂ h
  have h' := congrArg bpskDemod h
  simpa [bpskDemod_bpskMod] using h'

/-! ### Codeword Concatenation, Access Pattern Pool, and Kronecker Spreading (Eqs. (3)–(7)) -/

/-- Concatenation of a complex CS pilot of length `Lp` and a real BPSK data vector of length
`Lbd` into a complex codeword of length `Lp + Lbd`. -/
def concatCodeword {Lp Lbd : ℕ} (a : Fin Lp → ℂ) (s : Fin Lbd → ℝ) :
    Fin (Lp + Lbd) → ℂ :=
  Fin.addCases a (fun i ↦ (s i : ℂ))

theorem concatCodeword_def {Lp Lbd : ℕ} (a : Fin Lp → ℂ) (s : Fin Lbd → ℝ) :
    concatCodeword a s = Fin.addCases a (fun i ↦ (s i : ℂ)) := by
  rfl

@[simp]
theorem concatCodeword_castAdd {Lp Lbd : ℕ} (a : Fin Lp → ℂ) (s : Fin Lbd → ℝ) (i : Fin Lp) :
    concatCodeword a s (Fin.castAdd Lbd i) = a i := by
  rw [concatCodeword_def]
  exact Fin.addCases_left i

@[simp]
theorem concatCodeword_natAdd {Lp Lbd : ℕ} (a : Fin Lp → ℂ) (s : Fin Lbd → ℝ) (j : Fin Lbd) :
    concatCodeword a s (Fin.natAdd Lp j) = (s j : ℂ) := by
  rw [concatCodeword_def]
  exact Fin.addCases_right j

/-- `concatCodeword` is injective as a binary operation on `(a, s)`. -/
theorem concatCodeword_injective2 {Lp Lbd : ℕ} :
    Function.Injective2 (@concatCodeword Lp Lbd) := by
  intro a₁ a₂ s₁ s₂ h
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have hi := congrFun h (Fin.castAdd Lbd i)
    simpa [concatCodeword_castAdd] using hi
  · have hj := congrFun h (Fin.natAdd Lp j)
    simp only [concatCodeword_natAdd] at hj
    exact Complex.ofReal_injective hj

/-- Predicate characterizing a `k`-sparse binary channel access pattern vector of length `nSlot`. -/
def IsAccessPattern (nSlot k : ℕ) (s : Fin nSlot → ℝ) : Prop :=
  (∀ j, s j = 0 ∨ s j = 1) ∧ (Finset.univ.filter fun j ↦ s j = 1).card = k

theorem isAccessPattern_iff (nSlot k : ℕ) (s : Fin nSlot → ℝ) :
    IsAccessPattern nSlot k s ↔
      (∀ j, s j = 0 ∨ s j = 1) ∧ (Finset.univ.filter fun j ↦ s j = 1).card = k :=
  Iff.rfl

/-- Indicator vector `Fin nSlot → ℝ` of a subset `S : Finset (Fin nSlot)` of sub-slots. -/
def accessPatternVec {nSlot : ℕ} (S : Finset (Fin nSlot)) : Fin nSlot → ℝ :=
  fun j ↦ if j ∈ S then 1 else 0

theorem accessPatternVec_def {nSlot : ℕ} (S : Finset (Fin nSlot)) :
    accessPatternVec S = fun j ↦ if j ∈ S then 1 else 0 := by
  rfl

@[simp]
theorem accessPatternVec_apply {nSlot : ℕ} (S : Finset (Fin nSlot)) (j : Fin nSlot) :
    accessPatternVec S j = if j ∈ S then 1 else 0 := by
  rfl

/-- `accessPatternVec` is injective on `Finset (Fin nSlot)`. -/
theorem accessPatternVec_injective {nSlot : ℕ} :
    Function.Injective (@accessPatternVec nSlot) := by
  intro S₁ S₂ h
  ext j
  have hj := congrFun h j
  simp only [accessPatternVec_apply] at hj
  by_cases h₁ : j ∈ S₁ <;> by_cases h₂ : j ∈ S₂ <;> simp [h₁, h₂] at hj ⊢

/-- `accessPatternVec S` satisfies `IsAccessPattern nSlot k` whenever `S.card = k`. -/
theorem isAccessPattern_accessPatternVec {nSlot k : ℕ} {S : Finset (Fin nSlot)}
    (hS : S.card = k) :
    IsAccessPattern nSlot k (accessPatternVec S) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [accessPatternVec_apply]
    split_ifs <;> simp
  · have hfilt : (Finset.univ.filter fun j ↦ accessPatternVec S j = 1) = S := by
      ext j
      simp [accessPatternVec_apply]
    rw [hfilt, hS]

/-- The squared Euclidean norm `∑ j, (accessPatternVec S j) ^ 2` equals `S.card`. -/
theorem accessPatternVec_sum_sq {nSlot : ℕ} (S : Finset (Fin nSlot)) :
    ∑ j : Fin nSlot, (accessPatternVec S j) ^ 2 = (S.card : ℝ) := by
  have hterm : ∀ j : Fin nSlot, (accessPatternVec S j) ^ 2 = if j ∈ S then (1 : ℝ) else 0 := by
    intro j
    rw [accessPatternVec_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem card_powersetCard_fin (nSlot k : ℕ) :
    (Finset.univ.powersetCard k : Finset (Finset (Fin nSlot))).card = nSlot.choose k := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical access pattern pool `Matrix (Fin (nSlot.choose k)) (Fin nSlot) ℝ`, whose rows
are the `k`-sparse access pattern vectors indexed via `Finset.equivFinOfCardEq`. -/
noncomputable def accessPatternPool (nSlot k : ℕ) :
    Matrix (Fin (nSlot.choose k)) (Fin nSlot) ℝ :=
  Matrix.of fun r j ↦
    accessPatternVec
      (((Finset.univ.powersetCard k).equivFinOfCardEq (card_powersetCard_fin nSlot k)).symm r).1 j

/-- Every row of `accessPatternPool nSlot k` is a `k`-sparse binary access pattern. -/
theorem accessPatternPool_row_isAccessPattern (nSlot k : ℕ) (r : Fin (nSlot.choose k)) :
    IsAccessPattern nSlot k ((accessPatternPool nSlot k).row r) := by
  have hrow : (accessPatternPool nSlot k).row r =
      accessPatternVec
        (((Finset.univ.powersetCard k).equivFinOfCardEq
          (card_powersetCard_fin nSlot k)).symm r).1 := by
    ext j
    simp [accessPatternPool, Matrix.row, Matrix.of_apply]
  rw [hrow]
  have hmem :=
    (((Finset.univ.powersetCard k).equivFinOfCardEq (card_powersetCard_fin nSlot k)).symm r).2
  rw [Finset.mem_powersetCard] at hmem
  exact isAccessPattern_accessPatternVec hmem.2

/-- Distinct row indices in `accessPatternPool nSlot k` yield distinct access pattern rows. -/
theorem accessPatternPool_row_injective (nSlot k : ℕ) :
    Function.Injective (fun r : Fin (nSlot.choose k) ↦ (accessPatternPool nSlot k).row r) := by
  intro r₁ r₂ h
  have hvec : accessPatternVec
      (((Finset.univ.powersetCard k).equivFinOfCardEq
        (card_powersetCard_fin nSlot k)).symm r₁).1 =
      accessPatternVec
      (((Finset.univ.powersetCard k).equivFinOfCardEq
        (card_powersetCard_fin nSlot k)).symm r₂).1 := by
    ext j
    simpa [accessPatternPool, Matrix.row, Matrix.of_apply] using congrFun h j
  have hset := accessPatternVec_injective hvec
  exact ((Finset.univ.powersetCard k).equivFinOfCardEq
    (card_powersetCard_fin nSlot k)).symm.injective (Subtype.ext hset)

/-- Mapping an IM bit vector `bI : Fin (imBitLength nSlot k) → Fin 2` to the row of
`accessPatternPool nSlot k` indexed by `bitsToNat bI`. -/
noncomputable def imToAccessPattern {nSlot k : ℕ} (hk : k ≤ nSlot)
    (bI : Fin (imBitLength nSlot k) → Fin 2) : Fin nSlot → ℝ :=
  let hle : 2 ^ imBitLength nSlot k ≤ nSlot.choose k :=
    two_pow_imBitLength_le_choose (Nat.choose_pos hk)
  let idx : Fin (nSlot.choose k) :=
    ⟨bitsToNat bI, Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow bI) hle⟩
  (accessPatternPool nSlot k).row idx

/-- Every IM-encoded access pattern vector satisfies `IsAccessPattern nSlot k`. -/
theorem imToAccessPattern_isAccessPattern {nSlot k : ℕ} (hk : k ≤ nSlot)
    (bI : Fin (imBitLength nSlot k) → Fin 2) :
    IsAccessPattern nSlot k (imToAccessPattern hk bI) := by
  dsimp only [imToAccessPattern]
  exact accessPatternPool_row_isAccessPattern nSlot k _

/-- `imToAccessPattern` is injective on IM bit vectors of length `imBitLength nSlot k`. -/
theorem imToAccessPattern_injective {nSlot k : ℕ} (hk : k ≤ nSlot) :
    Function.Injective (@imToAccessPattern nSlot k hk) := by
  intro b₁ b₂ h
  have hrow := accessPatternPool_row_injective nSlot k h
  exact bitsToNat_injective (congrArg Fin.val hrow)

/-- Kronecker spreading of `sAP : Fin nSlot → ℂ` and `c : Fin Lc → ℂ`, realized via
`Matrix.kronecker` (`⊗ₖ`) on row matrices and `finProdFinEquiv.symm`. -/
def spreadSignal {nSlot Lc : ℕ} (sAP : Fin nSlot → ℂ) (c : Fin Lc → ℂ) :
    Fin (nSlot * Lc) → ℂ :=
  fun k ↦ (Matrix.replicateRow Unit sAP ⊗ₖ Matrix.replicateRow Unit c)
    ((), ()) (finProdFinEquiv.symm k)

theorem spreadSignal_def {nSlot Lc : ℕ} (sAP : Fin nSlot → ℂ) (c : Fin Lc → ℂ) :
    spreadSignal sAP c = fun k ↦
      (Matrix.replicateRow Unit sAP ⊗ₖ Matrix.replicateRow Unit c)
        ((), ()) (finProdFinEquiv.symm k) := by
  rfl

@[simp]
theorem spreadSignal_apply {nSlot Lc : ℕ} (sAP : Fin nSlot → ℂ) (c : Fin Lc → ℂ)
    (ns : Fin nSlot) (l : Fin Lc) :
    spreadSignal sAP c (finProdFinEquiv (ns, l)) = sAP ns * c l := by
  rw [spreadSignal_def]
  simp [Matrix.replicateRow_apply]

/-- `spreadSignal` is injective on pairs `(sAP, c)` when `sAP₂` takes values in `{0, 1}`,
`sAP₁` has at least one active sub-slot (`∃ ns, sAP₁ ns = 1`), and `c₁` is nonzero. -/
theorem spreadSignal_injective_of_binary {nSlot Lc : ℕ}
    {sAP₁ sAP₂ : Fin nSlot → ℂ} {c₁ c₂ : Fin Lc → ℂ}
    (hb₂ : ∀ ns, sAP₂ ns = 0 ∨ sAP₂ ns = 1)
    (hs₁ : ∃ ns₁, sAP₁ ns₁ = 1)
    (hc₁ : c₁ ≠ 0)
    (h : spreadSignal sAP₁ c₁ = spreadSignal sAP₂ c₂) :
    sAP₁ = sAP₂ ∧ c₁ = c₂ := by
  have hpt : ∀ ns l, sAP₁ ns * c₁ l = sAP₂ ns * c₂ l := fun ns l ↦ by
    have := congrFun h (finProdFinEquiv (ns, l))
    simpa [spreadSignal_apply] using this
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hc₁
  obtain ⟨ns₁, hns₁⟩ := hs₁
  have hns₁_eq : sAP₂ ns₁ = 1 := by
    rcases hb₂ ns₁ with h0 | h1
    · exfalso
      have := hpt ns₁ l₀
      rw [hns₁, one_mul, h0, zero_mul] at this
      exact hl₀ this
    · exact h1
  have hc : c₁ = c₂ := by
    ext l
    have := hpt ns₁ l
    rwa [hns₁, hns₁_eq, one_mul, one_mul] at this
  subst hc
  refine ⟨funext fun ns ↦ ?_, rfl⟩
  have hns := hpt ns l₀
  exact mul_right_cancel₀ hl₀ hns

/-- Complete single-user codeword `Fin (Lp + Lbd) → ℂ` constructed from the common CS pilot
codebook `A`, pilot bits `bp`, and BPSK data bits `bd`. -/
def encodeUserCodeword {Lp Lbp Lbd : ℕ}
    (A : Matrix (Fin Lp) (Fin (2 ^ Lbp)) ℂ)
    (bp : Fin Lbp → Fin 2) (bd : Fin Lbd → Fin 2) :
    Fin (Lp + Lbd) → ℂ :=
  concatCodeword (A.col (pilotIndex bp)) (bpskMod bd)

theorem encodeUserCodeword_def {Lp Lbp Lbd : ℕ}
    (A : Matrix (Fin Lp) (Fin (2 ^ Lbp)) ℂ)
    (bp : Fin Lbp → Fin 2) (bd : Fin Lbd → Fin 2) :
    encodeUserCodeword A bp bd = concatCodeword (A.col (pilotIndex bp)) (bpskMod bd) := by
  rfl

/-- Complete single-user transmitted signal of length `nSlot * (Lp + Lbd)` from the three bit
streams `(bp, bd, bI)`. -/
noncomputable def encodeUserSignal {Lp Lbp Lbd nSlot k : ℕ} (hk : k ≤ nSlot)
    (A : Matrix (Fin Lp) (Fin (2 ^ Lbp)) ℂ)
    (bp : Fin Lbp → Fin 2) (bd : Fin Lbd → Fin 2)
    (bI : Fin (imBitLength nSlot k) → Fin 2) :
    Fin (nSlot * (Lp + Lbd)) → ℂ :=
  spreadSignal (fun ns ↦ (imToAccessPattern hk bI ns : ℂ)) (encodeUserCodeword A bp bd)

theorem encodeUserSignal_def {Lp Lbp Lbd nSlot k : ℕ} (hk : k ≤ nSlot)
    (A : Matrix (Fin Lp) (Fin (2 ^ Lbp)) ℂ)
    (bp : Fin Lbp → Fin 2) (bd : Fin Lbd → Fin 2)
    (bI : Fin (imBitLength nSlot k) → Fin 2) :
    encodeUserSignal hk A bp bd bI =
      spreadSignal (fun ns ↦ (imToAccessPattern hk bI ns : ℂ)) (encodeUserCodeword A bp bd) := by
  rfl

/-- Single-user noiseless encoder injectivity: if the pilot codebook columns are pairwise distinct,
`1 ≤ k ≤ nSlot`, and `1 ≤ Lbd` (so the BPSK payload is nonempty and nonzero), then
`encodeUserSignal` is injective in `(bp, bd, bI)`. -/
theorem encodeUserSignal_injective {Lp Lbp Lbd nSlot k : ℕ}
    (hkpos : 1 ≤ k) (hk : k ≤ nSlot) (hLbd : 1 ≤ Lbd)
    {A : Matrix (Fin Lp) (Fin (2 ^ Lbp)) ℂ} (hA : Function.Injective A.col)
    {bp₁ bp₂ : Fin Lbp → Fin 2} {bd₁ bd₂ : Fin Lbd → Fin 2}
    {bI₁ bI₂ : Fin (imBitLength nSlot k) → Fin 2}
    (h : encodeUserSignal hk A bp₁ bd₁ bI₁ = encodeUserSignal hk A bp₂ bd₂ bI₂) :
    bp₁ = bp₂ ∧ bd₁ = bd₂ ∧ bI₁ = bI₂ := by
  have hap₁ := imToAccessPattern_isAccessPattern hk bI₁
  have hap₂ := imToAccessPattern_isAccessPattern hk bI₂
  have hb₂ : ∀ ns, (imToAccessPattern hk bI₂ ns : ℂ) = 0 ∨
      (imToAccessPattern hk bI₂ ns : ℂ) = 1 := by
    intro ns
    rcases hap₂.1 ns with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hs₁ : ∃ ns₁, (imToAccessPattern hk bI₁ ns₁ : ℂ) = 1 := by
    have hcard : 0 < (Finset.univ.filter fun j ↦ imToAccessPattern hk bI₁ j = 1).card := by
      rw [hap₁.2]
      exact hkpos
    obtain ⟨ns₁, hns₁⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_filter] at hns₁
    exact ⟨ns₁, by simp [hns₁.2]⟩
  have hc₁ : encodeUserCodeword A bp₁ bd₁ ≠ 0 := by
    intro hz
    let j₀ : Fin Lbd := ⟨0, hLbd⟩
    have hj := congrFun hz (Fin.natAdd Lp j₀)
    rw [encodeUserCodeword_def, concatCodeword_natAdd, Pi.zero_apply] at hj
    have hre := congrArg Complex.re hj
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hsq := bpskMod_sq_one bd₁ j₀
    rw [hre] at hsq
    norm_num at hsq
  rw [encodeUserSignal_def, encodeUserSignal_def] at h
  obtain ⟨hsAP, hc⟩ := spreadSignal_injective_of_binary hb₂ hs₁ hc₁ h
  have hbI_eq : bI₁ = bI₂ := by
    apply imToAccessPattern_injective hk
    ext ns
    exact Complex.ofReal_injective (congrFun hsAP ns)
  rw [encodeUserCodeword_def, encodeUserCodeword_def] at hc
  obtain ⟨hcol, hbpsk⟩ := concatCodeword_injective2 hc
  have hbp_eq : bp₁ = bp₂ := pilotIndex_injective (hA hcol)
  have hbd_eq : bd₁ = bd₂ := bpskMod_injective hbpsk
  exact ⟨hbp_eq, hbd_eq, hbI_eq⟩

/-! ### MIMO Uplink Received Signal and Per-Sub-Slot Slice Decomposition (Eq. (8)) -/

/-- MIMO uplink received signal `∑ u, Matrix.vecMulVec (g u) (x u) + noise`. -/
def mimoReceivedSignal {M Na nSlot Lc : ℕ}
    (g : Fin Na → Fin M → ℂ) (x : Fin Na → Fin (nSlot * Lc) → ℂ)
    (noise : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) :
    Matrix (Fin M) (Fin (nSlot * Lc)) ℂ :=
  (∑ u : Fin Na, Matrix.vecMulVec (g u) (x u)) + noise

theorem mimoReceivedSignal_def {M Na nSlot Lc : ℕ}
    (g : Fin Na → Fin M → ℂ) (x : Fin Na → Fin (nSlot * Lc) → ℂ)
    (noise : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) :
    mimoReceivedSignal g x noise =
      (∑ u : Fin Na, Matrix.vecMulVec (g u) (x u)) + noise := by
  rfl

/-- Extraction of the `ns`-th sub-slot matrix slice `Matrix (Fin M) (Fin Lc) ℂ` from the full
received signal `Matrix (Fin M) (Fin (nSlot * Lc)) ℂ`. -/
def subSlotSlice {M nSlot Lc : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) (ns : Fin nSlot) :
    Matrix (Fin M) (Fin Lc) ℂ :=
  Matrix.of fun m l ↦ Y m (finProdFinEquiv (ns, l))

theorem subSlotSlice_def {M nSlot Lc : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) (ns : Fin nSlot) :
    subSlotSlice Y ns = Matrix.of fun m l ↦ Y m (finProdFinEquiv (ns, l)) := by
  rfl

@[simp]
theorem subSlotSlice_apply {M nSlot Lc : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) (ns : Fin nSlot) (m : Fin M) (l : Fin Lc) :
    subSlotSlice Y ns m l = Y m (finProdFinEquiv (ns, l)) := by
  rfl

/-- Per-sub-slot decomposition of the MIMO uplink signal: the `ns`-th sub-slot slice equals
`∑ u, sAP u ns • Matrix.vecMulVec (g u) (c u) + subSlotSlice noise ns`. -/
theorem subSlotSlice_mimoReceivedSignal {M Na nSlot Lc : ℕ}
    (g : Fin Na → Fin M → ℂ) (sAP : Fin Na → Fin nSlot → ℂ)
    (c : Fin Na → Fin Lc → ℂ)
    (noise : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) (ns : Fin nSlot) :
    subSlotSlice
        (mimoReceivedSignal g (fun u ↦ spreadSignal (sAP u) (c u)) noise) ns =
      (∑ u : Fin Na, sAP u ns • Matrix.vecMulVec (g u) (c u)) +
        subSlotSlice noise ns := by
  ext m l
  simp only [subSlotSlice_apply, mimoReceivedSignal_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, spreadSignal_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

end Papers.arxiv_2505_01728
