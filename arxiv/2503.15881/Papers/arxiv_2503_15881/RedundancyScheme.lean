module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sharuvan, Ahmed Naufal Abdul Hadee,
   "Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data",
   arXiv:2503.15881, https://arxiv.org/abs/2503.15881, DOI:
   https://doi.org/10.1109/ICEST65883.2025.11428699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2503_15881.Fletcher16
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Layer Logical Data Redundancy and Recovery Scheme (Sections III.B, IV.A–B)

This module formalizes the two-layer logical redundancy architecture (parity blocks + sequential
checksum blocks), XOR parity error detection/cancellation properties, Regen header format
(Table 4), redundant data size accounting (Table 3), and Algorithm 2's brute-force combination
search recovery procedure from Sharuvan and Abdul Hadee (`arXiv:2503.15881`, `paper.md`
lines 105–165, 187, 210–408).

## Main definitions

- `Papers.arxiv_2503_15881.parityBlockLen`, `checksumBlockCount`, `lastChecksumBlockLen` —
  Data blob partitioning into `p` parity blocks of length `⌊l / p⌋` and `⌈pbl / cbl⌉` checksum
  blocks per parity block (`paper.md` lines 119–122, 272–281, 330–332).
- `Papers.arxiv_2503_15881.redundantDataBits` — Redundant bit budget `q * c + d / p`
  (`paper.md` lines 155–157, 187, Table 3).
- `Papers.arxiv_2503_15881.regenHeaderBytes` — Exact 11-byte unsigned big-endian Regen file
  header (`paper.md` lines 232–245, Table 4).
- `Papers.arxiv_2503_15881.xorParity`, `parityErrorMask`, `applyBitFlips` — Bitwise XOR parity
  and bit-flip error model on `Cslib.BitString m`.
- `Papers.arxiv_2503_15881.nonemptySubsets`, `orderedCombs`, `recoverBlock`, `recoverSlice` —
  Algorithm 2's descending-cardinality combination search and two-phase failed-slice deferral
  (`paper.md` lines 113, 159–162, 315–408).
- `Papers.arxiv_2503_15881.fletcher16Bits` — Concrete Fletcher-16 checksum on byte-aligned
  bitstrings `Cslib.BitString (8 * k)`.

## Main results

- `Papers.arxiv_2503_15881.lastChecksumBlockLen_spec` — Exact partition of each parity block into
  checksum blocks (`1 ≤ lcbl ≤ cbl` and total length equals `pbl`).
- `Papers.arxiv_2503_15881.table3_redundantDataBits` — Exact verification of all 8 rows of
  Table 3 (`paper.md` lines 216–223).
- `Papers.arxiv_2503_15881.mem_parityErrorMask_iff_odd` — A bit offset exhibits a parity mismatch
  iff an odd number of pairing blocks suffered an error at that bit offset.
- `Papers.arxiv_2503_15881.two_bit_same_index_undetected_by_xorParity` — Two bit errors at the
  same index in distinct parity blocks cancel in XOR parity (`paper.md` line 107).
- `Papers.arxiv_2503_15881.single_block_xor_recovery` — Exact XOR reconstruction when at most
  one pairing block is corrupted (`paper.md` line 109).
- `Papers.arxiv_2503_15881.card_nonemptySubsets` — The combination set size for `n` faulty bit
  indices equals `2 ^ n - 1` (`paper.md` line 113, Table 1).
- `Papers.arxiv_2503_15881.recoverSlice_exact_of_no_collision` — Exact recovery of a slice of `p`
  pairing blocks (including simultaneous faults in multiple parity blocks) under disjoint error
  bit offsets and no checksum collision on the discrepancy mask.
- `Papers.arxiv_2503_15881.parity_collision_unreachable` — Same-offset multi-block parity
  collisions hide the colliding bit index from `bbits`, preventing combination-search recovery
  (`paper.md` line 164).
- `Papers.arxiv_2503_15881.recoverSlice_unchanged_of_failed_block` — Two-phase deferral leaves
  the slice unmodified whenever any pairing block fails recovery
  (`paper.md` lines 161–162, 396–407).
- `Papers.arxiv_2503_15881.recoverSlice_fletcher16_exact_of_card_le_two` — Unconditional
  deterministic exact recovery with genuine Fletcher-16 for any slice of byte length `k ≤ 255`
  suffering at most 2 bit errors at distinct bit offsets across arbitrary parity blocks.
- `Papers.arxiv_2503_15881.recoverSlice_two_blocks_nonvacuity` — Concrete non-degenerate witness
  with `p = 5` parity blocks and 64-byte (`512`-bit) checksum blocks recovering simultaneous errors
  across two distinct parity blocks.
-/

public section

namespace Papers.arxiv_2503_15881

open Cslib Cslib.Crypto

/-! ### Block Partitioning, Table 3 Redundant Size, and Table 4 File Header -/

/-- Parity block length `⌊l / p⌋` in bytes (`paper.md` lines 119, 272, 330). -/
def parityBlockLen (l p : ℕ) : ℕ :=
  l / p

/-- Number of checksum blocks per parity block `⌈pbl / cbl⌉` (`paper.md` lines 280, 331). -/
def checksumBlockCount (pbl cbl : ℕ) : ℕ :=
  (pbl + cbl - 1) / cbl

/-- Byte length of the final wrapped checksum block inside a parity block
(`paper.md` lines 122, 281, 332). -/
def lastChecksumBlockLen (pbl cbl : ℕ) : ℕ :=
  pbl - (checksumBlockCount pbl cbl - 1) * cbl

/-- Total redundant data size `(q * c) + (d / p)` in bits (`paper.md` lines 155–157, 187,
Table 3). -/
def redundantDataBits (d p c q : ℕ) : ℕ :=
  q * c + d / p

/-- Fixed 11-byte unsigned big-endian header of a `.regen` file (`paper.md` lines 232–245,
Table 4): ASCII `"REGEN"` (5 bytes), `uint16` version, `uint16` checksum block length, and
`uint16` parity block count. -/
def regenHeaderBytes (version cbl pb : ℕ) : List Byte :=
  let magic : List Byte :=
    [⟨82, by decide⟩, ⟨69, by decide⟩, ⟨71, by decide⟩, ⟨69, by decide⟩, ⟨78, by decide⟩]
  magic ++ (natToFixedBytesBE 2 version).toList ++ (natToFixedBytesBE 2 cbl).toList ++
    (natToFixedBytesBE 2 pb).toList

/-- The Regen file header always occupies exactly 11 bytes (Table 4, `paper.md` lines 239–242). -/
theorem regenHeaderBytes_length (version cbl pb : ℕ) :
    (regenHeaderBytes version cbl pb).length = 11 := by
  simp [regenHeaderBytes]

/-- The `p` parity blocks of length `⌊l / p⌋` cover at most `l` bytes and neglect strictly fewer
than `p` trailing bytes (`paper.md` line 119). -/
theorem parityBlockLen_bounds (l : ℕ) {p : ℕ} (hp : 0 < p) :
    p * parityBlockLen l p ≤ l ∧ l < p * (parityBlockLen l p + 1) := by
  unfold parityBlockLen
  constructor
  · exact Nat.mul_div_le l p
  · rw [mul_add, mul_one]
    have hmod := Nat.mod_lt l hp
    have hdiv := Nat.div_add_mod l p
    omega

/-- Exact partition identity for sequential checksum blocks within a parity block of positive
length (`paper.md` lines 121–122, 280–281). -/
theorem lastChecksumBlockLen_spec {pbl cbl : ℕ} (hpbl : 0 < pbl) (hcbl : 0 < cbl) :
    1 ≤ lastChecksumBlockLen pbl cbl ∧
      lastChecksumBlockLen pbl cbl ≤ cbl ∧
      (checksumBlockCount pbl cbl - 1) * cbl + lastChecksumBlockLen pbl cbl = pbl := by
  unfold lastChecksumBlockLen checksumBlockCount
  have h1 : 1 ≤ (pbl + cbl - 1) / cbl := by
    rw [Nat.le_div_iff_mul_le hcbl, one_mul]
    omega
  have hq : ((pbl + cbl - 1) / cbl - 1) * cbl < pbl := by
    have hdiv : ((pbl + cbl - 1) / cbl) * cbl + (pbl + cbl - 1) % cbl = pbl + cbl - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (pbl + cbl - 1) cbl
    have hmod := Nat.mod_lt (pbl + cbl - 1) hcbl
    have hsub : ((pbl + cbl - 1) / cbl - 1) * cbl + cbl = ((pbl + cbl - 1) / cbl) * cbl := by
      cases h : (pbl + cbl - 1) / cbl with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    omega
  have hle : pbl ≤ ((pbl + cbl - 1) / cbl) * cbl := by
    have hdiv : ((pbl + cbl - 1) / cbl) * cbl + (pbl + cbl - 1) % cbl = pbl + cbl - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (pbl + cbl - 1) cbl
    have hmod := Nat.mod_lt (pbl + cbl - 1) hcbl
    omega
  have hsub2 : ((pbl + cbl - 1) / cbl - 1) * cbl + cbl = ((pbl + cbl - 1) / cbl) * cbl := by
    cases h : (pbl + cbl - 1) / cbl with
    | zero => omega
    | succ k => simp [Nat.add_mul]
  omega

/-- Table 3 (`paper.md` lines 216–223): Exact verification of all 8 redundant data bit counts for
`d = 8 * 10 ^ 6` bits (1 MB) and `q = 16`-bit Fletcher-16 checksums. -/
theorem table3_redundantDataBits :
    redundantDataBits 8000000 2 15625 16 = 4250000 ∧
      redundantDataBits 8000000 2 7813 16 = 4125008 ∧
      redundantDataBits 8000000 5 15625 16 = 1850000 ∧
      redundantDataBits 8000000 5 7813 16 = 1725008 ∧
      redundantDataBits 8000000 10 15625 16 = 1050000 ∧
      redundantDataBits 8000000 10 7813 16 = 925008 ∧
      redundantDataBits 8000000 20 15625 16 = 650000 ∧
      redundantDataBits 8000000 20 7813 16 = 525008 := by
  decide

/-! ### XOR Parity Layer and Error Detection/Cancellation Properties -/

/-- Bitwise XOR parity across `p` parity blocks of width `m` bits (`paper.md` lines 107, 157),
defined via `Cslib.parity`. -/
def xorParity {p m : ℕ} (blocks : Fin p → BitString m) : BitString m :=
  fun k ↦ Cslib.parity p (fun i ↦ blocks i k)

/-- Indicator bitstring of a set of bit indices `mask : Finset (Fin m)`. -/
def maskBitString {m : ℕ} (mask : Finset (Fin m)) : BitString m :=
  fun k ↦ decide (k ∈ mask)

/-- Apply a bit-flip mask `mask` to a bitstring `block` via bitwise XOR (`+` in `BooleanRing`). -/
def applyBitFlips {m : ℕ} (block : BitString m) (mask : Finset (Fin m)) : BitString m :=
  block + maskBitString mask

/-- Set of bit positions `bbits` where the stored XOR parity disagrees with the recomputed XOR
parity (`paper.md` lines 159, 366–375). -/
def parityErrorMask {m : ℕ} (stored computed : BitString m) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ stored k ≠ computed k

/-- Applying a bit-flip mask flips bit `k` iff `k ∈ mask`. -/
theorem applyBitFlips_apply {m : ℕ} (block : BitString m) (mask : Finset (Fin m)) (k : Fin m) :
    applyBitFlips block mask k = (block k ^^ decide (k ∈ mask)) := by
  change (block k + decide (k ∈ mask)) = _
  cases block k <;> cases decide (k ∈ mask) <;> decide

/-- Applying the empty mask leaves a bitstring unchanged. -/
@[simp]
theorem applyBitFlips_empty {m : ℕ} (block : BitString m) :
    applyBitFlips block ∅ = block := by
  ext k
  rw [applyBitFlips_apply]
  simp

/-- Applying two bit-flip masks sequentially equals applying their symmetric difference. -/
theorem applyBitFlips_applyBitFlips {m : ℕ} (block : BitString m) (s t : Finset (Fin m)) :
    applyBitFlips (applyBitFlips block s) t = applyBitFlips block (symmDiff s t) := by
  ext k
  rw [applyBitFlips_apply, applyBitFlips_apply, applyBitFlips_apply]
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;>
    cases block k <;> simp [Finset.mem_symmDiff, hs, ht]

/-- Applying the same bit-flip mask twice restores the original bitstring. -/
@[simp]
theorem applyBitFlips_self {m : ℕ} (block : BitString m) (mask : Finset (Fin m)) :
    applyBitFlips (applyBitFlips block mask) mask = block := by
  rw [applyBitFlips_applyBitFlips, symmDiff_self, Finset.bot_eq_empty, applyBitFlips_empty]

/-- Recovering the original bitstring from `applyBitFlips orig err` by flipping `mask` succeeds
iff `mask = err`. -/
theorem applyBitFlips_eq_iff {m : ℕ} (orig : BitString m) (err mask : Finset (Fin m)) :
    applyBitFlips (applyBitFlips orig err) mask = orig ↔ mask = err := by
  rw [applyBitFlips_applyBitFlips]
  constructor
  · intro h
    ext k
    have hk := congrFun h k
    rw [applyBitFlips_apply] at hk
    by_cases he : k ∈ err <;> by_cases hm : k ∈ mask <;>
      cases orig k <;> simp [Finset.mem_symmDiff, he, hm] at hk ⊢
  · intro h
    subst h
    simp [Finset.bot_eq_empty]

/-- XOR parity is linear under bitwise XOR (`paper.md` line 157). -/
theorem xorParity_add {p m : ℕ} (a b : Fin p → BitString m) :
    xorParity (a + b) = xorParity a + xorParity b := by
  ext k
  have hrhs : (xorParity a + xorParity b) k = (xorParity a k ^^ xorParity b k) := by
    change xorParity a k + xorParity b k = _
    cases xorParity a k <;> cases xorParity b k <;> decide
  rw [hrhs]
  exact Cslib.parityOn_add Finset.univ (fun i ↦ a i k) (fun i ↦ b i k)

private theorem parityOn_decide_eq_true_iff {ι : Type*} (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    Cslib.parityOn s (fun i ↦ decide (P i)) = true ↔ Odd (s.filter P).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Cslib.parityOn_empty]
  | insert a s ha ih =>
    rw [Cslib.parityOn_insert ha, Finset.filter_insert]
    by_cases hP : P a
    · have hnot : a ∉ s.filter P := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [hP, decide_true, Bool.true_xor, ↓reduceIte, Finset.card_insert_of_notMem hnot]
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih.not,
        Nat.not_odd_iff_even, Nat.odd_iff, Nat.even_iff]
      omega
    · simp only [hP, decide_false, Bool.false_xor, ↓reduceIte]
      exact ih

/-- Exact syndrome characterization: bit offset `k` appears in `parityErrorMask` iff an odd number
of pairing blocks experienced a bit flip at offset `k` (`paper.md` lines 107, 159). -/
theorem mem_parityErrorMask_iff_odd {p m : ℕ} (orig : Fin p → BitString m)
    (err : Fin p → Finset (Fin m)) (k : Fin m) :
    k ∈ parityErrorMask (xorParity orig) (xorParity fun i ↦ applyBitFlips (orig i) (err i)) ↔
      Odd (Finset.univ.filter fun i : Fin p ↦ k ∈ err i).card := by
  have hcorr : (fun i ↦ applyBitFlips (orig i) (err i)) =
      orig + fun i ↦ maskBitString (err i) := rfl
  rw [hcorr, xorParity_add]
  simp only [parityErrorMask, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : (xorParity orig k ≠ (xorParity orig + xorParity fun i ↦ maskBitString (err i)) k) ↔
      (xorParity (fun i ↦ maskBitString (err i)) k = true) := by
    change (xorParity orig k ≠ (xorParity orig k ^^ xorParity (fun i ↦ maskBitString (err i)) k)) ↔
      _
    cases xorParity orig k <;> cases xorParity (fun i ↦ maskBitString (err i)) k <;> decide
  rw [hne]
  exact parityOn_decide_eq_true_iff Finset.univ (fun i : Fin p ↦ k ∈ err i)

/-- Under pairwise-disjoint error bit positions across the `p` pairing blocks (no parity
collision), the parity error mask equals the exact union of all blocks' error sets. -/
theorem parityErrorMask_eq_biUnion_of_pairwiseDisjoint {p m : ℕ} (orig : Fin p → BitString m)
    (err : Fin p → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (err i₁) (err i₂)) :
    parityErrorMask (xorParity orig) (xorParity fun i ↦ applyBitFlips (orig i) (err i)) =
      Finset.univ.biUnion err := by
  ext k
  rw [mem_parityErrorMask_iff_odd, Finset.mem_biUnion]
  constructor
  · intro hodd
    have hpos : 0 < (Finset.univ.filter fun i : Fin p ↦ k ∈ err i).card := by
      rcases hodd with ⟨t, ht⟩; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, -, hki⟩
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ k ∈ err j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hkj
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hkj hki
      · rintro rfl
        exact hki
    rw [hfilt, Finset.card_singleton]
    exact odd_one

/-- Section III.B (`paper.md` line 107): A single-bit error at `(i₀, k)` is always detected by
XOR parity. -/
theorem single_bit_error_detected_by_xorParity {p m : ℕ} (orig : Fin p → BitString m)
    (i₀ : Fin p) (k : Fin m) :
    let err : Fin p → Finset (Fin m) := fun i ↦ if i = i₀ then {k} else ∅
    k ∈ parityErrorMask (xorParity orig) (xorParity fun i ↦ applyBitFlips (orig i) (err i)) := by
  intro err
  rw [mem_parityErrorMask_iff_odd]
  have hfilt : (Finset.univ.filter fun i : Fin p ↦ k ∈ err i) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, err]
    split_ifs with h <;> simp [h]
  rw [hfilt, Finset.card_singleton]
  exact odd_one

/-- Section III.B (`paper.md` line 107): Two bit errors at the same bit index `k` in two distinct
parity blocks `i₁ ≠ i₂` cancel out in XOR parity and are undetectable by parity data alone. -/
theorem two_bit_same_index_undetected_by_xorParity {p m : ℕ} (orig : Fin p → BitString m)
    {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) (k : Fin m) :
    let err : Fin p → Finset (Fin m) := fun i ↦ if i = i₁ ∨ i = i₂ then {k} else ∅
    xorParity (fun i ↦ applyBitFlips (orig i) (err i)) = xorParity orig := by
  intro err
  have hmask : parityErrorMask (xorParity orig)
      (xorParity fun i ↦ applyBitFlips (orig i) (err i)) = ∅ := by
    ext r
    rw [mem_parityErrorMask_iff_odd]
    simp only [Finset.notMem_empty, iff_false]
    by_cases hr : r = k
    · subst hr
      have hfilt : (Finset.univ.filter fun i : Fin p ↦ r ∈ err i) = {i₁, i₂} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, err]
        split_ifs with h <;> simp [h]
      rw [hfilt, Finset.card_pair hne]
      decide
    · have hfilt : (Finset.univ.filter fun i : Fin p ↦ r ∈ err i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, err]
        split_ifs <;> simp [hr]
      rw [hfilt, Finset.card_empty]
      decide
  ext r
  by_contra hne_r
  have hmem : r ∈ parityErrorMask (xorParity orig)
      (xorParity fun i ↦ applyBitFlips (orig i) (err i)) := by
    simp [parityErrorMask, Ne.symm hne_r]
  rw [hmask] at hmem
  exact Finset.notMem_empty r hmem

/-- Section III.B (`paper.md` line 107): XOR parity alone cannot identify which parity block was
corrupted: flipping bit `k` in block `i₁` produces the exact same XOR parity as flipping bit `k`
in any other block `i₂`. -/
theorem xorParity_nonidentifiable_of_two_blocks {p m : ℕ} (orig : Fin p → BitString m)
    (i₁ i₂ : Fin p) (k : Fin m) :
    xorParity (fun i ↦ applyBitFlips (orig i) (if i = i₁ then {k} else ∅)) =
      xorParity (fun i ↦ applyBitFlips (orig i) (if i = i₂ then {k} else ∅)) := by
  have h1 : ∀ i₀ : Fin p,
      xorParity (fun i ↦ applyBitFlips (orig i) (if i = i₀ then {k} else ∅)) =
        applyBitFlips (xorParity orig) {k} := by
    intro i₀
    ext r
    have hcorr : (fun i ↦ applyBitFlips (orig i) (if i = i₀ then {k} else ∅)) =
        orig + fun i ↦ maskBitString (if i = i₀ then {k} else ∅) := rfl
    rw [hcorr, xorParity_add]
    change (xorParity orig r ^^
      Cslib.parityOn Finset.univ
        (fun i ↦ decide (r ∈ if i = i₀ then ({k} : Finset (Fin m)) else ∅))) =
      (xorParity orig r ^^ decide (r ∈ ({k} : Finset (Fin m))))
    congr 1
    rw [Cslib.parityOn_eq_xor_erase (Finset.mem_univ i₀)]
    have hrest : Cslib.parityOn (Finset.univ.erase i₀)
        (fun i ↦ decide (r ∈ if i = i₀ then ({k} : Finset (Fin m)) else ∅)) = false := by
      have hcongr : Cslib.parityOn (Finset.univ.erase i₀)
          (fun i ↦ decide (r ∈ if i = i₀ then ({k} : Finset (Fin m)) else ∅)) =
          Cslib.parityOn (Finset.univ.erase i₀) (fun _ ↦ false) := by
        refine Cslib.parityOn_congr fun j hj ↦ ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hcongr]
      have hfalse : Cslib.parityOn (Finset.univ.erase i₀) (fun _ : Fin p ↦ false) = false := by
        induction (Finset.univ.erase i₀) using Finset.induction_on with
        | empty => exact Cslib.parityOn_empty _
        | insert a s ha ih => rw [Cslib.parityOn_insert ha, Bool.false_xor, ih]
      exact hfalse
    simp [hrest]
  rw [h1 i₁, h1 i₂]

/-- Section III.B (`paper.md` line 109): If at most one parity block `i₀` is erroneous and
identified, XORing the stored parity block with the remaining `p - 1` intact blocks reconstructs
`orig i₀` exactly. -/
theorem single_block_xor_recovery {p m : ℕ} (orig corr : Fin p → BitString m) (i₀ : Fin p)
    (hintact : ∀ i, i ≠ i₀ → corr i = orig i) :
    (fun k ↦ xorParity orig k ^^ Cslib.parityOn (Finset.univ.erase i₀) (fun i ↦ corr i k)) =
      orig i₀ := by
  ext k
  have herase : Cslib.parityOn (Finset.univ.erase i₀) (fun i ↦ corr i k) =
      Cslib.parityOn (Finset.univ.erase i₀) (fun i ↦ orig i k) := by
    refine Cslib.parityOn_congr fun j hj ↦ ?_
    rw [hintact j (Finset.mem_erase.mp hj).1]
  rw [herase]
  change (Cslib.parityOn Finset.univ (fun i ↦ orig i k) ^^
      Cslib.parityOn (Finset.univ.erase i₀) (fun i ↦ orig i k)) = orig i₀ k
  rw [Cslib.parityOn_eq_xor_erase (Finset.mem_univ i₀)]
  cases orig i₀ k <;> cases Cslib.parityOn (Finset.univ.erase i₀) (fun i ↦ orig i k) <;> decide

/-! ### Two-Layer Combination Search and Algorithm 2 Recovery -/

/-- Set of all non-empty subsets of `bbits`, modeling the combination search space
(`paper.md` lines 113, 159, 315). -/
def nonemptySubsets {m : ℕ} (bbits : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  bbits.powerset.erase ∅

/-- Section III.B (`paper.md` line 113) and Table 1: The combination set size for `n` faulty bit
indices equals `2 ^ n - 1`. -/
theorem card_nonemptySubsets {m : ℕ} (bbits : Finset (Fin m)) :
    (nonemptySubsets bbits).card = 2 ^ bbits.card - 1 := by
  rw [nonemptySubsets, Finset.card_erase_of_mem (Finset.empty_mem_powerset bbits),
    Finset.card_powerset]

/-- Canonical enumeration of `nonemptySubsets bbits` ordered from larger cardinality to smaller
cardinality (`paper.md` lines 159, 315: "in the order of more values to less values"). -/
noncomputable def orderedCombs {m : ℕ} (bbits : Finset (Fin m)) : List (Finset (Fin m)) :=
  ((List.range bbits.card).reverse).flatMap fun r ↦
    (bbits.powersetCard (r + 1)).toList

/-- `orderedCombs bbits` contains exactly the non-empty subsets of `bbits`. -/
theorem mem_orderedCombs_iff {m : ℕ} (bbits s : Finset (Fin m)) :
    s ∈ orderedCombs bbits ↔ s ∈ nonemptySubsets bbits := by
  simp only [orderedCombs, List.mem_flatMap, List.mem_reverse, List.mem_range,
    Finset.mem_toList, Finset.mem_powersetCard, nonemptySubsets, Finset.mem_erase,
    Finset.mem_powerset]
  constructor
  · rintro ⟨r, -, hs, hcard⟩
    refine ⟨?_, hs⟩
    intro h0
    subst h0
    simp at hcard
  · rintro ⟨hne, hs⟩
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle : s.card ≤ bbits.card := Finset.card_le_card hs
    exact ⟨s.card - 1, by omega, hs, by omega⟩

/-- `orderedCombs bbits` is sorted in non-increasing order of subset cardinality (`paper.md`
lines 159, 315). -/
theorem orderedCombs_pairwise_card_ge {m : ℕ} (bbits : Finset (Fin m)) :
    (orderedCombs bbits).Pairwise fun s t ↦ t.card ≤ s.card := by
  unfold orderedCombs
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro r _
    refine List.Pairwise.imp_of_mem (R := fun _ _ ↦ True) (fun {s t} hs ht _ ↦ ?_)
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ trivial)
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hs ht
    omega
  · have hrev : (List.range bbits.card).reverse.Pairwise fun r₁ r₂ ↦ r₂ < r₁ := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    refine hrev.imp fun {r₁ r₂} hlt s hs t ht ↦ ?_
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hs ht
    omega

/-- Algorithm 2 single-block recovery (`paper.md` lines 356–396): if the block's checksum already
matches `target`, return `some block`; otherwise search `orderedCombs bbits` in descending
cardinality order for the first combination whose flipped block matches `target`, returning `none`
when no combination matches. -/
noncomputable def recoverBlock {α : Type*} [DecidableEq α] {m : ℕ} (cs : BitString m → α)
    (bbits : Finset (Fin m)) (target : α) (block : BitString m) : Option (BitString m) :=
  if cs block = target then
    some block
  else
    ((orderedCombs bbits).find? fun mask ↦ decide (cs (applyBitFlips block mask) = target)).map
      fun mask ↦ applyBitFlips block mask

/-- Algorithm 2 slice-level recovery with two-phase failed-block deferral (`paper.md`
lines 161–162, 340–408): recover every pairing block in slice `j` using the slice parity
discrepancy mask `bbits`; if any block in the slice fails (`none`, recorded in `fbs`), commit no
writes to that slice and return `corr` unchanged. -/
noncomputable def recoverSlice {α : Type*} [DecidableEq α] {p m : ℕ} (cs : BitString m → α)
    (storedParity : BitString m) (storedChecksums : Fin p → α)
    (corr : Fin p → BitString m) : Fin p → BitString m :=
  let bbits := parityErrorMask storedParity (xorParity corr)
  let attempts : Fin p → Option (BitString m) :=
    fun i ↦ recoverBlock cs bbits (storedChecksums i) (corr i)
  if h : ∀ i, (attempts i).isSome then
    fun i ↦ (attempts i).get (h i)
  else
    corr

/-- Algorithm 2 exact recovery theorem (`paper.md` lines 113, 159–162, 340–408):
Suppose `p` pairing blocks suffer error masks `err : Fin p → Finset (Fin m)` with no parity
collision (`Pairwise Disjoint`) and no checksum collision among subsets of the slice error union
`bbits = ⋃ i, err i`. Then `recoverSlice` recovers the original pairing blocks `orig` identically,
even when multiple parity blocks are simultaneously corrupted in the same slice. -/
theorem recoverSlice_exact_of_no_collision {α : Type*} [DecidableEq α] {p m : ℕ}
    (cs : BitString m → α) (orig : Fin p → BitString m) (err : Fin p → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (err i₁) (err i₂))
    (hnocoll : ∀ i, ∀ mask ⊆ Finset.univ.biUnion err,
      cs (applyBitFlips (applyBitFlips (orig i) (err i)) mask) = cs (orig i) → mask = err i) :
    recoverSlice cs (xorParity orig) (fun i ↦ cs (orig i))
      (fun i ↦ applyBitFlips (orig i) (err i)) = orig := by
  set corr : Fin p → BitString m := fun i ↦ applyBitFlips (orig i) (err i)
  set bbits : Finset (Fin m) := parityErrorMask (xorParity orig) (xorParity corr)
  have hbbits : bbits = Finset.univ.biUnion err :=
    parityErrorMask_eq_biUnion_of_pairwiseDisjoint orig err hdisj
  have hblock : ∀ i, recoverBlock cs bbits (cs (orig i)) (corr i) = some (orig i) := by
    intro i
    unfold recoverBlock
    by_cases hmatch : cs (corr i) = cs (orig i)
    · have hempty : ∅ = err i := by
        apply hnocoll i ∅ (Finset.empty_subset _)
        simpa [corr] using hmatch
      simp only [hmatch, ↓reduceIte]
      simp [corr, ← hempty]
    · simp only [hmatch, ↓reduceIte]
      have herr_ne : err i ≠ ∅ := by
        intro h0
        apply hmatch
        simp [corr, h0]
      have herr_sub : err i ⊆ bbits := by
        rw [hbbits]
        exact Finset.subset_biUnion_of_mem err (Finset.mem_univ i)
      have herr_mem : err i ∈ orderedCombs bbits := by
        rw [mem_orderedCombs_iff, nonemptySubsets]
        exact Finset.mem_erase.mpr ⟨herr_ne, Finset.mem_powerset.mpr herr_sub⟩
      have hex : ∃ mask ∈ orderedCombs bbits,
          decide (cs (applyBitFlips (corr i) mask) = cs (orig i)) = true := by
        refine ⟨err i, herr_mem, ?_⟩
        simp [corr]
      obtain ⟨mask, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hmem_m := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      have hcs_m : cs (applyBitFlips (corr i) mask) = cs (orig i) := of_decide_eq_true hpred
      have hsub_m : mask ⊆ Finset.univ.biUnion err := by
        rw [← hbbits]
        exact Finset.mem_powerset.mp (Finset.mem_erase.mp ((mem_orderedCombs_iff _ _).mp hmem_m)).2
      have hmeq : mask = err i := hnocoll i mask hsub_m hcs_m
      rw [hfind, Option.map_some, hmeq]
      simp [corr]
  dsimp only [recoverSlice]
  have hsome : ∀ i, (recoverBlock cs bbits (cs (orig i)) (corr i)).isSome := fun i ↦ by
    rw [hblock i]; rfl
  rw [dite_eq_left hsome]
  ext i k
  have hbi : recoverBlock cs bbits (cs (orig i)) (corr i) = some (orig i) := hblock i
  change ((recoverBlock cs bbits (cs (orig i)) (corr i)).get (hsome i)) k = orig i k
  have hget : (recoverBlock cs bbits (cs (orig i)) (corr i)).get (hsome i) = orig i :=
    Option.some.inj ((Option.some_get (hsome i)).trans hbi)
  rw [hget]

/-- Section IV.A (`paper.md` line 164): When an even number of pairing blocks (e.g. two distinct
blocks) flip the same bit offset `r`, bit `r` cancels out of `bbits`, so no combination in
`orderedCombs bbits` can recover the original block `orig i₀`. -/
theorem parity_collision_unreachable {p m : ℕ} (orig : Fin p → BitString m)
    (err : Fin p → Finset (Fin m)) (i₀ : Fin p) (r : Fin m)
    (hr : r ∈ err i₀) (heven : Even (Finset.univ.filter fun i : Fin p ↦ r ∈ err i).card) :
    let corr := fun i ↦ applyBitFlips (orig i) (err i)
    let bbits := parityErrorMask (xorParity orig) (xorParity corr)
    r ∉ bbits ∧ ∀ mask ∈ orderedCombs bbits, applyBitFlips (corr i₀) mask ≠ orig i₀ := by
  intro corr bbits
  have hr_not : r ∉ bbits := by
    rw [mem_parityErrorMask_iff_odd]
    exact Nat.not_odd_iff_even.mpr heven
  refine ⟨hr_not, fun mask hmask heq ↦ ?_⟩
  have hmeq : mask = err i₀ := (applyBitFlips_eq_iff (orig i₀) (err i₀) mask).mp heq
  have hsub : mask ⊆ bbits :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp ((mem_orderedCombs_iff _ _).mp hmask)).2
  exact hr_not (hsub (hmeq ▸ hr))

/-- Algorithm 2 two-phase deferral safety (`paper.md` lines 161–162, 396–407): if any pairing block
in a slice fails to find a checksum match, `recoverSlice` writes no corrections to that slice. -/
theorem recoverSlice_unchanged_of_failed_block {α : Type*} [DecidableEq α] {p m : ℕ}
    (cs : BitString m → α) (storedParity : BitString m) (storedChecksums : Fin p → α)
    (corr : Fin p → BitString m) (i₀ : Fin p)
    (hfail : recoverBlock cs (parityErrorMask storedParity (xorParity corr))
      (storedChecksums i₀) (corr i₀) = none) :
    recoverSlice cs storedParity storedChecksums corr = corr := by
  unfold recoverSlice
  have hnot : ¬ ∀ i, (recoverBlock cs (parityErrorMask storedParity (xorParity corr))
      (storedChecksums i) (corr i)).isSome := by
    intro hall
    have h0 := hall i₀
    rw [hfail] at h0
    simp at h0
  simp [hnot]

/-! ### Concrete Fletcher-16 Instantiation and Unconditional 2-Bit Recovery -/

/-- Pack a byte-aligned bitstring `BitString (8 * k)` into `FixedBytes k` (little-endian bit
order within each byte, matching Algorithm 2 lines 370–384 `1 << (index % 8)`). -/
def bitStringToFixedBytes {k : ℕ} (x : BitString (8 * k)) : FixedBytes k :=
  fun pos ↦ ⟨∑ r : Fin 8, (x ⟨8 * pos.val + r.val, by omega⟩).toNat * 2 ^ r.val, by
    have hle : ∑ r : Fin 8, (x ⟨8 * pos.val + r.val, by omega⟩).toNat * 2 ^ r.val ≤
        ∑ r : Fin 8, 2 ^ r.val := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      cases x ⟨8 * pos.val + r.val, by omega⟩ <;> simp
    have hsum : ∑ r : Fin 8, 2 ^ r.val = 255 := by decide
    omega⟩

/-- Concrete Fletcher-16 checksum on byte-aligned bitstrings `BitString (8 * k)`. -/
def fletcher16Bits {k : ℕ} (x : BitString (8 * k)) : ℕ :=
  fletcher16Fixed (bitStringToFixedBytes x)

private theorem testBit_sum_bits (f : Fin 8 → Bool) (r : Fin 8) :
    (∑ j : Fin 8, (f j).toNat * 2 ^ j.val).testBit r.val = f r := by
  have hrec : ∀ (n : ℕ) (g : ℕ → Bool) (t : ℕ), t < n →
      (∑ j ∈ Finset.range n, (g j).toNat * 2 ^ j).testBit t = g t := by
    intro n
    induction n with
    | zero => intro _ _ ht; omega
    | succ n ih =>
      intro g t ht
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have heven : ∑ x ∈ Finset.range n, (g (x + 1)).toNat * 2 ^ (x + 1) =
          2 * ∑ x ∈ Finset.range n, (g (x + 1)).toNat * 2 ^ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [heven]
      cases t with
      | zero =>
        rw [Nat.testBit_zero]
        cases g 0 <;> simp
      | succ t =>
        rw [Nat.testBit_succ]
        have hdiv : (2 * ∑ x ∈ Finset.range n, (g (x + 1)).toNat * 2 ^ x + (g 0).toNat) / 2 =
            ∑ x ∈ Finset.range n, (g (x + 1)).toNat * 2 ^ x := by
          cases g 0 <;> simp
          omega
        rw [hdiv]
        exact ih (fun x ↦ g (x + 1)) t (by omega)
  have hfin : ∑ j : Fin 8, (f j).toNat * 2 ^ j.val =
      ∑ j ∈ Finset.range 8, (if h : j < 8 then f ⟨j, h⟩ else false).toNat * 2 ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (if h : j < 8 then f ⟨j, h⟩ else false).toNat * 2 ^ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  rw [hfin, hrec 8 _ r.val r.isLt]
  simp [r.isLt]

private theorem bitStringToFixedBytes_applyBitFlips_singleton {k : ℕ} (x : BitString (8 * k))
    (idx : Fin (8 * k)) :
    bitStringToFixedBytes (applyBitFlips x {idx}) =
      flipByteAt (bitStringToFixedBytes x) ⟨idx.val / 8, by omega⟩ ⟨idx.val % 8, by omega⟩ := by
  ext pos
  by_cases hpos : pos = ⟨idx.val / 8, by omega⟩
  · subst hpos
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 8
    · have h1 := testBit_sum_bits
        (fun j : Fin 8 ↦ applyBitFlips x {idx} ⟨8 * (idx.val / 8) + j.val, by omega⟩) ⟨t, ht⟩
      have h2 := testBit_sum_bits
        (fun j : Fin 8 ↦ x ⟨8 * (idx.val / 8) + j.val, by omega⟩) ⟨t, ht⟩
      rw [flipByteAt_self, testBit_flipBitByte _ _ ht]
      change (∑ j : Fin 8,
          (applyBitFlips x {idx} ⟨8 * (idx.val / 8) + j.val, by omega⟩).toNat * 2 ^ j.val).testBit
          t =
        ((∑ j : Fin 8, (x ⟨8 * (idx.val / 8) + j.val, by omega⟩).toNat * 2 ^ j.val).testBit t ^^
          decide (t = idx.val % 8))
      rw [h1, h2, applyBitFlips_apply]
      congr 1
      by_cases hmod : t = idx.val % 8
      · subst hmod
        have hidx : (⟨8 * (idx.val / 8) + idx.val % 8, by omega⟩ : Fin (8 * k)) = idx := by
          ext; dsimp; omega
        simp [hidx]
      · have hidx : (⟨8 * (idx.val / 8) + t, by omega⟩ : Fin (8 * k)) ≠ idx := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        simp [hidx, hmod]
    · have hb1 := (bitStringToFixedBytes (applyBitFlips x {idx}) ⟨idx.val / 8, by omega⟩).isLt
      have hb2 := (flipByteAt (bitStringToFixedBytes x) ⟨idx.val / 8, by omega⟩
        ⟨idx.val % 8, by omega⟩ ⟨idx.val / 8, by omega⟩).isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) (by omega)))]
  · rw [flipByteAt_of_ne _ _ hpos]
    simp only [bitStringToFixedBytes]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hidx : (⟨8 * pos.val + r.val, by omega⟩ : Fin (8 * k)) ≠ idx := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      apply hpos
      ext
      dsimp
      omega
    rw [applyBitFlips_apply]
    simp [hidx]

/-- On any byte-aligned block of length `k ≤ 255` bytes, `fletcher16Bits` detects every nonempty
bit-flip mask of size `1` or `2`. -/
theorem fletcher16Bits_detects_card_one_or_two {k : ℕ} (hk : k ≤ 255) (x : BitString (8 * k))
    (s : Finset (Fin (8 * k))) (hne : s.Nonempty) (hcard : s.card ≤ 2) :
    fletcher16Bits (applyBitFlips x s) ≠ fletcher16Bits x := by
  have h12 : s.card = 1 ∨ s.card = 2 := by
    have := Finset.card_pos.mpr hne
    omega
  rcases h12 with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [fletcher16Bits, fletcher16Bits, bitStringToFixedBytes_applyBitFlips_singleton]
    exact fletcher16Fixed_detects_single_bit (bitStringToFixedBytes x) _ _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hpair : applyBitFlips x {a, b} = applyBitFlips (applyBitFlips x {a}) {b} := by
      rw [applyBitFlips_applyBitFlips]
      congr 1
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hra : r = a <;> by_cases hrb : r = b <;> simp [hra, hrb, hab, hab.symm]
    rw [fletcher16Bits, fletcher16Bits, hpair, bitStringToFixedBytes_applyBitFlips_singleton,
      bitStringToFixedBytes_applyBitFlips_singleton]
    apply fletcher16Fixed_detects_two_bits hk
    intro heq
    have hdiv : a.val / 8 = b.val / 8 := congrArg (fun p ↦ p.1.val) heq
    have hmod : a.val % 8 = b.val % 8 := congrArg (fun p ↦ p.2.val) heq
    exact hab (Fin.ext (by omega))

/-- Unconditional deterministic recovery theorem for Algorithm 2 with genuine Fletcher-16
(`paper.md` Sections IV.A–B): for any slice of byte length `k ≤ 255` (such as the 64-byte and
128-byte blocks of Table 2 and Section V) suffering at most 2 bit errors at distinct bit offsets
across arbitrary parity blocks, `recoverSlice fletcher16Bits` recovers `orig` with zero collision
assumptions. -/
theorem recoverSlice_fletcher16_exact_of_card_le_two {p k : ℕ} (hk : k ≤ 255)
    (orig : Fin p → BitString (8 * k)) (err : Fin p → Finset (Fin (8 * k)))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (err i₁) (err i₂))
    (hcard : (Finset.univ.biUnion err).card ≤ 2) :
    recoverSlice fletcher16Bits (xorParity orig) (fun i ↦ fletcher16Bits (orig i))
      (fun i ↦ applyBitFlips (orig i) (err i)) = orig := by
  apply recoverSlice_exact_of_no_collision fletcher16Bits orig err hdisj
  intro i mask hsub hcs
  by_contra hne
  rw [applyBitFlips_applyBitFlips] at hcs
  have hsymm_ne : (symmDiff (err i) mask).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0).symm
  have hsymm_sub : symmDiff (err i) mask ⊆ Finset.univ.biUnion err := by
    intro r hr
    rcases Finset.mem_symmDiff.mp hr with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.subset_biUnion_of_mem err (Finset.mem_univ i) h1
    · exact hsub h2
  have hsymm_card : (symmDiff (err i) mask).card ≤ 2 :=
    (Finset.card_le_card hsymm_sub).trans hcard
  exact fletcher16Bits_detects_card_one_or_two hk (orig i) (symmDiff (err i) mask)
    hsymm_ne hsymm_card hcs

/-- Section II (`paper.md` line 37) and Section III.A (`paper.md` line 94): In a Reed–Solomon
code with `n` data blocks and `m` parity blocks (`Fintype.card ι = n + m`) evaluated at distinct
points `α : ι → F`, any `n` surviving blocks from the `n + m` data and parity blocks uniquely
determine the entire codeword (`Cslib.Code.reedSolomon` MDS erasure-reconstruction property). -/
theorem parchive_reedSolomon_unique_from_any_n_blocks {ι F : Type*} [Finite ι] [Field F]
    {α : ι → F} (hα : Function.Injective α) {n : ℕ}
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ Cslib.Code.reedSolomon α n)
    (hc₂ : c₂ ∈ Cslib.Code.reedSolomon α n)
    {S : Finset ι} (hS : n ≤ S.card) (hagree : ∀ i ∈ S, c₁ i = c₂ i) :
    c₁ = c₂ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_contra hne
  have hsub_mem : c₁ - c₂ ∈ Cslib.Code.reedSolomon α n := Submodule.sub_mem _ hc₁ hc₂
  have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdist : Fintype.card ι - n + 1 ≤ hammingNorm (c₁ - c₂) :=
    Cslib.Code.le_hammingNorm_of_mem_reedSolomon hα hsub_mem hsub_ne
  have hsubset : (Finset.univ.filter fun i : ι ↦ (c₁ - c₂) i ≠ 0) ⊆ Finset.univ \ S := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦ ?_⟩
    have hnz : c₁ i - c₂ i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact hnz (sub_eq_zero.mpr (hagree i hiS))
  have hle : hammingNorm (c₁ - c₂) ≤ Fintype.card ι - S.card := by
    calc hammingNorm (c₁ - c₂)
        = (Finset.univ.filter fun i : ι ↦ (c₁ - c₂) i ≠ 0).card := rfl
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsubset
      _ = Fintype.card ι - S.card := by rw [Finset.card_univ_sdiff]
  have hScard_le : S.card ≤ Fintype.card ι := S.card_le_univ
  omega

/-- Algorithm 1 (`paper.md` lines 155–157, 261–301): Generate redundant slice metadata consisting
of the per-block checksums `(fun i ↦ cs (orig i))` and the XOR parity `xorParity orig`. -/
def generateSliceRedundancy {α : Type*} {p m : ℕ} (cs : BitString m → α)
    (orig : Fin p → BitString m) : (Fin p → α) × BitString m :=
  (fun i ↦ cs (orig i), xorParity orig)

/-- Algorithm 1–2 round-trip on intact data: when no errors have occurred, `recoverSlice` returns
`orig` unchanged regardless of the checksum function `cs`. -/
theorem recoverSlice_generateRedundancy_of_no_error {α : Type*} [DecidableEq α] {p m : ℕ}
    (cs : BitString m → α) (orig : Fin p → BitString m) :
    let red := generateSliceRedundancy cs orig
    recoverSlice cs red.2 red.1 orig = orig := by
  intro red
  have hblock : ∀ i, recoverBlock cs (parityErrorMask red.2 (xorParity orig)) (red.1 i) (orig i) =
      some (orig i) := by
    intro i
    simp [recoverBlock, red, generateSliceRedundancy]
  dsimp only [recoverSlice]
  have hsome : ∀ i, (recoverBlock cs (parityErrorMask red.2 (xorParity orig))
      (red.1 i) (orig i)).isSome := fun i ↦ by rw [hblock i]; rfl
  rw [dite_eq_left hsome]
  ext i k
  have hget : (recoverBlock cs (parityErrorMask red.2 (xorParity orig))
      (red.1 i) (orig i)).get (hsome i) = orig i :=
    Option.some.inj ((Option.some_get (hsome i)).trans (hblock i))
  rw [hget]

/-- Unconditional non-degenerate intended-domain witness: in a Table 2 configuration (`p = 5`
parity blocks, `64`-byte = `512`-bit checksum blocks), when **two distinct parity blocks** (blocks
`0` and `3`) are simultaneously corrupted in the same slice at distinct bit offsets (`bit 7` and
`bit 291`), all hypotheses of `recoverSlice_exact_of_no_collision` hold simultaneously and
Algorithm 2 with Fletcher-16 recovers the entire slice exactly. -/
theorem recoverSlice_two_blocks_nonvacuity :
    let orig : Fin 5 → BitString (8 * 64) := fun i k ↦ decide ((i.val + k.val) % 3 = 0)
    let err : Fin 5 → Finset (Fin (8 * 64)) := fun i ↦
      if i = 0 then {⟨7, by decide⟩}
      else if i = 3 then {⟨291, by decide⟩}
      else ∅
    (Pairwise fun i₁ i₂ ↦ Disjoint (err i₁) (err i₂)) ∧
      (∀ i, ∀ mask ⊆ Finset.univ.biUnion err,
        fletcher16Bits (applyBitFlips (applyBitFlips (orig i) (err i)) mask) =
          fletcher16Bits (orig i) → mask = err i) ∧
      recoverSlice fletcher16Bits (xorParity orig) (fun i ↦ fletcher16Bits (orig i))
        (fun i ↦ applyBitFlips (orig i) (err i)) = orig := by
  intro orig err
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (err i₁) (err i₂) := by
    intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> simp [err] at hne ⊢
  have hunion : Finset.univ.biUnion err = {⟨7, by decide⟩, ⟨291, by decide⟩} := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [err] at hi <;> tauto
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [err]⟩
      · exact ⟨3, by simp [err]⟩
  have hcard : (Finset.univ.biUnion err).card ≤ 2 := by
    rw [hunion]
    exact Finset.card_le_two
  have hnocoll : ∀ i, ∀ mask ⊆ Finset.univ.biUnion err,
      fletcher16Bits (applyBitFlips (applyBitFlips (orig i) (err i)) mask) =
        fletcher16Bits (orig i) → mask = err i := by
    intro i mask hsub hcs
    by_contra hne
    rw [applyBitFlips_applyBitFlips] at hcs
    have hsymm_ne : (symmDiff (err i) mask).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hne (symmDiff_eq_bot.mp h0).symm
    have hsymm_sub : symmDiff (err i) mask ⊆ Finset.univ.biUnion err := by
      intro r hr
      rcases Finset.mem_symmDiff.mp hr with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.subset_biUnion_of_mem err (Finset.mem_univ i) h1
      · exact hsub h2
    exact fletcher16Bits_detects_card_one_or_two (by decide) (orig i) (symmDiff (err i) mask)
      hsymm_ne ((Finset.card_le_card hsymm_sub).trans hcard) hcs
  exact ⟨hdisj, hnocoll,
    recoverSlice_fletcher16_exact_of_card_le_two (by decide) orig err hdisj hcard⟩

end Papers.arxiv_2503_15881
