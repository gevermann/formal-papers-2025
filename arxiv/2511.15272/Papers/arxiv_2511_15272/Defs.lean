module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Data.BitString.BitVec
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QADR Protocol: Core Definitions

Core mathematical definitions for *QADR: A Scalable, Quantum-Resistant Protocol for Anonymous
Data Reporting* by Nilesh Vyas and Konstantin Baier (`arXiv:2511.15272`).

## Main definitions

* `XorWord`, `SlotVector`, `placeInSlot`: binary bitstrings under bitwise XOR (`Fin l → ZMod 2`),
  slot-structured bitvectors of total length `m * l`, and single-slot message embedding (Eqs. (2)
  and (7), `main.tex:189,244`).
* `xorWordEquivBitVec`, `slotVectorEquiv`: XOR-preserving equivalences connecting `XorWord l` to
  `BitVec l` and flattening `SlotVector m l` to `XorWord (m * l)`.
* `IsSymmetricPads`, `maskedVector`, `aggregateVectors`: pairwise symmetric pad matrices,
  participant masking (Eqs. (1), (4), (9), `main.tex:105,197,254`), and server XOR aggregation
  (Eqs. (5)–(6), (10), `main.tex:203,207,261`).
* `slotFiber`, `slotOccupancy`, `occupiedSlots`, `emptySlots`, `nonzeroSlots`, `zeroSlots`,
  `successfulParticipants`, `collidingParticipants`, `collisionStructure`, `HasCollisionStructure`,
  `IsValidCollisionStructure`, `totalOccupiedSlots`: slot occupancy, anonymity-set partitioning,
  and collision structure vectors (Section VI.B.1, `main.tex:298-316`; Appendix A.1,
  `main.tex:495`).
* `validationFlag`, `allFlagsValid`: post-broadcast participant verification flags (Section V.C,
  `main.tex:267-277`).
* `FixesCompl`, `Unlinkable`, `SenderAnonymous`: formal security goals corresponding to
  Definition 1 (Sender Anonymity, `main.tex:153-155`) and Definition 2 (Unlinkability,
  `main.tex:156-158`).
* `apmtSingleCost`, `apmtBulkCost`, `qadrBandwidthCost`, `qadrKeyCost`, `qadrShuffleKeyCost`,
  `qadrSetupLatency`, `apmtBulkLatency`: communication, QKD key, and latency cost functions
  (Section VII.B, Eqs. (17)–(19), `main.tex:434-474`).
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF
open scoped NNReal

/-! ### Bitstrings under Bitwise XOR and Slot Vectors -/

/-- An `l`-bit string modeled as a vector over `ZMod 2`, where addition is bitwise XOR (`⊕`). -/
abbrev XorWord (l : ℕ) : Type := Fin l → ZMod 2

/-- A vector of `m` slots, each carrying an `l`-bit word (total bit-length `L_v = m * l`). -/
abbrev SlotVector (m l : ℕ) : Type := Fin m → XorWord l

/-- Every `XorWord` is self-inverse under bitwise XOR (`x ⊕ x = 0`). -/
@[simp]
theorem xorWord_add_self {l : ℕ} (x : XorWord l) : x + x = 0 := by
  ext i
  change x i + x i = 0
  generalize x i = b
  fin_cases b <;> rfl

/-- Negation in `XorWord l` is the identity map. -/
@[simp]
theorem xorWord_neg {l : ℕ} (x : XorWord l) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, xorWord_add_self]

/-- Subtraction in `XorWord l` coincides with bitwise XOR. -/
@[simp]
theorem xorWord_sub_eq_add {l : ℕ} (x y : XorWord l) : x - y = x + y := by
  rw [sub_eq_add_neg, xorWord_neg]

/-- Every `SlotVector` is self-inverse under slot-wise bitwise XOR. -/
@[simp]
theorem slotVector_add_self {m l : ℕ} (v : SlotVector m l) : v + v = 0 := by
  ext s i
  exact congrFun (xorWord_add_self (v s)) i

/-- Negation in `SlotVector m l` is the identity map. -/
@[simp]
theorem slotVector_neg {m l : ℕ} (v : SlotVector m l) : -v = v := by
  rw [neg_eq_iff_add_eq_zero, slotVector_add_self]

/-- There are `2 ^ l` bitstrings of length `l`. -/
theorem card_xorWord (l : ℕ) : Fintype.card (XorWord l) = 2 ^ l := by
  simp [ZMod.card]

/-- There are `2 ^ (m * l)` slot vectors of `m` slots of width `l`. -/
theorem card_slotVector (m l : ℕ) : Fintype.card (SlotVector m l) = 2 ^ (m * l) := by
  rw [Fintype.card_fun, card_xorWord, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Canonical equivalence between `ZMod 2` and `Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- `zmodTwoEquivBool` maps addition in `ZMod 2` to Boolean `xor`. -/
theorem zmodTwoEquivBool_add (a b : ZMod 2) :
    zmodTwoEquivBool (a + b) = xor (zmodTwoEquivBool a) (zmodTwoEquivBool b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `zmodTwoEquivBool` maps `0` to `false`. -/
@[simp]
theorem zmodTwoEquivBool_zero : zmodTwoEquivBool 0 = false := by rfl

/-- Canonical equivalence between `XorWord l` (`Fin l → ZMod 2`) and `BitVec l`,
connecting bitwise addition in `ZMod 2` with `BitVec.xor` (`^^^`). -/
def xorWordEquivBitVec (l : ℕ) : XorWord l ≃ BitVec l :=
  (Equiv.arrowCongr (Equiv.refl (Fin l)) zmodTwoEquivBool).trans Cslib.BitString.equivBitVec

/-- `xorWordEquivBitVec` sends addition in `XorWord l` to `BitVec.xor` (`^^^`). -/
theorem xorWordEquivBitVec_add {l : ℕ} (x y : XorWord l) :
    xorWordEquivBitVec l (x + y) = xorWordEquivBitVec l x ^^^ xorWordEquivBitVec l y := by
  ext i hi
  simp only [xorWordEquivBitVec, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    BitVec.getElem_xor, Cslib.BitString.getElem_equivBitVec]
  exact zmodTwoEquivBool_add (x ⟨i, hi⟩) (y ⟨i, hi⟩)

/-- `xorWordEquivBitVec` sends `0` to `0#l`. -/
@[simp]
theorem xorWordEquivBitVec_zero (l : ℕ) : xorWordEquivBitVec l 0 = 0 := by
  ext i hi
  simp [xorWordEquivBitVec, Cslib.BitString.getElem_equivBitVec]

/-- Flattening equivalence between `SlotVector m l` (`m` slots of `l` bits) and
`XorWord (m * l)` (a flat bitstring of total length `L_v = m * l`). -/
def slotVectorEquiv (m l : ℕ) : SlotVector m l ≃ XorWord (m * l) :=
  (Equiv.curry (Fin m) (Fin l) (ZMod 2)).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2)))

/-- `slotVectorEquiv` preserves bitwise XOR (`+`). -/
theorem slotVectorEquiv_add {m l : ℕ} (u v : SlotVector m l) :
    slotVectorEquiv m l (u + v) = slotVectorEquiv m l u + slotVectorEquiv m l v := by
  ext k
  rfl

/-- Construct the slot vector `C_i^{srm}` or `C_i^{msg}` containing `msg` in slot `s` and
zeros in all other slots (Eqs. (2) and (7), `main.tex:189,244`). -/
def placeInSlot {m l : ℕ} (s : Fin m) (msg : XorWord l) : SlotVector m l :=
  fun j ↦ if j = s then msg else 0

/-- Evaluating `placeInSlot s msg` at the chosen slot `s` returns `msg`. -/
@[simp]
theorem placeInSlot_apply_self {m l : ℕ} (s : Fin m) (msg : XorWord l) :
    placeInSlot s msg s = msg := by
  simp [placeInSlot]

/-- Evaluating `placeInSlot s msg` at any slot `j ≠ s` returns `0`. -/
@[simp]
theorem placeInSlot_apply_of_ne {m l : ℕ} {s j : Fin m} (h : j ≠ s) (msg : XorWord l) :
    placeInSlot s msg j = 0 := by
  simp [placeInSlot, h]

/-- Pointwise evaluation formula for `placeInSlot`. -/
theorem placeInSlot_apply {m l : ℕ} (s j : Fin m) (msg : XorWord l) :
    placeInSlot s msg j = if j = s then msg else 0 := by rfl

/-! ### Pairwise Symmetric Masking and Server Aggregation -/

/-- Symmetry of the pairwise pad matrix (`C_{ij} = C_{ji}`), reflecting shared pairwise QKD
keys `S_{ij} = S_{ji}` and identical QS-PRF pad generation (Sections III.A, V.B, V.C). -/
def IsSymmetricPads {n : ℕ} {V : Type*} (pads : Fin n → Fin n → V) : Prop :=
  ∀ i j : Fin n, pads i j = pads j i

/-- Participant `i`'s masked vector `C_i = msg_i ⊕ ⨁_{j ≠ i} C_{ij}`
(Eqs. (1), (4), (9), `main.tex:105,197,254`). -/
def maskedVector {n : ℕ} {V : Type*} [AddCommMonoid V]
    (msg : Fin n → V) (pads : Fin n → Fin n → V) (i : Fin n) : V :=
  msg i + ∑ j ∈ Finset.univ.erase i, pads i j

/-- Service Provider (SP) aggregation `C = ⨁_{i=1}^n C_i`
(Eqs. (5), (10), `main.tex:203,261`). -/
def aggregateVectors {n : ℕ} {V : Type*} [AddCommMonoid V] (C : Fin n → V) : V :=
  ∑ i : Fin n, C i

/-- Evaluation formula for `maskedVector`. -/
theorem maskedVector_eq {n : ℕ} {V : Type*} [AddCommMonoid V]
    (msg : Fin n → V) (pads : Fin n → Fin n → V) (i : Fin n) :
    maskedVector msg pads i = msg i + ∑ j ∈ Finset.univ.erase i, pads i j := by rfl

/-- Evaluation formula for `aggregateVectors`. -/
theorem aggregateVectors_eq {n : ℕ} {V : Type*} [AddCommMonoid V] (C : Fin n → V) :
    aggregateVectors C = ∑ i : Fin n, C i := by rfl

/-! ### Slot Occupancy, Partitioning, and Collision Structure Vector -/

/-- The set of participants who selected slot `s` under slot assignment `f : Fin n → Fin m`. -/
def slotFiber {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ f i = s

/-- Membership characterization for `slotFiber`. -/
@[simp]
theorem mem_slotFiber_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) (i : Fin n) :
    i ∈ slotFiber f s ↔ f i = s := by
  simp [slotFiber]

/-- The number of participants who selected slot `s`. -/
def slotOccupancy {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) : ℕ :=
  (slotFiber f s).card

/-- `slotOccupancy f s` equals the cardinality of `slotFiber f s`. -/
theorem slotOccupancy_eq_card_slotFiber {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    slotOccupancy f s = (slotFiber f s).card := by rfl

/-- A slot has occupancy `0` iff no participant chooses it. -/
theorem slotOccupancy_eq_zero_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    slotOccupancy f s = 0 ↔ ∀ i : Fin n, f i ≠ s := by
  simp [slotOccupancy, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- A slot has positive occupancy iff at least one participant chooses it. -/
theorem slotOccupancy_pos_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    0 < slotOccupancy f s ↔ ∃ i : Fin n, f i = s := by
  simp [slotOccupancy, Finset.card_pos, Finset.Nonempty]

/-- Every participant's own chosen slot has occupancy at least `1`. -/
theorem one_le_slotOccupancy_self {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    1 ≤ slotOccupancy f (f i) :=
  (slotOccupancy_pos_iff f (f i)).mpr ⟨i, rfl⟩

/-- Every slot has occupancy at most `n`. -/
theorem slotOccupancy_le {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    slotOccupancy f s ≤ n := by
  simpa [slotOccupancy, Fintype.card_fin] using Finset.card_le_univ (slotFiber f s)

/-- A slot has occupancy `1` iff it is chosen by a unique participant. -/
theorem slotOccupancy_eq_one_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    slotOccupancy f s = 1 ↔ ∃! i : Fin n, f i = s := by
  rw [slotOccupancy, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, ?_⟩
    · have : i ∈ slotFiber f s := by rw [hi]; exact Finset.mem_singleton_self i
      exact (mem_slotFiber_iff f s i).mp this
    · intro j hj
      have : j ∈ slotFiber f s := (mem_slotFiber_iff f s j).mpr hj
      rw [hi, Finset.mem_singleton] at this
      exact this
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.ext fun j ↦ ?_⟩
    simp only [mem_slotFiber_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩

/-- The set of occupied slots (slots chosen by at least one participant). -/
def occupiedSlots {n m : ℕ} (f : Fin n → Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun s ↦ 0 < slotOccupancy f s

/-- Membership characterization for `occupiedSlots`. -/
@[simp]
theorem mem_occupiedSlots_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    s ∈ occupiedSlots f ↔ 0 < slotOccupancy f s := by
  simp [occupiedSlots]

/-- The set of empty slots (slots chosen by zero participants). -/
def emptySlots {n m : ℕ} (f : Fin n → Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun s ↦ slotOccupancy f s = 0

/-- Membership characterization for `emptySlots`. -/
@[simp]
theorem mem_emptySlots_iff {n m : ℕ} (f : Fin n → Fin m) (s : Fin m) :
    s ∈ emptySlots f ↔ slotOccupancy f s = 0 := by
  simp [emptySlots]

/-- Observed occupied slots `ℳ_occ = {j | S_j ≠ 0}` from a public aggregated slot vector `C`
(Section VI.B.1, `main.tex:298`). -/
def nonzeroSlots {m l : ℕ} (C : SlotVector m l) : Finset (Fin m) :=
  Finset.univ.filter fun s ↦ C s ≠ 0

/-- Observed empty slots `ℳ_emp = {j | S_j = 0}` from a public aggregated slot vector `C`
(Section VI.B.1, `main.tex:298`). -/
def zeroSlots {m l : ℕ} (C : SlotVector m l) : Finset (Fin m) :=
  Finset.univ.filter fun s ↦ C s = 0

/-- Membership characterization for `nonzeroSlots`. -/
@[simp]
theorem mem_nonzeroSlots_iff {m l : ℕ} (C : SlotVector m l) (s : Fin m) :
    s ∈ nonzeroSlots C ↔ C s ≠ 0 := by
  simp [nonzeroSlots]

/-- Membership characterization for `zeroSlots`. -/
@[simp]
theorem mem_zeroSlots_iff {m l : ℕ} (C : SlotVector m l) (s : Fin m) :
    s ∈ zeroSlots C ↔ C s = 0 := by
  simp [zeroSlots]

/-- The set `𝒫_succ` of successful (non-colliding) participants whose chosen slot has
occupancy exactly `1` (Section VI.B.1, `main.tex:303`). -/
def successfulParticipants {n m : ℕ} (f : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ slotOccupancy f (f i) = 1

/-- Membership characterization for `successfulParticipants`. -/
@[simp]
theorem mem_successfulParticipants_iff {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    i ∈ successfulParticipants f ↔ slotOccupancy f (f i) = 1 := by
  simp [successfulParticipants]

/-- The set `𝒫_coll` of colliding participants whose chosen slot has occupancy at least `2`
(Section VI.B.1, `main.tex:304`). -/
def collidingParticipants {n m : ℕ} (f : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 2 ≤ slotOccupancy f (f i)

/-- Membership characterization for `collidingParticipants`. -/
@[simp]
theorem mem_collidingParticipants_iff {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    i ∈ collidingParticipants f ↔ 2 ≤ slotOccupancy f (f i) := by
  simp [collidingParticipants]

/-- Entry `c_k` of the collision structure vector `c⃗ = (c_1, ..., c_n)`: the number of slots
containing exactly `k` participants (Eq. (11), `main.tex:314-316`; Appendix A.1,
`main.tex:495`). -/
def collisionStructure {n m : ℕ} (f : Fin n → Fin m) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ slotOccupancy f s = k).card

/-- Cardinality formula for `collisionStructure f k`. -/
theorem collisionStructure_eq_card {n m : ℕ} (f : Fin n → Fin m) (k : ℕ) :
    collisionStructure f k =
      (Finset.univ.filter fun s : Fin m ↦ slotOccupancy f s = k).card := by rfl

/-- Predicate stating that slot assignment `f` realizes collision structure vector `c` on
`1 ≤ k ≤ n`. -/
def HasCollisionStructure {n m : ℕ} (f : Fin n → Fin m) (c : ℕ → ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, collisionStructure f k = c k

/-- Characterization of `HasCollisionStructure`. -/
theorem hasCollisionStructure_iff {n m : ℕ} (f : Fin n → Fin m) (c : ℕ → ℕ) :
    HasCollisionStructure f c ↔ ∀ k ∈ Finset.Icc 1 n, collisionStructure f k = c k := by rfl

/-- Validity constraint `∑_{k=1}^n k · c_k = n` for a collision structure vector on `n`
participants (`main.tex:316,495`). -/
def IsValidCollisionStructure (n : ℕ) (c : ℕ → ℕ) : Prop :=
  ∑ k ∈ Finset.Icc 1 n, k * c k = n

/-- Characterization of `IsValidCollisionStructure`. -/
theorem isValidCollisionStructure_iff (n : ℕ) (c : ℕ → ℕ) :
    IsValidCollisionStructure n c ↔ ∑ k ∈ Finset.Icc 1 n, k * c k = n := by rfl

/-- Total number of occupied slots `j = ∑_{k=1}^n c_k` for a collision structure vector `c`
(`main.tex:316,495`). -/
def totalOccupiedSlots (n : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, c k

/-- Evaluation formula for `totalOccupiedSlots`. -/
theorem totalOccupiedSlots_eq (n : ℕ) (c : ℕ → ℕ) :
    totalOccupiedSlots n c = ∑ k ∈ Finset.Icc 1 n, c k := by rfl

/-! ### Data Submission Validation Flags -/

/-- Binary validation flag `f_i` sent by participant `i` after checking whether `C[pos_i] = msg_i`
(Section V.C, `main.tex:267-274`). -/
def validationFlag {n l : ℕ} (pos : Fin n → Fin n) (msg : Fin n → XorWord l)
    (C : SlotVector n l) (i : Fin n) : Bool :=
  decide (C (pos i) = msg i)

/-- The SP accepts and forwards `C` to the Task Requester iff all validation flags equal `1`
(Section V.C, `main.tex:277`). -/
def allFlagsValid {n l : ℕ} (pos : Fin n → Fin n) (msg : Fin n → XorWord l)
    (C : SlotVector n l) : Prop :=
  ∀ i : Fin n, validationFlag pos msg C i = true

/-- `validationFlag` is `true` iff participant `i`'s message appears intact in slot `pos i`. -/
@[simp]
theorem validationFlag_eq_true_iff {n l : ℕ} (pos : Fin n → Fin n) (msg : Fin n → XorWord l)
    (C : SlotVector n l) (i : Fin n) :
    validationFlag pos msg C i = true ↔ C (pos i) = msg i := by
  simp [validationFlag]

/-- `allFlagsValid` holds iff every participant's message appears intact at their assigned slot. -/
theorem allFlagsValid_iff {n l : ℕ} (pos : Fin n → Fin n) (msg : Fin n → XorWord l)
    (C : SlotVector n l) :
    allFlagsValid pos msg C ↔ ∀ i : Fin n, C (pos i) = msg i := by
  simp [allFlagsValid]

/-- Symmetry characterization of `IsSymmetricPads`. -/
theorem isSymmetricPads_iff {n : ℕ} {V : Type*} (pads : Fin n → Fin n → V) :
    IsSymmetricPads pads ↔ ∀ i j : Fin n, pads i j = pads j i := by rfl

/-! ### Security Goals (Section IV.C, Definitions 1 and 2) -/

/-- A permutation `σ` of `Fin n` permutes only the honest set `H` (fixing all corrupt
participants outside `H`). -/
def FixesCompl {n : ℕ} (H : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ H → σ i = i

/-- Evaluation characterization of `FixesCompl`. -/
theorem fixesCompl_iff {n : ℕ} (H : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    FixesCompl H σ ↔ ∀ i : Fin n, i ∉ H → σ i = i := by rfl

/-- Applying a `FixesCompl H` permutation to an index outside `H` fixes it. -/
theorem fixesCompl_apply {n : ℕ} {H : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : FixesCompl H σ) {i : Fin n} (hi : i ∉ H) : σ i = i :=
  hσ i hi

/-- `FixesCompl H` is closed under identity. -/
theorem fixesCompl_refl {n : ℕ} (H : Finset (Fin n)) : FixesCompl H 1 :=
  fun _ _ ↦ rfl

/-- `FixesCompl H` is closed under permutation inverse. -/
theorem fixesCompl_inv {n : ℕ} {H : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : FixesCompl H σ) : FixesCompl H σ⁻¹ := by
  intro i hi
  exact Equiv.Perm.inv_eq_iff_eq.mpr (hσ i hi).symm

/-- `FixesCompl H` is closed under permutation composition. -/
theorem fixesCompl_mul {n : ℕ} {H : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (hσ : FixesCompl H σ) (hτ : FixesCompl H τ) : FixesCompl H (σ * τ) := by
  intro i hi
  simp [Equiv.Perm.mul_apply, hτ i hi, hσ i hi]

/-- A permutation fixing the complement of `H` maps elements of `H` back into `H`. -/
theorem fixesCompl_mem {n : ℕ} {H : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : FixesCompl H σ) {i : Fin n} (hi : i ∈ H) : σ i ∈ H := by
  by_contra hnot
  have h1 : σ (σ i) = σ i := hσ (σ i) hnot
  have h2 : σ i = i := σ.injective h1
  rw [h2] at hnot
  exact hnot hi

/-- **Definition 2 (Unlinkability, `main.tex:156-158`)**: the adversary's view distribution
`view msg` is `ε`-statistically indistinguishable regardless of any permutation `σ` mapping
honest participants `H` to their messages. For `ε = 0`, this is exact distributional equality
(perfect information-theoretic unlinkability). -/
def Unlinkable {n : ℕ} {Msg View : Type*} [Fintype View]
    (H : Finset (Fin n)) (view : (Fin n → Msg) → PMF View) (ε : ℝ≥0) : Prop :=
  ∀ (msg : Fin n → Msg) (σ : Equiv.Perm (Fin n)),
    FixesCompl H σ → StatisticallyClose (view msg) (view (msg ∘ σ)) ε

/-- **Definition 1 (Sender Anonymity, `main.tex:153-155`)**: when a specific honest message is
assigned to a uniformly random originator in `H` (via swapping a reference honest index `i₀ ∈ H`
with the uniformly chosen originator `i ∈ H`), conditioning on any observable transcript `v` leaves
the adversary's posterior over the originator exactly uniform on `H`. -/
def SenderAnonymous {n : ℕ} {Msg View : Type*}
    (H : Finset (Fin n)) (hH : H.Nonempty) (view : (Fin n → Msg) → PMF View) : Prop :=
  ∀ (msg : Fin n → Msg) (i₀ : Fin n), i₀ ∈ H →
    let channel : Fin n → PMF View := fun i ↦ view (msg ∘ Equiv.swap i₀ i)
    ∀ (v : View) (hv : v ∈ ((uniformOfFinset H hH).bind channel).support),
      posteriorDist (uniformOfFinset H hH) channel v hv = uniformOfFinset H hH

/-- Characterization of `Unlinkable`. -/
theorem unlinkable_iff {n : ℕ} {Msg View : Type*} [Fintype View]
    (H : Finset (Fin n)) (view : (Fin n → Msg) → PMF View) (ε : ℝ≥0) :
    Unlinkable H view ε ↔
      ∀ (msg : Fin n → Msg) (σ : Equiv.Perm (Fin n)),
        FixesCompl H σ → StatisticallyClose (view msg) (view (msg ∘ σ)) ε := by rfl

/-- Characterization of `SenderAnonymous`. -/
theorem senderAnonymous_iff {n : ℕ} {Msg View : Type*}
    (H : Finset (Fin n)) (hH : H.Nonempty) (view : (Fin n → Msg) → PMF View) :
    SenderAnonymous H hH view ↔
      ∀ (msg : Fin n → Msg) (i₀ : Fin n), i₀ ∈ H →
        let channel : Fin n → PMF View := fun i ↦ view (msg ∘ Equiv.swap i₀ i)
        ∀ (v : View) (hv : v ∈ ((uniformOfFinset H hH).bind channel).support),
          posteriorDist (uniformOfFinset H hH) channel v hv = uniformOfFinset H hH := by rfl

/-! ### Cost, Key-Consumption, and Latency Models (Section VII.B) -/

/-- Single-message secret-bit cost `c_APMT` of the APMT protocol for `n` participants, message
length `m`, and security parameter `β` (Eq. (17), `main.tex:434`). -/
noncomputable def apmtSingleCost (n m β : ℝ) : ℝ :=
  2 * β * n ^ 2 * (n - 1) +
    (m + 2 * (Real.logb 2 (m + 1) + β)) * (n * (n - 1) / 2)

/-- Effective bulk cost `n · c_APMT` for `n` sequential APMT message transmissions
(Section VII.B, `main.tex:437`). -/
noncomputable def apmtBulkCost (n m β : ℝ) : ℝ :=
  n * apmtSingleCost n m β

/-- Total QADR communication bandwidth `BW_QADR = r · n · (γ n · l_srm) + n · (n · l_mes)`
(Eq. (18), `main.tex:441`). -/
def qadrBandwidthCost (n r γ lSrm lMes : ℝ) : ℝ :=
  r * n * (γ * n * lSrm) + n * (n * lMes)

/-- Total QADR QKD key consumption `c_QADR = (r + 2) · λ · n(n - 1) / 2`
(Eq. (19), `main.tex:446`). -/
noncomputable def qadrKeyCost (n r lam : ℝ) : ℝ :=
  (r + 2) * lam * (n * (n - 1) / 2)

/-- Revised QKD key consumption `KeyBits_{QADR-Shuffle} = 2 · λ · n(n - 1) / 2` under the
verifiable oblivious shuffle reservation variant (Section VII.B.2, `main.tex:474`). -/
noncomputable def qadrShuffleKeyCost (n lam : ℝ) : ℝ :=
  2 * lam * (n * (n - 1) / 2)

/-- QADR slot-reservation latency `r · τ` for `r` rounds and network round-trip time `τ`
(Section VII.B.1, `main.tex:457`). -/
def qadrSetupLatency (r τ : ℝ) : ℝ :=
  r * τ

/-- APMT bulk-reporting latency `n · k · τ` for `n` sequential executions of `k` interactive
rounds each (Section VII.B.1, `main.tex:459`). -/
def apmtBulkLatency (n k τ : ℝ) : ℝ :=
  n * k * τ

/-- Algebraic expansion of `qadrBandwidthCost` isolating the `n ^ 2` coefficient. -/
theorem qadrBandwidthCost_eq (n r γ lSrm lMes : ℝ) :
    qadrBandwidthCost n r γ lSrm lMes = (r * γ * lSrm + lMes) * n ^ 2 := by
  unfold qadrBandwidthCost
  ring

/-- Algebraic expansion of `qadrKeyCost`. -/
theorem qadrKeyCost_eq (n r lam : ℝ) :
    qadrKeyCost n r lam = (r + 2) * lam / 2 * n ^ 2 - (r + 2) * lam / 2 * n := by
  unfold qadrKeyCost
  ring

/-- Simplification of `qadrShuffleKeyCost = λ · n · (n - 1)`. -/
theorem qadrShuffleKeyCost_eq (n lam : ℝ) :
    qadrShuffleKeyCost n lam = lam * n * (n - 1) := by
  unfold qadrShuffleKeyCost
  ring

/-- Polynomial expansion of `apmtBulkCost` in powers of `n`, separating the leading `2β n⁴` term
from lower-order terms. -/
theorem apmtBulkCost_eq (n m β : ℝ) :
    apmtBulkCost n m β =
      2 * β * n ^ 4 + ((m + 2 * (Real.logb 2 (m + 1) + β)) / 2 - 2 * β) * n ^ 3 -
        (m + 2 * (Real.logb 2 (m + 1) + β)) / 2 * n ^ 2 := by
  unfold apmtBulkCost apmtSingleCost
  ring

/-- Evaluation of `qadrSetupLatency`. -/
theorem qadrSetupLatency_eq (r τ : ℝ) : qadrSetupLatency r τ = r * τ := by rfl

/-- Evaluation of `apmtBulkLatency`. -/
theorem apmtBulkLatency_eq (n k τ : ℝ) : apmtBulkLatency n k τ = n * k * τ := by rfl

end Papers.arxiv_2511_15272
