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

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# Core Definitions for Flexible Windowed Cuckoo Filters

This module defines the mathematical models for standard bucketed, asymmetric signed-offset
bucketed, linear windowed, and cyclic windowed Cuckoo filters from Schmitz, Zentgraf, and
Rahmann, *Smaller and More Flexible Cuckoo Filters* (`arXiv:2505.05847`, Sections 2–4).

## Main definitions

- `Papers.arxiv_2505_05847.xorAlt`, `grafAlt`, `addMod`, `subMod`, `altIndex`: alternative
  bucket/window address calculations (`main.tex:327-329`, `main.tex:372-381`).
- `Papers.arxiv_2505_05847.BucketEntry`, `BucketedHashScheme`, `BucketedTable`: $(2, l)$
  bucketed Cuckoo filters with explicit choice bits and signed-offset addressing
  (`main.tex:378-390`).
- `Papers.arxiv_2505_05847.WindowEntry`, `WindowedHashScheme`, `WindowedTable`,
  `CyclicWindowedTable`: $(2, l)$ overlapping-window Cuckoo filters (`main.tex:303-305`,
  `main.tex:417-438`), together with slot-to-window reconstruction (`currentWindow`, `altWindow`)
  and bounded-walk Cuckoo insertion (`insertWalk`, `lookupAndInsert`).
- `Papers.arxiv_2505_05847.nonzeroFp`: empty-slot reservation encoding $f_0(x) = f'_0(x) + 1$
  (`main.tex:512-519`).
-/

namespace Papers.arxiv_2505_05847

public section

/-! ### Alternative Bucket / Window Addressing -/

/-- Standard Cuckoo filter XOR-based alternative bucket computation
`b' = b ⊕ h` (`main.tex:327`, `main.tex:372`). -/
@[expose] def xorAlt (b h : ℕ) : ℕ := b ^^^ h

/-- Graf–Lemire symmetric modular alternative bucket computation
`b' = -(b + fp) mod B` (`main.tex:375`). -/
@[expose] def grafAlt {B : ℕ} (b fp : ZMod B) : ZMod B := -(b + fp)

/-- Modular forward shift `(b + δ) mod B` on `Fin B` (`main.tex:379`). -/
@[expose] def addMod {B : ℕ} (b : Fin B) (δ : ℕ) : Fin B :=
  ⟨(b.val + δ) % B, Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.ne_of_gt b.pos))⟩

/-- Modular backward shift `(b - δ) mod B` on `Fin B` (`main.tex:380`). -/
@[expose] def subMod {B : ℕ} (b : Fin B) (δ : ℕ) : Fin B :=
  ⟨(b.val + (B - δ % B)) % B, Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.ne_of_gt b.pos))⟩

/-- Asymmetric signed-offset alternative index: adds `δ` when `choice = false` (moving from first
to second bucket/window) and subtracts `δ` when `choice = true` (moving back from second to first)
(`main.tex:379-381`). -/
@[expose] def altIndex {B : ℕ} (b : Fin B) (choice : Bool) (δ : ℕ) : Fin B :=
  if choice then subMod b δ else addMod b δ

@[simp] theorem addMod_val {B : ℕ} (b : Fin B) (δ : ℕ) :
    (addMod b δ).val = (b.val + δ) % B := by rfl

@[simp] theorem subMod_val {B : ℕ} (b : Fin B) (δ : ℕ) :
    (subMod b δ).val = (b.val + (B - δ % B)) % B := by rfl

@[simp] theorem altIndex_false {B : ℕ} (b : Fin B) (δ : ℕ) :
    altIndex b false δ = addMod b δ := by rfl

@[simp] theorem altIndex_true {B : ℕ} (b : Fin B) (δ : ℕ) :
    altIndex b true δ = subMod b δ := by rfl

/-- Semantic equation exposing `xorAlt` as bitwise XOR. -/
theorem xorAlt_eq (b h : ℕ) : xorAlt b h = b ^^^ h := by rfl

/-- Semantic equation exposing `grafAlt` as modular negation of the sum. -/
theorem grafAlt_eq {B : ℕ} (b fp : ZMod B) : grafAlt b fp = -(b + fp) := by rfl

/-! ### Nonzero Fingerprint Encoding (§4.2) -/

/-- Encoding `f₀(x) = f'₀(x) + 1` mapping `[2^k - 1]` into nonzero `k`-bit fingerprints so that `0`
uniquely represents an empty slot (`main.tex:513-517`). -/
@[expose] def nonzeroFp (k : ℕ) (f' : Fin (2 ^ k - 1)) : Fin (2 ^ k) :=
  ⟨f'.val + 1, by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega⟩

@[simp] theorem nonzeroFp_val {k : ℕ} (f' : Fin (2 ^ k - 1)) :
    (nonzeroFp k f').val = f'.val + 1 := by rfl

/-- Every encoded fingerprint `nonzeroFp k f'` is strictly positive (distinct from empty `0`). -/
theorem nonzeroFp_ne_zero {k : ℕ} (f' : Fin (2 ^ k - 1)) :
    (nonzeroFp k f').val ≠ 0 := by
  simp

/-- The empty-slot-avoiding fingerprint encoding `f' ↦ f' + 1` is injective. -/
theorem nonzeroFp_injective (k : ℕ) :
    Function.Injective (nonzeroFp k) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [nonzeroFp_val] at hv
  omega

/-- Bijection between `Fin (2 ^ k - 1)` and the set of nonzero `k`-bit fingerprints. -/
def nonzeroFpEquiv (k : ℕ) :
    Fin (2 ^ k - 1) ≃ { f : Fin (2 ^ k) // f.val ≠ 0 } where
  toFun f' := ⟨nonzeroFp k f', nonzeroFp_ne_zero f'⟩
  invFun f := ⟨f.1.val - 1, by
    have hpos : 0 < f.1.val := Nat.pos_of_ne_zero f.2
    have hlt : f.1.val < 2 ^ k := f.1.isLt
    omega⟩
  left_inv f' := by
    apply Fin.ext
    simp
  right_inv f := by
    apply Subtype.ext
    apply Fin.ext
    have hpos : 0 < f.1.val := Nat.pos_of_ne_zero f.2
    simp only [nonzeroFp_val]
    omega

@[simp] theorem nonzeroFpEquiv_apply_val {k : ℕ} (f' : Fin (2 ^ k - 1)) :
    ((nonzeroFpEquiv k f').1 : Fin (2 ^ k)) = nonzeroFp k f' := by rfl

@[simp] theorem nonzeroFpEquiv_symm_apply_val {k : ℕ}
    (f : { f : Fin (2 ^ k) // f.val ≠ 0 }) :
    ((nonzeroFpEquiv k).symm f).val = f.1.val - 1 := by rfl

/-! ### Standard Bucketed Cuckoo Filter without Choice Bit (§2.2) -/

/-- A standard $(2, l)$ bucketed Cuckoo filter table storing raw fingerprints of type `F` in `B`
disjoint buckets of `l` slots each (`main.tex:315-320`). -/
@[ext] structure StandardBucketTable (B l : ℕ) (F : Type*) where
  /-- Slot array indexed by bucket and within-bucket slot offset. -/
  slots : Fin B → Fin l → Option F

namespace StandardBucketTable

/-- Empty standard bucketed Cuckoo filter table. -/
def empty (B l : ℕ) (F : Type*) : StandardBucketTable B l F :=
  ⟨fun _ _ ↦ none⟩

@[simp] theorem empty_slots (B l : ℕ) (F : Type*) (b : Fin B) (j : Fin l) :
    (empty B l F).slots b j = none := by rfl

/-- Query predicate for a standard bucketed Cuckoo filter: checks all `2 * l` slots across
candidate buckets `b₁` and `b₂` (`main.tex:344-348`). -/
def query {B l : ℕ} {F : Type*} [DecidableEq F]
    (T : StandardBucketTable B l F) (b₁ b₂ : Fin B) (f : F) : Bool :=
  decide ((∃ j : Fin l, T.slots b₁ j = some f) ∨ (∃ j : Fin l, T.slots b₂ j = some f))

/-- Number of occupied slots in a standard bucketed Cuckoo filter table. -/
def occupiedCount {B l : ℕ} {F : Type*} (T : StandardBucketTable B l F) : ℕ :=
  (Finset.univ.filter fun p : Fin B × Fin l ↦ (T.slots p.1 p.2).isSome).card

/-- Characterization of a positive query in a standard bucketed Cuckoo filter. -/
theorem query_eq_true_iff {B l : ℕ} {F : Type*} [DecidableEq F]
    (T : StandardBucketTable B l F) (b₁ b₂ : Fin B) (f : F) :
    T.query b₁ b₂ f = true ↔
      (∃ j : Fin l, T.slots b₁ j = some f) ∨ (∃ j : Fin l, T.slots b₂ j = some f) := by
  simp [query]

/-- The occupied slot count of a standard bucketed table never exceeds total capacity `B * l`. -/
theorem occupiedCount_le {B l : ℕ} {F : Type*} (T : StandardBucketTable B l F) :
    T.occupiedCount ≤ B * l := by
  calc T.occupiedCount
      ≤ (Finset.univ : Finset (Fin B × Fin l)).card := Finset.card_filter_le _ _
    _ = B * l := by simp

/-- The occupied slot count equals the sum of per-slot-index bucket occupancy counts. -/
theorem occupiedCount_eq_sum {B l : ℕ} {F : Type*} (T : StandardBucketTable B l F) :
    T.occupiedCount =
      ∑ j : Fin l, (Finset.univ.filter fun b : Fin B ↦ (T.slots b j).isSome).card := by
  unfold occupiedCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    exact ⟨(q.2, q.1), by simp [hq], rfl⟩

end StandardBucketTable

/-! ### Asymmetric Signed-Offset Bucketed Cuckoo Filter (§3.1) -/

/-- Entry stored in a slot of an asymmetric signed-offset bucketed Cuckoo filter: a choice bit
(`false` for first bucket, `true` for second bucket) paired with a fingerprint
(`main.tex:381-385`). -/
@[ext] structure BucketEntry (F : Type*) where
  /-- Choice bit: `false` indicates first bucket `b`, `true` indicates second bucket `b'`. -/
  choice : Bool
  /-- Stored key fingerprint. -/
  fp : F
  deriving DecidableEq

/-- Hash configuration for an asymmetric signed-offset bucketed Cuckoo filter with `B` buckets,
key universe `U`, and fingerprint alphabet `F` (`main.tex:378-381`). -/
@[ext] structure BucketedHashScheme (U : Type*) (B : ℕ) (F : Type*) where
  /-- Fingerprint hash function `f₀ : U → F`. -/
  fp : U → F
  /-- First bucket hash function `f₁ : U → [B]`. -/
  bucket₁ : U → Fin B
  /-- Nonzero offset hash function `f₂ : F → {1, ..., B - 1}`. -/
  offset : F → ℕ
  /-- Every offset is strictly positive so the two candidate buckets are distinct. -/
  offset_pos : ∀ f, 0 < offset f
  /-- Every offset is strictly less than the number of buckets `B`. -/
  offset_lt : ∀ f, offset f < B

namespace BucketedHashScheme

/-- Second candidate bucket `b' = (b + f₂(f₀(x))) mod B` (`main.tex:379`). -/
def bucket₂ {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F) (x : U) : Fin B :=
  addMod (h.bucket₁ x) (h.offset (h.fp x))

/-- Candidate bucket selected by choice bit `c` for key `x`. -/
def bucketOf {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F) (x : U) (c : Bool) : Fin B :=
  if c then h.bucket₂ x else h.bucket₁ x

/-- Alternative bucket computed solely from the current bucket and stored entry
(`main.tex:380-381`). -/
def altBucket {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F)
    (b : Fin B) (e : BucketEntry F) : Fin B :=
  altIndex b e.choice (h.offset e.fp)

/-- Flipped entry for moving `e` to its alternative bucket. -/
def flipEntry {F : Type*} (e : BucketEntry F) : BucketEntry F :=
  ⟨!e.choice, e.fp⟩

/-- Equation lemma exposing the definition of `bucket₂`. -/
theorem bucket₂_eq {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F) (x : U) :
    h.bucket₂ x = addMod (h.bucket₁ x) (h.offset (h.fp x)) := by rfl

/-- Equation lemma exposing `altBucket` in terms of `altIndex`. -/
theorem altBucket_eq {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F)
    (b : Fin B) (e : BucketEntry F) :
    h.altBucket b e = altIndex b e.choice (h.offset e.fp) := by rfl

@[simp] theorem bucketOf_false {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F) (x : U) :
    h.bucketOf x false = h.bucket₁ x := by rfl

@[simp] theorem bucketOf_true {U F : Type*} {B : ℕ} (h : BucketedHashScheme U B F) (x : U) :
    h.bucketOf x true = h.bucket₂ x := by rfl

@[simp] theorem flipEntry_choice {F : Type*} (e : BucketEntry F) :
    (flipEntry e).choice = !e.choice := by rfl

@[simp] theorem flipEntry_fp {F : Type*} (e : BucketEntry F) :
    (flipEntry e).fp = e.fp := by rfl

@[simp] theorem flipEntry_mk {F : Type*} (c : Bool) (f : F) :
    flipEntry ⟨c, f⟩ = ⟨!c, f⟩ := by rfl

@[simp] theorem flipEntry_flipEntry {F : Type*} (e : BucketEntry F) :
    flipEntry (flipEntry e) = e := by
  rcases e with ⟨c, f⟩
  simp [flipEntry]

end BucketedHashScheme

/-- Asymmetric signed-offset $(2, l)$ bucketed Cuckoo filter table (`main.tex:378-390`). -/
@[ext] structure BucketedTable (B l : ℕ) (F : Type*) where
  /-- Slot array indexed by bucket `b : Fin B` and slot `j : Fin l`. -/
  slots : Fin B → Fin l → Option (BucketEntry F)

namespace BucketedTable

/-- Empty bucketed Cuckoo filter table. -/
def empty (B l : ℕ) (F : Type*) : BucketedTable B l F :=
  ⟨fun _ _ ↦ none⟩

@[simp] theorem empty_slots (B l : ℕ) (F : Type*) (b : Fin B) (j : Fin l) :
    (empty B l F).slots b j = none := by rfl

/-- Update a single slot `(b, j)` in a bucketed Cuckoo filter table. -/
def setSlot {B l : ℕ} {F : Type*} (T : BucketedTable B l F)
    (b : Fin B) (j : Fin l) (v : Option (BucketEntry F)) : BucketedTable B l F :=
  ⟨fun b' j' ↦ if b' = b ∧ j' = j then v else T.slots b' j'⟩

@[simp] theorem setSlot_same {B l : ℕ} {F : Type*} (T : BucketedTable B l F)
    (b : Fin B) (j : Fin l) (v : Option (BucketEntry F)) :
    (T.setSlot b j v).slots b j = v := by
  simp [setSlot]

/-- Updating slot `(b, j)` leaves every distinct slot `(b', j')` unchanged. -/
theorem setSlot_of_ne {B l : ℕ} {F : Type*} (T : BucketedTable B l F)
    {b b' : Fin B} {j j' : Fin l} (hne : b' ≠ b ∨ j' ≠ j) (v : Option (BucketEntry F)) :
    (T.setSlot b j v).slots b' j' = T.slots b' j' := by
  have hnot : ¬ (b' = b ∧ j' = j) := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  simp [setSlot, hnot]

/-- Query predicate for a bucketed Cuckoo filter given candidate buckets `b₁, b₂` and fingerprint
`f`: matches `(false, f)` in `b₁` or `(true, f)` in `b₂` (`main.tex:384-388`). -/
def queryRaw {B l : ℕ} {F : Type*} [DecidableEq F]
    (T : BucketedTable B l F) (b₁ b₂ : Fin B) (f : F) : Bool :=
  decide ((∃ j : Fin l, T.slots b₁ j = some ⟨false, f⟩) ∨
    (∃ j : Fin l, T.slots b₂ j = some ⟨true, f⟩))

/-- Key membership query for a bucketed Cuckoo filter under hash scheme `h`. -/
def query {U F : Type*} {B l : ℕ} [DecidableEq F]
    (T : BucketedTable B l F) (h : BucketedHashScheme U B F) (x : U) : Bool :=
  T.queryRaw (h.bucket₁ x) (h.bucket₂ x) (h.fp x)

/-- Characterization of a positive raw query in an asymmetric bucketed Cuckoo filter. -/
theorem queryRaw_eq_true_iff {B l : ℕ} {F : Type*} [DecidableEq F]
    (T : BucketedTable B l F) (b₁ b₂ : Fin B) (f : F) :
    T.queryRaw b₁ b₂ f = true ↔
      (∃ j : Fin l, T.slots b₁ j = some ⟨false, f⟩) ∨
      (∃ j : Fin l, T.slots b₂ j = some ⟨true, f⟩) := by
  simp [queryRaw]

/-- Characterization of a positive key query in an asymmetric bucketed Cuckoo filter. -/
theorem query_eq_true_iff {U F : Type*} {B l : ℕ} [DecidableEq F]
    (T : BucketedTable B l F) (h : BucketedHashScheme U B F) (x : U) :
    T.query h x = true ↔
      (∃ j : Fin l, T.slots (h.bucket₁ x) j = some ⟨false, h.fp x⟩) ∨
      (∃ j : Fin l, T.slots (h.bucket₂ x) j = some ⟨true, h.fp x⟩) :=
  T.queryRaw_eq_true_iff (h.bucket₁ x) (h.bucket₂ x) (h.fp x)

/-- Number of occupied slots in `T` storing choice bit `c`. -/
def choiceCount {B l : ℕ} {F : Type*} (T : BucketedTable B l F) (c : Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin B × Fin l ↦
    (match T.slots p.1 p.2 with
    | some e => e.choice == c
    | none => false) = true).card

/-- Total number of occupied slots in `T`. -/
def occupiedCount {B l : ℕ} {F : Type*} (T : BucketedTable B l F) : ℕ :=
  (Finset.univ.filter fun p : Fin B × Fin l ↦ (T.slots p.1 p.2).isSome).card

/-- The choice-0 and choice-1 counts partition all occupied slots of a bucketed table. -/
theorem choiceCount_false_add_true {B l : ℕ} {F : Type*} (T : BucketedTable B l F) :
    T.choiceCount false + T.choiceCount true = T.occupiedCount := by
  unfold choiceCount occupiedCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨b, j⟩
    cases h : T.slots b j with
    | none => simp [h]
    | some e => cases hc : e.choice <;> simp [h, hc]
  · rw [Finset.disjoint_left]
    intro ⟨b, j⟩ h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    cases h : T.slots b j with
    | none => simp [h] at h0
    | some e =>
      simp only [h, beq_iff_eq] at h0 h1
      rw [h0] at h1
      cases h1

/-- An empty bucketed table has zero occupied slots. -/
@[simp] theorem occupiedCount_empty (B l : ℕ) (F : Type*) :
    (empty B l F).occupiedCount = 0 := by
  simp [occupiedCount, empty]

/-- The occupied slot count of a bucketed table never exceeds total capacity `B * l`. -/
theorem occupiedCount_le {B l : ℕ} {F : Type*} (T : BucketedTable B l F) :
    T.occupiedCount ≤ B * l := by
  calc T.occupiedCount
      ≤ (Finset.univ : Finset (Fin B × Fin l)).card := Finset.card_filter_le _ _
    _ = B * l := by simp

/-- Writing an entry into an empty bucketed slot increases `occupiedCount` by `1`. -/
theorem occupiedCount_setSlot_of_none {B l : ℕ} {F : Type*}
    (T : BucketedTable B l F) {b : Fin B} {j : Fin l} (hempty : T.slots b j = none)
    (e : BucketEntry F) :
    (T.setSlot b j (some e)).occupiedCount = T.occupiedCount + 1 := by
  unfold occupiedCount
  have hset :
      (Finset.univ.filter fun p : Fin B × Fin l ↦ ((T.setSlot b j (some e)).slots p.1 p.2).isSome) =
        insert (b, j) (Finset.univ.filter fun p : Fin B × Fin l ↦ (T.slots p.1 p.2).isSome) := by
    ext ⟨b', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
    by_cases h : b' = b ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hne : b' ≠ b ∨ j' ≠ j := by
        by_contra hnot
        push Not at hnot
        exact h hnot
      rw [T.setSlot_of_ne hne]
      simp [h]
  have hnotmem : (b, j) ∉ (Finset.univ.filter fun p : Fin B × Fin l ↦ (T.slots p.1 p.2).isSome) :=
    by simp [hempty]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Overwriting an already occupied bucketed slot preserves `occupiedCount`. -/
theorem occupiedCount_setSlot_of_some {B l : ℕ} {F : Type*}
    (T : BucketedTable B l F) {b : Fin B} {j : Fin l} {old : BucketEntry F}
    (hfull : T.slots b j = some old) (e : BucketEntry F) :
    (T.setSlot b j (some e)).occupiedCount = T.occupiedCount := by
  unfold occupiedCount
  congr 1
  ext ⟨b', j'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : b' = b ∧ j' = j
  · rcases h with ⟨rfl, rfl⟩
    simp [hfull]
  · have hne : b' ≠ b ∨ j' ≠ j := by
      by_contra hnot
      push Not at hnot
      exact h hnot
    rw [T.setSlot_of_ne hne]

/-- The choice-`c` count equals the sum of per-slot-index choice-`c` bucket counts. -/
theorem choiceCount_eq_sum {B l : ℕ} {F : Type*} (T : BucketedTable B l F) (c : Bool) :
    T.choiceCount c =
      ∑ j : Fin l, (Finset.univ.filter fun b : Fin B ↦
        (match T.slots b j with
        | some e => e.choice == c
        | none => false) = true).card := by
  unfold choiceCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    exact hp
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq

/-- Find an empty slot in bucket `b`, if one exists. -/
def findEmptyInBucket {B l : ℕ} {F : Type*} (T : BucketedTable B l F) (b : Fin B) :
    Option (Fin l) :=
  (List.finRange l).find? fun j ↦ (T.slots b j).isNone

/-- Any slot returned by `findEmptyInBucket` is indeed empty. -/
theorem findEmptyInBucket_eq_some {B l : ℕ} {F : Type*} {T : BucketedTable B l F}
    {b : Fin B} {j : Fin l} (h : T.findEmptyInBucket b = some j) :
    T.slots b j = none := by
  have hmem := List.find?_some h
  cases hslot : T.slots b j with
  | none => rfl
  | some e => simp [hslot] at hmem

/-- `findEmptyInBucket` returns `none` iff every slot in bucket `b` is occupied. -/
theorem findEmptyInBucket_eq_none_iff {B l : ℕ} {F : Type*} (T : BucketedTable B l F) (b : Fin B) :
    T.findEmptyInBucket b = none ↔ ∀ j : Fin l, T.slots b j ≠ none := by
  unfold findEmptyInBucket
  rw [List.find?_eq_none]
  constructor
  · intro h j hj
    have := h j (List.mem_finRange j)
    simp [hj] at this
  · intro h j _
    cases hslot : T.slots b j with
    | none => exact absurd hslot (h j)
    | some _ => simp

/-- Recursive bounded eviction walk for inserting entry `e` into candidate bucket `b` using
victim-slot schedule `pick` (`main.tex:333-338`, `main.tex:378-381`). -/
def evictLoop {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) : ℕ → BucketedTable B l F → Fin B → BucketEntry F →
    Option (BucketedTable B l F)
  | 0, _, _, _ => none
  | steps + 1, T, b, e =>
    match T.findEmptyInBucket b with
    | some j => some (T.setSlot b j (some e))
    | none =>
      let j := pick steps
      match T.slots b j with
      | none => some (T.setSlot b j (some e))
      | some evicted =>
        let T' := T.setSlot b j (some e)
        evictLoop h pick steps T' (h.altBucket b evicted) (BucketedHashScheme.flipEntry evicted)

/-- Bounded-walk insertion of key `x` into a bucketed Cuckoo filter: tries an empty slot in `b₁`,
then in `b₂`, otherwise evicts and follows alternative buckets for up to `maxSteps` steps
(`main.tex:333-338`). -/
def insertWalk {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) (initSide : Bool) (maxSteps : ℕ)
    (T : BucketedTable B l F) (x : U) : Option (BucketedTable B l F) :=
  match T.findEmptyInBucket (h.bucket₁ x) with
  | some j => some (T.setSlot (h.bucket₁ x) j (some ⟨false, h.fp x⟩))
  | none =>
    match T.findEmptyInBucket (h.bucket₂ x) with
    | some j => some (T.setSlot (h.bucket₂ x) j (some ⟨true, h.fp x⟩))
    | none =>
      let b0 := h.bucketOf x initSide
      let e0 : BucketEntry F := ⟨initSide, h.fp x⟩
      evictLoop h pick maxSteps T b0 e0

/-- Equation lemma for `evictLoop` at `0` remaining steps. -/
@[simp] theorem evictLoop_zero {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) (T : BucketedTable B l F) (b : Fin B) (e : BucketEntry F) :
    evictLoop h pick 0 T b e = none := by rfl

/-- Equation lemma for `evictLoop` at `steps + 1` remaining steps. -/
theorem evictLoop_succ {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) (steps : ℕ) (T : BucketedTable B l F) (b : Fin B) (e : BucketEntry F) :
    evictLoop h pick (steps + 1) T b e =
      match T.findEmptyInBucket b with
      | some j => some (T.setSlot b j (some e))
      | none =>
        let j := pick steps
        match T.slots b j with
        | none => some (T.setSlot b j (some e))
        | some evicted =>
          evictLoop h pick steps (T.setSlot b j (some e)) (h.altBucket b evicted)
            (BucketedHashScheme.flipEntry evicted) := by rfl

/-- Equation lemma unfolding one step of `insertWalk`. -/
theorem insertWalk_eq {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) (initSide : Bool) (maxSteps : ℕ)
    (T : BucketedTable B l F) (x : U) :
    T.insertWalk h pick initSide maxSteps x =
      match T.findEmptyInBucket (h.bucket₁ x) with
      | some j => some (T.setSlot (h.bucket₁ x) j (some ⟨false, h.fp x⟩))
      | none =>
        match T.findEmptyInBucket (h.bucket₂ x) with
        | some j => some (T.setSlot (h.bucket₂ x) j (some ⟨true, h.fp x⟩))
        | none => evictLoop h pick maxSteps T (h.bucketOf x initSide) ⟨initSide, h.fp x⟩ := by rfl

end BucketedTable

/-! ### Overlapping-Window Cuckoo Filter (§2.1, §3.2) -/

/-- Entry stored in a slot of a $(2, l)$ windowed Cuckoo filter: choice bit (`false` for first
window, `true` for second window), window offset `offset ∈ Fin l`, and fingerprint
(`main.tex:423-428`). -/
@[ext] structure WindowEntry (l : ℕ) (F : Type*) where
  /-- Choice bit: `false` indicates first window, `true` indicates second window. -/
  choice : Bool
  /-- Offset within the window (`0 ≤ offset < l`). -/
  offset : Fin l
  /-- Stored key fingerprint. -/
  fp : F
  deriving DecidableEq

/-- Hash configuration for a $(2, l)$ windowed Cuckoo filter with `W` windows (`main.tex:378-381`,
`main.tex:418-436`). -/
@[ext] structure WindowedHashScheme (U : Type*) (W : ℕ) (F : Type*) where
  /-- Fingerprint hash function `f₀ : U → F`. -/
  fp : U → F
  /-- First window hash function `f₁ : U → [W]`. -/
  window₁ : U → Fin W
  /-- Nonzero offset hash function `f₂ : F → {1, ..., W - 1}`. -/
  offset : F → ℕ
  /-- Every offset is strictly positive so the two candidate windows are distinct. -/
  offset_pos : ∀ f, 0 < offset f
  /-- Every offset is strictly less than the number of windows `W`. -/
  offset_lt : ∀ f, offset f < W

namespace WindowedHashScheme

/-- Second candidate window `w' = (w + f₂(f₀(x))) mod W` (`main.tex:379`, `main.tex:434`). -/
def window₂ {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F) (x : U) : Fin W :=
  addMod (h.window₁ x) (h.offset (h.fp x))

/-- Candidate window selected by choice bit `c` for key `x`. -/
def windowOf {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F) (x : U) (c : Bool) : Fin W :=
  if c then h.window₂ x else h.window₁ x

/-- Alternative window computed from current window `w`, choice bit `c`, and fingerprint `f`. -/
def altWindow {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F)
    (w : Fin W) (c : Bool) (f : F) : Fin W :=
  altIndex w c (h.offset f)

/-- Equation lemma exposing the definition of `window₂`. -/
theorem window₂_eq {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F) (x : U) :
    h.window₂ x = addMod (h.window₁ x) (h.offset (h.fp x)) := by rfl

/-- Equation lemma exposing `altWindow` in terms of `altIndex`. -/
theorem altWindow_eq {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F)
    (w : Fin W) (c : Bool) (f : F) :
    h.altWindow w c f = altIndex w c (h.offset f) := by rfl

@[simp] theorem windowOf_false {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F) (x : U) :
    h.windowOf x false = h.window₁ x := by rfl

@[simp] theorem windowOf_true {U F : Type*} {W : ℕ} (h : WindowedHashScheme U W F) (x : U) :
    h.windowOf x true = h.window₂ x := by rfl

end WindowedHashScheme

/-- Slot index `w + o` in a linear windowed array of `s = W + l - 1` slots (`main.tex:304`,
`main.tex:418-425`). -/
@[expose] def windowSlot {W l : ℕ} (w : Fin W) (o : Fin l) : Fin (W + l - 1) :=
  ⟨w.val + o.val, by omega⟩

@[simp] theorem windowSlot_val {W l : ℕ} (w : Fin W) (o : Fin l) :
    (windowSlot w o).val = w.val + o.val := by rfl

/-- Slot index `(w + o) mod W` in a cyclic (wrap-around) windowed array of `W` slots
(`main.tex:419`). -/
@[expose] def cyclicSlot {W l : ℕ} (w : Fin W) (o : Fin l) : Fin W :=
  addMod w o.val

@[simp] theorem cyclicSlot_val {W l : ℕ} (w : Fin W) (o : Fin l) :
    (cyclicSlot w o).val = (w.val + o.val) % W := by rfl

/-- Linear $(2, l)$ windowed Cuckoo filter table with `W` overlapping windows and `W + l - 1`
total slots (`main.tex:304`, `main.tex:418-438`). -/
@[ext] structure WindowedTable (W l : ℕ) (F : Type*) where
  /-- Flat slot array of length `W + l - 1`. -/
  slots : Fin (W + l - 1) → Option (WindowEntry l F)

namespace WindowedTable

/-- Empty linear windowed Cuckoo filter table. -/
def empty (W l : ℕ) (F : Type*) : WindowedTable W l F :=
  ⟨fun _ ↦ none⟩

@[simp] theorem empty_slots (W l : ℕ) (F : Type*) (i : Fin (W + l - 1)) :
    (empty W l F).slots i = none := by rfl

/-- Update a single slot `i` in a linear windowed Cuckoo filter table. -/
def setSlot {W l : ℕ} {F : Type*} (T : WindowedTable W l F)
    (i : Fin (W + l - 1)) (v : Option (WindowEntry l F)) : WindowedTable W l F :=
  ⟨fun i' ↦ if i' = i then v else T.slots i'⟩

@[simp] theorem setSlot_same {W l : ℕ} {F : Type*} (T : WindowedTable W l F)
    (i : Fin (W + l - 1)) (v : Option (WindowEntry l F)) :
    (T.setSlot i v).slots i = v := by
  simp [setSlot]

/-- Updating slot `i` leaves every distinct slot `i'` unchanged. -/
theorem setSlot_of_ne {W l : ℕ} {F : Type*} (T : WindowedTable W l F)
    {i i' : Fin (W + l - 1)} (hne : i' ≠ i) (v : Option (WindowEntry l F)) :
    (T.setSlot i v).slots i' = T.slots i' := by
  simp [setSlot, hne]

/-- Placement validity invariant: every stored entry at slot `i` has a valid window origin
`i - e.offset ∈ [W]` so its window address is uniquely reconstructible (`main.tex:423-425`). -/
def ValidPlacement {W l : ℕ} {F : Type*} (T : WindowedTable W l F) : Prop :=
  ∀ (i : Fin (W + l - 1)) (e : WindowEntry l F),
    T.slots i = some e → e.offset.val ≤ i.val ∧ i.val - e.offset.val < W

/-- Characterization of `WindowedTable.ValidPlacement`. -/
theorem validPlacement_iff {W l : ℕ} {F : Type*} (T : WindowedTable W l F) :
    T.ValidPlacement ↔
      ∀ (i : Fin (W + l - 1)) (e : WindowEntry l F),
        T.slots i = some e → e.offset.val ≤ i.val ∧ i.val - e.offset.val < W := by
  constructor <;> intro h i e hi <;> exact h i e hi

/-- An empty windowed table vacuously satisfies `ValidPlacement`. -/
theorem validPlacement_empty (W l : ℕ) (F : Type*) :
    (empty W l F).ValidPlacement := by
  intro i e h
  simp [empty] at h

/-- Placing an entry with offset `o` into slot `windowSlot w o` preserves `ValidPlacement`. -/
theorem validPlacement_setSlot_windowSlot {W l : ℕ} {F : Type*}
    {T : WindowedTable W l F} (hvp : T.ValidPlacement)
    (w : Fin W) (c : Bool) (o : Fin l) (f : F) :
    (T.setSlot (windowSlot w o) (some ⟨c, o, f⟩)).ValidPlacement := by
  intro i e hslot
  by_cases hi : i = windowSlot w o
  · subst hi
    simp only [setSlot_same, Option.some.injEq] at hslot
    subst hslot
    simp only [windowSlot_val]
    exact ⟨Nat.le_add_left o.val w.val, by omega⟩
  · rw [T.setSlot_of_ne hi] at hslot
    exact hvp i e hslot

/-- Reconstruct the window address `i - e.offset` from a valid slot index and stored offset
(`main.tex:423-425`, `main.tex:434`). -/
def currentWindow {W l : ℕ} {F : Type*} {i : Fin (W + l - 1)} {e : WindowEntry l F}
    (hvalid : e.offset.val ≤ i.val ∧ i.val - e.offset.val < W) : Fin W :=
  ⟨i.val - e.offset.val, hvalid.2⟩

@[simp] theorem currentWindow_val {W l : ℕ} {F : Type*} {i : Fin (W + l - 1)}
    {e : WindowEntry l F} (hvalid : e.offset.val ≤ i.val ∧ i.val - e.offset.val < W) :
    (currentWindow hvalid).val = i.val - e.offset.val := by rfl

/-- Query predicate for a linear windowed Cuckoo filter given candidate windows `w₁, w₂` and
fingerprint `f`: checks exact choice bit, window offset, and fingerprint at all `2 * l` candidate
slots (`main.tex:436`). -/
def queryRaw {W l : ℕ} {F : Type*} [DecidableEq F]
    (T : WindowedTable W l F) (w₁ w₂ : Fin W) (f : F) : Bool :=
  decide ((∃ o : Fin l, T.slots (windowSlot w₁ o) = some ⟨false, o, f⟩) ∨
    (∃ o : Fin l, T.slots (windowSlot w₂ o) = some ⟨true, o, f⟩))

/-- Key membership query for a linear windowed Cuckoo filter under hash scheme `h`. -/
def query {U F : Type*} {W l : ℕ} [DecidableEq F]
    (T : WindowedTable W l F) (h : WindowedHashScheme U W F) (x : U) : Bool :=
  T.queryRaw (h.window₁ x) (h.window₂ x) (h.fp x)

/-- Characterization of a positive raw query in a linear windowed Cuckoo filter. -/
theorem queryRaw_eq_true_iff {W l : ℕ} {F : Type*} [DecidableEq F]
    (T : WindowedTable W l F) (w₁ w₂ : Fin W) (f : F) :
    T.queryRaw w₁ w₂ f = true ↔
      (∃ o : Fin l, T.slots (windowSlot w₁ o) = some ⟨false, o, f⟩) ∨
      (∃ o : Fin l, T.slots (windowSlot w₂ o) = some ⟨true, o, f⟩) := by
  simp [queryRaw]

/-- Characterization of a positive key query in a linear windowed Cuckoo filter. -/
theorem query_eq_true_iff {U F : Type*} {W l : ℕ} [DecidableEq F]
    (T : WindowedTable W l F) (h : WindowedHashScheme U W F) (x : U) :
    T.query h x = true ↔
      (∃ o : Fin l, T.slots (windowSlot (h.window₁ x) o) = some ⟨false, o, h.fp x⟩) ∨
      (∃ o : Fin l, T.slots (windowSlot (h.window₂ x) o) = some ⟨true, o, h.fp x⟩) :=
  T.queryRaw_eq_true_iff (h.window₁ x) (h.window₂ x) (h.fp x)

/-- Number of occupied slots in `T` storing choice bit `c` and window offset `o`. -/
def choiceOffsetCount {W l : ℕ} {F : Type*}
    (T : WindowedTable W l F) (c : Bool) (o : Fin l) : ℕ :=
  (Finset.univ.filter fun i : Fin (W + l - 1) ↦
    (match T.slots i with
    | some e => e.choice == c && e.offset == o
    | none => false) = true).card

/-- Total number of occupied slots in a linear windowed Cuckoo filter table. -/
def occupiedCount {W l : ℕ} {F : Type*} (T : WindowedTable W l F) : ℕ :=
  (Finset.univ.filter fun i : Fin (W + l - 1) ↦ (T.slots i).isSome).card

/-- Summing `choiceOffsetCount` over all `(choice, offset)` pairs recovers `occupiedCount`. -/
theorem sum_choiceOffsetCount {W l : ℕ} {F : Type*} (T : WindowedTable W l F) :
    ∑ p : Bool × Fin l, T.choiceOffsetCount p.1 p.2 = T.occupiedCount := by
  unfold choiceOffsetCount occupiedCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    cases h : T.slots q.2 with
    | none => simp [h] at hq
    | some e => simp [h]
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq₁ hq₂
    rcases q₁ with ⟨⟨c₁, o₁⟩, i₁⟩
    rcases q₂ with ⟨⟨c₂, o₂⟩, i₂⟩
    dsimp only at heq
    subst heq
    cases h : T.slots i₁ with
    | none => simp [h] at hq₁
    | some e =>
      simp only [h, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
      rcases hq₁ with ⟨rfl, rfl⟩
      rcases hq₂ with ⟨hc, ho⟩
      subst hc; subst ho; rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : T.slots i with
    | none => simp [h] at hi
    | some e =>
      exact ⟨⟨(e.choice, e.offset), i⟩, by simp [h], rfl⟩

/-- An empty linear windowed table has zero occupied slots. -/
@[simp] theorem occupiedCount_empty (W l : ℕ) (F : Type*) :
    (empty W l F).occupiedCount = 0 := by
  simp [occupiedCount, empty]

/-- The occupied slot count of a linear windowed table never exceeds `W + l - 1`. -/
theorem occupiedCount_le {W l : ℕ} {F : Type*} (T : WindowedTable W l F) :
    T.occupiedCount ≤ W + l - 1 := by
  calc T.occupiedCount
      ≤ (Finset.univ : Finset (Fin (W + l - 1))).card := Finset.card_filter_le _ _
    _ = W + l - 1 := by simp

/-- Writing an entry into an empty linear windowed slot increases `occupiedCount` by `1`. -/
theorem occupiedCount_setSlot_of_none {W l : ℕ} {F : Type*}
    (T : WindowedTable W l F) {i : Fin (W + l - 1)} (hempty : T.slots i = none)
    (e : WindowEntry l F) :
    (T.setSlot i (some e)).occupiedCount = T.occupiedCount + 1 := by
  unfold occupiedCount
  have hset :
      (Finset.univ.filter fun i' : Fin (W + l - 1) ↦ ((T.setSlot i (some e)).slots i').isSome) =
        insert i (Finset.univ.filter fun i' : Fin (W + l - 1) ↦ (T.slots i').isSome) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : i' = i
    · subst h
      simp
    · rw [T.setSlot_of_ne h]
      simp [h]
  have hnotmem : i ∉ (Finset.univ.filter fun i' : Fin (W + l - 1) ↦ (T.slots i').isSome) := by
    simp [hempty]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Overwriting an already occupied linear windowed slot preserves `occupiedCount`. -/
theorem occupiedCount_setSlot_of_some {W l : ℕ} {F : Type*}
    (T : WindowedTable W l F) {i : Fin (W + l - 1)} {old : WindowEntry l F}
    (hfull : T.slots i = some old) (e : WindowEntry l F) :
    (T.setSlot i (some e)).occupiedCount = T.occupiedCount := by
  unfold occupiedCount
  congr 1
  ext i'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i' = i
  · subst h
    rw [T.setSlot_same i' (some e), hfull]
    simp
  · rw [T.setSlot_of_ne h]

/-- Expresses `choiceOffsetCount` as a filter over mapped `(choice, offset)` tags. -/
theorem choiceOffsetCount_eq_card_map {W l : ℕ} {F : Type*}
    (T : WindowedTable W l F) (c : Bool) (o : Fin l) :
    T.choiceOffsetCount c o =
      (Finset.univ.filter fun i : Fin (W + l - 1) ↦
        (match (T.slots i).map (fun e ↦ ((e.choice, e.offset), e.fp)) with
        | some v => v.1 == (c, o)
        | none => false) = true).card := by
  unfold choiceOffsetCount
  congr 1
  ext i
  cases h : T.slots i <;> simp [h]

/-- Find an empty slot offset in window `w`, if one exists. -/
def findEmptyInWindow {W l : ℕ} {F : Type*} (T : WindowedTable W l F) (w : Fin W) :
    Option (Fin l) :=
  (List.finRange l).find? fun o ↦ (T.slots (windowSlot w o)).isNone

/-- Any offset returned by `findEmptyInWindow` addresses an empty slot. -/
theorem findEmptyInWindow_eq_some {W l : ℕ} {F : Type*} {T : WindowedTable W l F}
    {w : Fin W} {o : Fin l} (h : T.findEmptyInWindow w = some o) :
    T.slots (windowSlot w o) = none := by
  have hmem := List.find?_some h
  cases hslot : T.slots (windowSlot w o) with
  | none => rfl
  | some e => simp [hslot] at hmem

/-- `findEmptyInWindow` returns `none` iff every slot in window `w` is occupied. -/
theorem findEmptyInWindow_eq_none_iff {W l : ℕ} {F : Type*} (T : WindowedTable W l F) (w : Fin W) :
    T.findEmptyInWindow w = none ↔ ∀ o : Fin l, T.slots (windowSlot w o) ≠ none := by
  unfold findEmptyInWindow
  rw [List.find?_eq_none]
  constructor
  · intro h o ho
    have := h o (List.mem_finRange o)
    simp [ho] at this
  · intro h o _
    cases hslot : T.slots (windowSlot w o) with
    | none => exact absurd hslot (h o)
    | some _ => simp

/-- Recursive bounded eviction walk for a linear windowed Cuckoo filter (`main.tex:430-435`,
Figure 4 at `main.tex:397-402`): checks both candidate windows `wCur` and `wAlt` of the displaced
fingerprint (allowing direct re-insertion into its current window when a free slot exists there,
as in Figure 4), and otherwise evicts a slot chosen by `pick` and reconstructs the evicted
fingerprint's windows from its stored choice and offset bits. -/
def evictLoop {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) : ℕ → WindowedTable W l F → Fin W → Bool → F →
    Option (WindowedTable W l F)
  | 0, _, _, _, _ => none
  | steps + 1, T, wCur, cCur, f =>
    let wAlt := h.altWindow wCur cCur f
    match T.findEmptyInWindow wCur with
    | some o => some (T.setSlot (windowSlot wCur o) (some ⟨cCur, o, f⟩))
    | none =>
      match T.findEmptyInWindow wAlt with
      | some o => some (T.setSlot (windowSlot wAlt o) (some ⟨!cCur, o, f⟩))
      | none =>
        let (useAlt, oVic) := pick steps
        let wVic := if useAlt then wAlt else wCur
        let cVic := if useAlt then !cCur else cCur
        let iVic := windowSlot wVic oVic
        match T.slots iVic with
        | none => some (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
        | some evicted =>
          if hvalid : evicted.offset.val ≤ iVic.val ∧ iVic.val - evicted.offset.val < W then
            let T' := T.setSlot iVic (some ⟨cVic, oVic, f⟩)
            let wEvCur := currentWindow hvalid
            evictLoop h pick steps T' wEvCur evicted.choice evicted.fp
          else
            none

/-- Bounded-walk insertion of key `x` into a linear windowed Cuckoo filter (`main.tex:430-435`). -/
def insertWalk {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) (maxSteps : ℕ)
    (T : WindowedTable W l F) (x : U) : Option (WindowedTable W l F) :=
  match T.findEmptyInWindow (h.window₁ x) with
  | some o => some (T.setSlot (windowSlot (h.window₁ x) o) (some ⟨false, o, h.fp x⟩))
  | none =>
    match T.findEmptyInWindow (h.window₂ x) with
    | some o => some (T.setSlot (windowSlot (h.window₂ x) o) (some ⟨true, o, h.fp x⟩))
    | none => evictLoop h pick maxSteps T (h.window₁ x) false (h.fp x)

/-- Lookup-and-insert operation used in evaluation: only inserts `x` if `x` is not already reported
present (`main.tex:633`). -/
def lookupAndInsert {U F : Type*} {W l : ℕ} [DecidableEq F]
    (h : WindowedHashScheme U W F) (pick : ℕ → Bool × Fin l) (maxSteps : ℕ)
    (T : WindowedTable W l F) (x : U) : Option (WindowedTable W l F) :=
  if T.query h x then some T else T.insertWalk h pick maxSteps x

@[simp] theorem evictLoop_zero {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) (T : WindowedTable W l F) (wCur : Fin W) (cCur : Bool) (f : F) :
    evictLoop h pick 0 T wCur cCur f = none := by rfl

/-- Equation lemma unfolding one step of `WindowedTable.evictLoop`. -/
theorem evictLoop_succ {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) (steps : ℕ) (T : WindowedTable W l F)
    (wCur : Fin W) (cCur : Bool) (f : F) :
    evictLoop h pick (steps + 1) T wCur cCur f =
      let wAlt := h.altWindow wCur cCur f
      match T.findEmptyInWindow wCur with
      | some o => some (T.setSlot (windowSlot wCur o) (some ⟨cCur, o, f⟩))
      | none =>
        match T.findEmptyInWindow wAlt with
        | some o => some (T.setSlot (windowSlot wAlt o) (some ⟨!cCur, o, f⟩))
        | none =>
          let (useAlt, oVic) := pick steps
          let wVic := if useAlt then wAlt else wCur
          let cVic := if useAlt then !cCur else cCur
          let iVic := windowSlot wVic oVic
          match T.slots iVic with
          | none => some (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
          | some evicted =>
            if hvalid : evicted.offset.val ≤ iVic.val ∧ iVic.val - evicted.offset.val < W then
              evictLoop h pick steps (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
                (currentWindow hvalid) evicted.choice evicted.fp
            else
              none := by rfl

/-- Equation lemma unfolding `WindowedTable.insertWalk`. -/
theorem insertWalk_eq {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) (maxSteps : ℕ) (T : WindowedTable W l F) (x : U) :
    T.insertWalk h pick maxSteps x =
      match T.findEmptyInWindow (h.window₁ x) with
      | some o => some (T.setSlot (windowSlot (h.window₁ x) o) (some ⟨false, o, h.fp x⟩))
      | none =>
        match T.findEmptyInWindow (h.window₂ x) with
        | some o => some (T.setSlot (windowSlot (h.window₂ x) o) (some ⟨true, o, h.fp x⟩))
        | none => evictLoop h pick maxSteps T (h.window₁ x) false (h.fp x) := by rfl

/-- Equation lemma unfolding `WindowedTable.lookupAndInsert`. -/
theorem lookupAndInsert_eq {U F : Type*} {W l : ℕ} [DecidableEq F]
    (h : WindowedHashScheme U W F) (pick : ℕ → Bool × Fin l) (maxSteps : ℕ)
    (T : WindowedTable W l F) (x : U) :
    T.lookupAndInsert h pick maxSteps x =
      if T.query h x then some T else T.insertWalk h pick maxSteps x := by rfl

end WindowedTable

/-- Cyclic (wrap-around) $(2, l)$ windowed Cuckoo filter table with `W` windows and `W` total
slots (`main.tex:419`). -/
@[ext] structure CyclicWindowedTable (W l : ℕ) (F : Type*) where
  /-- Cyclic slot array of length `W`. -/
  slots : Fin W → Option (WindowEntry l F)

namespace CyclicWindowedTable

/-- Empty cyclic windowed Cuckoo filter table. -/
def empty (W l : ℕ) (F : Type*) : CyclicWindowedTable W l F :=
  ⟨fun _ ↦ none⟩

@[simp] theorem empty_slots (W l : ℕ) (F : Type*) (i : Fin W) :
    (empty W l F).slots i = none := by rfl

/-- Query predicate for a cyclic windowed Cuckoo filter (`main.tex:419`, `main.tex:436`). -/
def queryRaw {W l : ℕ} {F : Type*} [DecidableEq F]
    (T : CyclicWindowedTable W l F) (w₁ w₂ : Fin W) (f : F) : Bool :=
  decide ((∃ o : Fin l, T.slots (cyclicSlot w₁ o) = some ⟨false, o, f⟩) ∨
    (∃ o : Fin l, T.slots (cyclicSlot w₂ o) = some ⟨true, o, f⟩))

/-- Key membership query for a cyclic windowed Cuckoo filter under hash scheme `h`. -/
def query {U F : Type*} {W l : ℕ} [DecidableEq F]
    (T : CyclicWindowedTable W l F) (h : WindowedHashScheme U W F) (x : U) : Bool :=
  T.queryRaw (h.window₁ x) (h.window₂ x) (h.fp x)

/-- Characterization of a positive raw query in a cyclic windowed Cuckoo filter. -/
theorem queryRaw_eq_true_iff {W l : ℕ} {F : Type*} [DecidableEq F]
    (T : CyclicWindowedTable W l F) (w₁ w₂ : Fin W) (f : F) :
    T.queryRaw w₁ w₂ f = true ↔
      (∃ o : Fin l, T.slots (cyclicSlot w₁ o) = some ⟨false, o, f⟩) ∨
      (∃ o : Fin l, T.slots (cyclicSlot w₂ o) = some ⟨true, o, f⟩) := by
  simp [queryRaw]

/-- Number of occupied slots in `T` storing choice bit `c` and window offset `o`. -/
def choiceOffsetCount {W l : ℕ} {F : Type*}
    (T : CyclicWindowedTable W l F) (c : Bool) (o : Fin l) : ℕ :=
  (Finset.univ.filter fun i : Fin W ↦
    (match T.slots i with
    | some e => e.choice == c && e.offset == o
    | none => false) = true).card

/-- Total number of occupied slots in a cyclic windowed Cuckoo filter table. -/
def occupiedCount {W l : ℕ} {F : Type*} (T : CyclicWindowedTable W l F) : ℕ :=
  (Finset.univ.filter fun i : Fin W ↦ (T.slots i).isSome).card

/-- Summing `choiceOffsetCount` over all `(choice, offset)` pairs recovers `occupiedCount`. -/
theorem sum_choiceOffsetCount {W l : ℕ} {F : Type*} (T : CyclicWindowedTable W l F) :
    ∑ p : Bool × Fin l, T.choiceOffsetCount p.1 p.2 = T.occupiedCount := by
  unfold choiceOffsetCount occupiedCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    cases h : T.slots q.2 with
    | none => simp [h] at hq
    | some e => simp [h]
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq₁ hq₂
    rcases q₁ with ⟨⟨c₁, o₁⟩, i₁⟩
    rcases q₂ with ⟨⟨c₂, o₂⟩, i₂⟩
    dsimp only at heq
    subst heq
    cases h : T.slots i₁ with
    | none => simp [h] at hq₁
    | some e =>
      simp only [h, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
      rcases hq₁ with ⟨rfl, rfl⟩
      rcases hq₂ with ⟨hc, ho⟩
      subst hc; subst ho; rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : T.slots i with
    | none => simp [h] at hi
    | some e =>
      exact ⟨⟨(e.choice, e.offset), i⟩, by simp [h], rfl⟩

/-- The occupied slot count of a cyclic windowed table never exceeds `W`. -/
theorem occupiedCount_le {W l : ℕ} {F : Type*} (T : CyclicWindowedTable W l F) :
    T.occupiedCount ≤ W := by
  calc T.occupiedCount
      ≤ (Finset.univ : Finset (Fin W)).card := Finset.card_filter_le _ _
    _ = W := by simp

/-- Expresses cyclic `choiceOffsetCount` as a filter over mapped `(choice, offset)` tags. -/
theorem choiceOffsetCount_eq_card_map {W l : ℕ} {F : Type*}
    (T : CyclicWindowedTable W l F) (c : Bool) (o : Fin l) :
    T.choiceOffsetCount c o =
      (Finset.univ.filter fun i : Fin W ↦
        (match (T.slots i).map (fun e ↦ ((e.choice, e.offset), e.fp)) with
        | some v => v.1 == (c, o)
        | none => false) = true).card := by
  unfold choiceOffsetCount
  congr 1
  ext i
  cases h : T.slots i <;> simp [h]

end CyclicWindowedTable

end

end Papers.arxiv_2505_05847
