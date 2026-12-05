module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Wakiyama, Tomohiro I, Hiroshi
   Sakamoto, "Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic
   Encryption", arXiv:2505.12869, https://arxiv.org/abs/2505.12869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Monotone.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Consistency-Based Feature Selection, Plaintext CWC, and Bitwise FHE Arithmetic

Core definitions and foundational theorems for the formalization of Koki Wakiyama, Tomohiro I,
and Hiroshi Sakamoto, *Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic
Encryption* (`arXiv:2505.12869`), covering Section 3 (Preliminaries, Algorithm 1 `cwc`, Tables 2–3,
and bitwise FHE arithmetic) and Section 4.1 (power-of-two dataset padding).

## Main definitions

- `Papers.arxiv_2505_12869.Dataset`: binary feature dataset `(D, F, C)` with `n` samples and `k`
  features (`main.tex:127-129`, `main.tex:569`).
- `Papers.arxiv_2505_12869.IsConsistent`, `Papers.arxiv_2505_12869.IsMinimalConsistent`:
  consistency and minimality of a feature subset `S ⊆ F` (`main.tex:131-133`).
- `Papers.arxiv_2505_12869.IsConsistencyMeasure`, `Papers.arxiv_2505_12869.binaryConsistency`:
  general consistency measures (determinacy + monotonicity) and the binary consistency measure
  `μ_bin` (`main.tex:171-176`).
- `Papers.arxiv_2505_12869.cwcAscending`, `Papers.arxiv_2505_12869.cwcDescending`: plaintext
  Algorithm 1 (`\label{cwc}`, `main.tex:183-196`) in ascending (`i = 1, ..., k`) and descending
  (`t = k, ..., 1`) elimination order.
- `Papers.arxiv_2505_12869.padDepth`, `Papers.arxiv_2505_12869.padDataset`: power-of-two dummy
  padding (`main.tex:251-252`).
- `Papers.arxiv_2505_12869.fullAdderSum`, `Papers.arxiv_2505_12869.fullAdderCarry`,
  `Papers.arxiv_2505_12869.rippleAdder`: bitwise XOR/AND full-adder and comparison primitives
  (`main.tex:209-218`).

## Main results

- `Papers.arxiv_2505_12869.binaryConsistency_isConsistencyMeasure`: `μ_bin` satisfies determinacy
  and monotonicity.
- `Papers.arxiv_2505_12869.isConsistent_iff_adjacent_of_monotone`: equivalence between global
  consistency and adjacent-row consistency after sorting.
- `Papers.arxiv_2505_12869.cwcAscending_isMinimalConsistent`,
  `Papers.arxiv_2505_12869.cwcDescending_isMinimalConsistent`: correctness of Algorithm 1.
- `Papers.arxiv_2505_12869.isConsistent_padDataset_iff`,
  `Papers.arxiv_2505_12869.cwcDescending_padDataset`: invariance under power-of-two padding.
- `Papers.arxiv_2505_12869.rippleAdder_eq_add`, `Papers.arxiv_2505_12869.carryOutGt_iff`,
  `Papers.arxiv_2505_12869.twosComplementGt_iff`: correctness of bitwise FHE arithmetic.
- Concrete Table 2 (`Shin2017`) verification, plus compiling counterexamples for the three minor
  source discrepancies recorded in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_12869

/-! ### General Consistency Definitions -/

section General

variable {D F α β : Type*}

/-- A subset `S` of features is *consistent* on a dataset `(feat, cls)` if any two data samples
agreeing on every feature in `S` have the same class label (`main.tex:132`). -/
@[expose] def IsConsistentFn (feat : D → F → α) (cls : D → β) (S : Finset F) : Prop :=
  ∀ d d' : D, (∀ f ∈ S, feat d f = feat d' f) → cls d = cls d'

/-- A subset `S` of features is *minimal consistent* if `S` is consistent and no proper subset of
`S` is consistent (`main.tex:133`). -/
@[expose] def IsMinimalConsistentFn (feat : D → F → α) (cls : D → β) (S : Finset F) : Prop :=
  IsConsistentFn feat cls S ∧ ∀ T : Finset F, T ⊂ S → ¬ IsConsistentFn feat cls T

/-- Consistency is monotone with respect to feature subset inclusion. -/
theorem isConsistentFn_mono {feat : D → F → α} {cls : D → β} {S T : Finset F}
    (hST : S ⊆ T) (hS : IsConsistentFn feat cls S) : IsConsistentFn feat cls T :=
  fun d d' hT => hS d d' fun f hf => hT f (hST hf)

/-- A nonnegative set function `μ : Finset F → NNReal` is a *consistency measure* for `(feat, cls)`
if it satisfies determinacy (`μ S = 0 ↔ IsConsistentFn feat cls S`) and antitonicity
(`S ⊆ T → μ T ≤ μ S`) (`main.tex:171-174`). -/
@[expose] def IsConsistencyMeasure (feat : D → F → α) (cls : D → β)
    (μ : Finset F → NNReal) : Prop :=
  (∀ S : Finset F, μ S = 0 ↔ IsConsistentFn feat cls S) ∧
    (∀ S T : Finset F, S ⊆ T → μ T ≤ μ S)

/-- The binary consistency measure `μ_bin(S) = 0` if `S` is consistent and `1` otherwise
(`main.tex:175-176`). -/
@[expose] noncomputable def binaryConsistencyFn (feat : D → F → α) (cls : D → β)
    (S : Finset F) : NNReal := by
  classical
  exact if IsConsistentFn feat cls S then 0 else 1

/-- The binary consistency measure `μ_bin` satisfies determinacy and monotonicity. -/
theorem binaryConsistencyFn_isConsistencyMeasure (feat : D → F → α) (cls : D → β) :
    IsConsistencyMeasure feat cls (binaryConsistencyFn feat cls) := by
  classical
  constructor
  · intro S
    simp only [binaryConsistencyFn]
    by_cases h : IsConsistentFn feat cls S
    · simp [h]
    · simp [h]
  · intro S T hST
    simp only [binaryConsistencyFn]
    by_cases hT : IsConsistentFn feat cls T <;> by_cases hS : IsConsistentFn feat cls S
    · simp [hT, hS]
    · simp [hT, hS]
    · exact absurd (isConsistentFn_mono hST hS) hT
    · simp [hT, hS]

/-- Minimality characterization via single-element removals: a consistent subset `S` is minimal
consistent iff removing any single feature from `S` breaks consistency. -/
theorem isMinimalConsistentFn_iff_erase [DecidableEq F] {feat : D → F → α} {cls : D → β}
    {S : Finset F} :
    IsMinimalConsistentFn feat cls S ↔
      IsConsistentFn feat cls S ∧ ∀ f ∈ S, ¬ IsConsistentFn feat cls (S.erase f) := by
  constructor
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun f hf => hmin (S.erase f) (Finset.erase_ssubset hf)⟩
  · rintro ⟨hS, herase⟩
    refine ⟨hS, fun T hTS hT => ?_⟩
    obtain ⟨f, hfS, hfT⟩ := Finset.exists_of_ssubset hTS
    have hsub : T ⊆ S.erase f := Finset.subset_erase.mpr ⟨hTS.subset, hfT⟩
    exact herase f hfS (isConsistentFn_mono hsub hT)

end General

/-! ### Binary Datasets and Consistency -/

/-- A binary dataset `(D, F, C)` consisting of `n` data samples, `k` binary features, and a binary
class label (`main.tex:127-129`, `main.tex:569`). -/
@[ext] structure Dataset (n k : ℕ) where
  /-- Feature values `d_i(f_j) ∈ {0, 1}` for sample `i` and feature `j`. -/
  features : Fin n → Fin k → Bool
  /-- Class label `d_i(C) ∈ {0, 1}` for sample `i`. -/
  label : Fin n → Bool

/-- A single row of a binary dataset with `k` features and one class label. -/
@[ext] structure Row (k : ℕ) where
  /-- Feature vector `(f_1, ..., f_k)`. -/
  features : Fin k → Bool
  /-- Class label `C`. -/
  label : Bool
deriving DecidableEq

/-- View a dataset as a function from sample indices to rows. -/
@[expose] def Dataset.row {n k : ℕ} (D : Dataset n k) (i : Fin n) : Row k :=
  ⟨D.features i, D.label i⟩

/-- Build a dataset from a family of rows. -/
@[expose] def Dataset.ofRows {n k : ℕ} (rows : Fin n → Row k) : Dataset n k where
  features i := (rows i).features
  label i := (rows i).label

@[simp] theorem Dataset.row_ofRows {n k : ℕ} (rows : Fin n → Row k) (i : Fin n) :
    (Dataset.ofRows rows).row i = rows i := rfl

@[simp] theorem Dataset.ofRows_row {n k : ℕ} (D : Dataset n k) :
    Dataset.ofRows D.row = D := rfl

@[simp] theorem Dataset.row_features {n k : ℕ} (D : Dataset n k) (i : Fin n) :
    (D.row i).features = D.features i := rfl

@[simp] theorem Dataset.row_label {n k : ℕ} (D : Dataset n k) (i : Fin n) :
    (D.row i).label = D.label i := rfl

@[simp] theorem Dataset.ofRows_features {n k : ℕ} (rows : Fin n → Row k) (i : Fin n) :
    (Dataset.ofRows rows).features i = (rows i).features := rfl

@[simp] theorem Dataset.ofRows_label {n k : ℕ} (rows : Fin n → Row k) (i : Fin n) :
    (Dataset.ofRows rows).label i = (rows i).label := rfl

/-- Consistency of a feature subset `S ⊆ Fin k` for a binary dataset `D`. -/
@[expose] def IsConsistent {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) : Prop :=
  IsConsistentFn D.features D.label S

/-- Decidability of consistency on a finite binary dataset. -/
instance instDecidableIsConsistent {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    Decidable (IsConsistent D S) :=
  inferInstanceAs (Decidable (∀ d d' : Fin n, (∀ f ∈ S, D.features d f = D.features d' f) →
    D.label d = D.label d'))

/-- Minimal consistency of a feature subset `S ⊆ Fin k` for a binary dataset `D`. -/
@[expose] def IsMinimalConsistent {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) : Prop :=
  IsMinimalConsistentFn D.features D.label S

/-- Binary consistency indicator `μ_bin(S) ∈ {false, true}` (`false` = `0` if `S` is consistent,
`true` = `1` if `S` is inconsistent; `main.tex:175-176`). -/
@[expose] def binaryConsistencyBool {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) : Bool :=
  !decide (IsConsistent D S)

/-- `binaryConsistencyBool D S = true` iff `S` is inconsistent. -/
theorem binaryConsistencyBool_eq_true_iff {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    binaryConsistencyBool D S = true ↔ ¬ IsConsistent D S := by
  simp [binaryConsistencyBool]

/-- `binaryConsistencyBool D S = false` iff `S` is consistent. -/
theorem binaryConsistencyBool_eq_false_iff {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    binaryConsistencyBool D S = false ↔ IsConsistent D S := by
  simp [binaryConsistencyBool]

/-- The real-valued binary consistency measure `μ_bin` on `Dataset n k`. -/
@[expose] def binaryConsistency {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) : NNReal :=
  if IsConsistent D S then 0 else 1

/-- `binaryConsistency` is a valid consistency measure (determinacy + monotonicity). -/
theorem binaryConsistency_isConsistencyMeasure {n k : ℕ} (D : Dataset n k) :
    IsConsistencyMeasure D.features D.label (binaryConsistency D) := by
  have h := binaryConsistencyFn_isConsistencyMeasure D.features D.label
  have heq : binaryConsistency D = binaryConsistencyFn D.features D.label := by
    funext S
    by_cases hS : IsConsistentFn D.features D.label S
    · simp only [binaryConsistency, binaryConsistencyFn, IsConsistent, hS, ↓reduceIte]
    · simp only [binaryConsistency, binaryConsistencyFn, IsConsistent, hS, ↓reduceIte]
  rwa [heq]

/-- Monotonicity of `IsConsistent`. -/
theorem isConsistent_mono {n k : ℕ} {D : Dataset n k} {S T : Finset (Fin k)}
    (hST : S ⊆ T) (hS : IsConsistent D S) : IsConsistent D T :=
  isConsistentFn_mono hST hS

/-- Consistency depends only on the set of `(features, label)` rows up to permutation. -/
theorem isConsistent_iff_of_perm {n k : ℕ} {rows₁ rows₂ : Fin n → Row k}
    (hperm : (List.ofFn rows₁).Perm (List.ofFn rows₂)) (S : Finset (Fin k)) :
    IsConsistent (Dataset.ofRows rows₁) S ↔ IsConsistent (Dataset.ofRows rows₂) S := by
  have hmem : ∀ r, (∃ i, rows₁ i = r) ↔ (∃ j, rows₂ j = r) := fun r => by
    have := hperm.mem_iff (a := r)
    simpa [List.mem_ofFn] using this
  constructor
  · intro h i j hij
    obtain ⟨i', hi'⟩ := (hmem (rows₂ i)).mpr ⟨i, rfl⟩
    obtain ⟨j', hj'⟩ := (hmem (rows₂ j)).mpr ⟨j, rfl⟩
    have hfeat : ∀ f ∈ S, (rows₁ i').features f = (rows₁ j').features f := by
      intro f hf
      rw [hi', hj']
      exact hij f hf
    have hlbl := h i' j' hfeat
    simpa [Dataset.ofRows, hi', hj'] using hlbl
  · intro h i j hij
    obtain ⟨i', hi'⟩ := (hmem (rows₁ i)).mp ⟨i, rfl⟩
    obtain ⟨j', hj'⟩ := (hmem (rows₁ j)).mp ⟨j, rfl⟩
    have hfeat : ∀ f ∈ S, (rows₂ i').features f = (rows₂ j').features f := by
      intro f hf
      rw [hi', hj']
      exact hij f hf
    have hlbl := h i' j' hfeat
    simpa [Dataset.ofRows, hi', hj'] using hlbl

/-- Key sorting-to-consistency theorem: if rows are ordered so that a linearly-ordered key `κ` is
monotone and determines equality on `S`, then `S` is consistent iff every adjacent pair with equal
keys has equal class labels. -/
theorem isConsistent_iff_adjacent_of_monotone {n k : ℕ} {K : Type*} [LinearOrder K]
    (D : Dataset n k) (S : Finset (Fin k)) (κ : Fin n → K)
    (hmono : Monotone κ)
    (hkey : ∀ i j : Fin n, κ i = κ j ↔ ∀ f ∈ S, D.features i f = D.features j f) :
    IsConsistent D S ↔
      ∀ p : Fin (n - 1),
        κ ⟨p.val, by omega⟩ = κ ⟨p.val + 1, by omega⟩ →
          D.label ⟨p.val, by omega⟩ = D.label ⟨p.val + 1, by omega⟩ := by
  constructor
  · intro h p hp
    exact h ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ ((hkey _ _).mp hp)
  · intro hadj i j hij
    have hκ : κ i = κ j := (hkey i j).mpr hij
    have hle_case : ∀ a b : Fin n, a.val ≤ b.val → κ a = κ b → D.label a = D.label b := by
      intro a b hab hκab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        let mid : Fin n := ⟨a.val + 1, by omega⟩
        have hle1 : a ≤ mid := Nat.le_succ a.val
        have hle2 : mid ≤ b := by change a.val + 1 ≤ b.val; omega
        have hκmid : κ a = κ mid :=
          le_antisymm (hmono hle1) (hκab ▸ hmono hle2)
        have hstep : D.label a = D.label mid :=
          hadj ⟨a.val, by omega⟩ hκmid
        have hrest : D.label mid = D.label b :=
          ih mid b (by omega) (hκmid.symm.trans hκab) (by change b.val = (a.val + 1) + d; omega)
        exact hstep.trans hrest
    rcases le_total i.val j.val with hij_le | hji_le
    · exact hle_case i j hij_le hκ
    · exact (hle_case j i hji_le hκ.symm).symm

/-- Negated (inconsistency) form of `isConsistent_iff_adjacent_of_monotone`: `S` is inconsistent
iff some adjacent pair shares the same key but differs in class label. -/
theorem not_isConsistent_iff_exists_adjacent_of_monotone {n k : ℕ} {K : Type*} [LinearOrder K]
    (D : Dataset n k) (S : Finset (Fin k)) (κ : Fin n → K)
    (hmono : Monotone κ)
    (hkey : ∀ i j : Fin n, κ i = κ j ↔ ∀ f ∈ S, D.features i f = D.features j f) :
    ¬ IsConsistent D S ↔
      ∃ p : Fin (n - 1),
        κ ⟨p.val, by omega⟩ = κ ⟨p.val + 1, by omega⟩ ∧
          D.label ⟨p.val, by omega⟩ ≠ D.label ⟨p.val + 1, by omega⟩ := by
  rw [isConsistent_iff_adjacent_of_monotone D S κ hmono hkey]
  push Not
  rfl

/-! ### Algorithm 1: Plaintext CWC (`main.tex:183-196`) -/

/-- One elimination step of CWC: remove feature `f` from `S` iff `S.erase f` remains consistent. -/
@[expose] def cwcStep {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) (f : Fin k) :
    Finset (Fin k) :=
  if IsConsistent D (S.erase f) then S.erase f else S

/-- Loop body for processing a list of candidate features sequentially. -/
@[expose] def cwcFold {n k : ℕ} (D : Dataset n k) (order : List (Fin k))
    (S : Finset (Fin k)) : Finset (Fin k) :=
  order.foldl (cwcStep D) S

/-- Algorithm 1 (`\label{cwc}`, `main.tex:183-196`) over plaintexts in ascending feature order
`f_1, f_2, ..., f_k`. -/
@[expose] def cwcAscending {n k : ℕ} (D : Dataset n k) : Finset (Fin k) :=
  cwcFold D (List.finRange k) Finset.univ

/-- Algorithm 1 over plaintexts in descending feature order `f_k, f_{k-1}, ..., f_1`, matching the
loop order `for t = k, ..., 1` of Algorithms 2 and 3 (`main.tex:327`, `main.tex:390`). -/
@[expose] def cwcDescending {n k : ℕ} (D : Dataset n k) : Finset (Fin k) :=
  cwcFold D (List.finRange k).reverse Finset.univ

/-- Semantic step equation for `cwcStep` when removing `f` preserves consistency. -/
theorem cwcStep_of_consistent {n k : ℕ} (D : Dataset n k) {S : Finset (Fin k)} {f : Fin k}
    (h : IsConsistent D (S.erase f)) : cwcStep D S f = S.erase f := by
  simp only [cwcStep, h, ↓reduceIte]

/-- Semantic step equation for `cwcStep` when removing `f` breaks consistency. -/
theorem cwcStep_of_not_consistent {n k : ℕ} (D : Dataset n k) {S : Finset (Fin k)} {f : Fin k}
    (h : ¬ IsConsistent D (S.erase f)) : cwcStep D S f = S := by
  simp only [cwcStep, h, ↓reduceIte]

/-- Membership of any feature `j ≠ f` is invariant under `cwcStep D S f`. -/
theorem mem_cwcStep_of_ne {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) {f j : Fin k}
    (hjf : j ≠ f) : j ∈ cwcStep D S f ↔ j ∈ S := by
  by_cases h : IsConsistent D (S.erase f)
  · rw [cwcStep_of_consistent D h, Finset.mem_erase]
    exact and_iff_right hjf
  · rw [cwcStep_of_not_consistent D h]

/-- Base equation for `cwcFold` on the empty feature list. -/
@[simp] theorem cwcFold_nil {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    cwcFold D [] S = S := rfl

/-- Step equation for `cwcFold` on a nonempty feature list. -/
@[simp] theorem cwcFold_cons {n k : ℕ} (D : Dataset n k) (f : Fin k) (fs : List (Fin k))
    (S : Finset (Fin k)) :
    cwcFold D (f :: fs) S = cwcFold D fs (cwcStep D S f) := rfl

/-- Unfolding characterization of `cwcDescending` via `cwcFold`. -/
theorem cwcDescending_eq_fold {n k : ℕ} (D : Dataset n k) :
    cwcDescending D = cwcFold D (List.finRange k).reverse Finset.univ := rfl

/-- Bit-vector representation `b : Fin k → Bool` of a selected feature subset (`b_t = true` iff
`f_t` is selected). -/
@[expose] def subsetToBits {k : ℕ} (S : Finset (Fin k)) : Fin k → Bool :=
  fun f => decide (f ∈ S)

/-- Feature subset represented by a bit vector `b : Fin k → Bool`. -/
@[expose] def bitsToSubset {k : ℕ} (b : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun f => b f = true

@[simp] theorem mem_bitsToSubset {k : ℕ} (b : Fin k → Bool) (f : Fin k) :
    f ∈ bitsToSubset b ↔ b f = true := by
  simp [bitsToSubset]

@[simp] theorem bitsToSubset_subsetToBits {k : ℕ} (S : Finset (Fin k)) :
    bitsToSubset (subsetToBits S) = S := by
  ext f
  simp [bitsToSubset, subsetToBits]

@[simp] theorem subsetToBits_bitsToSubset {k : ℕ} (b : Fin k → Bool) :
    subsetToBits (bitsToSubset b) = b := by
  funext f
  cases h : b f <;> simp [subsetToBits, bitsToSubset, h]

/-- Each CWC step shrinks the candidate subset. -/
theorem cwcStep_subset {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) (f : Fin k) :
    cwcStep D S f ⊆ S := by
  simp only [cwcStep]
  split_ifs
  · exact Finset.erase_subset f S
  · exact Finset.Subset.rfl

/-- `cwcFold` shrinks the candidate subset. -/
theorem cwcFold_subset {n k : ℕ} (D : Dataset n k) (order : List (Fin k)) (S : Finset (Fin k)) :
    cwcFold D order S ⊆ S := by
  induction order generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons f fs ih => exact (ih (cwcStep D S f)).trans (cwcStep_subset D S f)

/-- Each CWC step preserves consistency. -/
theorem cwcStep_isConsistent {n k : ℕ} (D : Dataset n k) {S : Finset (Fin k)}
    (hS : IsConsistent D S) (f : Fin k) : IsConsistent D (cwcStep D S f) := by
  simp only [cwcStep]
  split_ifs with h
  · exact h
  · exact hS

/-- `cwcFold` preserves consistency. -/
theorem cwcFold_isConsistent {n k : ℕ} (D : Dataset n k) (order : List (Fin k))
    {S : Finset (Fin k)} (hS : IsConsistent D S) : IsConsistent D (cwcFold D order S) := by
  induction order generalizing S with
  | nil => exact hS
  | cons f fs ih => exact ih (cwcStep_isConsistent D hS f)

/-- Every feature processed during `cwcFold` that remains in the final subset is essential (cannot
be removed without breaking consistency). -/
theorem cwcFold_not_consistent_erase {n k : ℕ} (D : Dataset n k) (order : List (Fin k))
    (S : Finset (Fin k)) {f : Fin k} (hf_ord : f ∈ order)
    (hf_fin : f ∈ cwcFold D order S) :
    ¬ IsConsistent D ((cwcFold D order S).erase f) := by
  induction order generalizing S with
  | nil => cases hf_ord
  | cons g gs ih =>
    simp only [cwcFold, List.foldl_cons] at hf_fin ⊢
    rcases List.mem_cons.mp hf_ord with rfl | hf_gs
    · have hsub : cwcFold D gs (cwcStep D S f) ⊆ cwcStep D S f := cwcFold_subset D gs _
      have hf_step : f ∈ cwcStep D S f := hsub hf_fin
      have hnot : ¬ IsConsistent D (S.erase f) := by
        intro hcons
        have hstep : cwcStep D S f = S.erase f := by simp [cwcStep, hcons]
        rw [hstep] at hf_step
        exact Finset.notMem_erase f S hf_step
      have hsub_erase : (cwcFold D gs (cwcStep D S f)).erase f ⊆ S.erase f :=
        Finset.erase_subset_erase f (hsub.trans (cwcStep_subset D S f))
      exact fun hcons => hnot (isConsistent_mono hsub_erase hcons)
    · exact ih (cwcStep D S g) hf_gs hf_fin

/-- Generic correctness of CWC for any complete feature ordering: if the dataset is consistent on
all features, `cwcFold` returns a minimal consistent subset (`main.tex:188`). -/
theorem cwcFold_isMinimalConsistent {n k : ℕ} (D : Dataset n k) (order : List (Fin k))
    (hcover : ∀ f : Fin k, f ∈ order) (hcons : IsConsistent D Finset.univ) :
    IsMinimalConsistent D (cwcFold D order Finset.univ) := by
  rw [IsMinimalConsistent, isMinimalConsistentFn_iff_erase]
  exact ⟨cwcFold_isConsistent D order hcons,
    fun f hf => cwcFold_not_consistent_erase D order Finset.univ (hcover f) hf⟩

/-- Algorithm 1 (`cwcAscending`) returns a minimal consistent subset whenever `(D, F, C)` is
consistent (`main.tex:183-196`). -/
theorem cwcAscending_isMinimalConsistent {n k : ℕ} (D : Dataset n k)
    (hcons : IsConsistent D Finset.univ) :
    IsMinimalConsistent D (cwcAscending D) :=
  cwcFold_isMinimalConsistent D (List.finRange k) List.mem_finRange hcons

/-- Descending-order CWC (`cwcDescending`) returns a minimal consistent subset whenever `(D, F, C)`
is consistent. -/
theorem cwcDescending_isMinimalConsistent {n k : ℕ} (D : Dataset n k)
    (hcons : IsConsistent D Finset.univ) :
    IsMinimalConsistent D (cwcDescending D) :=
  cwcFold_isMinimalConsistent D (List.finRange k).reverse
    (fun f => List.mem_reverse.mpr (List.mem_finRange f)) hcons

/-- Reversing the feature indices of a dataset. -/
@[expose] def Dataset.revFeatures {n k : ℕ} (D : Dataset n k) : Dataset n k where
  features i j := D.features i (Fin.rev j)
  label := D.label

/-- Feature-reversal embedding `Fin k ↪ Fin k`. -/
@[expose] def revEmbedding (k : ℕ) : Fin k ↪ Fin k :=
  ⟨Fin.rev, Fin.rev_injective⟩

/-- Consistency under feature reversal. -/
theorem isConsistent_revFeatures_iff {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    IsConsistent D.revFeatures S ↔ IsConsistent D (S.map (revEmbedding k)) := by
  constructor
  · intro h d d' hmap
    apply h d d'
    intro f hf
    exact hmap (Fin.rev f) (Finset.mem_map.mpr ⟨f, hf, rfl⟩)
  · intro h d d' hS
    apply h d d'
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
    exact hS f hf

private theorem cwcFold_map_rev {n k : ℕ} (D : Dataset n k) (order : List (Fin k))
    (S : Finset (Fin k)) :
    (cwcFold D.revFeatures order S).map (revEmbedding k) =
      cwcFold D (order.map Fin.rev) (S.map (revEmbedding k)) := by
  induction order generalizing S with
  | nil => rfl
  | cons f fs ih =>
    have hstep :
        (cwcStep D.revFeatures S f).map (revEmbedding k) =
          cwcStep D (S.map (revEmbedding k)) (Fin.rev f) := by
      have herase :
          (S.erase f).map (revEmbedding k) =
            (S.map (revEmbedding k)).erase (Fin.rev f) := by
        ext g
        simp only [Finset.mem_map, Finset.mem_erase, revEmbedding, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, ⟨haf, haS⟩, rfl⟩
          exact ⟨fun h => haf (Fin.rev_inj.mp h), ⟨a, haS, rfl⟩⟩
        · rintro ⟨hgf, ⟨a, haS, rfl⟩⟩
          exact ⟨a, ⟨fun h => hgf (congrArg Fin.rev h), haS⟩, rfl⟩
      simp only [cwcStep, isConsistent_revFeatures_iff, herase]
      split_ifs <;> simp [herase]
    calc
      (cwcFold D.revFeatures (f :: fs) S).map (revEmbedding k)
          = (cwcFold D.revFeatures fs (cwcStep D.revFeatures S f)).map (revEmbedding k) := rfl
      _ = cwcFold D (fs.map Fin.rev) ((cwcStep D.revFeatures S f).map (revEmbedding k)) :=
            ih (cwcStep D.revFeatures S f)
      _ = cwcFold D (fs.map Fin.rev) (cwcStep D (S.map (revEmbedding k)) (Fin.rev f)) := by
            rw [hstep]
      _ = cwcFold D ((f :: fs).map Fin.rev) (S.map (revEmbedding k)) := rfl

/-- Descending-order CWC on `D` is exactly ascending-order Algorithm 1 on `D.revFeatures`, mapped
back via `Fin.rev`. -/
theorem cwcDescending_eq_map_rev_cwcAscending {n k : ℕ} (D : Dataset n k) :
    cwcDescending D = (cwcAscending D.revFeatures).map (revEmbedding k) := by
  have hmap : (List.finRange k).map Fin.rev = (List.finRange k).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse,
        List.length_finRange]
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_cast]
      omega
  have huniv : (Finset.univ : Finset (Fin k)).map (revEmbedding k) = Finset.univ := by
    ext f
    simp only [Finset.mem_map, Finset.mem_univ, true_and, revEmbedding,
      Function.Embedding.coeFn_mk, iff_true]
    exact ⟨Fin.rev f, Fin.rev_rev f⟩
  unfold cwcDescending cwcAscending
  rw [← hmap]
  conv_lhs => rw [← huniv]
  exact (cwcFold_map_rev D (List.finRange k) Finset.univ).symm

/-- `cwcFold` depends on `D` only through `IsConsistent D`. -/
theorem cwcFold_congr_isConsistent {n₁ n₂ k : ℕ} (D₁ : Dataset n₁ k) (D₂ : Dataset n₂ k)
    (hcons : ∀ S : Finset (Fin k), IsConsistent D₁ S ↔ IsConsistent D₂ S)
    (order : List (Fin k)) (S : Finset (Fin k)) :
    cwcFold D₁ order S = cwcFold D₂ order S := by
  induction order generalizing S with
  | nil => rfl
  | cons f fs ih =>
    simp only [cwcFold, List.foldl_cons, cwcStep, hcons]
    exact ih _

/-- `cwcDescending` depends on `D` only through `IsConsistent D`. -/
theorem cwcDescending_congr_isConsistent {n₁ n₂ k : ℕ} (D₁ : Dataset n₁ k) (D₂ : Dataset n₂ k)
    (hcons : ∀ S : Finset (Fin k), IsConsistent D₁ S ↔ IsConsistent D₂ S) :
    cwcDescending D₁ = cwcDescending D₂ :=
  cwcFold_congr_isConsistent D₁ D₂ hcons _ _

/-- `cwcAscending` depends on `D` only through `IsConsistent D`. -/
theorem cwcAscending_congr_isConsistent {n₁ n₂ k : ℕ} (D₁ : Dataset n₁ k) (D₂ : Dataset n₂ k)
    (hcons : ∀ S : Finset (Fin k), IsConsistent D₁ S ↔ IsConsistent D₂ S) :
    cwcAscending D₁ = cwcAscending D₂ :=
  cwcFold_congr_isConsistent D₁ D₂ hcons _ _

/-- `cwcDescending` is invariant under row permutations. -/
theorem cwcDescending_of_perm {n k : ℕ} {rows₁ rows₂ : Fin n → Row k}
    (hperm : (List.ofFn rows₁).Perm (List.ofFn rows₂)) :
    cwcDescending (Dataset.ofRows rows₁) = cwcDescending (Dataset.ofRows rows₂) :=
  cwcDescending_congr_isConsistent _ _ (isConsistent_iff_of_perm hperm)

/-! ### Power-of-Two Padding (`Section 4.1`, `main.tex:251-252`) -/

/-- Padding depth `d = ⌈log₂ n⌉` so that `n ≤ 2 ^ d` (and `2 ^ d < 2 * n` for `n ≥ 1`). -/
@[expose] def padDepth (n : ℕ) : ℕ := Nat.clog 2 n

/-- `n ≤ 2 ^ padDepth n` for all `n`. -/
theorem le_two_pow_padDepth (n : ℕ) : n ≤ 2 ^ padDepth n :=
  Nat.le_pow_clog (by decide : 1 < 2) n

/-- For `n ≥ 1`, `2 ^ padDepth n < 2 * n`. -/
theorem two_pow_padDepth_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ padDepth n < 2 * n := by
  unfold padDepth
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have hclog : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega]
      rw [pow_succ']
    omega

/-- `padDepth n ≤ Nat.log 2 n + 1` for all `n`. -/
theorem padDepth_le_log_add_one (n : ℕ) : padDepth n ≤ Nat.log 2 n + 1 := by
  unfold padDepth
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- Pad a dataset of `n` samples to `2 ^ padDepth n` samples by repeating row `0` (or inserting
a single all-false dummy row when `n = 0`). -/
@[expose] def padDataset {n k : ℕ} (D : Dataset n k) : Dataset (2 ^ padDepth n) k where
  features i j :=
    if h : i.val < n then D.features ⟨i.val, h⟩ j
    else if hn : 0 < n then D.features ⟨0, hn⟩ j
    else false
  label i :=
    if h : i.val < n then D.label ⟨i.val, h⟩
    else if hn : 0 < n then D.label ⟨0, hn⟩
    else false

/-- Power-of-two padding preserves consistency of every feature subset `S` (`main.tex:251-252`). -/
theorem isConsistent_padDataset_iff {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    IsConsistent (padDataset D) S ↔ IsConsistent D S := by
  by_cases hn : 0 < n
  · let proj : Fin (2 ^ padDepth n) → Fin n := fun i =>
      if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
    have hfeat : ∀ i j, (padDataset D).features i j = D.features (proj i) j := by
      intro i j
      simp only [padDataset, proj]
      split_ifs <;> rfl
    have hlbl : ∀ i, (padDataset D).label i = D.label (proj i) := by
      intro i
      simp only [padDataset, proj]
      split_ifs <;> rfl
    constructor
    · intro h d d' hdd'
      let i : Fin (2 ^ padDepth n) := ⟨d.val, d.isLt.trans_le (le_two_pow_padDepth n)⟩
      let j : Fin (2 ^ padDepth n) := ⟨d'.val, d'.isLt.trans_le (le_two_pow_padDepth n)⟩
      have hi : proj i = d := by simp [proj, i, d.isLt]
      have hj : proj j = d' := by simp [proj, j, d'.isLt]
      have := h i j fun f hf => by rw [hfeat, hfeat, hi, hj]; exact hdd' f hf
      rwa [hlbl, hlbl, hi, hj] at this
    · intro h i j hij
      rw [hlbl, hlbl]
      exact h (proj i) (proj j) fun f hf => by simpa only [hfeat] using hij f hf
  · have hn0 : n = 0 := by omega
    subst hn0
    constructor
    · intro _ d; exact d.elim0
    · intro _ i j _
      simp [padDataset]

/-- Descending CWC is invariant under power-of-two padding. -/
theorem cwcDescending_padDataset {n k : ℕ} (D : Dataset n k) :
    cwcDescending (padDataset D) = cwcDescending D :=
  cwcDescending_congr_isConsistent (padDataset D) D (isConsistent_padDataset_iff D)

/-- Ascending CWC is invariant under power-of-two padding. -/
theorem cwcAscending_padDataset {n k : ℕ} (D : Dataset n k) :
    cwcAscending (padDataset D) = cwcAscending D :=
  cwcAscending_congr_isConsistent (padDataset D) D (isConsistent_padDataset_iff D)

/-! ### Bitwise FHE Full-Adder and Comparison Primitives (`Section 3.2`, `main.tex:209-218`) -/

/-- Sum bit `s_i = x_i ⊕ y_i ⊕ c_i` of the FHE full adder (`main.tex:212`). -/
@[expose] def fullAdderSum (x y c : Bool) : Bool :=
  xor (xor x y) c

/-- Carry-out bit `c_{i+1} = (x_i ⊕ c_i) · (y_i ⊕ c_i) ⊕ c_i` of the FHE full adder using one
homomorphic AND gate (`main.tex:212`). -/
@[expose] def fullAdderCarry (x y c : Bool) : Bool :=
  xor (xor x c && xor y c) c

/-- Equivalence of the 1-AND-gate carry formula `main.tex:212` with the standard majority carry. -/
theorem fullAdderCarry_eq_majority (x y c : Bool) :
    fullAdderCarry x y c = ((x && y) || (c && (x || y))) := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Carry chain of the `main.tex:212` ripple-carry full adder. -/
@[expose] def rippleCarry {w : ℕ} (x y : BitVec w) (c₀ : Bool) : ℕ → Bool
  | 0 => c₀
  | i + 1 => fullAdderCarry (x.getLsbD i) (y.getLsbD i) (rippleCarry x y c₀ i)

/-- `rippleCarry` agrees identically with `BitVec.carry`. -/
theorem rippleCarry_eq_bitVecCarry {w : ℕ} (x y : BitVec w) (c₀ : Bool) (i : ℕ) :
    rippleCarry x y c₀ i = BitVec.carry i x y c₀ := by
  induction i with
  | zero => simp [rippleCarry, BitVec.carry_zero]
  | succ i ih =>
    rw [rippleCarry, ih, BitVec.carry_succ, fullAdderCarry_eq_majority]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y c₀ <;> rfl

/-- `w`-bit ripple-carry addition built from `fullAdderSum` and `fullAdderCarry`. -/
@[expose] def rippleAdder {w : ℕ} (x y : BitVec w) (c₀ : Bool) : BitVec w :=
  Cslib.BitString.equivBitVec fun i : Fin w =>
    fullAdderSum (x.getLsbD i.val) (y.getLsbD i.val) (rippleCarry x y c₀ i.val)

/-- Correctness of the FHE full-adder `rippleAdder` (`main.tex:211-212`). -/
theorem rippleAdder_eq_add {w : ℕ} (x y : BitVec w) (c₀ : Bool) :
    rippleAdder x y c₀ = x + y + BitVec.setWidth w (BitVec.ofBool c₀) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rippleAdder, Cslib.BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
  simp only [fullAdderSum, rippleCarry_eq_bitVecCarry, BitVec.getLsbD_add_add_bool hi,
    Bool.xor_assoc]

/-- Exact unsigned comparison `x > y` via bit complement and full-adder carry-out: the carry-out
of `x + ~~~y` (with carry-in `0`) is `true` iff `x.toNat > y.toNat`. -/
theorem carryOutGt_iff {w : ℕ} (x y : BitVec w) :
    rippleCarry x (~~~y) false w = true ↔ y.toNat < x.toNat := by
  rw [rippleCarry_eq_bitVecCarry]
  change decide (2 ^ w ≤ x.toNat % 2 ^ w + (~~~y).toNat % 2 ^ w + false.toNat) = true ↔ _
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ w - 1 - y.toNat := BitVec.toNat_not
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (~~~y).isLt, hnot]
  simp only [Bool.toNat_false, Nat.add_zero, decide_eq_true_eq]
  omega

/-- Exact comparison `x > y` via two's-complement sign bit on `(w + 1)`-bit zero-extended integers:
the MSB of `y + (~~~x) + 1` in `BitVec (w + 1)` is `true` iff `x.toNat > y.toNat`. -/
theorem twosComplementGt_iff {w : ℕ} (x y : BitVec w) :
    (rippleAdder (y.zeroExtend (w + 1)) (~~~(x.zeroExtend (w + 1))) true).msb = true ↔
      y.toNat < x.toNat := by
  rw [rippleAdder_eq_add, BitVec.msb_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have h1 : (y.zeroExtend (w + 1) + ~~~(x.zeroExtend (w + 1)) +
      BitVec.setWidth (w + 1) (BitVec.ofBool true)).toNat =
      (y.toNat + (2 ^ (w + 1) - 1 - x.toNat) + 1) % 2 ^ (w + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
      Bool.toNat_true,
      Nat.mod_eq_of_lt (show y.toNat < 2 ^ (w + 1) by omega),
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ (w + 1) by omega),
      Nat.mod_eq_of_lt (show 1 < 2 ^ (w + 1) by have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega)]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  by_cases hlt : y.toNat < x.toNat
  · have hmod : (y.toNat + (2 ^ (w + 1) - 1 - x.toNat) + 1) % 2 ^ (w + 1) =
        2 ^ (w + 1) + y.toNat - x.toNat := by
      rw [Nat.mod_eq_of_lt] <;> omega
    rw [hmod]
    constructor <;> intro _ <;> omega
  · have hmod : (y.toNat + (2 ^ (w + 1) - 1 - x.toNat) + 1) % 2 ^ (w + 1) =
        y.toNat - x.toNat := by
      have : y.toNat + (2 ^ (w + 1) - 1 - x.toNat) + 1 =
          2 ^ (w + 1) + (y.toNat - x.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt]
      omega
    rw [hmod]
    constructor <;> intro _ <;> omega

/-! ### Concrete Paper Examples (Table 2) and Source Discrepancy Witnesses -/

/-- The 8-sample, 5-feature dataset from Table 2 (`\label{feature}`, `main.tex:144-168`, citing
Shin et al. 2017). -/
@[expose] def table2Dataset : Dataset 8 5 where
  features
    | ⟨0, _⟩ => ![true, false, true, true, true]
    | ⟨1, _⟩ => ![true, true, false, false, false]
    | ⟨2, _⟩ => ![false, false, false, true, true]
    | ⟨3, _⟩ => ![true, false, true, false, false]
    | ⟨4, _⟩ => ![true, true, true, true, false]
    | ⟨5, _⟩ => ![false, true, false, true, false]
    | ⟨6, _⟩ => ![false, true, false, false, true]
    | ⟨7, _⟩ => ![false, false, false, false, true]
  label
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
    | ⟨4, _⟩ => true
    | ⟨5, _⟩ => true
    | ⟨6, _⟩ => true
    | ⟨7, _⟩ => true

/-- In Table 2, `{f_1, f_2}` is inconsistent because `d_2` and `d_5` agree on `f_1, f_2` yet have
different class labels (`main.tex:138-139`). -/
theorem table2_not_consistent_f1_f2 :
    ¬ IsConsistent table2Dataset {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  intro h
  have hlbl := h ⟨1, by decide⟩ ⟨4, by decide⟩ (by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> rfl)
  exact Bool.false_ne_true hlbl

/-- In Table 2, `C = f_4 ⊕ f_5` holds on all 8 samples (`main.tex:140-141`). -/
theorem table2_label_eq_xor (d : Fin 8) :
    table2Dataset.label d =
      xor (table2Dataset.features d ⟨3, by decide⟩)
        (table2Dataset.features d ⟨4, by decide⟩) := by
  fin_cases d <;> rfl

/-- In Table 2, `{f_4, f_5}` is a minimal consistent subset (`main.tex:140-141`). -/
theorem table2_isMinimalConsistent_f4_f5 :
    IsMinimalConsistent table2Dataset {⟨3, by decide⟩, ⟨4, by decide⟩} := by
  rw [IsMinimalConsistent, isMinimalConsistentFn_iff_erase]
  refine ⟨?_, ?_⟩
  · intro d d' h
    rw [table2_label_eq_xor d, table2_label_eq_xor d',
      h ⟨3, by decide⟩ (by simp), h ⟨4, by decide⟩ (by simp)]
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · intro h
      have hlbl := h ⟨0, by decide⟩ ⟨6, by decide⟩ (by
        intro g hg
        have hg4 : g = ⟨4, by decide⟩ := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        rw [hg4]; rfl)
      exact Bool.false_ne_true hlbl
    · intro h
      have hlbl := h ⟨0, by decide⟩ ⟨4, by decide⟩ (by
        intro g hg
        have hg3 : g = ⟨3, by decide⟩ := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with ⟨hne, rfl | rfl⟩
          · rfl
          · exact absurd rfl hne
        rw [hg3]; rfl)
      exact Bool.false_ne_true hlbl

/-- The full Table 2 dataset is consistent. -/
theorem table2_isConsistent_univ : IsConsistent table2Dataset Finset.univ :=
  isConsistent_mono (Finset.subset_univ _) table2_isMinimalConsistent_f4_f5.1

/-- Source discrepancy witness 1 (`main.tex:189` vs `main.tex:327, 390`): literal ascending
Algorithm 1 (`cwcAscending`) and descending-order CWC (`cwcDescending`) return distinct minimal
consistent subsets `{f_2}` and `{f_1}` on a consistent 2-sample, 2-feature dataset. -/
theorem cwc_order_mismatch_counterexample :
    ∃ (D : Dataset 2 2),
      IsConsistent D Finset.univ ∧
        cwcAscending D ≠ cwcDescending D := by
  let D : Dataset 2 2 :=
    { features := fun i _ => decide (i.val = 1)
      label := fun i => decide (i.val = 1) }
  have hcons_f1 : IsConsistent D {(1 : Fin 2)} := fun d d' h => h 1 (by simp)
  have hcons_f0 : IsConsistent D {(0 : Fin 2)} := fun d d' h => h 0 (by simp)
  have hnot_empty : ¬ IsConsistent D ∅ := by
    intro h
    have := h 0 1 (by simp)
    exact Bool.false_ne_true this
  have hrange : List.finRange 2 = [0, 1] := by decide
  have hrev : (List.finRange 2).reverse = [1, 0] := by decide
  have huniv_erase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have huniv_erase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hasc : cwcAscending D = {1} := by
    simp only [cwcAscending, cwcFold, hrange, List.foldl_cons, List.foldl_nil, cwcStep,
      huniv_erase0, hcons_f1, ↓reduceIte, Finset.erase_singleton, hnot_empty]
  have hdesc : cwcDescending D = {0} := by
    simp only [cwcDescending, cwcFold, hrev, List.foldl_cons, List.foldl_nil, cwcStep,
      huniv_erase1, hcons_f0, ↓reduceIte, Finset.erase_singleton, hnot_empty]
  refine ⟨D, isConsistent_mono (Finset.subset_univ _) hcons_f0, ?_⟩
  rw [hasc, hdesc]
  decide

/-- Literal unnegated conjunction formula written at `main.tex:310`:
`b_t^lit = ⋀_{i=2}^n ((D_{i-1} ≠ D_i) ∨ (D_{i-1}(C) = D_i(C)))`. -/
@[expose] def literalBtFormula {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) : Bool :=
  decide (∀ p : Fin (n - 1),
    (∃ f ∈ S, D.features ⟨p.val, by omega⟩ f ≠ D.features ⟨p.val + 1, by omega⟩ f) ∨
      D.label ⟨p.val, by omega⟩ = D.label ⟨p.val + 1, by omega⟩)

/-- Source discrepancy witness 2 (`main.tex:310-312`): on a consistent, already-sorted 2-sample,
1-feature dataset where `f_1` is strictly necessary, the unnegated formula `literalBtFormula` at
`main.tex:310` evaluates to `false` (`0`), whereas selecting `f_1` requires `b_1 = true` (`1`),
i.e., `binaryConsistencyBool D ∅ = !literalBtFormula D ∅ = true`. -/
theorem literal_bt_formula_counterexample :
    ∃ (D : Dataset 2 1),
      IsConsistent D Finset.univ ∧
        literalBtFormula D ∅ = false ∧
        ¬ IsConsistent D (bitsToSubset (fun _ => literalBtFormula D ∅)) ∧
        binaryConsistencyBool D ∅ = true := by
  let D : Dataset 2 1 :=
    { features := fun i _ => decide (i.val = 1)
      label := fun i => decide (i.val = 1) }
  have hlit : literalBtFormula D ∅ = false := by
    simp only [literalBtFormula, Finset.notMem_empty, false_and, exists_false, false_or,
      decide_eq_false_iff_not]
    intro h
    have := h 0
    exact Bool.false_ne_true this
  refine ⟨D, fun d d' h => h 0 (Finset.mem_univ _), hlit, ?_, ?_⟩
  · intro h
    have := h 0 1 (by
      intro f hf
      simp only [mem_bitsToSubset, hlit] at hf
      exact absurd hf Bool.false_ne_true)
    exact Bool.false_ne_true this
  · rw [binaryConsistencyBool_eq_true_iff]
    intro h
    have := h 0 1 (by simp)
    exact Bool.false_ne_true this

/-- Source discrepancy witness 3 (`main.tex:215-218`): using literal bit-complement `~~~x` without
adding `+ 1` (ones' complement instead of two's complement), the MSB of `y + ~~~x` is `true` at
`x = y = 0`, disagreeing with `x > y` (`false`). -/
theorem onesComplement_msb_counterexample :
    (rippleAdder (0#4) (~~~(0#4)) false).msb = true ∧ ¬ ((0#4).toNat > (0#4).toNat) := by
  rw [rippleAdder_eq_add]
  decide

end Papers.arxiv_2505_12869
