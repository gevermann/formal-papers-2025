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

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Correctness
public import Papers.arxiv_2505_12869.SortingPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Naive pCWC) and Theorem 1

Formalization of Algorithm 2 (`\label{naive-pcwc}`, `main.tex:321-335`) and Theorem 1
(`\label{Th1}`, `main.tex:337-358`) of Koki Wakiyama, Tomohiro I, and Hiroshi Sakamoto,
*Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic Encryption*
(`arXiv:2505.12869`).

## Main definitions

- `Papers.arxiv_2505_12869.datasetWidth`, `Papers.arxiv_2505_12869.encodeDataset`,
  `Papers.arxiv_2505_12869.decodeDataset`: bitwise encoding of a power-of-two padded dataset.
- `Papers.arxiv_2505_12869.naivePCwcStep`, `Papers.arxiv_2505_12869.naivePCwc`: exact
  step-by-step model of Algorithm 2 (`for t = k, ..., 1`: stable Batcher sort on `F \ {f_t}`,
  prefix-label computation `L[j][i]`, consistency bit `b_t = μ_bin(F \ {f_t})`, and oblivious
  masking `D_i(f_t) ← D_i(f_t) · b_t`).
- `Papers.arxiv_2505_12869.naivePCwcWordSpace`, `Papers.arxiv_2505_12869.naivePCwcBitSpace`:
  working-memory accounting for `(D, F, C)`, `L[1..k][1..N]`, and output `b`.

## Main results

- `Papers.arxiv_2505_12869.naivePCwc_eq_cwcDescending`: Algorithm 2 simulates plaintext CWC
  (in descending elimination order `t = k, ..., 1`, returning a minimal consistent subset on every
  consistent dataset).
- `Papers.arxiv_2505_12869.exists_naivePCwc_circuit`: existence of a De Morgan Boolean circuit
  computing Algorithm 2 with at most `36 * k ^ 2 * 2 ^ d * (d + 1) ^ 3` gates
  (`O(k² n log³ n)` for `n`-sample datasets padded to `2 ^ padDepth n`).
- `Papers.arxiv_2505_12869.theorem1_naivePCwc_fhe`: full Theorem 1 over any correct, fixed-width,
  bootstrappable FHE scheme via `Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`.
-/

public section

namespace Papers.arxiv_2505_12869

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Iteration
open Cslib.Crypto.Homomorphic

/-! ### Bitstring Encoding of Power-of-Two Datasets -/

/-- Total number of input bits for a `2 ^ d`-row, `k`-feature binary dataset (`k` features plus
`1` class label per row). -/
@[expose] def datasetWidth (d k : ℕ) : ℕ :=
  BitonicSort.arity d * (k + 1)

/-- Encode one row `(features, label)` as a `BitString (k + 1)`. -/
@[expose] def encodeRow {k : ℕ} (r : Row k) : BitString (k + 1) :=
  Fin.snoc r.features r.label

@[simp] theorem encodeRow_castSucc {k : ℕ} (r : Row k) (j : Fin k) :
    encodeRow r j.castSucc = r.features j := by
  simp [encodeRow]

@[simp] theorem encodeRow_last {k : ℕ} (r : Row k) :
    encodeRow r (Fin.last k) = r.label := by
  simp [encodeRow]

/-- Decode a `BitString (k + 1)` into a `Row k`. -/
@[expose] def decodeRow {k : ℕ} (bits : BitString (k + 1)) : Row k where
  features j := bits j.castSucc
  label := bits (Fin.last k)

@[simp] theorem decodeRow_encodeRow {k : ℕ} (r : Row k) : decodeRow (encodeRow r) = r := by
  ext j
  · simp [decodeRow, encodeRow]
  · simp [decodeRow, encodeRow]

@[simp] theorem encodeRow_decodeRow {k : ℕ} (bits : BitString (k + 1)) :
    encodeRow (decodeRow bits) = bits := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [encodeRow, decodeRow]
  · simp [encodeRow, decodeRow]

/-- Encode a `Dataset (BitonicSort.arity d) k` as a flat `BitString (datasetWidth d k)`. -/
@[expose] def encodeDataset {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    BitString (datasetWidth d k) :=
  fun idx =>
    let pair := finProdFinEquiv.symm idx
    encodeRow (D.row pair.1) pair.2

/-- Decode a flat `BitString (datasetWidth d k)` into a `Dataset (BitonicSort.arity d) k`. -/
@[expose] def decodeDataset {d k : ℕ} (x : BitString (datasetWidth d k)) :
    Dataset (BitonicSort.arity d) k where
  features p j := x (finProdFinEquiv (p, j.castSucc))
  label p := x (finProdFinEquiv (p, Fin.last k))

@[simp] theorem decodeDataset_features {d k : ℕ} (x : BitString (datasetWidth d k))
    (p : Fin (BitonicSort.arity d)) (j : Fin k) :
    (decodeDataset x).features p j = x (finProdFinEquiv (p, j.castSucc)) := rfl

@[simp] theorem decodeDataset_label {d k : ℕ} (x : BitString (datasetWidth d k))
    (p : Fin (BitonicSort.arity d)) :
    (decodeDataset x).label p = x (finProdFinEquiv (p, Fin.last k)) := rfl

@[simp] theorem decodeDataset_encodeDataset {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    decodeDataset (encodeDataset D) = D := by
  ext p j
  · simp [decodeDataset, encodeDataset]
  · simp [decodeDataset, encodeDataset]

/-- Encode a padded dataset of arbitrary size `n` (via `padDataset` and `arity_eq_two_pow`). -/
@[expose] def encodePaddedDataset {n k : ℕ} (D : Dataset n k) :
    BitString (datasetWidth (padDepth n) k) :=
  encodeDataset
    { features := fun p j => (padDataset D).features (p.cast (BitonicSort.arity_eq_two_pow _)) j
      label := fun p => (padDataset D).label (p.cast (BitonicSort.arity_eq_two_pow _)) }

/-- Decoding `encodePaddedDataset D` gives a dataset with the exact same consistency predicate
as `D`. -/
theorem isConsistent_decode_encodePadded_iff {n k : ℕ} (D : Dataset n k) (S : Finset (Fin k)) :
    IsConsistent (decodeDataset (encodePaddedDataset D)) S ↔ IsConsistent D S := by
  rw [encodePaddedDataset, decodeDataset_encodeDataset, ← isConsistent_padDataset_iff D S]
  constructor
  · intro h d d' hdd'
    let i : Fin (BitonicSort.arity (padDepth n)) :=
      d.cast (BitonicSort.arity_eq_two_pow (padDepth n)).symm
    let j : Fin (BitonicSort.arity (padDepth n)) :=
      d'.cast (BitonicSort.arity_eq_two_pow (padDepth n)).symm
    exact h i j hdd'
  · intro h i j hij
    exact h (i.cast (BitonicSort.arity_eq_two_pow (padDepth n)))
      (j.cast (BitonicSort.arity_eq_two_pow (padDepth n))) hij

/-! ### Masking Helper and Algorithm 2 (`naivePCwc`) -/

/-- Zero out all features outside `S` in a row. -/
@[expose] def maskRow {k : ℕ} (S : Finset (Fin k)) (r : Row k) : Row k where
  features j := if j ∈ S then r.features j else false
  label := r.label

@[simp] theorem maskRow_label {k : ℕ} (S : Finset (Fin k)) (r : Row k) :
    (maskRow S r).label = r.label := rfl

theorem maskRow_features_of_mem {k : ℕ} {S : Finset (Fin k)} (r : Row k) {j : Fin k}
    (hj : j ∈ S) : (maskRow S r).features j = r.features j := by
  simp [maskRow, hj]

theorem maskRow_features_of_notMem {k : ℕ} {S : Finset (Fin k)} (r : Row k) {j : Fin k}
    (hj : j ∉ S) : (maskRow S r).features j = false := by
  simp [maskRow, hj]

theorem maskRow_features {k : ℕ} (S : Finset (Fin k)) (r : Row k) (j : Fin k) :
    (maskRow S r).features j = if j ∈ S then r.features j else false := rfl

/-- Zero out feature `t` in a row if `b = false`, preserving it if `b = true` (`main.tex:331`). -/
@[expose] def updateFeatureRow {k : ℕ} (t : Fin k) (b : Bool) (r : Row k) : Row k where
  features j := if j = t then r.features t && b else r.features j
  label := r.label

/-- Updating column `t` with `b = true` is the identity. -/
@[simp] theorem updateFeatureRow_true {k : ℕ} (t : Fin k) (r : Row k) :
    updateFeatureRow t true r = r := by
  ext j
  · simp only [updateFeatureRow, Bool.and_true]
    split_ifs with h
    · rw [h]
    · rfl
  · rfl

/-- Updating column `t` with `b = false` on a masked row erases `t` from the mask. -/
theorem updateFeatureRow_false_maskRow {k : ℕ} (S : Finset (Fin k)) (t : Fin k) (r : Row k) :
    updateFeatureRow t false (maskRow S r) = maskRow (S.erase t) r := by
  ext j
  · simp only [updateFeatureRow, maskRow, Bool.and_false, Finset.mem_erase]
    by_cases hjt : j = t
    · simp [hjt]
    · simp [hjt]
  · rfl

/-- Consistency of masked rows on `univ.erase t` equals consistency of original rows on
`S.erase t`. -/
theorem isConsistent_maskRow_erase_iff {n k : ℕ} (rows : Fin n → Row k) (S : Finset (Fin k))
    (t : Fin k) :
    IsConsistent (Dataset.ofRows fun p => maskRow S (rows p)) (Finset.univ.erase t) ↔
      IsConsistent (Dataset.ofRows rows) (S.erase t) := by
  constructor
  · intro h i j hij
    apply h i j
    intro f hf
    simp only [Dataset.ofRows_features, maskRow]
    by_cases hfS : f ∈ S
    · simp only [hfS, ↓reduceIte]
      exact hij f (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1, hfS⟩)
    · simp only [hfS, ↓reduceIte]
  · intro h i j hij
    apply h i j
    intro f hf
    obtain ⟨hft, hfS⟩ := Finset.mem_erase.mp hf
    have := hij f (Finset.mem_erase.mpr ⟨hft, Finset.mem_univ f⟩)
    simpa only [Dataset.ofRows_features, maskRow, hfS, ↓reduceIte] using this

/-- Record packing for Line 2 of Algorithm 2: `(features, label, indexBits p)` of width
`k + 1 + d`. -/
@[expose] def naivePackRecord {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k)
    (p : Fin (BitonicSort.arity d)) : BitString (k + 1 + d) :=
  Fin.append (encodeRow (rows p)) (indexBits p)

/-- Extract the `Row k` back from a packed record of width `k + 1 + d`. -/
@[expose] def naiveUnpackRow {d k : ℕ} (recBits : BitString (k + 1 + d)) : Row k :=
  decodeRow (recBits ∘ Fin.castAdd d)

@[simp] theorem naiveUnpackRow_naivePackRecord {d k : ℕ}
    (rows : Fin (BitonicSort.arity d) → Row k) (p : Fin (BitonicSort.arity d)) :
    naiveUnpackRow (naivePackRecord rows p) = rows p := by
  have h : naivePackRecord rows p ∘ Fin.castAdd d = encodeRow (rows p) := by
    funext i
    simp [naivePackRecord, Fin.append_left]
  simp [naiveUnpackRow, h]

/-- Sort key selector for Line 2 of Algorithm 2 (`k = k' + 1`): all `k'` features other than
`t : Fin (k' + 1)` followed by the `d`-bit stability suffix (`main.tex:328, 354`). -/
@[expose] def naiveSortKey {d k' : ℕ} (t : Fin (k' + 1)) :
    Fin (k' + d) → Fin ((k' + 1) + 1 + d) :=
  Fin.addCases
    (fun j => Fin.castAdd d (t.succAbove j).castSucc)
    (fun i => Fin.natAdd ((k' + 1) + 1) i)

/-- Sorted packed records after Line 2 of Algorithm 2 for feature `t : Fin (k' + 1)`. -/
@[expose] noncomputable def naiveSortRecords {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    Fin (BitonicSort.arity d) → BitString ((k' + 1) + 1 + d) :=
  BitonicSort.sort (fun r : BitString ((k' + 1) + 1 + d) => toLex (r ∘ naiveSortKey t)) d true
    (naivePackRecord rows)

/-- Sorted rows after Line 2 of Algorithm 2 for feature `t : Fin (k' + 1)`. -/
@[expose] noncomputable def naiveSortedRows {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    Fin (BitonicSort.arity d) → Row (k' + 1) :=
  fun p => naiveUnpackRow (naiveSortRecords t rows p)

/-- Incremental prefix equality flags `eqPrefix[j][p]` on a row array (excluding column `t`),
used to compute the feature labels `L[j][i]` in Line 3 of Algorithm 2 (`main.tex:329, 342-346`). -/
@[expose] def naivePrefixEq {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    (j : ℕ) → Fin (BitonicSort.arity d) → Bool
  | 0, _ => true
  | j + 1, p =>
    if hj : j < k' then
      if hp : 0 < p.val then
        naivePrefixEq t rows j p &&
          decide ((rows ⟨p.val - 1, by omega⟩).features (t.succAbove ⟨j, hj⟩) =
            (rows p).features (t.succAbove ⟨j, hj⟩))
      else true
    else naivePrefixEq t rows j p

/-- Feature labels `L[j][p]` computed in Line 3 of Algorithm 2 (`main.tex:329, 342-346`). -/
@[expose] def naiveFeatureLabels {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) (j : ℕ) :
    Fin (BitonicSort.arity d) → BitVec d :=
  prefixLabels d (naivePrefixEq t rows j)

/-- Line 4 of Algorithm 2 (`main.tex:330`): compute `b_t ∈ {0, 1}` = `μ_bin(F \ {f_t})` from the
adjacent pairs of `(L[k'][p], C[p])` after sorting. -/
@[expose] def naiveComputeBt {d k' : ℕ} (t : Fin (k' + 1))
    (sortedRows : Fin (BitonicSort.arity d) → Row (k' + 1)) : Bool :=
  let Lfull := naiveFeatureLabels t sortedRows k'
  decide (∃ p : Fin (BitonicSort.arity d - 1),
    Lfull ⟨p.val, by omega⟩ = Lfull ⟨p.val + 1, by omega⟩ ∧
      (sortedRows ⟨p.val, by omega⟩).label ≠ (sortedRows ⟨p.val + 1, by omega⟩).label)

/-- State threaded through Algorithm 2's loop: current masked rows and accumulated bit vector. -/
@[ext] structure NaiveState (d k : ℕ) where
  /-- Current encrypted/masked row array `(D, F, C)`. -/
  rows : Fin (BitonicSort.arity d) → Row k
  /-- Decision bits `b_j` computed so far. -/
  bits : Fin k → Bool

/-- One full iteration (Lines 2–5) of Algorithm 2 for feature `t : Fin (k' + 1)`. -/
@[expose] noncomputable def naivePCwcStep {d k' : ℕ} (st : NaiveState d (k' + 1))
    (t : Fin (k' + 1)) : NaiveState d (k' + 1) :=
  let sorted := naiveSortedRows t st.rows
  let bt := naiveComputeBt t sorted
  { rows := fun p => updateFeatureRow t bt (sorted p)
    bits := fun j => if j = t then bt else st.bits j }

/-- Loop of Algorithm 2 for `t = m - 1, m - 2, ..., 0`. -/
@[expose] noncomputable def naivePCwcLoop {d k' : ℕ} (st : NaiveState d (k' + 1)) :
    (m : ℕ) → m ≤ k' + 1 → NaiveState d (k' + 1)
  | 0, _ => st
  | m + 1, hm =>
    naivePCwcLoop (naivePCwcStep st ⟨m, hm⟩) m (by omega)

/-- Algorithm 2 (`\label{naive-pcwc}`, `main.tex:321-335`) on a `2 ^ d`-row, `k`-feature dataset:
returns the selection bit vector `b = (b_1, ..., b_k)`. -/
@[expose] noncomputable def naivePCwc (d : ℕ) :
    (k : ℕ) → Dataset (BitonicSort.arity d) k → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k' + 1, D =>
    (naivePCwcLoop ⟨D.row, fun _ => false⟩ (k' + 1) le_rfl).bits

/-! ### Correctness of Algorithm 2 (Theorem 1, Simulation Part) -/

/-- The sorted rows produced by Line 2 are a permutation of the input rows. -/
theorem naiveSortedRows_perm {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    (List.ofFn (naiveSortedRows t rows)).Perm (List.ofFn rows) := by
  have hperm : (List.ofFn (naiveSortRecords t rows)).Perm (List.ofFn (naivePackRecord rows)) :=
    BitonicSort.sort_perm
      (fun r : BitString ((k' + 1) + 1 + d) => toLex (r ∘ naiveSortKey t)) d true
      (naivePackRecord rows)
  have hmap := hperm.map naiveUnpackRow
  have h1 : (List.ofFn (naiveSortRecords t rows)).map naiveUnpackRow =
      List.ofFn (naiveSortedRows t rows) := by
    rw [List.map_ofFn]
    rfl
  have h2 : (List.ofFn (naivePackRecord rows)).map naiveUnpackRow = List.ofFn rows := by
    rw [List.map_ofFn]
    congr 1
    funext p
    exact naiveUnpackRow_naivePackRecord rows p
  rwa [h1, h2] at hmap

/-- The sorted rows produced by Line 2 are lexicographically monotone on the `k'` features
excluding `t`. -/
theorem naiveSortedRows_monotone {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    Monotone (fun p => toLex fun j : Fin k' =>
      (naiveSortedRows t rows p).features (t.succAbove j)) := by
  have hmono : Monotone (fun p => toLex (naiveSortRecords t rows p ∘ naiveSortKey t)) :=
    BitonicSort.monotone_sort
      (fun r : BitString ((k' + 1) + 1 + d) => toLex (r ∘ naiveSortKey t)) d
      (naivePackRecord rows)
  intro a b hab
  have hle := hmono hab
  rw [le_iff_lt_or_eq] at hle ⊢
  rcases hle with hlt | heq
  · obtain ⟨idx, hlt_eq, hlt_at⟩ := hlt
    refine Fin.addCases (fun j hj_eq hj_lt => ?_) (fun s hs_eq _ => ?_) idx hlt_eq hlt_at
    · left
      refine ⟨j, ?_, ?_⟩
      · intro i hi
        have h := hj_eq (Fin.castAdd d i) (by change i.val < j.val; exact hi)
        simpa [naiveSortedRows, naiveUnpackRow, decodeRow, naiveSortKey, Fin.addCases] using h
      · simpa [naiveSortedRows, naiveUnpackRow, decodeRow, naiveSortKey, Fin.addCases] using hj_lt
    · right
      apply toLex.injective.eq_iff.mpr
      funext j
      have h := hs_eq (Fin.castAdd d j) (by change j.val < k' + s.val; omega)
      simpa [naiveSortedRows, naiveUnpackRow, decodeRow, naiveSortKey, Fin.addCases] using h
  · right
    have hfun := toLex.injective heq
    apply toLex.injective.eq_iff.mpr
    funext j
    have h := congrFun hfun (Fin.castAdd d j)
    simpa [naiveSortedRows, naiveUnpackRow, decodeRow, naiveSortKey, Fin.addCases] using h

/-- Exact characterization of `naivePrefixEq`: for `j ≤ k'` and `i + 1 < 2 ^ d`,
`naivePrefixEq t rows j ⟨i + 1, _⟩ = true` iff rows `i` and `i + 1` agree on the first `j`
features of `F \ {f_t}`. -/
theorem naivePrefixEq_eq_true_iff {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) (j : ℕ) (hj : j ≤ k')
    (i : ℕ) (hi : i + 1 < BitonicSort.arity d) :
    naivePrefixEq t rows j ⟨i + 1, hi⟩ = true ↔
      ∀ s : Fin k', s.val < j →
        (rows ⟨i, by omega⟩).features (t.succAbove s) =
          (rows ⟨i + 1, hi⟩).features (t.succAbove s) := by
  induction j with
  | zero =>
    simp [naivePrefixEq]
  | succ j ih =>
    have hj' : j < k' := by omega
    simp only [naivePrefixEq, hj', ↓reduceDIte, Nat.succ_pos', Bool.and_eq_true,
      decide_eq_true_eq, Nat.add_sub_cancel]
    rw [ih (by omega)]
    constructor
    · rintro ⟨hprev, hlast⟩ s hs
      by_cases hslt : s.val < j
      · exact hprev s hslt
      · have hseq : s = ⟨j, hj'⟩ := Fin.ext (by change s.val = j; omega)
        rwa [hseq]
    · intro hall
      exact ⟨fun s hs => hall s (by omega), hall ⟨j, hj'⟩ (by change j < j + 1; omega)⟩

/-- `naiveComputeBt` computes the exact binary inconsistency `¬ IsConsistent (univ.erase t)` on
the sorted rows of Line 2. -/
theorem naiveComputeBt_eq_true_iff {d k' : ℕ} (t : Fin (k' + 1))
    (rows : Fin (BitonicSort.arity d) → Row (k' + 1)) :
    naiveComputeBt t (naiveSortedRows t rows) = true ↔
      ¬ IsConsistent (Dataset.ofRows (naiveSortedRows t rows)) (Finset.univ.erase t) := by
  let sorted := naiveSortedRows t rows
  let κ : Fin (BitonicSort.arity d) → Lex (BitString k') :=
    fun p => toLex fun s : Fin k' => (sorted p).features (t.succAbove s)
  have hmono : Monotone κ := naiveSortedRows_monotone t rows
  have hsame : ∀ (i : ℕ) (hi : i + 1 < BitonicSort.arity d),
      naivePrefixEq t sorted k' ⟨i + 1, hi⟩ = true ↔ κ ⟨i, by omega⟩ = κ ⟨i + 1, hi⟩ := by
    intro i hi
    rw [naivePrefixEq_eq_true_iff t sorted k' le_rfl i hi]
    constructor
    · intro h
      apply toLex.injective.eq_iff.mpr
      funext s
      exact h s s.isLt
    · intro h s _
      exact congrFun (toLex.injective h) s
  have hL : ∀ p q, naiveFeatureLabels t sorted k' p = naiveFeatureLabels t sorted k' q ↔
      κ p = κ q :=
    prefixLabels_eq_iff d (naivePrefixEq t sorted k') κ hmono hsame
  have hkey : ∀ i j, κ i = κ j ↔
      ∀ f ∈ (Finset.univ.erase t : Finset (Fin (k' + 1))),
        (Dataset.ofRows sorted).features i f = (Dataset.ofRows sorted).features j f := by
    intro i j
    constructor
    · intro h f hf
      have hne : f ≠ t := (Finset.mem_erase.mp hf).1
      obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
      exact congrFun (toLex.injective h) s
    · intro h
      apply toLex.injective.eq_iff.mpr
      funext s
      exact h (t.succAbove s) (Finset.mem_erase.mpr ⟨Fin.succAbove_ne t s, Finset.mem_univ _⟩)
  rw [not_isConsistent_iff_exists_adjacent_of_monotone (Dataset.ofRows sorted)
    (Finset.univ.erase t) κ hmono hkey]
  simp only [naiveComputeBt, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hLp, hlbl⟩
    exact ⟨p, (hL _ _).mp hLp, hlbl⟩
  · rintro ⟨p, hκp, hlbl⟩
    exact ⟨p, (hL _ _).mpr hκp, hlbl⟩

/-- Helper relating `cwcFold` on `List.finRange` prefix reversed to step-by-step descending loop. -/
private def descList (k : ℕ) : (m : ℕ) → m ≤ k → List (Fin k)
  | 0, _ => []
  | m + 1, hm => ⟨m, hm⟩ :: descList k m (by omega)

private theorem descList_full (k : ℕ) : descList k k le_rfl = (List.finRange k).reverse := by
  have hlen : (descList k k le_rfl).length = k := by
    suffices ∀ m (hm : m ≤ k), (descList k m hm).length = m from this k le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => simp [descList, ih (by omega)]
  have hget : ∀ m (hm : m ≤ k) (i : ℕ) (hi : i < (descList k m hm).length),
      ((descList k m hm)[i]'hi).val = m - 1 - i := by
    intro m hm
    induction m with
    | zero => intro i hi; simp [descList] at hi
    | succ m ih =>
      intro i hi
      cases i with
      | zero => simp [descList]
      | succ i =>
        simp only [descList, List.getElem_cons_succ]
        rw [ih (by omega) i (by simpa [descList] using hi)]
        omega
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    apply Fin.ext
    rw [hget k le_rfl i hi1]
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, Fin.val_cast]

/-- Loop invariant for `naivePCwcLoop`: after processing features `k'`, ..., `m`, the current
row array is a permutation of the `S`-masked initial rows and `bits` agrees with `S` on all
processed features `j ≥ m`. -/
private theorem naivePCwcLoop_spec {d k' : ℕ} (init : Dataset (BitonicSort.arity d) (k' + 1))
    (m : ℕ) (hm : m ≤ k' + 1) (S : Finset (Fin (k' + 1))) (st : NaiveState d (k' + 1))
    (hS_lo : ∀ j : Fin (k' + 1), j.val < m → j ∈ S)
    (hperm : (List.ofFn st.rows).Perm (List.ofFn fun p => maskRow S (init.row p)))
    (hbits : ∀ j : Fin (k' + 1), m ≤ j.val → (st.bits j = true ↔ j ∈ S)) :
    ∀ j : Fin (k' + 1),
      (naivePCwcLoop st m hm).bits j = true ↔ j ∈ cwcFold init (descList (k' + 1) m hm) S := by
  induction m generalizing S st with
  | zero =>
    intro j
    simpa [naivePCwcLoop, descList] using hbits j (Nat.zero_le _)
  | succ m ih =>
    let t : Fin (k' + 1) := ⟨m, hm⟩
    let st' := naivePCwcStep st t
    let sorted := naiveSortedRows t st.rows
    let bt := naiveComputeBt t sorted
    have hperm_sorted : (List.ofFn sorted).Perm (List.ofFn fun p => maskRow S (init.row p)) :=
      (naiveSortedRows_perm t st.rows).trans hperm
    have hbt_iff : bt = true ↔ ¬ IsConsistent init (S.erase t) := by
      rw [naiveComputeBt_eq_true_iff t st.rows, isConsistent_iff_of_perm hperm_sorted,
        isConsistent_maskRow_erase_iff init.row S t]
      rfl
    let S' := cwcStep init S t
    have hS'_lo : ∀ j : Fin (k' + 1), j.val < m → j ∈ S' := by
      intro j hj
      have hne : j ≠ t := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
      exact (mem_cwcStep_of_ne init S hne).mpr (hS_lo j (by omega))
    have hperm' : (List.ofFn st'.rows).Perm (List.ofFn fun p => maskRow S' (init.row p)) := by
      by_cases hcons : IsConsistent init (S.erase t)
      · have hbt_f : bt = false := by
          cases h : bt
          · rfl
          · exact absurd hcons (hbt_iff.mp h)
        have hS'_eq : S' = S.erase t := cwcStep_of_consistent init hcons
        have hmap := hperm_sorted.map (updateFeatureRow t false)
        have h1 : (List.ofFn sorted).map (updateFeatureRow t false) = List.ofFn st'.rows := by
          rw [List.map_ofFn]
          congr 1
          funext p
          simp [st', naivePCwcStep, sorted, bt, hbt_f]
        have h2 : (List.ofFn fun p => maskRow S (init.row p)).map (updateFeatureRow t false) =
            List.ofFn fun p => maskRow S' (init.row p) := by
          rw [List.map_ofFn]
          congr 1
          funext p
          rw [hS'_eq]
          exact updateFeatureRow_false_maskRow S t (init.row p)
        rwa [h1, h2] at hmap
      · have hbt_t : bt = true := hbt_iff.mpr hcons
        have hS'_eq : S' = S := cwcStep_of_not_consistent init hcons
        have heq : st'.rows = sorted := by
          funext p
          simp [st', naivePCwcStep, sorted, bt, hbt_t]
        rw [heq, hS'_eq]
        exact hperm_sorted
    have hbits' : ∀ j : Fin (k' + 1), m ≤ j.val → (st'.bits j = true ↔ j ∈ S') := by
      intro j hj
      by_cases hjt : j = t
      · subst hjt
        have hst'_t : st'.bits t = bt := by simp [st', naivePCwcStep, sorted, bt]
        have htS : t ∈ S := hS_lo t (by change m < m + 1; omega)
        rw [hst'_t, hbt_iff]
        by_cases hcons : IsConsistent init (S.erase t)
        · simp [S', cwcStep_of_consistent init hcons, hcons]
        · simp [S', cwcStep_of_not_consistent init hcons, hcons, htS]
      · have hgt : m + 1 ≤ j.val := by
          have : j.val ≠ m := fun h => hjt (Fin.ext h)
          omega
        have hst'_j : st'.bits j = st.bits j := by simp [st', naivePCwcStep, hjt]
        rw [hst'_j, hbits j hgt]
        exact (mem_cwcStep_of_ne init S hjt).symm
    simpa [naivePCwcLoop, descList, st', S'] using
      ih (by omega) S' st' hS'_lo hperm' hbits'

/-- Theorem 1 (simulation part, `main.tex:338`): Algorithm 2 (`naivePCwc`) simulates plaintext
CWC (in descending elimination order `t = k, ..., 1`). -/
theorem naivePCwc_eq_cwcDescending (d k : ℕ) (D : Dataset (BitonicSort.arity d) k) :
    bitsToSubset (naivePCwc d k D) = cwcDescending D := by
  cases k with
  | zero =>
    ext j
    exact j.elim0
  | succ k' =>
    ext j
    rw [mem_bitsToSubset, cwcDescending_eq_fold, ← descList_full]
    simpa only [naivePCwc] using
      naivePCwcLoop_spec D (k' + 1) le_rfl Finset.univ ⟨D.row, fun _ => false⟩
        (fun _ _ => Finset.mem_univ _)
        (by
          have h : (fun p => maskRow Finset.univ (D.row p)) = D.row := by
            funext p; ext i <;> simp [maskRow]
          rw [h])
        (fun i hi => by omega) j

/-- Theorem 1 (simulation on arbitrary dataset size `n` via power-of-two padding):
Algorithm 2 on `padDataset D` produces `cwcDescending D`. -/
theorem naivePCwc_padded_eq_cwcDescending {n k : ℕ} (D : Dataset n k) :
    bitsToSubset (naivePCwc (padDepth n) k (decodeDataset (encodePaddedDataset D))) =
      cwcDescending D := by
  rw [naivePCwc_eq_cwcDescending]
  exact cwcDescending_congr_isConsistent _ D (isConsistent_decode_encodePadded_iff D)

/-- On any consistent dataset, Algorithm 2 outputs a minimal consistent feature subset. -/
theorem naivePCwc_isMinimalConsistent {n k : ℕ} (D : Dataset n k)
    (hcons : IsConsistent D Finset.univ) :
    IsMinimalConsistent D
      (bitsToSubset (naivePCwc (padDepth n) k (decodeDataset (encodePaddedDataset D)))) := by
  rw [naivePCwc_padded_eq_cwcDescending]
  exact cwcDescending_isMinimalConsistent D hcons

/-! ### Boolean Circuit Synthesis & Gate Complexity (Theorem 1, `O(k² n log³ n)`) -/

/-- Wire set of a `NaiveState d k` function on `BitString inp`. -/
@[expose] def naiveStateWires {inp d k : ℕ} (st : BitString inp → NaiveState d k) :
    Set (BooleanFunction inp) :=
  (⋃ p, wires fun x => encodeRow ((st x).rows p)) ∪
    (Set.range fun j x => (st x).bits j)

/-- Synthesizing `naivePrefixEq` for all `j ≤ k'` incrementally in `7 * k' * 2 ^ d` gates. -/
private theorem synthesis_naivePrefixEq {inp d k' : ℕ} (s : Set (BooleanFunction inp))
    (t : Fin (k' + 1)) (rows : BitString inp → Fin (BitonicSort.arity d) → Row (k' + 1))
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hrows : ∀ p j, (fun x => (rows x p).features j) ∈ s) (m : ℕ) (hm : m ≤ k') :
    Synthesis interpretation s
      (⋃ (j : Fin (m + 1)), Set.range fun p x => naivePrefixEq t (rows x) j.val p)
      (m * (7 * 2 ^ d)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    refine Synthesis.of_subset ?_
    rintro _ hfn
    obtain ⟨j, p, rfl⟩ := Set.mem_iUnion.mp hfn
    have hj0 : j.val = 0 := by omega
    simpa only [hj0, naivePrefixEq] using htrue
  | succ m ih =>
    have hprev := ih (by omega)
    let s₁ := s ∪ ⋃ (j : Fin (m + 1)), Set.range fun p x => naivePrefixEq t (rows x) j.val p
    have hm' : m < k' := by omega
    have hstep : Synthesis interpretation s₁
        (Set.range fun p x => naivePrefixEq t (rows x) (m + 1) p) (7 * 2 ^ d) := by
      have hfam := Synthesis.family (I := interpretation) (s := s₁)
        (fun p x => naivePrefixEq t (rows x) (m + 1) p) (fun _ => 7) fun p => by
          by_cases hp : 0 < p.val
          · have hprev_p : (fun x => naivePrefixEq t (rows x) m p) ∈ s₁ :=
              Or.inr (Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, ⟨p, rfl⟩⟩)
            have ha : (fun x => (rows x ⟨p.val - 1, by omega⟩).features (t.succAbove ⟨m, hm'⟩))
                ∈ s₁ := Or.inl (hrows _ _)
            have hb : (fun x => (rows x p).features (t.succAbove ⟨m, hm'⟩)) ∈ s₁ :=
              Or.inl (hrows _ _)
            have heq : Synthesis interpretation s₁
                {fun x => decide ((rows x ⟨p.val - 1, by omega⟩).features (t.succAbove ⟨m, hm'⟩) =
                  (rows x p).features (t.succAbove ⟨m, hm'⟩))} 5 := by
              have hxor := (Synthesis.of_mem ha).xor (Synthesis.of_mem hb)
              exact Synthesis.congr_iff hxor.not fun x => by
                cases (rows x ⟨p.val - 1, by omega⟩).features (t.succAbove ⟨m, hm'⟩) <;>
                cases (rows x p).features (t.succAbove ⟨m, hm'⟩) <;> simp
            have hand := (Synthesis.of_mem hprev_p).and heq
            have hfn_eq : (fun x => naivePrefixEq t (rows x) (m + 1) p) =
                fun x => naivePrefixEq t (rows x) m p &&
                  decide ((rows x ⟨p.val - 1, by omega⟩).features (t.succAbove ⟨m, hm'⟩) =
                    (rows x p).features (t.succAbove ⟨m, hm'⟩)) := by
              funext x
              simp only [naivePrefixEq, hm', hp, ↓reduceDIte]
            rw [hfn_eq]
            exact hand.mono Set.Subset.rfl Set.Subset.rfl (by omega)
          · have hfn_eq : (fun x => naivePrefixEq t (rows x) (m + 1) p) = fun _ => true := by
              funext x
              simp only [naivePrefixEq, hm', hp, ↓reduceDIte]
            rw [hfn_eq]
            exact (Synthesis.of_mem (Or.inl htrue)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
      have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow]
      omega
    refine (hprev.comp hstep).mono Set.Subset.rfl ?_ (by ring_nf; omega)
    rintro _ hfn
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hfn
    by_cases hjm : j.val < m + 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨j.val, hjm⟩, hj⟩)
    · have hjeq : j.val = m + 1 := by omega
      exact Or.inr (hjeq ▸ hj)

/-- One iteration (Lines 2–5) of Algorithm 2 can be synthesized in
`25 * (k' + 1) * 2 ^ d * (d + 1) ^ 3` Boolean gates. -/
theorem synthesis_naivePCwcStep {inp d k' : ℕ} (s : Set (BooleanFunction inp))
    (st : BitString inp → NaiveState d (k' + 1)) (t : Fin (k' + 1))
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hst : naiveStateWires st ⊆ s) :
    Synthesis interpretation s (naiveStateWires fun x => naivePCwcStep (st x) t)
      (34 * (k' + 1) * 2 ^ d * (d + 1) ^ 3) := by
  let b₀ := Synthesis.Builder.start interpretation s
  -- Step 1 (Line 2): Batcher sort records of width `(k' + 1) + 1 + d` on key width `k' + d`
  have hpack : arrayWires (fun x => naivePackRecord (st x).rows) ⊆ b₀.wires := by
    rintro _ hfn
    obtain ⟨p, bit, rfl⟩ := Set.mem_iUnion.mp hfn
    refine Fin.addCases (fun b => ?_) (fun b => ?_) bit
    · dsimp only
      have hcoord : (fun x => naivePackRecord (st x).rows p (Fin.castAdd d b)) =
          fun x => encodeRow ((st x).rows p) b := by
        funext x; simp [naivePackRecord, Fin.append_left]
      rw [hcoord]
      exact hst (Or.inl (Set.mem_iUnion.mpr ⟨p, ⟨b, rfl⟩⟩))
    · dsimp only
      have hcoord : (fun x => naivePackRecord (st x).rows p (Fin.natAdd ((k' + 1) + 1) b)) =
          fun _ => indexBits p b := by
        funext x; simp [naivePackRecord, Fin.append_right]
      rw [hcoord]
      cases indexBits p b
      · exact hfalse
      · exact htrue
  let b₁ := b₀.add (synthesis_bitonicSort b₀.wires (naiveSortKey t) d
    (fun x => naivePackRecord (st x).rows) hpack)
  have hsorted_feat : ∀ p j, (fun x => (naiveSortedRows t (st x).rows p).features j) ∈ b₁.wires :=
    fun p j => Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.castAdd d j.castSucc, funext fun _ => rfl⟩⟩)
  have hsorted_lbl : ∀ p, (fun x => (naiveSortedRows t (st x).rows p).label) ∈ b₁.wires :=
    fun p =>
      Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.castAdd d (Fin.last (k' + 1)), funext fun _ => rfl⟩⟩)
  -- Step 2 (Line 3): Compute prefix equality flags & prefix labels L[0..k']
  let b₂ := b₁.add (synthesis_naivePrefixEq b₁.wires t (fun x => naiveSortedRows t (st x).rows)
    (Or.inl htrue) hsorted_feat k' le_rfl)
  have hlabels : Synthesis interpretation b₂.wires
      (⋃ (j : Fin (k' + 1)),
        wordArrayWires fun x => naiveFeatureLabels t (naiveSortedRows t (st x).rows) j.val)
      ((k' + 1) * (2 ^ d * (12 * d + 2))) := by
    have h := Synthesis.iUnion (I := interpretation) (s := b₂.wires)
      (fun j : Fin (k' + 1) =>
        wordArrayWires fun x => naiveFeatureLabels t (naiveSortedRows t (st x).rows) j.val)
      (fun _ => 2 ^ d * (12 * d + 2)) fun j =>
        synthesis_prefixLabels b₂.wires d
          (fun x => naivePrefixEq t (naiveSortedRows t (st x).rows) j.val)
          (Or.inl (Or.inl hfalse))
          (fun p => Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨p, rfl⟩⟩))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  let b₃ := b₂.add hlabels
  -- Step 3 (Line 4): Compute b_t from adjacent pairs of `(L[k'], C)`
  let Lkey : BitString inp → Fin (BitonicSort.arity d) → BitString d :=
    fun x p i => (naiveFeatureLabels t (naiveSortedRows t (st x).rows) k' p).getLsbD i.val
  have hLkey : arrayWires Lkey ⊆ b₃.wires := by
    rintro _ hfn
    obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hfn
    exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last k', Set.mem_iUnion.mpr ⟨p, ⟨i, rfl⟩⟩⟩)
  have hadj := synthesis_adjacentInconsistent b₃.wires d Lkey
    (fun x p => (naiveSortedRows t (st x).rows p).label) hLkey
    (fun p => Or.inl (Or.inl (hsorted_lbl p)))
  have hbt : Synthesis interpretation b₃.wires
      {fun x => naiveComputeBt t (naiveSortedRows t (st x).rows)}
      (2 ^ d * (6 * d + 7) + 1) := by
    refine Synthesis.congr_iff hadj fun x => ?_
    simp only [naiveComputeBt, decide_eq_true_eq]
    constructor
    · rintro ⟨p, h1, h2⟩
      exact ⟨p, BitVec.eq_of_getLsbD_eq fun i hi => congrFun h1 ⟨i, hi⟩, h2⟩
    · rintro ⟨p, h1, h2⟩
      exact ⟨p, funext fun i => by simp [Lkey, h1], h2⟩
  let b₄ := b₃.add hbt
  -- Step 4 (Line 5): Update column `t` via `2 ^ d` AND gates
  have hupd : Synthesis interpretation b₄.wires
      (Set.range fun p x => (naiveSortedRows t (st x).rows p).features t &&
        naiveComputeBt t (naiveSortedRows t (st x).rows))
      (2 ^ d) := by
    have hfam := Synthesis.family (I := interpretation) (s := b₄.wires)
      (fun p x => (naiveSortedRows t (st x).rows p).features t &&
        naiveComputeBt t (naiveSortedRows t (st x).rows))
      (fun _ => 1) fun p =>
        (Synthesis.of_mem (Or.inl (Or.inl (Or.inl (hsorted_feat p t))))).and
          (Synthesis.of_mem (Or.inr rfl))
    have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow,
      mul_one] using hfam
  let b₅ := b₄.add hupd
  refine b₅.finish ?_ ?_
  · rintro _ (hrow | hbit)
    · obtain ⟨p, b, rfl⟩ := Set.mem_iUnion.mp hrow
      refine Fin.lastCases ?_ (fun j => ?_) b
      · dsimp only
        have hlbl_eq : (fun x => encodeRow ((naivePCwcStep (st x) t).rows p) (Fin.last (k' + 1))) =
            fun x => (naiveSortedRows t (st x).rows p).label := by
          funext x; simp [naivePCwcStep, encodeRow, updateFeatureRow]
        rw [hlbl_eq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (hsorted_lbl p))))
      · dsimp only
        by_cases hjt : j = t
        · subst hjt
          have hfeat_eq : (fun x => encodeRow ((naivePCwcStep (st x) j).rows p) j.castSucc) =
              fun x => (naiveSortedRows j (st x).rows p).features j &&
                naiveComputeBt j (naiveSortedRows j (st x).rows) := by
            funext x; simp [naivePCwcStep, encodeRow, updateFeatureRow]
          rw [hfeat_eq]
          exact Or.inr ⟨p, rfl⟩
        · have hfeat_eq : (fun x => encodeRow ((naivePCwcStep (st x) t).rows p) j.castSucc) =
              fun x => (naiveSortedRows t (st x).rows p).features j := by
            funext x; simp [naivePCwcStep, encodeRow, updateFeatureRow, hjt]
          rw [hfeat_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl (hsorted_feat p j))))
    · obtain ⟨j, rfl⟩ := hbit
      dsimp only
      by_cases hjt : j = t
      · subst hjt
        have hbit_eq : (fun x => (naivePCwcStep (st x) j).bits j) =
            fun x => naiveComputeBt j (naiveSortedRows j (st x).rows) := by
          funext x; simp [naivePCwcStep]
        rw [hbit_eq]
        exact Or.inl (Or.inr rfl)
      · have hbit_eq : (fun x => (naivePCwcStep (st x) t).bits j) = fun x => (st x).bits j := by
          funext x; simp [naivePCwcStep, hjt]
        rw [hbit_eq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hst (Or.inr ⟨j, rfl⟩))))))
  · dsimp only [b₅, b₄, b₃, b₂, b₁, b₀, Synthesis.Builder.add, Synthesis.Builder.start]
    set B := (k' + 1) * 2 ^ d * (d + 1) ^ 3
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hd_le_cu : d + 1 ≤ (d + 1) ^ 3 := by
      have : (d + 1) ^ 3 = (d + 1) * (d + 1) ^ 2 := by ring
      have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
      nlinarith
    have hcu : 1 ≤ (d + 1) ^ 3 := by omega
    have hB_pos : 1 ≤ B := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k') hpos) hcu
    have h1 : (k' + d) + (k' + 1 + 1 + d) + 1 = 2 * k' + 2 * d + 3 := by omega
    rw [h1]
    have hsort_le : 2 * d * (d + 1) * 2 ^ d * (2 * k' + 2 * d + 3) ≤ 6 * B := by
      have hmul : d * (2 * k' + 2 * d + 3) ≤ 3 * (k' + 1) * (d + 1) ^ 2 := by nlinarith
      have hmul2 := Nat.mul_le_mul_left (2 * (d + 1) * 2 ^ d) hmul
      linarith [show 2 * (d + 1) * 2 ^ d * (d * (2 * k' + 2 * d + 3)) =
          2 * d * (d + 1) * 2 ^ d * (2 * k' + 2 * d + 3) by ring,
        show 2 * (d + 1) * 2 ^ d * (3 * (k' + 1) * (d + 1) ^ 2) = 6 * B by ring]
    have hpeq_le : k' * (7 * 2 ^ d) ≤ 7 * B := by
      have hsub : k' * 2 ^ d ≤ B := by
        calc
          k' * 2 ^ d ≤ (k' + 1) * 2 ^ d := Nat.mul_le_mul_right _ (Nat.le_succ k')
          _ ≤ (k' + 1) * 2 ^ d * (d + 1) ^ 3 := Nat.le_mul_of_pos_right _ hcu
      linarith
    have hlab_le : (k' + 1) * (2 ^ d * (12 * d + 2)) ≤ 12 * B := by
      have h12 : 12 * d + 2 ≤ 12 * (d + 1) ^ 3 := by omega
      calc
        (k' + 1) * (2 ^ d * (12 * d + 2))
            = (k' + 1) * 2 ^ d * (12 * d + 2) := by ring
        _ ≤ (k' + 1) * 2 ^ d * (12 * (d + 1) ^ 3) := Nat.mul_le_mul_left _ h12
        _ = 12 * B := by ring
    have hbt_le : 2 ^ d * (6 * d + 7) + 1 ≤ 8 * B := by
      have h7 : 6 * d + 7 ≤ 7 * (d + 1) ^ 3 := by omega
      have hterm : 2 ^ d * (6 * d + 7) ≤ 7 * B := by
        calc
          2 ^ d * (6 * d + 7) ≤ 2 ^ d * (7 * (d + 1) ^ 3) := Nat.mul_le_mul_left _ h7
          _ ≤ (k' + 1) * (2 ^ d * (7 * (d + 1) ^ 3)) :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos k')
          _ = 7 * B := by ring
      omega
    have hupd_le : 2 ^ d ≤ B := by
      calc
        2 ^ d ≤ (k' + 1) * 2 ^ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos k')
        _ ≤ B := Nat.le_mul_of_pos_right _ hcu
    have hgoal : 34 * (k' + 1) * 2 ^ d * (d + 1) ^ 3 = 34 * B := by ring
    omega

/-- Synthesizing the `m`-step loop of Algorithm 2 costs at most
`m * (34 * (k' + 1) * 2 ^ d * (d + 1) ^ 3)` gates. -/
private theorem synthesis_naivePCwcLoop {inp d k' : ℕ} (s : Set (BooleanFunction inp))
    (st : BitString inp → NaiveState d (k' + 1)) (m : ℕ) (hm : m ≤ k' + 1)
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hst : naiveStateWires st ⊆ s) :
    Synthesis interpretation s (naiveStateWires fun x => naivePCwcLoop (st x) m hm)
      (m * (34 * (k' + 1) * 2 ^ d * (d + 1) ^ 3)) := by
  induction m generalizing s st with
  | zero =>
    rw [Nat.zero_mul]
    exact Synthesis.of_subset hst
  | succ m ih =>
    have hstep := synthesis_naivePCwcStep s st ⟨m, hm⟩ hfalse htrue hst
    have hrest := ih (s ∪ naiveStateWires fun x => naivePCwcStep (st x) ⟨m, hm⟩)
      (fun x => naivePCwcStep (st x) ⟨m, hm⟩) (by omega)
      (Or.inl hfalse) (Or.inl htrue) Set.subset_union_right
    refine (hstep.trans hrest).mono Set.Subset.rfl Set.Subset.rfl ?_
    ring_nf
    omega

/-- Full Boolean circuit synthesis for Algorithm 2: at most `36 * k ^ 2 * 2 ^ d * (d + 1) ^ 3`
De Morgan gates for all `d, k : ℕ`. -/
theorem synthesis_naivePCwc (d k : ℕ) :
    Synthesis interpretation (inputs (datasetWidth d k))
      (Set.range fun j x => naivePCwc d k (decodeDataset x) j)
      (36 * k ^ 2 * 2 ^ d * (d + 1) ^ 3) := by
  cases k with
  | zero =>
    simpa only [Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero, Nat.zero_mul] using
      Synthesis.of_subset (I := interpretation) (s := inputs (datasetWidth d 0))
        (t := Set.range fun j x => naivePCwc d 0 (decodeDataset x) j)
        (by rintro _ ⟨j, _⟩; exact j.elim0)
  | succ k' =>
    have hconsts := synthesis_boolConsts (inputs (datasetWidth d (k' + 1)))
    let s₀ := inputs (datasetWidth d (k' + 1)) ∪ ({fun _ => false} ∪ {fun _ => true})
    have hfalse : (fun _ : BitString (datasetWidth d (k' + 1)) => false) ∈ s₀ :=
      Or.inr (Or.inl rfl)
    have htrue : (fun _ : BitString (datasetWidth d (k' + 1)) => true) ∈ s₀ :=
      Or.inr (Or.inr rfl)
    let initSt : BitString (datasetWidth d (k' + 1)) → NaiveState d (k' + 1) :=
      fun x => ⟨(decodeDataset x).row, fun _ => false⟩
    have hinit : naiveStateWires initSt ⊆ s₀ := by
      rintro _ (hrow | hbit)
      · obtain ⟨p, b, rfl⟩ := Set.mem_iUnion.mp hrow
        refine Fin.lastCases ?_ (fun j => ?_) b
        · dsimp only
          have hlbl : (fun x => encodeRow ((initSt x).rows p) (Fin.last (k' + 1))) =
              fun x => x (finProdFinEquiv (p, Fin.last (k' + 1))) := by
            funext x; simp [initSt]
          rw [hlbl]
          exact Or.inl ⟨finProdFinEquiv (p, Fin.last (k' + 1)), rfl⟩
        · dsimp only
          have hfeat : (fun x => encodeRow ((initSt x).rows p) j.castSucc) =
              fun x => x (finProdFinEquiv (p, j.castSucc)) := by
            funext x; simp [initSt]
          rw [hfeat]
          exact Or.inl ⟨finProdFinEquiv (p, j.castSucc), rfl⟩
      · obtain ⟨j, rfl⟩ := hbit
        exact hfalse
    have hloop := synthesis_naivePCwcLoop s₀ initSt (k' + 1) le_rfl hfalse htrue hinit
    refine (hconsts.trans hloop).mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact Or.inr ⟨j, rfl⟩
    · have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hcu : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow 3 (d + 1) (Nat.succ_pos d)
      have hprod : 1 ≤ (k' + 1) ^ 2 * 2 ^ d * (d + 1) ^ 3 := by
        have hk2 : 1 ≤ (k' + 1) ^ 2 := Nat.one_le_pow 2 (k' + 1) (Nat.succ_pos k')
        exact Nat.mul_pos (Nat.mul_pos hk2 hpos) hcu
      have hring : (k' + 1) * (34 * (k' + 1) * 2 ^ d * (d + 1) ^ 3) =
          34 * ((k' + 1) ^ 2 * 2 ^ d * (d + 1) ^ 3) := by ring
      have hring2 : 36 * (k' + 1) ^ 2 * 2 ^ d * (d + 1) ^ 3 =
          36 * ((k' + 1) ^ 2 * 2 ^ d * (d + 1) ^ 3) := by ring
      omega

/-- Theorem 1 (circuit existence & gate complexity, `main.tex:339`): there exists a De Morgan
Boolean circuit computing Algorithm 2 (hence `cwcDescending`) of size at most
`36 * k ^ 2 * 2 ^ d * (d + 1) ^ 3`. -/
theorem exists_naivePCwc_circuit (d k : ℕ) :
    ∃ c : Circuit Boolean.signature (datasetWidth d k) k,
      (∀ D : Dataset (BitonicSort.arity d) k,
        bitsToSubset (c.eval interpretation (encodeDataset D)) = cwcDescending D) ∧
      c.size ≤ 36 * k ^ 2 * 2 ^ d * (d + 1) ^ 3 := by
  obtain ⟨c, hcomp, hsize⟩ := (synthesis_naivePCwc d k).exists_circuit_outputs
  refine ⟨c, fun D => ?_, hsize⟩
  have heval : c.eval interpretation (encodeDataset D) = naivePCwc d k D := by
    funext j
    have := congrFun (hcomp (encodeDataset D)) j
    simpa only [decodeDataset_encodeDataset] using this
  rw [heval]
  exact naivePCwc_eq_cwcDescending d k D

/-- Theorem 1 (time complexity for arbitrary `n ≥ 1`, `main.tex:339`): the Boolean circuit for
Algorithm 2 on an `n`-sample, `k`-feature dataset (padded to `2 ^ padDepth n`) has size
`≤ 576 * k ^ 2 * n * (Nat.log 2 n + 1) ^ 3 = O(k² n log³ n)`. -/
theorem exists_naivePCwc_circuit_of_size {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ c : Circuit Boolean.signature (datasetWidth (padDepth n) k) k,
      (∀ D : Dataset n k,
        bitsToSubset (c.eval interpretation (encodePaddedDataset D)) = cwcDescending D) ∧
      c.size ≤ 576 * k ^ 2 * n * (Nat.log 2 n + 1) ^ 3 := by
  obtain ⟨c, hcomp, hsize⟩ := (synthesis_naivePCwc (padDepth n) k).exists_circuit_outputs
  refine ⟨c, fun D => ?_, ?_⟩
  · have heval : c.eval interpretation (encodePaddedDataset D) =
        naivePCwc (padDepth n) k (decodeDataset (encodePaddedDataset D)) := by
      funext j
      exact congrFun (hcomp (encodePaddedDataset D)) j
    rw [heval]
    exact naivePCwc_padded_eq_cwcDescending D
  · have hpow : 2 ^ padDepth n ≤ 2 * n := (two_pow_padDepth_lt_two_mul hn).le
    have hlog : padDepth n + 1 ≤ 2 * (Nat.log 2 n + 1) := by
      have := padDepth_le_log_add_one n
      omega
    have hcube : (padDepth n + 1) ^ 3 ≤ 8 * (Nat.log 2 n + 1) ^ 3 := by
      calc
        (padDepth n + 1) ^ 3 ≤ (2 * (Nat.log 2 n + 1)) ^ 3 := Nat.pow_le_pow_left hlog 3
        _ = 8 * (Nat.log 2 n + 1) ^ 3 := by ring
    calc
      c.size ≤ 36 * k ^ 2 * 2 ^ padDepth n * (padDepth n + 1) ^ 3 := hsize
      _ ≤ 36 * k ^ 2 * (2 * n) * (8 * (Nat.log 2 n + 1) ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (36 * k ^ 2) hpow) hcube
      _ = 576 * k ^ 2 * n * (Nat.log 2 n + 1) ^ 3 := by ring

/-! ### Space Complexity of Algorithm 2 (`O(kn)` Words, `O(kn log n)` Bits) -/

/-- Working-memory word count of Algorithm 2: `(k + 1) * N` words for `(D, F, C)`, `k * N`
integer label words for `L[1..k][1..N]`, and `k` output bits `b[1..k]` (`main.tex:339`). -/
@[expose] def naivePCwcWordSpace (d k : ℕ) : ℕ :=
  (k + 1) * BitonicSort.arity d + k * BitonicSort.arity d + k

/-- Working-memory encrypted-bit count of Algorithm 2 (accounting for `d = ⌈log₂ N⌉` bits per
label `L[j][i]` and per stability suffix). -/
@[expose] def naivePCwcBitSpace (d k : ℕ) : ℕ :=
  (k + 1 + d) * BitonicSort.arity d + k * BitonicSort.arity d * d + k

/-- Theorem 1 (space complexity, `main.tex:339`): Algorithm 2 uses `O(kn)` words (`≤ 7 * k * n`
for all `n ≥ 1, k ≥ 1`). -/
theorem naivePCwcWordSpace_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    naivePCwcWordSpace (padDepth n) k ≤ 7 * k * n := by
  have hpow : BitonicSort.arity (padDepth n) ≤ 2 * n := by
    rw [BitonicSort.arity_eq_two_pow]
    exact (two_pow_padDepth_lt_two_mul hn).le
  unfold naivePCwcWordSpace
  have h1 : (k + 1) * BitonicSort.arity (padDepth n) ≤ (2 * k) * (2 * n) :=
    Nat.mul_le_mul (by omega) hpow
  have h2 : k * BitonicSort.arity (padDepth n) ≤ k * (2 * n) :=
    Nat.mul_le_mul_left k hpow
  have h3 : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
  linarith

/-- Bit-level space bound for Algorithm 2: `O(k n log n)` encrypted bits when counting each
`⌈log₂ n⌉`-bit label explicitly. -/
theorem naivePCwcBitSpace_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    naivePCwcBitSpace (padDepth n) k ≤ 9 * k * n * (Nat.log 2 n + 1) := by
  have hpow : BitonicSort.arity (padDepth n) ≤ 2 * n := by
    rw [BitonicSort.arity_eq_two_pow]
    exact (two_pow_padDepth_lt_two_mul hn).le
  have hlog : padDepth n ≤ Nat.log 2 n + 1 := padDepth_le_log_add_one n
  unfold naivePCwcBitSpace
  have h1 : (k + 1 + padDepth n) ≤ 3 * k * (Nat.log 2 n + 1) := by nlinarith
  have h2 : (k + 1 + padDepth n) * BitonicSort.arity (padDepth n) ≤
      6 * k * n * (Nat.log 2 n + 1) := by
    calc
      (k + 1 + padDepth n) * BitonicSort.arity (padDepth n)
          ≤ (3 * k * (Nat.log 2 n + 1)) * (2 * n) := Nat.mul_le_mul h1 hpow
      _ = 6 * k * n * (Nat.log 2 n + 1) := by ring
  have h3 : k * BitonicSort.arity (padDepth n) * padDepth n ≤
      2 * k * n * (Nat.log 2 n + 1) := by
    calc
      k * BitonicSort.arity (padDepth n) * padDepth n
          ≤ k * (2 * n) * (Nat.log 2 n + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left k hpow) hlog
      _ = 2 * k * n * (Nat.log 2 n + 1) := by ring
  have h4 : k ≤ k * n * (Nat.log 2 n + 1) := by nlinarith
  linarith

/-! ### Full Theorem 1 on Outsourced FHE Ciphertexts (`main.tex:337-358`) -/

/-- **Theorem 1 (`\label{Th1}`, `main.tex:337-358`)**: Algorithm 2 (naive pCWC) executed in a single
round over any correct, fixed-width, bootstrappable FHE scheme (`FixedKey.evaluateCircuit`)
simulates plaintext CWC (`cwcDescending`) without intermediate decryption, with Boolean/FHE gate
complexity `O(k² n log³ n)` and word-space complexity `O(kn)` (for `n ≥ 1, k ≥ 1`). -/
theorem theorem1_naivePCwc_fhe {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (dec : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable dec) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ c : Circuit Boolean.signature (datasetWidth (padDepth n) k) k,
      c.size ≤ 576 * k ^ 2 * n * (Nat.log 2 n + 1) ^ 3 ∧
      naivePCwcWordSpace (padDepth n) k ≤ 7 * k * n ∧
      (∀ (D : Dataset n k) (sec : ℕ) (keys : List Bool × List Bool),
        keys ∈ (ProbComp.eval (E.keyGen sec)).support →
        ∀ (encryptedKey : List (List Bool)),
          E.FreshInputs sec keys.1 keys.2 encryptedKey →
          ∀ (inputs : List (List Bool)),
            E.EncryptedWires ciphertextWidth sec keys.2
              (List.ofFn (encodePaddedDataset D)) inputs →
            ∀ (outputs : List (List Bool)),
              outputs ∈ (ProbComp.eval
                (FixedKey.evaluateCircuit dec sec keys.1 encryptedKey inputs
                  (datasetWidth (padDepth n) k) c.code)).support →
              E.EncryptedWires ciphertextWidth sec keys.2
                (List.ofFn (subsetToBits (cwcDescending D))) outputs) := by
  obtain ⟨c, hsim, hsize⟩ := exists_naivePCwc_circuit_of_size hn k
  refine ⟨c, hsize, naivePCwcWordSpace_le hn hk, ?_⟩
  intro D sec keys hkeys encryptedKey hlink inputs hinputs outputs houtputs
  have heval := FixedKey.encryptedWires_evaluateCircuit dec hE hwidth hboot sec keys hkeys
    encryptedKey hlink c (encodePaddedDataset D) inputs hinputs outputs houtputs
  have hbits : c.eval interpretation (encodePaddedDataset D) = subsetToBits (cwcDescending D) := by
    rw [← hsim D, subsetToBits_bitsToSubset]
  rwa [hbits] at heval

end Papers.arxiv_2505_12869
