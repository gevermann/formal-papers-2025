module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Basis Partitions and Their Signature

Canonical definitions for ordinary basis partitions, successive rank vectors, signatures,
Rogers–Ramanujan partitions, primary partitions, complete basis partitions, and `ofPartMult`
on `Nat.Partition` and `YoungDiagram`.

## Main declarations

- `Papers.«arxiv-2507.14734».succRank` / `rankDiff`: successive ranks $r_i = b_i - c_i$ and
  their differences $\delta_i = r_i - r_{i+1}$ (with $r_{k+1} = 0$).
- `Papers.«arxiv-2507.14734».IsBasisDiagram` / `IsBasisPartition` / `basisChar`: minimal-size
  partitions for their successive rank vector and the disjointness characterization.
- `Papers.«arxiv-2507.14734».signature` / `bottomDistinctCount` / `partSignature`: the
  signature $\Sigma(\pi)$ and $\nu_d(\pi_b)$.
- `Papers.«arxiv-2507.14734».ofPartMult`: constructing a `YoungDiagram` from prescribed part
  multiplicities up to $d$.
- `Papers.«arxiv-2507.14734».IsDiffAtLeast`, `IsRogersRamanujan`, `rrStrictCount`, `IsPrimary`,
  `primaryStrictCount`, `IsCompleteBasis`, `d3Weight`, `durfeeCount`.

## Source correspondence

Corresponds to Sections 1, 2, 3, 5, 7, and 8 (`eq:1.1`, `eq:2.4`, `eq:2.7`, `eq:3.1`, `eq:5.1`)
of K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None in the definitions collected here; see `Papers/arxiv-2507.14734/README.md`
(`## Formalization Notes`) for discrepancies in Sections 8 and 9.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-- The successive rank $r_i = b_i - c_i$ of a Young diagram `μ` at index `i < μ.durfee`,
where $b_i$ is the length of row `i` and $c_i$ is the length of column `i`. -/
def succRank (μ : YoungDiagram) (i : Fin μ.durfee) : ℤ :=
  (μ.rowLen i.1 : ℤ) - (μ.colLen i.1 : ℤ)

theorem succRank_def (μ : YoungDiagram) (i : Fin μ.durfee) :
    succRank μ i = (μ.rowLen i.1 : ℤ) - (μ.colLen i.1 : ℤ) := by
  rfl

/-- Successive rank difference $\delta_i = r_i - r_{i+1}$ for `i < μ.durfee`, with the
boundary convention $r_{k+1} = 0$ at `i.1 + 1 = μ.durfee`. -/
def rankDiff (μ : YoungDiagram) (i : Fin μ.durfee) : ℤ :=
  succRank μ i - if h : i.1 + 1 < μ.durfee then succRank μ ⟨i.1 + 1, h⟩ else 0

theorem rankDiff_def (μ : YoungDiagram) (i : Fin μ.durfee) :
    rankDiff μ i =
      succRank μ i - if h : i.1 + 1 < μ.durfee then succRank μ ⟨i.1 + 1, h⟩ else 0 := by
  rfl

/-- The multiset of column lengths strictly to the right of the Durfee square of `μ`. -/
def rightColLens (μ : YoungDiagram) : Multiset ℕ :=
  (μ.durfeeRightArm.rowLens : Multiset ℕ)

theorem rightColLens_def (μ : YoungDiagram) :
    rightColLens μ = (μ.durfeeRightArm.rowLens : Multiset ℕ) := by
  rfl

/-- The multiset of row lengths strictly below the Durfee square of `μ`. -/
def bottomRowLens (μ : YoungDiagram) : Multiset ℕ :=
  (μ.durfeeBottomLeg.rowLens : Multiset ℕ)

theorem bottomRowLens_def (μ : YoungDiagram) :
    bottomRowLens μ = (μ.durfeeBottomLeg.rowLens : Multiset ℕ) := by
  rfl

/-- Multiplicity of columns of length `l` to the right of the Durfee square of `μ`. -/
def rightColMult (μ : YoungDiagram) (l : ℕ) : ℕ :=
  μ.durfeeRightArm.rowLens.count l

theorem rightColMult_def (μ : YoungDiagram) (l : ℕ) :
    rightColMult μ l = μ.durfeeRightArm.rowLens.count l := by
  rfl

/-- Multiplicity of rows of length `l` below the Durfee square of `μ`. -/
def bottomRowMult (μ : YoungDiagram) (l : ℕ) : ℕ :=
  μ.durfeeBottomLeg.rowLens.count l

theorem bottomRowMult_def (μ : YoungDiagram) (l : ℕ) :
    bottomRowMult μ l = μ.durfeeBottomLeg.rowLens.count l := by
  rfl

/-- Two Young diagrams have the same successive rank vector when they share the same Durfee
square size and agree on every successive rank. -/
def SameSuccRank (μ ν : YoungDiagram) : Prop :=
  ∃ h : ν.durfee = μ.durfee, ∀ i : Fin μ.durfee, succRank ν (i.cast h.symm) = succRank μ i

theorem sameSuccRank_iff (μ ν : YoungDiagram) :
    SameSuccRank μ ν ↔
      ∃ h : ν.durfee = μ.durfee,
        ∀ i : Fin μ.durfee, succRank ν (i.cast h.symm) = succRank μ i := by
  rfl

/-- Decidability of `SameSuccRank`. -/
instance instDecidableSameSuccRank (μ ν : YoungDiagram) : Decidable (SameSuccRank μ ν) := by
  refine decidable_of_iff
    (if h : ν.durfee = μ.durfee then
      ∀ i : Fin μ.durfee, succRank ν (i.cast h.symm) = succRank μ i
    else False) ?_
  rw [sameSuccRank_iff]
  split_ifs with h
  · exact ⟨fun H ↦ ⟨h, H⟩, fun ⟨_, H⟩ ↦ H⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ ↦ h h'⟩

/-- A Young diagram `μ` is a basis diagram if it minimizes total cell count among all diagrams
with the same successive rank vector. -/
def IsBasisDiagram (μ : YoungDiagram) : Prop :=
  ∀ ν : YoungDiagram, SameSuccRank μ ν → μ.card ≤ ν.card

theorem isBasisDiagram_iff (μ : YoungDiagram) :
    IsBasisDiagram μ ↔ ∀ ν : YoungDiagram, SameSuccRank μ ν → μ.card ≤ ν.card := by
  rfl

/-- Disjointness characterization of basis diagrams: no column length to the right of the
Durfee square equals any row length below the Durfee square. -/
def basisChar (μ : YoungDiagram) : Prop :=
  ∀ l : ℕ, l ∈ μ.durfeeRightArm.rowLens → l ∉ μ.durfeeBottomLeg.rowLens

theorem basisChar_iff (μ : YoungDiagram) :
    basisChar μ ↔ ∀ l : ℕ, l ∈ μ.durfeeRightArm.rowLens → l ∉ μ.durfeeBottomLeg.rowLens := by
  rfl

/-- Decidability of `basisChar`. -/
instance instDecidableBasisChar (μ : YoungDiagram) : Decidable (basisChar μ) :=
  decidable_of_iff (∀ l ∈ μ.durfeeRightArm.rowLens, l ∉ μ.durfeeBottomLeg.rowLens)
    (basisChar_iff μ).symm

/-- A partition `p : Nat.Partition n` is a basis partition if its Ferrers diagram is a basis
diagram. -/
def IsBasisPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsBasisDiagram (YoungDiagram.ofPartition p)

theorem isBasisPartition_iff {n : ℕ} (p : Nat.Partition n) :
    IsBasisPartition p ↔ IsBasisDiagram (YoungDiagram.ofPartition p) := by
  rfl

/-- The signature $\Sigma(\mu)$ of a Young diagram: the number of indices $i$ for which the
successive rank difference $\delta_i = r_i - r_{i+1}$ is negative. -/
def signature (μ : YoungDiagram) : ℕ :=
  (Finset.univ.filter fun i : Fin μ.durfee ↦ rankDiff μ i < 0).card

theorem signature_def (μ : YoungDiagram) :
    signature μ = (Finset.univ.filter fun i : Fin μ.durfee ↦ rankDiff μ i < 0).card := by
  rfl

/-- The number of distinct row lengths $\nu_d(\pi_b)$ below the Durfee square of `μ`. -/
def bottomDistinctCount (μ : YoungDiagram) : ℕ :=
  μ.durfeeBottomLeg.rowLens.toFinset.card

theorem bottomDistinctCount_def (μ : YoungDiagram) :
    bottomDistinctCount μ = μ.durfeeBottomLeg.rowLens.toFinset.card := by
  rfl

/-- The signature of a partition `p : Nat.Partition n`. -/
def partSignature {n : ℕ} (p : Nat.Partition n) : ℕ :=
  signature (YoungDiagram.ofPartition p)

theorem partSignature_def {n : ℕ} (p : Nat.Partition n) :
    partSignature p = signature (YoungDiagram.ofPartition p) := by
  rfl

/-- List of parts in nonincreasing order with multiplicity `m l` for each `1 ≤ l ≤ d`. -/
def rowLensOfMult (d : ℕ) (m : ℕ → ℕ) : List ℕ :=
  (List.range d).reverse.flatMap fun i ↦ List.replicate (m (i + 1)) (i + 1)

theorem rowLensOfMult_def (d : ℕ) (m : ℕ → ℕ) :
    rowLensOfMult d m =
      (List.range d).reverse.flatMap fun i ↦ List.replicate (m (i + 1)) (i + 1) := by
  rfl

private theorem rowLensOfMult_zero (m : ℕ → ℕ) : rowLensOfMult 0 m = [] := by
  simp [rowLensOfMult]

private theorem rowLensOfMult_succ (d : ℕ) (m : ℕ → ℕ) :
    rowLensOfMult (d + 1) m = List.replicate (m (d + 1)) (d + 1) ++ rowLensOfMult d m := by
  simp [rowLensOfMult, List.range_succ]

/-- Every element of `rowLensOfMult d m` is strictly positive. -/
theorem pos_of_mem_rowLensOfMult {d : ℕ} {m : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ rowLensOfMult d m) : 0 < x := by
  simp only [rowLensOfMult, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_replicate] at hx
  obtain ⟨i, _, _, rfl⟩ := hx
  omega

/-- Every element of `rowLensOfMult d m` is bounded above by `d`. -/
theorem le_of_mem_rowLensOfMult {d : ℕ} {m : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ rowLensOfMult d m) : x ≤ d := by
  simp only [rowLensOfMult, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_replicate] at hx
  obtain ⟨i, hi, _, rfl⟩ := hx
  omega

/-- The part list `rowLensOfMult d m` is sorted in nonincreasing order. -/
theorem rowLensOfMult_sortedGE (d : ℕ) (m : ℕ → ℕ) : (rowLensOfMult d m).SortedGE := by
  induction d with
  | zero =>
    rw [rowLensOfMult_zero, List.sortedGE_iff_pairwise]
    exact List.Pairwise.nil
  | succ d ih =>
    rw [rowLensOfMult_succ, List.sortedGE_iff_pairwise, List.pairwise_append]
    rw [List.sortedGE_iff_pairwise] at ih
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_replicate]
      exact Or.inr (le_refl _)
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      have hbd := le_of_mem_rowLensOfMult hb
      omega

/-- Multiplicity of `l` in `rowLensOfMult d m` equals `m l` for `1 ≤ l ≤ d` and `0` otherwise. -/
theorem count_rowLensOfMult (d : ℕ) (m : ℕ → ℕ) (l : ℕ) :
    (rowLensOfMult d m).count l = if 1 ≤ l ∧ l ≤ d then m l else 0 := by
  induction d with
  | zero =>
    rw [rowLensOfMult_zero]
    simp only [List.count_nil]
    split_ifs with h
    · omega
    · rfl
  | succ d ih =>
    rw [rowLensOfMult_succ, List.count_append, List.count_replicate, ih]
    by_cases hld : l = d + 1
    · subst hld
      simp
    · have hneq : (d + 1 == l) = false := beq_false_of_ne (Ne.symm hld)
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hiff : (1 ≤ l ∧ l ≤ d) ↔ (1 ≤ l ∧ l ≤ d + 1) := by omega
      simp [hiff]

/-- Construct the `YoungDiagram` whose positive row lengths up to `d` have multiplicities `m l`. -/
def ofPartMult (d : ℕ) (m : ℕ → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (rowLensOfMult d m) (rowLensOfMult_sortedGE d m)

theorem ofPartMult_def (d : ℕ) (m : ℕ → ℕ) :
    ofPartMult d m = YoungDiagram.ofRowLens (rowLensOfMult d m) (rowLensOfMult_sortedGE d m) := by
  rfl

/-- The row-length list of `ofPartMult d m` equals `rowLensOfMult d m`. -/
@[simp]
theorem rowLens_ofPartMult (d : ℕ) (m : ℕ → ℕ) :
    (ofPartMult d m).rowLens = rowLensOfMult d m :=
  YoungDiagram.rowLens_ofRowLens_eq_self (fun _ hx ↦ pos_of_mem_rowLensOfMult hx)

/-- Multiplicity of row length `l` in `ofPartMult d m`. -/
theorem count_rowLens_ofPartMult (d : ℕ) (m : ℕ → ℕ) (l : ℕ) :
    (ofPartMult d m).rowLens.count l = if 1 ≤ l ∧ l ≤ d then m l else 0 := by
  rw [rowLens_ofPartMult, count_rowLensOfMult]

/-- Top row length of `ofPartMult d m` is at most `d`. -/
theorem rowLen_zero_ofPartMult_le (d : ℕ) (m : ℕ → ℕ) :
    (ofPartMult d m).rowLen 0 ≤ d := by
  by_cases h0 : (ofPartMult d m).rowLens.length = 0
  · rw [YoungDiagram.length_rowLens] at h0
    by_contra hlt
    push Not at hlt
    have hmem : (0, 0) ∈ ofPartMult d m := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    rw [YoungDiagram.mem_iff_lt_colLen] at hmem
    omega
  · have hpos : 0 < (ofPartMult d m).rowLens.length := Nat.pos_of_ne_zero h0
    have hmem : (ofPartMult d m).rowLens[0] ∈ rowLensOfMult d m := by
      rw [← rowLens_ofPartMult]
      exact List.getElem_mem hpos
    rw [YoungDiagram.get_rowLens] at hmem
    exact le_of_mem_rowLensOfMult hmem

/-- Any Young diagram with all row lengths `≤ d` is determined by its row-length multiplicities
on `1..d`. -/
theorem ofPartMult_count_eq_self {α : YoungDiagram} {d : ℕ} (hd : α.rowLen 0 ≤ d) :
    ofPartMult d (fun l ↦ α.rowLens.count l) = α := by
  have hlen : (ofPartMult d (fun l ↦ α.rowLens.count l)).rowLens = α.rowLens := by
    have hperm : (ofPartMult d (fun l ↦ α.rowLens.count l)).rowLens.Perm α.rowLens := by
      rw [List.perm_iff_count]
      intro l
      rw [count_rowLens_ofPartMult]
      split_ifs with hl
      · rfl
      · symm
        rw [List.count_eq_zero]
        intro hmem
        have hpos : 0 < l := YoungDiagram.pos_of_mem_rowLens α l hmem
        have hle : l ≤ d := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
          rw [YoungDiagram.get_rowLens]
          exact (α.rowLen_anti 0 i (Nat.zero_le _)).trans hd
        exact hl ⟨hpos, hle⟩
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
      (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
  calc ofPartMult d (fun l ↦ α.rowLens.count l)
      = YoungDiagram.ofRowLens (ofPartMult d (fun l ↦ α.rowLens.count l)).rowLens
          (YoungDiagram.rowLens_sorted _) :=
        (YoungDiagram.ofRowLens_to_rowLens_eq_self).symm
    _ = YoungDiagram.ofRowLens α.rowLens (YoungDiagram.rowLens_sorted _) := by
        simp [hlen]
    _ = α := YoungDiagram.ofRowLens_to_rowLens_eq_self

/-- A partition `p : Nat.Partition n` has consecutive sorted parts differing by at least `d`. -/
def IsDiffAtLeast (d : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  let L := (YoungDiagram.ofPartition p).rowLens
  ∀ (i : ℕ) (h : i + 1 < L.length), L[i + 1] + d ≤ L[i]

theorem isDiffAtLeast_iff (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsDiffAtLeast d p ↔
      ∀ (i : ℕ) (h : i + 1 < (YoungDiagram.ofPartition p).rowLens.length),
        (YoungDiagram.ofPartition p).rowLens[i + 1] + d ≤
          (YoungDiagram.ofPartition p).rowLens[i] := by
  rfl

/-- Decidability of `IsDiffAtLeast`. -/
instance instDecidableIsDiffAtLeast (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsDiffAtLeast d p) := by
  refine decidable_of_iff
    (∀ i : Fin (YoungDiagram.ofPartition p).rowLens.length,
      (h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length) →
      (YoungDiagram.ofPartition p).rowLens[i.1 + 1] + d ≤
        (YoungDiagram.ofPartition p).rowLens[i.1]) ?_
  rw [isDiffAtLeast_iff]
  exact ⟨fun H i h ↦ H ⟨i, by omega⟩ h, fun H i h ↦ H i.1 h⟩

/-- Rogers–Ramanujan partitions: partitions whose parts differ by at least $2$. -/
def IsRogersRamanujan {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsDiffAtLeast 2 p

theorem isRogersRamanujan_iff {n : ℕ} (p : Nat.Partition n) :
    IsRogersRamanujan p ↔ IsDiffAtLeast 2 p := by
  rfl

/-- Decidability of `IsRogersRamanujan`. -/
instance instDecidableIsRogersRamanujan {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsRogersRamanujan p) :=
  decidable_of_iff (IsDiffAtLeast 2 p) (isRogersRamanujan_iff p).symm

/-- Number of strict inequalities $t$ for a Rogers–Ramanujan partition:
$b_i - b_{i+1} > 2$ for $1 \le i < k$ and $b_k > 1$. -/
def rrStrictCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let L := (YoungDiagram.ofPartition p).rowLens
  (Finset.univ.filter fun i : Fin L.length ↦
    if h : i.1 + 1 < L.length then L[i.1 + 1] + 2 < L[i.1] else 1 < L[i.1]).card

theorem rrStrictCount_def {n : ℕ} (p : Nat.Partition n) :
    rrStrictCount p =
      (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length then
          (YoungDiagram.ofPartition p).rowLens[i.1 + 1] + 2 <
            (YoungDiagram.ofPartition p).rowLens[i.1]
        else 1 < (YoungDiagram.ofPartition p).rowLens[i.1]).card := by
  rfl

/-- Primary partitions: partitions with no nodes below the Durfee square ($\pi_b = \emptyset$). -/
def IsPrimary {n : ℕ} (p : Nat.Partition n) : Prop :=
  (YoungDiagram.ofPartition p).durfeeBottomLeg = ⊥

theorem isPrimary_iff {n : ℕ} (p : Nat.Partition n) :
    IsPrimary p ↔ (YoungDiagram.ofPartition p).durfeeBottomLeg = ⊥ := by
  rfl

/-- Decidability of `IsPrimary`. -/
instance instDecidableIsPrimary {n : ℕ} (p : Nat.Partition n) : Decidable (IsPrimary p) := by
  refine decidable_of_iff ((YoungDiagram.ofPartition p).durfeeBottomLeg.cells = ∅) ?_
  rw [isPrimary_iff]
  constructor
  · intro h
    ext c
    simp [h]
  · intro h
    simp [h]

/-- Number of strict inequalities $t$ for a primary partition into $k$ parts:
$b_i > b_{i+1}$ for $1 \le i < k$ and $b_k > k$. -/
def primaryStrictCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let L := (YoungDiagram.ofPartition p).rowLens
  (Finset.univ.filter fun i : Fin L.length ↦
    if h : i.1 + 1 < L.length then L[i.1 + 1] < L[i.1] else L.length < L[i.1]).card

theorem primaryStrictCount_def {n : ℕ} (p : Nat.Partition n) :
    primaryStrictCount p =
      (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length then
          (YoungDiagram.ofPartition p).rowLens[i.1 + 1] <
            (YoungDiagram.ofPartition p).rowLens[i.1]
        else
          (YoungDiagram.ofPartition p).rowLens.length <
            (YoungDiagram.ofPartition p).rowLens[i.1]).card := by
  rfl

/-- Complete basis partition: a basis partition with Durfee size $k$ in which every length
$j \in \{1, \dots, k-1\}$ occurs either as a right-arm column length or as a bottom-leg
row length. -/
def IsCompleteBasis {n : ℕ} (p : Nat.Partition n) : Prop :=
  let μ := YoungDiagram.ofPartition p
  IsBasisDiagram μ ∧
    ∀ j ∈ Finset.Ico 1 μ.durfee,
      j ∈ μ.durfeeRightArm.rowLens ∨ j ∈ μ.durfeeBottomLeg.rowLens

theorem isCompleteBasis_iff {n : ℕ} (p : Nat.Partition n) :
    IsCompleteBasis p ↔
      IsBasisDiagram (YoungDiagram.ofPartition p) ∧
        ∀ j ∈ Finset.Ico 1 (YoungDiagram.ofPartition p).durfee,
          j ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens ∨
            j ∈ (YoungDiagram.ofPartition p).durfeeBottomLeg.rowLens := by
  rfl

/-- Weight $w(\tilde\pi)$ on partitions $\tilde\pi$ whose parts differ by at least $3$:
$2^{\nu(\tilde\pi) - 1}$ if $1 \in \tilde\pi$, and $2^{\nu(\tilde\pi)}$ otherwise. -/
def d3Weight {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if 1 ∈ p.parts then 2 ^ (p.parts.card - 1) else 2 ^ p.parts.card

theorem d3Weight_def {n : ℕ} (p : Nat.Partition n) :
    d3Weight p = if 1 ∈ p.parts then 2 ^ (p.parts.card - 1) else 2 ^ p.parts.card := by
  rfl

/-- Number $p(n; k)$ of partitions of $n$ with a $k \times k$ Durfee square. -/
def durfeeCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦ p.durfee = k).card

theorem durfeeCount_def (n k : ℕ) :
    durfeeCount n k = (Finset.univ.filter fun p : Nat.Partition n ↦ p.durfee = k).card := by
  rfl

end Papers.arxiv_2507_14734
