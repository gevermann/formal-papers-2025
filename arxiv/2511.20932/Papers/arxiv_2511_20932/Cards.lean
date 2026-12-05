module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Phan, Ilie Ugarcovici, "On the Expected
   Duration of a Generalized Bingo Game", arXiv:2511.20932 (v1),
   https://arxiv.org/abs/2511.20932v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# Concrete Generalized Bingo Cards and Grid Winning Patterns

This module formalizes the concrete combinatorics of generalized `(n, m)`-Bingo cards and their
winning patterns under standard Lean axioms. An `(n, m)`-Bingo game draws numbers from the pool
`{1, ..., m * n}` partitioned into `n` disjoint column intervals of size `m`, where column `j`
(`0 ≤ j < n` in zero-indexed coordinates) takes distinct values in
`[m * j + 1, m * (j + 1)]`.

We define the finite type `BingoCard n m` of valid `n × n` cards, prove injectivity of all `n^2`
card entries across the entire grid, characterize nonemptiness by `n ≤ m`, construct canonical and
row-reversed distinct witness cards, and construct the column-range widening embedding from `m₀`
to `m ≥ m₀` that preserves the winning-pattern intersection hypergraph of any fixed card
configuration. Finally, we formalize the grid winning lines (with and without the classical center
free square) as well as the Four Corners winning pattern, together with their exact cardinalities
and card-level number-set images.

## Main declarations

* `Papers.arxiv_2511_20932.callPool`, `Papers.arxiv_2511_20932.columnRange`: the call pool
  `[1, m * n]` and its partition into `n` disjoint column intervals of size `m`.
* `Papers.arxiv_2511_20932.BingoCard`: concrete `n × n` Bingo cards with column interval bounds
  and within-column injectivity, equipped with `DecidableEq`, `Fintype`, and discrete
  `MeasurableSpace` instances.
* `Papers.arxiv_2511_20932.canonicalBingoCard`, `Papers.arxiv_2511_20932.reversedBingoCard`,
  `Papers.arxiv_2511_20932.nonempty_bingoCard_iff`: explicit distinct cards and exact
  nonemptiness criterion `n ≤ m` (for `1 ≤ n`).
* `Papers.arxiv_2511_20932.widenPoolEmb`, `Papers.arxiv_2511_20932.BingoCard.widenColumnRange`:
  injective relabeling that embeds `(n, m₀)`-Bingo cards into `(n, m)`-Bingo cards for `1 ≤ m₀ ≤ m`.
* `Papers.arxiv_2511_20932.fullGridLines`, `Papers.arxiv_2511_20932.bingoGridLines`,
  `Papers.arxiv_2511_20932.fourCornersGrid`: full `2n + 2` grid lines, center-punctured classical
  Bingo lines, and the four-corner pattern on `Fin n × Fin n`.
* `Papers.arxiv_2511_20932.cardWinningLines`, `Papers.arxiv_2511_20932.cardFullWinningLines`,
  `Papers.arxiv_2511_20932.cardFourCorners`: the induced winning number sets on a concrete card.

## Source correspondence

* Section 2 of `arXiv:2511.20932v1` (`main.tex`, lines 49–59): `(n, m)`-Bingo card
  specification, column intervals `[m(j - 1) + 1, m j]`, center free space, and `2n + 2` winning
  lines.
* Section 4 Remark of `arXiv:2511.20932v1` (`main.tex`, line 276): invariance of the winning-line
  combinatorics when widening the column range `m` on fixed cards.
* Section 5 of `arXiv:2511.20932v1` (`main.tex`, lines 322–327): Four Corners Bingo variation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20932

open scoped Finset

/-! ### Call pool and column intervals -/

/-- The pool `{1, ..., m * n}` of all callable numbers in an `(n, m)`-Bingo game. -/
def callPool (n m : ℕ) : Finset ℕ :=
  Finset.Icc 1 (m * n)

/-- Unfolding equation for `callPool`. -/
theorem callPool_def (n m : ℕ) : callPool n m = Finset.Icc 1 (m * n) := by
  rfl

/-- Membership characterization for `callPool`. -/
@[simp, grind =]
theorem mem_callPool {n m x : ℕ} : x ∈ callPool n m ↔ 1 ≤ x ∧ x ≤ m * n := by
  simp [callPool]

/-- The call pool of an `(n, m)`-Bingo game has cardinality `m * n`. -/
@[simp]
theorem card_callPool (n m : ℕ) : #(callPool n m) = m * n := by
  rw [callPool, Nat.card_Icc]
  omega

/-- The interval `[m * j + 1, m * (j + 1)]` of `m` allowed numbers for zero-indexed column `j`
on an `(n, m)`-Bingo card. -/
def columnRange (m : ℕ) {n : ℕ} (j : Fin n) : Finset ℕ :=
  Finset.Icc (m * j.val + 1) (m * (j.val + 1))

/-- Unfolding equation for `columnRange`. -/
theorem columnRange_def (m : ℕ) {n : ℕ} (j : Fin n) :
    columnRange m j = Finset.Icc (m * j.val + 1) (m * (j.val + 1)) := by
  rfl

/-- Membership characterization for `columnRange`. -/
@[simp, grind =]
theorem mem_columnRange {m n : ℕ} {j : Fin n} {x : ℕ} :
    x ∈ columnRange m j ↔ m * j.val + 1 ≤ x ∧ x ≤ m * (j.val + 1) := by
  simp [columnRange]

/-- Every column interval `columnRange m j` contains exactly `m` numbers. -/
@[simp]
theorem card_columnRange (m : ℕ) {n : ℕ} (j : Fin n) : #(columnRange m j) = m := by
  rw [columnRange, Nat.card_Icc, Nat.mul_add, Nat.mul_one]
  omega

/-- Every column interval `columnRange m j` is contained in `callPool n m`. -/
theorem columnRange_subset_callPool (m : ℕ) {n : ℕ} (j : Fin n) :
    columnRange m j ⊆ callPool n m := by
  intro x hx
  rw [mem_columnRange] at hx
  rw [mem_callPool]
  have hj : m * (j.val + 1) ≤ m * n := Nat.mul_le_mul_left m j.isLt
  omega

/-- Distinct columns have disjoint allowed number intervals. -/
theorem disjoint_columnRange {n m : ℕ} {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    Disjoint (columnRange m j₁) (columnRange m j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_columnRange] at hx₁ hx₂
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · have hmul : m * (j₁.val + 1) ≤ m * j₂.val := Nat.mul_le_mul_left m hlt
    omega
  · exact h (Fin.ext heq)
  · have hmul : m * (j₂.val + 1) ≤ m * j₁.val := Nat.mul_le_mul_left m hgt
    omega

/-- The `n` column intervals `columnRange m j` partition `callPool n m`. -/
theorem biUnion_columnRange (n m : ℕ) :
    Finset.univ.biUnion (fun j : Fin n ↦ columnRange m j) = callPool n m := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.biUnion_subset.mpr (fun j _ ↦ columnRange_subset_callPool m j)
  · rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ disjoint_columnRange hne)]
    simp [Nat.mul_comm]

/-! ### Concrete `(n, m)`-Bingo cards -/

/-- A concrete `(n, m)`-Bingo card is an `n × n` matrix of natural numbers whose `j`-th column
draws `n` pairwise distinct numbers from `columnRange m j`. -/
@[ext]
structure BingoCard (n m : ℕ) where
  /-- The number placed in row `i` and column `j` of the card. -/
  entry : Fin n → Fin n → ℕ
  /-- Every entry in column `j` belongs to the `j`-th column interval `columnRange m j`. -/
  entry_mem_columnRange : ∀ i j : Fin n, entry i j ∈ columnRange m j
  /-- Within each column `j`, the `n` entries across rows are pairwise distinct. -/
  col_injective : ∀ j : Fin n, Function.Injective (fun i : Fin n ↦ entry i j)

/-- Every entry of an `(n, m)`-Bingo card belongs to `callPool n m`. -/
theorem BingoCard.entry_mem_callPool {n m : ℕ} (card : BingoCard n m) (i j : Fin n) :
    card.entry i j ∈ callPool n m :=
  columnRange_subset_callPool m j (card.entry_mem_columnRange i j)

/-- Decidable equality on `(n, m)`-Bingo cards, induced by comparing their entry matrices. -/
instance instDecidableEqBingoCard (n m : ℕ) : DecidableEq (BingoCard n m) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.entry = c₂.entry) BingoCard.ext_iff.symm

/-- Finite type instance on `BingoCard n m`, as a decidable subtype of bounded `n × n` grids. -/
instance instFintypeBingoCard (n m : ℕ) : Fintype (BingoCard n m) :=
  Fintype.ofEquiv
    { f : Fin n → Fin n → callPool n m //
        (∀ i j : Fin n, (f i j : ℕ) ∈ columnRange m j) ∧
          (∀ j : Fin n, Function.Injective (fun i : Fin n ↦ (f i j : ℕ))) }
    { toFun := fun s ↦ ⟨fun i j ↦ (s.1 i j).val, s.2.1, s.2.2⟩
      invFun := fun c ↦ ⟨fun i j ↦ ⟨c.entry i j, c.entry_mem_callPool i j⟩,
        c.entry_mem_columnRange, c.col_injective⟩
      left_inv := fun s ↦ by
        ext i j
        rfl
      right_inv := fun c ↦ by
        ext i j
        rfl }

/-- Discrete measurable space structure on `BingoCard n m`. -/
instance instMeasurableSpaceBingoCard (n m : ℕ) : MeasurableSpace (BingoCard n m) :=
  ⊤

/-- Discrete measurable space class instance on `BingoCard n m`. -/
instance instDiscreteMeasurableSpaceBingoCard (n m : ℕ) :
    DiscreteMeasurableSpace (BingoCard n m) :=
  ⟨fun _ ↦ trivial⟩

/-- Every singleton `(n, m)`-Bingo card is measurable in the discrete measurable space. -/
instance instMeasurableSingletonClassBingoCard (n m : ℕ) :
    MeasurableSingletonClass (BingoCard n m) :=
  ⟨fun _ ↦ trivial⟩

/-- All `n^2` entries of an `(n, m)`-Bingo card are globally pairwise distinct across the entire
`Fin n × Fin n` grid, because distinct columns occupy disjoint intervals and each column is
injective. -/
theorem BingoCard.entry_injective {n m : ℕ} (card : BingoCard n m) :
    Function.Injective (fun p : Fin n × Fin n ↦ card.entry p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp at heq
  have hj : j₁ = j₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_columnRange hne)
      (card.entry_mem_columnRange i₁ j₁) (heq ▸ card.entry_mem_columnRange i₂ j₂)
  subst hj
  exact Prod.ext (card.col_injective j₁ heq) rfl

/-- The injective embedding `Fin n × Fin n ↪ ℕ` mapping each grid cell to its number on `card`. -/
def BingoCard.entryEmb {n m : ℕ} (card : BingoCard n m) : Fin n × Fin n ↪ ℕ :=
  ⟨fun p ↦ card.entry p.1 p.2, card.entry_injective⟩

/-- Unfolding equation for `BingoCard.entryEmb`. -/
theorem BingoCard.entryEmb_def {n m : ℕ} (card : BingoCard n m) :
    card.entryEmb = ⟨fun p ↦ card.entry p.1 p.2, card.entry_injective⟩ := by
  rfl

/-- Evaluation of `BingoCard.entryEmb` at a grid coordinate pair `p`. -/
@[simp, grind =]
theorem BingoCard.entryEmb_apply {n m : ℕ} (card : BingoCard n m) (p : Fin n × Fin n) :
    card.entryEmb p = card.entry p.1 p.2 := by
  rfl

/-- The canonical `(n, m)`-Bingo card (for `n ≤ m`) placing `m * j + i + 1` at `(i, j)`. -/
def canonicalBingoCard {n m : ℕ} (hm : n ≤ m) : BingoCard n m where
  entry i j := m * j.val + i.val + 1
  entry_mem_columnRange i j := by
    rw [mem_columnRange, Nat.mul_add, Nat.mul_one]
    omega
  col_injective j i₁ i₂ h := by
    dsimp only at h
    ext
    omega

/-- Entry formula for `canonicalBingoCard`. -/
@[simp, grind =]
theorem canonicalBingoCard_entry {n m : ℕ} (hm : n ≤ m) (i j : Fin n) :
    (canonicalBingoCard hm).entry i j = m * j.val + i.val + 1 := by
  rfl

/-- The row-reversed `(n, m)`-Bingo card (for `n ≤ m`) placing `m * j + (n - 1 - i) + 1` at
`(i, j)`. -/
def reversedBingoCard {n m : ℕ} (hm : n ≤ m) : BingoCard n m where
  entry i j := m * j.val + (n - 1 - i.val) + 1
  entry_mem_columnRange i j := by
    rw [mem_columnRange, Nat.mul_add, Nat.mul_one]
    omega
  col_injective j i₁ i₂ h := by
    dsimp only at h
    ext
    omega

/-- Entry formula for `reversedBingoCard`. -/
@[simp, grind =]
theorem reversedBingoCard_entry {n m : ℕ} (hm : n ≤ m) (i j : Fin n) :
    (reversedBingoCard hm).entry i j = m * j.val + (n - 1 - i.val) + 1 := by
  rfl

/-- For `2 ≤ n` and `n ≤ m`, `canonicalBingoCard` and `reversedBingoCard` are distinct cards. -/
theorem canonicalBingoCard_ne_reversedBingoCard {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    canonicalBingoCard (n := n) hm ≠ reversedBingoCard (n := n) hm := by
  intro heq
  have h00 := congrArg (fun c : BingoCard n m ↦ c.entry ⟨0, by omega⟩ ⟨0, by omega⟩) heq
  simp only [canonicalBingoCard_entry, reversedBingoCard_entry] at h00
  omega

/-- For `1 ≤ n`, the type `BingoCard n m` of valid `(n, m)`-Bingo cards is nonempty if and only if
`n ≤ m`. -/
theorem nonempty_bingoCard_iff {n m : ℕ} (hn : 1 ≤ n) :
    Nonempty (BingoCard n m) ↔ n ≤ m := by
  constructor
  · rintro ⟨card⟩
    let j₀ : Fin n := ⟨0, hn⟩
    have hsub : Finset.univ.image (fun i : Fin n ↦ card.entry i j₀) ⊆ columnRange m j₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact card.entry_mem_columnRange i j₀
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (card.col_injective j₀), Finset.card_univ,
      Fintype.card_fin, card_columnRange] at hle
    exact hle
  · exact fun hm ↦ ⟨canonicalBingoCard hm⟩

/-! ### Column-range widening embedding -/

/-- Auxiliary function shifting `1`-indexed column intervals of width `m₀` into column intervals
of width `m ≥ m₀` while keeping `0` fixed. -/
private def widenPoolFn (m₀ m : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => m * (x / m₀) + x % m₀ + 1

/-- Injective natural-number embedding mapping each column interval `[m₀ * j + 1, m₀ * (j + 1)]`
into `[m * j + 1, m * (j + 1)]` when widening the column range from `m₀` to `m` (`1 ≤ m₀ ≤ m`). -/
def widenPoolEmb {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) : ℕ ↪ ℕ where
  toFun := widenPoolFn m₀ m
  inj' := by
    intro u v huv
    cases u with
    | zero =>
      cases v with
      | zero => rfl
      | succ y =>
        simp [widenPoolFn] at huv
    | succ x =>
      cases v with
      | zero =>
        simp [widenPoolFn] at huv
      | succ y =>
        simp only [widenPoolFn] at huv
        have hrx : x % m₀ < m := Nat.lt_of_lt_of_le (Nat.mod_lt x hm₀) hm
        have hry : y % m₀ < m := Nat.lt_of_lt_of_le (Nat.mod_lt y hm₀) hm
        have hq : x / m₀ = y / m₀ := by
          rcases lt_trichotomy (x / m₀) (y / m₀) with hlt | heq | hgt
          · have hmul : m * (x / m₀ + 1) ≤ m * (y / m₀) := Nat.mul_le_mul_left m hlt
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          · exact heq
          · have hmul : m * (y / m₀ + 1) ≤ m * (x / m₀) := Nat.mul_le_mul_left m hgt
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
        rw [hq] at huv
        have hr : x % m₀ = y % m₀ := by omega
        have hx := Nat.div_add_mod x m₀
        have hy := Nat.div_add_mod y m₀
        rw [← hx, ← hy, hq, hr]

/-- `widenPoolEmb` fixes `0`. -/
@[simp, grind =]
theorem widenPoolEmb_zero {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    widenPoolEmb hm₀ hm 0 = 0 := by
  rfl

/-- Explicit formula for `widenPoolEmb` on positive integers `x + 1`. -/
@[simp, grind =]
theorem widenPoolEmb_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) (x : ℕ) :
    widenPoolEmb hm₀ hm (x + 1) = m * (x / m₀) + x % m₀ + 1 := by
  rfl

/-- `widenPoolEmb` maps the `j`-th column interval of width `m₀` into the `j`-th column interval
of width `m`. -/
theorem widenPoolEmb_mem_columnRange {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) {j : Fin n}
    {v : ℕ} (hv : v ∈ columnRange m₀ j) :
    widenPoolEmb hm₀ hm v ∈ columnRange m j := by
  rw [mem_columnRange] at hv ⊢
  obtain ⟨x, rfl⟩ : ∃ x, v = x + 1 := ⟨v - 1, by omega⟩
  rw [widenPoolEmb_succ]
  have hdivmod := Nat.div_add_mod x m₀
  have hmod : x % m₀ < m₀ := Nat.mod_lt x hm₀
  have hq : x / m₀ = j.val := by
    rcases lt_trichotomy (x / m₀) j.val with hlt | heq | hgt
    · have hmul : m₀ * (x / m₀ + 1) ≤ m₀ * j.val := Nat.mul_le_mul_left m₀ hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact heq
    · have hmul : m₀ * (j.val + 1) ≤ m₀ * (x / m₀) := Nat.mul_le_mul_left m₀ hgt
      omega
  rw [hq, Nat.mul_add, Nat.mul_one]
  omega

/-- `widenPoolEmb` maps `callPool n m₀` into `callPool n m`. -/
theorem widenPoolEmb_mem_callPool {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) {v : ℕ}
    (hv : v ∈ callPool n m₀) :
    widenPoolEmb hm₀ hm v ∈ callPool n m := by
  rw [← biUnion_columnRange] at hv
  rcases Finset.mem_biUnion.mp hv with ⟨j, _, hj⟩
  exact columnRange_subset_callPool m j (widenPoolEmb_mem_columnRange hm₀ hm hj)

/-- Reinterpret an `(n, m₀)`-Bingo card as an `(n, m)`-Bingo card for `1 ≤ m₀ ≤ m` by applying
`widenPoolEmb` entrywise, preserving the within-column offsets of all numbers. -/
def BingoCard.widenColumnRange {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) : BingoCard n m where
  entry i j := widenPoolEmb hm₀ hm (card.entry i j)
  entry_mem_columnRange i j := widenPoolEmb_mem_columnRange hm₀ hm (card.entry_mem_columnRange i j)
  col_injective j := (widenPoolEmb hm₀ hm).injective.comp (card.col_injective j)

/-- Entrywise formula for `BingoCard.widenColumnRange`. -/
@[simp, grind =]
theorem BingoCard.widenColumnRange_entry {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) (i j : Fin n) :
    (card.widenColumnRange hm₀ hm).entry i j = widenPoolEmb hm₀ hm (card.entry i j) := by
  rfl

/-- The grid-entry embedding of `card.widenColumnRange hm₀ hm` factors as `card.entryEmb` followed
by `widenPoolEmb hm₀ hm`. -/
@[simp, grind =]
theorem BingoCard.widenColumnRange_entryEmb {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) :
    (card.widenColumnRange hm₀ hm).entryEmb = card.entryEmb.trans (widenPoolEmb hm₀ hm) := by
  ext p
  rfl

/-! ### Grid winning patterns -/

/-- Row `i` of the `n × n` grid `Fin n × Fin n`. -/
def gridRow (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j : Fin n ↦ (i, j))

/-- Unfolding equation for `gridRow`. -/
theorem gridRow_def (n : ℕ) (i : Fin n) :
    gridRow n i = Finset.univ.image (fun j : Fin n ↦ (i, j)) := by
  rfl

/-- Membership characterization for `gridRow`. -/
@[simp, grind =]
theorem mem_gridRow {n : ℕ} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ gridRow n i ↔ p.1 = i := by
  rw [gridRow, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    rfl
  · intro hp
    exact ⟨p.2, Finset.mem_univ _, Prod.ext hp.symm rfl⟩

/-- Every row `gridRow n i` contains `n` grid cells. -/
@[simp]
theorem card_gridRow (n : ℕ) (i : Fin n) : #(gridRow n i) = n := by
  rw [gridRow, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

/-- Column `j` of the `n × n` grid `Fin n × Fin n`. -/
def gridCol (n : ℕ) (j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ (i, j))

/-- Unfolding equation for `gridCol`. -/
theorem gridCol_def (n : ℕ) (j : Fin n) :
    gridCol n j = Finset.univ.image (fun i : Fin n ↦ (i, j)) := by
  rfl

/-- Membership characterization for `gridCol`. -/
@[simp, grind =]
theorem mem_gridCol {n : ℕ} {j : Fin n} {p : Fin n × Fin n} :
    p ∈ gridCol n j ↔ p.2 = j := by
  rw [gridCol, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩

/-- Every column `gridCol n j` contains `n` grid cells. -/
@[simp]
theorem card_gridCol (n : ℕ) (j : Fin n) : #(gridCol n j) = n := by
  rw [gridCol, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- The main diagonal `{(i, i) | i : Fin n}` of the `n × n` grid. -/
def gridMainDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ (i, i))

/-- Unfolding equation for `gridMainDiag`. -/
theorem gridMainDiag_def (n : ℕ) :
    gridMainDiag n = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
  rfl

/-- Membership characterization for `gridMainDiag`. -/
@[simp, grind =]
theorem mem_gridMainDiag {n : ℕ} {p : Fin n × Fin n} :
    p ∈ gridMainDiag n ↔ p.1 = p.2 := by
  rw [gridMainDiag, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩

/-- The main diagonal `gridMainDiag n` contains `n` grid cells. -/
@[simp]
theorem card_gridMainDiag (n : ℕ) : #(gridMainDiag n) = n := by
  rw [gridMainDiag, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- The anti-diagonal `{(i, n - 1 - i) | i : Fin n}` of the `n × n` grid. -/
def gridAntiDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ (i, ⟨n - 1 - i.val, by omega⟩))

/-- Unfolding equation for `gridAntiDiag`. -/
theorem gridAntiDiag_def (n : ℕ) :
    gridAntiDiag n = Finset.univ.image (fun i : Fin n ↦ (i, ⟨n - 1 - i.val, by omega⟩)) := by
  rfl

/-- Membership characterization for `gridAntiDiag`. -/
@[simp, grind =]
theorem mem_gridAntiDiag {n : ℕ} {p : Fin n × Fin n} :
    p ∈ gridAntiDiag n ↔ p.2.val = n - 1 - p.1.val := by
  rw [gridAntiDiag, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp.symm)⟩

/-- The anti-diagonal `gridAntiDiag n` contains `n` grid cells. -/
@[simp]
theorem card_gridAntiDiag (n : ℕ) : #(gridAntiDiag n) = n := by
  rw [gridAntiDiag, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- The family of all full grid lines on `Fin n × Fin n`, consisting of all `n` rows, `n` columns,
and both diagonals (`gridMainDiag n` and `gridAntiDiag n`). -/
def fullGridLines (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ.image (gridRow n)) ∪ (Finset.univ.image (gridCol n)) ∪
    {gridMainDiag n, gridAntiDiag n}

/-- Unfolding equation for `fullGridLines`. -/
theorem fullGridLines_def (n : ℕ) :
    fullGridLines n =
      (Finset.univ.image (gridRow n)) ∪ (Finset.univ.image (gridCol n)) ∪
        {gridMainDiag n, gridAntiDiag n} := by
  rfl

/-- The center free-square set `{(n / 2, n / 2)}` on `Fin n × Fin n`. -/
def freeSquares (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1.val = n / 2 ∧ p.2.val = n / 2)

/-- Unfolding equation for `freeSquares`. -/
theorem freeSquares_def (n : ℕ) :
    freeSquares n = Finset.univ.filter (fun p ↦ p.1.val = n / 2 ∧ p.2.val = n / 2) := by
  rfl

/-- Membership characterization for `freeSquares`. -/
@[simp, grind =]
theorem mem_freeSquares {n : ℕ} {p : Fin n × Fin n} :
    p ∈ freeSquares n ↔ p.1.val = n / 2 ∧ p.2.val = n / 2 := by
  simp [freeSquares]

/-- The family of classical Bingo winning lines on `Fin n × Fin n`, obtained by removing the center
free square `(n / 2, n / 2)` from each full line in `fullGridLines n`. -/
def bingoGridLines (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (fullGridLines n).image (fun L ↦ L \ freeSquares n)

/-- Unfolding equation for `bingoGridLines`. -/
theorem bingoGridLines_def (n : ℕ) :
    bingoGridLines n = (fullGridLines n).image (fun L ↦ L \ freeSquares n) := by
  rfl

/-- The Four Corners winning pattern `{(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1)}` on
`Fin n × Fin n`. -/
def fourCornersGrid (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ (p.1.val = 0 ∨ p.1.val = n - 1) ∧ (p.2.val = 0 ∨ p.2.val = n - 1))

/-- Unfolding equation for `fourCornersGrid`. -/
theorem fourCornersGrid_def (n : ℕ) :
    fourCornersGrid n =
      Finset.univ.filter
        (fun p ↦ (p.1.val = 0 ∨ p.1.val = n - 1) ∧ (p.2.val = 0 ∨ p.2.val = n - 1)) := by
  rfl

/-- Membership characterization for `fourCornersGrid`. -/
@[simp, grind =]
theorem mem_fourCornersGrid {n : ℕ} {p : Fin n × Fin n} :
    p ∈ fourCornersGrid n ↔
      (p.1.val = 0 ∨ p.1.val = n - 1) ∧ (p.2.val = 0 ∨ p.2.val = n - 1) := by
  simp [fourCornersGrid]

/-- `fullGridLines n` is nonempty for every `n`. -/
theorem fullGridLines_nonempty (n : ℕ) : (fullGridLines n).Nonempty := by
  exact ⟨gridMainDiag n, by simp [fullGridLines]⟩

/-- `bingoGridLines n` is nonempty for every `n`. -/
theorem bingoGridLines_nonempty (n : ℕ) : (bingoGridLines n).Nonempty := by
  exact (fullGridLines_nonempty n).image _

/-- When `1 ≤ n`, every line in `fullGridLines n` is nonempty. -/
theorem nonempty_of_mem_fullGridLines {n : ℕ} (hn : 1 ≤ n) {L : Finset (Fin n × Fin n)}
    (hL : L ∈ fullGridLines n) : L.Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  simp only [fullGridLines, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with (⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl)
  · exact ⟨(i, i₀), by simp⟩
  · exact ⟨(i₀, j), by simp⟩
  · exact ⟨(i₀, i₀), by simp⟩
  · exact ⟨(i₀, ⟨n - 1, by omega⟩), by simp [i₀]⟩

/-- When `2 ≤ n`, every center-punctured line in `bingoGridLines n` is nonempty. -/
theorem nonempty_of_mem_bingoGridLines {n : ℕ} (hn : 2 ≤ n) {L : Finset (Fin n × Fin n)}
    (hL : L ∈ bingoGridLines n) : L.Nonempty := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have h0ne : (0 : ℕ) ≠ n / 2 := by omega
  rcases Finset.mem_image.mp hL with ⟨L₀, hL₀, rfl⟩
  simp only [fullGridLines, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hL₀
  rcases hL₀ with (⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl)
  · exact ⟨(i, i₀), by simp [i₀, h0ne]⟩
  · exact ⟨(i₀, j), by simp [i₀, h0ne]⟩
  · exact ⟨(i₀, i₀), by simp [i₀, h0ne]⟩
  · exact ⟨(i₀, i₁), by simp [i₀, i₁, h0ne]⟩

/-- When `2 ≤ n`, the `n` rows, `n` columns, and `2` diagonals in `fullGridLines n` are all
pairwise distinct, giving exactly `2 * n + 2` full winning lines. -/
theorem card_fullGridLines {n : ℕ} (hn : 2 ≤ n) : #(fullGridLines n) = 2 * n + 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  have hrow_inj : Function.Injective (gridRow n) := by
    intro a b hab
    have hmem : (a, i₀) ∈ gridRow n b := hab ▸ mem_gridRow.mpr rfl
    exact mem_gridRow.mp hmem
  have hcol_inj : Function.Injective (gridCol n) := by
    intro a b hab
    have hmem : (i₀, a) ∈ gridCol n b := hab ▸ mem_gridCol.mpr rfl
    exact mem_gridCol.mp hmem
  have hrow_col_disj :
      Disjoint (Finset.univ.image (gridRow n)) (Finset.univ.image (gridCol n)) := by
    rw [Finset.disjoint_left]
    intro L hL₁ hL₂
    rcases Finset.mem_image.mp hL₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hL₂ with ⟨j, _, heq⟩
    by_cases hj : j = i₀
    · have hmem : (i, i₁) ∈ gridCol n j := heq ▸ mem_gridRow.mpr rfl
      exact hi₀₁ (hj.symm.trans (mem_gridCol.mp hmem).symm)
    · have hmem : (i, i₀) ∈ gridCol n j := heq ▸ mem_gridRow.mpr rfl
      exact hj (mem_gridCol.mp hmem).symm
  have hmain0 : (i₀, i₀) ∈ gridMainDiag n := mem_gridMainDiag.mpr rfl
  have hmain1 : (i₁, i₁) ∈ gridMainDiag n := mem_gridMainDiag.mpr rfl
  have hmain_not_rc :
      gridMainDiag n ∉ (Finset.univ.image (gridRow n)) ∪ (Finset.univ.image (gridCol n)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, heq⟩
      have h0 : i₀ = i := mem_gridRow.mp (heq ▸ hmain0)
      have h1 : i₁ = i := mem_gridRow.mp (heq ▸ hmain1)
      exact hi₀₁ (h0.trans h1.symm)
    · rintro ⟨j, heq⟩
      have h0 : i₀ = j := mem_gridCol.mp (heq ▸ hmain0)
      have h1 : i₁ = j := mem_gridCol.mp (heq ▸ hmain1)
      exact hi₀₁ (h0.trans h1.symm)
  have hanti_not_rc :
      gridAntiDiag n ∉ (Finset.univ.image (gridRow n)) ∪ (Finset.univ.image (gridCol n)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    have hm0 : (i₀, i₁) ∈ gridAntiDiag n := by simp [i₀, i₁]
    have hm1 : (i₁, i₀) ∈ gridAntiDiag n := by
      rw [mem_gridAntiDiag]
      dsimp [i₀, i₁]
      omega
    refine ⟨?_, ?_⟩
    · rintro ⟨i, heq⟩
      have h0 : i₀ = i := mem_gridRow.mp (heq ▸ hm0)
      have h1 : i₁ = i := mem_gridRow.mp (heq ▸ hm1)
      exact hi₀₁ (h0.trans h1.symm)
    · rintro ⟨j, heq⟩
      have h0 : i₁ = j := mem_gridCol.mp (heq ▸ hm0)
      have h1 : i₀ = j := mem_gridCol.mp (heq ▸ hm1)
      exact hi₀₁ (h1.trans h0.symm)
  have hdiag_ne : gridMainDiag n ≠ gridAntiDiag n := by
    intro heq
    have h0 : (i₀, i₀) ∈ gridAntiDiag n := heq ▸ hmain0
    rw [mem_gridAntiDiag] at h0
    dsimp [i₀] at h0
    omega
  have hrc_diag_disj :
      Disjoint ((Finset.univ.image (gridRow n)) ∪ (Finset.univ.image (gridCol n)))
        {gridMainDiag n, gridAntiDiag n} := by
    rw [Finset.disjoint_right]
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact hmain_not_rc
    · exact hanti_not_rc
  rw [fullGridLines, Finset.card_union_of_disjoint hrc_diag_disj,
    Finset.card_union_of_disjoint hrow_col_disj, Finset.card_image_of_injective _ hrow_inj,
    Finset.card_image_of_injective _ hcol_inj, Finset.card_pair hdiag_ne, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- For odd `n ≥ 3`, removing the center free square `(n / 2, n / 2)` keeps all `n` rows, `n`
columns, and `2` diagonals pairwise distinct, so `#(bingoGridLines n) = 2 * n + 2`. -/
theorem card_bingoGridLines {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    #(bingoGridLines n) = 2 * n + 2 := by
  rcases hn with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let i₂ : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  have hi₀₂ : i₀ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₀, i₂] at hv
    omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hnot_free_left : ∀ c : Fin (2 * k + 1), c = i₀ ∨ c = i₂ →
      ∀ b : Fin (2 * k + 1), (c, b) ∉ freeSquares (2 * k + 1) := by
    rintro c (rfl | rfl) b <;> simp [i₀, i₂, hdiv] <;> omega
  have hnot_free_right : ∀ c : Fin (2 * k + 1), c = i₀ ∨ c = i₂ →
      ∀ a : Fin (2 * k + 1), (a, c) ∉ freeSquares (2 * k + 1) := by
    rintro c (rfl | rfl) a <;> simp [i₀, i₂, hdiv] <;> omega
  -- Helper: distinguish any two lines in `fullGridLines` after puncturing `freeSquares`.
  have hinj : Set.InjOn (fun L : Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) ↦
      L \ freeSquares (2 * k + 1)) (fullGridLines (2 * k + 1)) := by
    -- Show each punctured line determines its original line by checking boundary cells `(i₀/i₂, ·)`
    have hrow_ne_col : ∀ i j : Fin (2 * k + 1),
        gridRow (2 * k + 1) i \ freeSquares (2 * k + 1) ≠
          gridCol (2 * k + 1) j \ freeSquares (2 * k + 1) := by
      intro i j heq
      by_cases hj : j = i₀
      · have hm : (i, i₂) ∈ gridRow (2 * k + 1) i \ freeSquares (2 * k + 1) :=
          Finset.mem_sdiff.mpr ⟨mem_gridRow.mpr rfl, hnot_free_right i₂ (Or.inr rfl) i⟩
        rw [heq, Finset.mem_sdiff] at hm
        exact hi₀₂ (hj.symm.trans (mem_gridCol.mp hm.1).symm)
      · have hm : (i, i₀) ∈ gridRow (2 * k + 1) i \ freeSquares (2 * k + 1) :=
          Finset.mem_sdiff.mpr ⟨mem_gridRow.mpr rfl, hnot_free_right i₀ (Or.inl rfl) i⟩
        rw [heq, Finset.mem_sdiff] at hm
        exact hj (mem_gridCol.mp hm.1).symm
    have hmain_mem₀ : (i₀, i₀) ∈ gridMainDiag (2 * k + 1) \ freeSquares (2 * k + 1) :=
      Finset.mem_sdiff.mpr ⟨mem_gridMainDiag.mpr rfl, hnot_free_left i₀ (Or.inl rfl) i₀⟩
    have hmain_mem₂ : (i₂, i₂) ∈ gridMainDiag (2 * k + 1) \ freeSquares (2 * k + 1) :=
      Finset.mem_sdiff.mpr ⟨mem_gridMainDiag.mpr rfl, hnot_free_left i₂ (Or.inr rfl) i₂⟩
    have hanti_mem₀ : (i₀, i₂) ∈ gridAntiDiag (2 * k + 1) \ freeSquares (2 * k + 1) :=
      Finset.mem_sdiff.mpr ⟨by simp [i₀, i₂], hnot_free_left i₀ (Or.inl rfl) i₂⟩
    have hanti_mem₂ : (i₂, i₀) ∈ gridAntiDiag (2 * k + 1) \ freeSquares (2 * k + 1) :=
      Finset.mem_sdiff.mpr ⟨by simp [i₀, i₂], hnot_free_left i₂ (Or.inr rfl) i₀⟩
    have hmain_ne_row : ∀ i : Fin (2 * k + 1),
        gridMainDiag (2 * k + 1) \ freeSquares (2 * k + 1) ≠
          gridRow (2 * k + 1) i \ freeSquares (2 * k + 1) := by
      intro i heq
      have h0 : i₀ = i := mem_gridRow.mp (Finset.mem_sdiff.mp (heq ▸ hmain_mem₀)).1
      have h2 : i₂ = i := mem_gridRow.mp (Finset.mem_sdiff.mp (heq ▸ hmain_mem₂)).1
      exact hi₀₂ (h0.trans h2.symm)
    have hmain_ne_col : ∀ j : Fin (2 * k + 1),
        gridMainDiag (2 * k + 1) \ freeSquares (2 * k + 1) ≠
          gridCol (2 * k + 1) j \ freeSquares (2 * k + 1) := by
      intro j heq
      have h0 : i₀ = j := mem_gridCol.mp (Finset.mem_sdiff.mp (heq ▸ hmain_mem₀)).1
      have h2 : i₂ = j := mem_gridCol.mp (Finset.mem_sdiff.mp (heq ▸ hmain_mem₂)).1
      exact hi₀₂ (h0.trans h2.symm)
    have hanti_ne_row : ∀ i : Fin (2 * k + 1),
        gridAntiDiag (2 * k + 1) \ freeSquares (2 * k + 1) ≠
          gridRow (2 * k + 1) i \ freeSquares (2 * k + 1) := by
      intro i heq
      have h0 : i₀ = i := mem_gridRow.mp (Finset.mem_sdiff.mp (heq ▸ hanti_mem₀)).1
      have h2 : i₂ = i := mem_gridRow.mp (Finset.mem_sdiff.mp (heq ▸ hanti_mem₂)).1
      exact hi₀₂ (h0.trans h2.symm)
    have hanti_ne_col : ∀ j : Fin (2 * k + 1),
        gridAntiDiag (2 * k + 1) \ freeSquares (2 * k + 1) ≠
          gridCol (2 * k + 1) j \ freeSquares (2 * k + 1) := by
      intro j heq
      have h0 : i₂ = j := mem_gridCol.mp (Finset.mem_sdiff.mp (heq ▸ hanti_mem₀)).1
      have h2 : i₀ = j := mem_gridCol.mp (Finset.mem_sdiff.mp (heq ▸ hanti_mem₂)).1
      exact hi₀₂ (h2.trans h0.symm)
    have hmain_ne_anti :
        gridMainDiag (2 * k + 1) \ freeSquares (2 * k + 1) ≠
          gridAntiDiag (2 * k + 1) \ freeSquares (2 * k + 1) := by
      intro heq
      have h0 := mem_gridAntiDiag.mp (Finset.mem_sdiff.mp (heq ▸ hmain_mem₀)).1
      dsimp [i₀] at h0
      omega
    intro L₁ hL₁ L₂ hL₂ heq
    dsimp at heq
    simp only [Finset.mem_coe, fullGridLines, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hL₁ hL₂
    rcases hL₁ with (⟨a, rfl⟩ | ⟨a, rfl⟩) | (rfl | rfl) <;>
      rcases hL₂ with (⟨b, rfl⟩ | ⟨b, rfl⟩) | (rfl | rfl)
    · have hm : (a, i₀) ∈ gridRow (2 * k + 1) a \ freeSquares (2 * k + 1) :=
        Finset.mem_sdiff.mpr ⟨mem_gridRow.mpr rfl, hnot_free_right i₀ (Or.inl rfl) a⟩
      rw [heq, Finset.mem_sdiff] at hm
      have hab : a = b := mem_gridRow.mp hm.1
      rw [hab]
    · exact False.elim (hrow_ne_col a b heq)
    · exact False.elim (hmain_ne_row a heq.symm)
    · exact False.elim (hanti_ne_row a heq.symm)
    · exact False.elim (hrow_ne_col b a heq.symm)
    · have hm : (i₀, a) ∈ gridCol (2 * k + 1) a \ freeSquares (2 * k + 1) :=
        Finset.mem_sdiff.mpr ⟨mem_gridCol.mpr rfl, hnot_free_left i₀ (Or.inl rfl) a⟩
      rw [heq, Finset.mem_sdiff] at hm
      have hab : a = b := mem_gridCol.mp hm.1
      rw [hab]
    · exact False.elim (hmain_ne_col a heq.symm)
    · exact False.elim (hanti_ne_col a heq.symm)
    · exact False.elim (hmain_ne_row b heq)
    · exact False.elim (hmain_ne_col b heq)
    · rfl
    · exact False.elim (hmain_ne_anti heq)
    · exact False.elim (hanti_ne_row b heq)
    · exact False.elim (hanti_ne_col b heq)
    · exact False.elim (hmain_ne_anti heq.symm)
    · rfl
  rw [bingoGridLines, Finset.card_image_of_injOn hinj, card_fullGridLines (by omega)]

/-- When `1 ≤ n`, the four-corner pattern `fourCornersGrid n` is nonempty. -/
theorem fourCornersGrid_nonempty {n : ℕ} (hn : 1 ≤ n) : (fourCornersGrid n).Nonempty := by
  exact ⟨(⟨0, hn⟩, ⟨0, hn⟩), by simp⟩

/-- When `2 ≤ n`, `fourCornersGrid n` contains exactly `4` distinct cells. -/
theorem card_fourCornersGrid {n : ℕ} (hn : 2 ≤ n) : #(fourCornersGrid n) = 4 := by
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  have hc : c₀ ≠ c₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [c₀, c₁] at hv
    omega
  have heq : fourCornersGrid n = ({c₀, c₁} : Finset (Fin n)) ×ˢ ({c₀, c₁} : Finset (Fin n)) := by
    ext ⟨a, b⟩
    simp only [mem_fourCornersGrid, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, c₀, c₁]
  rw [heq, Finset.card_product, Finset.card_pair hc]

/-! ### Card-level winning number sets -/

/-- Injectivity of `Finset.map e` for any embedding `e`. -/
private theorem finset_map_injective {α β : Type*} (e : α ↪ β) :
    Function.Injective (fun L : Finset α ↦ L.map e) := by
  intro L₁ L₂ h
  ext x
  simpa using congrArg (e x ∈ ·) h

/-- The family of classical Bingo winning number sets on `card` (with the center free square
removed from any line passing through the center). -/
def cardWinningLines {n m : ℕ} (card : BingoCard n m) : Finset (Finset ℕ) :=
  (bingoGridLines n).image (fun L ↦ L.map card.entryEmb)

/-- Unfolding equation for `cardWinningLines`. -/
theorem cardWinningLines_def {n m : ℕ} (card : BingoCard n m) :
    cardWinningLines card = (bingoGridLines n).image (fun L ↦ L.map card.entryEmb) := by
  rfl

/-- The family of full `n`-square winning number sets on `card` (rows, columns, and diagonals
without a center free square). -/
def cardFullWinningLines {n m : ℕ} (card : BingoCard n m) : Finset (Finset ℕ) :=
  (fullGridLines n).image (fun L ↦ L.map card.entryEmb)

/-- Unfolding equation for `cardFullWinningLines`. -/
theorem cardFullWinningLines_def {n m : ℕ} (card : BingoCard n m) :
    cardFullWinningLines card = (fullGridLines n).image (fun L ↦ L.map card.entryEmb) := by
  rfl

/-- The set of corner numbers on `card` for the Four Corners Bingo variation. -/
def cardFourCorners {n m : ℕ} (card : BingoCard n m) : Finset ℕ :=
  (fourCornersGrid n).map card.entryEmb

/-- Unfolding equation for `cardFourCorners`. -/
theorem cardFourCorners_def {n m : ℕ} (card : BingoCard n m) :
    cardFourCorners card = (fourCornersGrid n).map card.entryEmb := by
  rfl

/-- `cardWinningLines card` is nonempty for every card. -/
theorem cardWinningLines_nonempty {n m : ℕ} (card : BingoCard n m) :
    (cardWinningLines card).Nonempty := by
  exact (bingoGridLines_nonempty n).image _

/-- Every winning number set in `cardWinningLines card` is a subset of `callPool n m`. -/
theorem subset_callPool_of_mem_cardWinningLines {n m : ℕ} (card : BingoCard n m) {L : Finset ℕ}
    (hL : L ∈ cardWinningLines card) : L ⊆ callPool n m := by
  rcases Finset.mem_image.mp hL with ⟨G, _, rfl⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨p, _, rfl⟩
  exact card.entry_mem_callPool p.1 p.2

/-- When `2 ≤ n`, every winning number set in `cardWinningLines card` is nonempty. -/
theorem nonempty_of_mem_cardWinningLines {n m : ℕ} (hn : 2 ≤ n) (card : BingoCard n m)
    {L : Finset ℕ} (hL : L ∈ cardWinningLines card) : L.Nonempty := by
  rcases Finset.mem_image.mp hL with ⟨G, hG, rfl⟩
  exact (nonempty_of_mem_bingoGridLines hn hG).map

/-- For odd `n ≥ 3`, every `(n, m)`-Bingo card has `2 * n + 2` distinct winning number lines. -/
theorem card_cardWinningLines {n m : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (card : BingoCard n m) :
    #(cardWinningLines card) = 2 * n + 2 := by
  rw [cardWinningLines, Finset.card_image_of_injective _ (finset_map_injective card.entryEmb),
    card_bingoGridLines hn hn3]

/-- Widening the column range from `m₀` to `m` maps `cardWinningLines` via `widenPoolEmb`. -/
theorem cardWinningLines_widenColumnRange {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) :
    cardWinningLines (card.widenColumnRange hm₀ hm) =
      (cardWinningLines card).image (fun L ↦ L.map (widenPoolEmb hm₀ hm)) := by
  simp only [cardWinningLines, BingoCard.widenColumnRange_entryEmb, Finset.image_image]
  refine Finset.image_congr (fun G _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Finset.map_map]

/-- `cardFullWinningLines card` is nonempty for every card. -/
theorem cardFullWinningLines_nonempty {n m : ℕ} (card : BingoCard n m) :
    (cardFullWinningLines card).Nonempty := by
  exact (fullGridLines_nonempty n).image _

/-- Every full winning number set in `cardFullWinningLines card` is a subset of `callPool n m`. -/
theorem subset_callPool_of_mem_cardFullWinningLines {n m : ℕ} (card : BingoCard n m)
    {L : Finset ℕ} (hL : L ∈ cardFullWinningLines card) : L ⊆ callPool n m := by
  rcases Finset.mem_image.mp hL with ⟨G, _, rfl⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨p, _, rfl⟩
  exact card.entry_mem_callPool p.1 p.2

/-- When `1 ≤ n`, every full winning number set in `cardFullWinningLines card` is nonempty. -/
theorem nonempty_of_mem_cardFullWinningLines {n m : ℕ} (hn : 1 ≤ n) (card : BingoCard n m)
    {L : Finset ℕ} (hL : L ∈ cardFullWinningLines card) : L.Nonempty := by
  rcases Finset.mem_image.mp hL with ⟨G, hG, rfl⟩
  exact (nonempty_of_mem_fullGridLines hn hG).map

/-- When `2 ≤ n`, every `(n, m)`-Bingo card has `2 * n + 2` distinct full winning number lines. -/
theorem card_cardFullWinningLines {n m : ℕ} (hn : 2 ≤ n) (card : BingoCard n m) :
    #(cardFullWinningLines card) = 2 * n + 2 := by
  rw [cardFullWinningLines, Finset.card_image_of_injective _ (finset_map_injective card.entryEmb),
    card_fullGridLines hn]

/-- Widening the column range from `m₀` to `m` maps `cardFullWinningLines` via `widenPoolEmb`. -/
theorem cardFullWinningLines_widenColumnRange {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) :
    cardFullWinningLines (card.widenColumnRange hm₀ hm) =
      (cardFullWinningLines card).image (fun L ↦ L.map (widenPoolEmb hm₀ hm)) := by
  simp only [cardFullWinningLines, BingoCard.widenColumnRange_entryEmb, Finset.image_image]
  refine Finset.image_congr (fun G _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Finset.map_map]

/-- The corner number set `cardFourCorners card` is a subset of `callPool n m`. -/
theorem cardFourCorners_subset_callPool {n m : ℕ} (card : BingoCard n m) :
    cardFourCorners card ⊆ callPool n m := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨p, _, rfl⟩
  exact card.entry_mem_callPool p.1 p.2

/-- When `1 ≤ n`, the corner number set `cardFourCorners card` is nonempty. -/
theorem cardFourCorners_nonempty {n m : ℕ} (hn : 1 ≤ n) (card : BingoCard n m) :
    (cardFourCorners card).Nonempty := by
  exact (fourCornersGrid_nonempty hn).map

/-- When `2 ≤ n`, `cardFourCorners card` contains `4` distinct numbers. -/
theorem card_cardFourCorners {n m : ℕ} (hn : 2 ≤ n) (card : BingoCard n m) :
    #(cardFourCorners card) = 4 := by
  rw [cardFourCorners, Finset.card_map, card_fourCornersGrid hn]

/-- Widening the column range from `m₀` to `m` maps `cardFourCorners` via `widenPoolEmb`. -/
theorem cardFourCorners_widenColumnRange {n m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (card : BingoCard n m₀) :
    cardFourCorners (card.widenColumnRange hm₀ hm) =
      (cardFourCorners card).map (widenPoolEmb hm₀ hm) := by
  rw [cardFourCorners, BingoCard.widenColumnRange_entryEmb, ← Finset.map_map, cardFourCorners]

end Papers.arxiv_2511_20932

end
