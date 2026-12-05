module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Capacity Statistic Distribution on Compositions of 1's and 2's: Definitions and Structural API

Foundational combinatorial and algebraic definitions for Mark Shattuck, *Further Results for the
Capacity Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), formalized
under standard Lean axioms. Each `π : Composition n` has geometric `bargraph π`, water cells
`waterCells π` (`IsWaterCell`), and capacity `cap π`, which on `binCompositions n` counts `1`s
flanked on both sides by `2`s.

## Main declarations

* `compositions`, `mkComposition`, `bargraph`, `IsWaterCell`, `waterCells`, `cap`, `listCap`:
  compositions $\mathcal{C}_n$, geometric bargraphs, water cells, and `{1, 2}`-block capacity laws.
* `fibSeq`, `fibSeqZ`, `five_mul_sum_fibSeq_conv`: shifted Fibonacci sequences and convolution.
* `binCompositions`, `binCompositionsCap`, `w`, `binCompositionsEven`, `binCompositionsOdd`:
  $\mathcal{B}_n$, $\mathcal{B}_{n,k}$, $w(n, k)$, and parity subsets.
* `capDistPoly`, `capBivGenSeries`, `partialDerivY`, `tau`, `sigma`, `listSigma`,
  `binCompositionsCapOnes`, `jointDist`, `jointGenSeries`: generating polynomials and series.
* `fibPoly`, `fibPolyZ`, `ColoredBinComposition`: Fibonacci polynomials and `p`-colored
  $\mathcal{B}_n$.

## Source correspondence

* Section 1 (`main.tex`, lines 57–132): `compositions`, `bargraph`, `IsWaterCell`, `waterCells`,
  `cap`, `fig1Composition`, `binCompositions`, `fibSeq`, `binCompositionsCap`, `w`,
  `binCompositionsCap_five_one`, `fig2Comp9a_mem_binCompositionsCap`,
  `fig2Comp9b_mem_binCompositionsCap`, `capDistPoly`, `capDistPoly_six`.
* Section 2.2–2.4 (`main.tex`, lines 186–260, 310–355): `capBivGenSeries`, `partialDerivY`,
  `fibSeqZ`, `lucas_eq_fibSeq_add`, `lucas_intCast_eq_fibSeqZ_add`, `five_mul_sum_fibSeq_conv`,
  `binCompositionsEven`, `binCompositionsOdd`, `capDistPoly_one`, `capDistPoly_two`,
  `capDistPoly_three`.
* Section 3 (`main.tex`, lines 380–485): `tau`, `sigma`, `listSigma`, `binCompositionsCapOnes`,
  `jointDist`, `jointGenSeries`, `fibPoly`, `fibPolyZ`, `ColoredBinComposition`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09931

/-! ### Compositions $\mathcal{C}_n$ and list constructors -/
/-- The finite set $\mathcal{C}_n$ of all integer compositions of `n`. -/
def compositions (n : ℕ) : Finset (Composition n) := Finset.univ
/-- Unfolding equation for `compositions`. -/
theorem compositions_def (n : ℕ) : compositions n = Finset.univ := rfl
/-- Every `π : Composition n` belongs to `compositions n`. -/
@[simp, grind =] theorem mem_compositions {n : ℕ} (π : Composition n) :
    π ∈ compositions n ↔ True := by simp [compositions]
/-- There is a unique composition of `0` (the empty composition). -/
theorem card_compositions_zero : (compositions 0).card = 1 := by
  simp [compositions, composition_card]
/-- For `1 ≤ n`, the number of compositions of `n` is `2 ^ (n - 1)`. -/
theorem card_compositions_pos {n : ℕ} (hn : 1 ≤ n) : (compositions n).card = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [compositions, composition_card]
/-- Construct a `Composition n` from a list of positive integers `l` summing to `n`. -/
def mkComposition {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n) :
    Composition n := ⟨l, fun hb ↦ hpos _ hb, hsum⟩
/-- Unfolding equation for `mkComposition`. -/
theorem mkComposition_def {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n) :
    mkComposition l hpos hsum = ⟨l, fun hb ↦ hpos _ hb, hsum⟩ := rfl
/-- The block list of `mkComposition l hpos hsum` is `l`. -/
@[simp, grind =] theorem blocks_mkComposition {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b)
    (hsum : l.sum = n) : (mkComposition l hpos hsum).blocks = l := rfl
/-- The number of parts of `mkComposition l hpos hsum` is `l.length`. -/
@[simp, grind =] theorem length_mkComposition {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b)
    (hsum : l.sum = n) : (mkComposition l hpos hsum).length = l.length := rfl

/-! ### Geometric bargraphs, water cells, and capacity -/
/-- The geometric bargraph of `π`, consisting of unit cells `(i, h)` with `i < π.length` and
`h < π.blocks[i]`. -/
def bargraph {n : ℕ} (π : Composition n) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin π.length)).biUnion fun i ↦ {(i : ℕ)} ×ˢ Finset.range (π.blocksFun i)
/-- Unfolding equation for `bargraph`. -/
theorem bargraph_def {n : ℕ} (π : Composition n) :
    bargraph π = (Finset.univ : Finset (Fin π.length)).biUnion
      fun i ↦ {(i : ℕ)} ×ˢ Finset.range (π.blocksFun i) := rfl
/-- Membership characterization for `bargraph π`. -/
@[simp, grind =] theorem mem_bargraph_iff {n : ℕ} (π : Composition n) (cell : ℕ × ℕ) :
    cell ∈ bargraph π ↔ ∃ hi : cell.1 < π.length, cell.2 < π.blocks[cell.1] := by
  rcases cell with ⟨c1, c2⟩
  simp only [bargraph, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]
  exact ⟨fun ⟨i, hi, hh⟩ ↦ by subst hi; exact ⟨i.2, hh⟩, fun ⟨hi, hh⟩ ↦ ⟨⟨c1, hi⟩, rfl, hh⟩⟩
/-- The bargraph of any composition of `n` consists of `n` unit cells. -/
@[simp] theorem card_bargraph {n : ℕ} (π : Composition n) : (bargraph π).card = n := by
  rw [bargraph, Finset.card_biUnion]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_range]
    exact π.sum_blocksFun
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun cell hi hj ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at hi hj
      exact hij (Fin.ext (hi.1.symm.trans hj.1))
/-- Predicate asserting that `cell = (i, h)` is a water cell of `π`: `π.blocks[i] ≤ h`, and
strictly taller columns exist both to the left and to the right of column `i`. -/
def IsWaterCell {n : ℕ} (π : Composition n) (cell : ℕ × ℕ) : Prop :=
  (∃ hi : cell.1 < π.length, π.blocks[cell.1] ≤ cell.2) ∧
    (∃ (j : ℕ) (hj : j < π.length), j < cell.1 ∧ cell.2 < π.blocks[j]) ∧
    (∃ (k : ℕ) (hk : k < π.length), cell.1 < k ∧ cell.2 < π.blocks[k])
/-- Propositional equality unfolding `IsWaterCell`. -/
theorem isWaterCell_def {n : ℕ} (π : Composition n) (cell : ℕ × ℕ) :
    IsWaterCell π cell = ((∃ hi : cell.1 < π.length, π.blocks[cell.1] ≤ cell.2) ∧
      (∃ (j : ℕ) (hj : j < π.length), j < cell.1 ∧ cell.2 < π.blocks[j]) ∧
      (∃ (k : ℕ) (hk : k < π.length), cell.1 < k ∧ cell.2 < π.blocks[k])) := rfl
/-- Logical equivalence unfolding `IsWaterCell`. -/
@[simp, grind =] theorem isWaterCell_iff {n : ℕ} (π : Composition n) (cell : ℕ × ℕ) :
    IsWaterCell π cell ↔ (∃ hi : cell.1 < π.length, π.blocks[cell.1] ≤ cell.2) ∧
      (∃ (j : ℕ) (hj : j < π.length), j < cell.1 ∧ cell.2 < π.blocks[j]) ∧
      (∃ (k : ℕ) (hk : k < π.length), cell.1 < k ∧ cell.2 < π.blocks[k]) := Iff.rfl
/-- Computable decidability of `IsWaterCell π`. -/
instance instDecidablePredIsWaterCell {n : ℕ} (π : Composition n) :
    DecidablePred (IsWaterCell π) := fun cell ↦ decidable_of_iff _ (isWaterCell_iff π cell).symm
/-- The finite set of all water cells of `π`. -/
def waterCells {n : ℕ} (π : Composition n) : Finset (ℕ × ℕ) :=
  (Finset.range π.length ×ˢ Finset.range n).filter (IsWaterCell π)
/-- Unfolding equation for `waterCells`. -/
theorem waterCells_def {n : ℕ} (π : Composition n) :
    waterCells π = (Finset.range π.length ×ˢ Finset.range n).filter (IsWaterCell π) := rfl
/-- A cell belongs to `waterCells π` if and only if `IsWaterCell π cell` holds. -/
@[simp, grind =] theorem mem_waterCells_iff {n : ℕ} (π : Composition n) (cell : ℕ × ℕ) :
    cell ∈ waterCells π ↔ IsWaterCell π cell := by
  rw [waterCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.choose, ?_⟩, h⟩⟩
  obtain ⟨_, ⟨j, hj, _, hlt⟩, _⟩ := h
  exact lt_of_lt_of_le hlt (π.blocks_le (List.getElem_mem hj))
/-- The bargraph cells and water cells of any composition `π` are disjoint. -/
theorem disjoint_bargraph_waterCells {n : ℕ} (π : Composition n) :
    Disjoint (bargraph π) (waterCells π) := by
  rw [Finset.disjoint_left]; intro cell hbar hwat
  rw [mem_bargraph_iff] at hbar; rw [mem_waterCells_iff, isWaterCell_iff] at hwat
  obtain ⟨_, hlt⟩ := hbar; obtain ⟨⟨_, hle⟩, _, _⟩ := hwat; omega
/-- The water capacity $\mathrm{cap}(\pi)$ of `π`, defined as `(waterCells π).card`. -/
def cap {n : ℕ} (π : Composition n) : ℕ := (waterCells π).card
/-- Unfolding equation for `cap`. -/
theorem cap_def {n : ℕ} (π : Composition n) : cap π = (waterCells π).card := rfl

/-! ### List-level capacity and `{1, 2}`-block structural lemmas -/
/-- Geometric water-cell count (capacity) of an arbitrary list of column heights `l`. -/
def listCap (l : List ℕ) : ℕ :=
  ((Finset.range l.length ×ˢ Finset.range l.sum).filter fun cell ↦
    (∃ hi : cell.1 < l.length, l[cell.1] ≤ cell.2) ∧
      (∃ (j : ℕ) (hj : j < l.length), j < cell.1 ∧ cell.2 < l[j]) ∧
      (∃ (k : ℕ) (hk : k < l.length), cell.1 < k ∧ cell.2 < l[k])).card
/-- Unfolding equation for `listCap`. -/
theorem listCap_def (l : List ℕ) :
    listCap l = ((Finset.range l.length ×ˢ Finset.range l.sum).filter fun cell ↦
      (∃ hi : cell.1 < l.length, l[cell.1] ≤ cell.2) ∧
        (∃ (j : ℕ) (hj : j < l.length), j < cell.1 ∧ cell.2 < l[j]) ∧
        (∃ (k : ℕ) (hk : k < l.length), cell.1 < k ∧ cell.2 < l[k])).card := rfl
/-- The capacity of any composition `π` coincides with `listCap π.blocks`. -/
theorem cap_eq_listCap {n : ℕ} (π : Composition n) : cap π = listCap π.blocks := by
  rw [cap_def, listCap_def]; congr 1; ext cell
  rw [mem_waterCells_iff, isWaterCell_iff, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, π.blocks_sum]
  refine ⟨fun h ↦ ⟨⟨h.1.choose, ?_⟩, h⟩, fun h ↦ h.2⟩
  obtain ⟨_, ⟨j, hj, _, hlt⟩, _⟩ := h
  exact lt_of_lt_of_le hlt (π.blocks_le (List.getElem_mem hj))
/-- The empty list has capacity `0`. -/
@[simp, grind =] theorem listCap_nil : listCap [] = 0 := rfl
private lemma lt_foldr_max_iff (s : List ℕ) (h : ℕ) : h < s.foldr max 0 ↔ ∃ x ∈ s, h < x := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, lt_max_iff, ih, List.mem_cons, exists_eq_or_imp]
private lemma listCap_eq_sum_columns (l : List ℕ) : listCap l = ∑ i ∈ Finset.range l.length,
      (min ((l.take i).foldr max 0) ((l.drop (i + 1)).foldr max 0) - l.getD i 0) := by
  rw [listCap_def]
  have hfib : ((Finset.range l.length ×ˢ Finset.range l.sum).filter fun cell ↦
      (∃ hi : cell.1 < l.length, l[cell.1] ≤ cell.2) ∧
        (∃ (j : ℕ) (hj : j < l.length), j < cell.1 ∧ cell.2 < l[j]) ∧
        (∃ (k : ℕ) (hk : k < l.length), cell.1 < k ∧ cell.2 < l[k])) =
      (Finset.range l.length).biUnion fun i ↦ {i} ×ˢ Finset.Ico (l.getD i 0)
        (min ((l.take i).foldr max 0) ((l.drop (i + 1)).foldr max 0)) := by
    ext ⟨i, h⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_singleton, Finset.mem_Ico, lt_min_iff, lt_foldr_max_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi, _⟩, ⟨_, hle⟩, ⟨j, hj, hji, hlj⟩, ⟨k, hk, hik, hlk⟩⟩
      obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
      exact ⟨i, hi, rfl, by simpa [List.getD_eq_getElem?_getD, hi] using hle,
        ⟨l[j], List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩, hlj⟩,
        ⟨l[i + 1 + d], List.mem_drop_iff_getElem.mpr ⟨d, by omega, rfl⟩, hlk⟩⟩
    · rintro ⟨_, hi, rfl, hle, ⟨x, hx, hlt1⟩, ⟨y, hy, hlt2⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      obtain ⟨d, hd, rfl⟩ := List.mem_drop_iff_getElem.mp hy
      have hj_lt : j < l.length := by omega
      have hk_lt : i + 1 + d < l.length := by omega
      have hsum : h < l.sum := lt_of_lt_of_le hlt1 (List.le_sum_of_mem (List.getElem_mem hj_lt))
      exact ⟨⟨hi, hsum⟩, ⟨hi, by simpa [List.getD_eq_getElem?_getD, hi] using hle⟩,
        ⟨j, hj_lt, by omega, hlt1⟩, ⟨i + 1 + d, hk_lt, by omega, hlt2⟩⟩
  rw [hfib, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.card_Ico]
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun cell hi hj ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at hi hj
      exact hij (hi.1.symm.trans hj.1)
private lemma listCap_reverse_le (l : List ℕ) : listCap l.reverse ≤ listCap l := by
  rw [listCap_def, listCap_def]
  refine Finset.card_le_card_of_injOn (fun c ↦ (l.length - 1 - c.1, c.2)) ?_ ?_
  · intro ⟨i, h⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      List.length_reverse, List.sum_reverse, List.getElem_reverse] at hc ⊢
    obtain ⟨⟨hi, hh⟩, ⟨_, hle⟩, ⟨j, hj, hji, hlj⟩, ⟨k, hk, hik, hlk⟩⟩ := hc
    exact ⟨⟨by omega, hh⟩, ⟨by omega, by convert hle using 2⟩,
      ⟨l.length - 1 - k, by omega, by omega, by convert hlk using 2⟩,
      ⟨l.length - 1 - j, by omega, by omega, by convert hlj using 2⟩⟩
  · intro ⟨i₁, h₁⟩ hc₁ ⟨i₂, h₂⟩ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      List.length_reverse] at hc₁ hc₂
    have := hc₁.1.1; have := hc₂.1.1; simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) heq.2
/-- Reversing a list of column heights preserves `listCap`. -/
theorem listCap_reverse (l : List ℕ) : listCap l.reverse = listCap l :=
  le_antisymm (listCap_reverse_le l) (by simpa using listCap_reverse_le l.reverse)
/-- On a `{1, 2}`-list `l`, `listCap l` counts indices `i` with `l[i] = 1` flanked by `2`s. -/
theorem listCap_eq_count_trapped_ones {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    listCap l = ((Finset.range l.length).filter fun i ↦
      l.getD i 0 = 1 ∧ (∃ j < i, l.getD j 0 = 2) ∧
        (∃ k < l.length, i < k ∧ l.getD k 0 = 2)).card := by
  rw [listCap_eq_sum_columns, Finset.card_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hget : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hli : l[i] = 1 ∨ l[i] = 2 := hl l[i] (List.getElem_mem hi)
  have hmax : ∀ {s : List ℕ}, (∀ b ∈ s, b = 1 ∨ b = 2) →
      s.foldr max 0 ≤ 2 ∧ (1 < s.foldr max 0 ↔ 2 ∈ s) := fun hs ↦
    ⟨by by_contra! h; obtain ⟨x, hx, _⟩ := (lt_foldr_max_iff _ _).mp h
        rcases hs x hx with rfl | rfl <;> omega,
     by rw [lt_foldr_max_iff]
        exact ⟨fun ⟨x, hx, _⟩ ↦ by rcases hs x hx with rfl | rfl <;> omega,
          fun h2 ↦ ⟨2, h2, by omega⟩⟩⟩
  obtain ⟨hL_le, hL_mem⟩ := hmax (s := l.take i) fun b hb ↦ hl b (List.mem_of_mem_take hb)
  obtain ⟨hR_le, hR_mem⟩ := hmax (s := l.drop (i + 1)) fun b hb ↦ hl b (List.mem_of_mem_drop hb)
  have hL_two : 1 < (l.take i).foldr max 0 ↔ ∃ j < i, l.getD j 0 = 2 := by
    rw [hL_mem, List.mem_take_iff_getElem]
    exact ⟨fun ⟨j, hj, hj2⟩ ↦ ⟨j, by omega, by simp [List.getD_eq_getElem?_getD,
        (show j < l.length by omega), hj2]⟩,
      fun ⟨j, hji, hj2⟩ ↦ ⟨j, by omega, by simpa [List.getD_eq_getElem?_getD,
        (show j < l.length by omega)] using hj2⟩⟩
  have hR_two : 1 < (l.drop (i + 1)).foldr max 0 ↔ ∃ k < l.length, i < k ∧ l.getD k 0 = 2 := by
    rw [hR_mem, List.mem_drop_iff_getElem]
    refine ⟨fun ⟨d, hd, hd2⟩ ↦ ⟨i + 1 + d, by omega, by omega,
      by simp [List.getD_eq_getElem?_getD, show i + 1 + d < l.length by omega, hd2]⟩,
      fun ⟨k, hk_lt, hik, hk2⟩ ↦ ?_⟩
    have hk_eq : l[k] = 2 := by simpa [List.getD_eq_getElem?_getD, hk_lt] using hk2
    obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
    exact ⟨d, by omega, hk_eq⟩
  split_ifs with hcond
  · have := hL_two.mpr hcond.2.1; have := hR_two.mpr hcond.2.2; omega
  · rw [hget] at hcond ⊢; rcases hli with h1 | h2
    · rw [h1] at hcond ⊢; push Not at hcond
      by_cases hL : ∃ j < i, l.getD j 0 = 2
      · have hR := hcond rfl hL
        have : ¬ 1 < (l.drop (i + 1)).foldr max 0 := fun h ↦
          let ⟨k, hk1, hk2, hk3⟩ := hR_two.mp h; hR k hk1 hk2 hk3
        omega
      · have : ¬ 1 < (l.take i).foldr max 0 := mt hL_two.mp hL; omega
    · omega
/-- Prepending `1` to a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem listCap_cons_one {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    listCap (1 :: l) = listCap l := by
  rw [listCap_eq_sum_columns, listCap_eq_sum_columns, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_zero, List.foldr_nil, zero_min, List.getD_cons_zero, Nat.zero_sub,
    add_zero, List.take_succ_cons, List.foldr_cons, List.drop_succ_cons, List.getD_cons_succ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpos : 1 ≤ l.getD i 0 := by
    rcases hl l[i] (List.getElem_mem hi) with h | h <;>
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, h]
  omega
/-- Appending `1` to a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem listCap_append_one {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    listCap (l ++ [1]) = listCap l := by
  have hrev : ∀ b ∈ l.reverse, b = 1 ∨ b = 2 := fun b hb ↦ hl b (List.mem_reverse.mp hb)
  rw [← listCap_reverse (l ++ [1]), List.reverse_append, List.reverse_singleton,
    List.singleton_append, listCap_cons_one hrev, listCap_reverse]
/-- Prepending `m` copies of `1` to a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem listCap_replicate_one_append {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (m : ℕ) :
    listCap (List.replicate m 1 ++ l) = listCap l := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ b ∈ List.replicate m 1 ++ l, b = 1 ∨ b = 2 := fun b hb ↦
      (List.mem_append.mp hb).elim (fun h ↦ Or.inl (List.eq_of_mem_replicate h)) (hl b)
    rw [List.replicate_succ, List.cons_append, listCap_cons_one hm, ih]
/-- Appending `m` copies of `1` to a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem listCap_append_replicate_one {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (m : ℕ) :
    listCap (l ++ List.replicate m 1) = listCap l := by
  have hrev : ∀ b ∈ l.reverse, b = 1 ∨ b = 2 := fun b hb ↦ hl b (List.mem_reverse.mp hb)
  rw [← listCap_reverse (l ++ List.replicate m 1), List.reverse_append, List.reverse_replicate,
    listCap_replicate_one_append hrev, listCap_reverse]
/-- A `{1, 2}`-list containing at most one `2` has zero water capacity. -/
theorem listCap_eq_zero_of_count_two_le_one {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hc : l.count 2 ≤ 1) : listCap l = 0 := by
  rw [listCap_eq_count_trapped_ones hl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi ⟨_, ⟨j, hji, hj2⟩, ⟨k, hk_len, hik, hk2⟩⟩; rw [Finset.mem_range] at hi
  have hj_lt : j < l.length := by omega
  have hj_eq : l[j] = 2 := by simpa [List.getD_eq_getElem?_getD, hj_lt] using hj2
  have hj_mem : 2 ∈ l.take (i + 1) := List.mem_take_iff_getElem.mpr ⟨j, by omega, hj_eq⟩
  have hk_eq : l[k] = 2 := by simpa [List.getD_eq_getElem?_getD, hk_len] using hk2
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
  have hk_mem : 2 ∈ l.drop (i + 1) := List.mem_drop_iff_getElem.mpr ⟨d, by omega, hk_eq⟩
  have := List.count_pos_iff.mpr hj_mem; have := List.count_pos_iff.mpr hk_mem
  have : l.count 2 = (l.take (i + 1)).count 2 + (l.drop (i + 1)).count 2 := by
    conv_lhs => rw [← List.take_append_drop (i + 1) l, List.count_append]
  omega
private lemma getD_append_left {l r : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l ++ r).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
/-- For any `{1, 2}`-list `l'`, `listCap (l' ++ [2])` counts `1`s in `l'` preceded by a `2`. -/
theorem listCap_append_two_eq {l' : List ℕ} (hl' : ∀ b ∈ l', b = 1 ∨ b = 2) :
    listCap (l' ++ [2]) = ((Finset.range l'.length).filter
      fun i ↦ l'.getD i 0 = 1 ∧ ∃ j < i, l'.getD j 0 = 2).card := by
  have hl2 : ∀ b ∈ l' ++ [2], b = 1 ∨ b = 2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hl' b) (fun h ↦ Or.inr (List.mem_singleton.mp h))
  rw [listCap_eq_count_trapped_ones hl2]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hi, hval, ⟨j, hji, hj2⟩, _⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · simp [List.getD_eq_getElem?_getD] at hval
    · rw [getD_append_left hlt] at hval; rw [getD_append_left (lt_trans hji hlt)] at hj2
      exact ⟨hlt, hval, ⟨j, hji, hj2⟩⟩
  · rintro ⟨hlt, hval, ⟨j, hji, hj2⟩⟩
    exact ⟨by omega, (getD_append_left hlt).trans hval,
      ⟨j, hji, (getD_append_left (lt_trans hji hlt)).trans hj2⟩,
      ⟨l'.length, by omega, hlt, by simp [List.getD_eq_getElem?_getD]⟩⟩
private lemma card_filter_getD_eq (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v).card = l.count v := by
  rw [Finset.card_filter]; induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]; by_cases h : a = v <;> simp [h]
private lemma filter_trapped_left_append_singleton (l' : List ℕ) (b : ℕ) :
    ((Finset.range (l' ++ [b]).length).filter fun i ↦
        (l' ++ [b]).getD i 0 = 1 ∧ ∃ j < i, (l' ++ [b]).getD j 0 = 2) =
      (if b = 1 ∧ 2 ∈ l' then {l'.length} else ∅) ∪
        ((Finset.range l'.length).filter fun i ↦
          l'.getD i 0 = 1 ∧ ∃ j < i, l'.getD j 0 = 2) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range, List.length_append,
    List.length_singleton, Finset.mem_union]
  rcases lt_trichotomy i l'.length with hlt | rfl | hgt
  · have hnot : i ∉ (if b = 1 ∧ 2 ∈ l' then ({l'.length} : Finset ℕ) else ∅) := by
      split_ifs <;> simp [hlt.ne]
    simp only [hnot, false_or, hlt, Nat.lt_succ_of_lt hlt, true_and, getD_append_left hlt]
    exact and_congr_right fun _ ↦ ⟨fun ⟨j, hji, hj2⟩ ↦ ⟨j, hji,
      (getD_append_left (lt_trans hji hlt)).symm.trans hj2⟩, fun ⟨j, hji, hj2⟩ ↦
        ⟨j, hji, (getD_append_left (lt_trans hji hlt)).trans hj2⟩⟩
  · simp only [lt_irrefl, false_and, or_false, lt_add_iff_pos_right, zero_lt_one, true_and]
    rw [show (l' ++ [b]).getD l'.length 0 = b by simp [List.getD_eq_getElem?_getD]]
    have hex : (∃ j < l'.length, (l' ++ [b]).getD j 0 = 2) ↔ 2 ∈ l' := by
      rw [List.mem_iff_getElem]
      exact ⟨fun ⟨j, hj, hj2⟩ ↦ ⟨j, hj, by
          rw [getD_append_left hj] at hj2
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hj2⟩,
        fun ⟨j, hj, hj2⟩ ↦ ⟨j, hj, by
          rw [getD_append_left hj]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hj2]⟩⟩
    rw [hex]; split_ifs with h <;> simp [h]
  · have hnot : i ∉ (if b = 1 ∧ 2 ∈ l' then ({l'.length} : Finset ℕ) else ∅) := by
      split_ifs <;> simp [hgt.ne']
    simp only [hnot, false_or]; exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun ⟨h1, _⟩ ↦ by omega⟩
/-- Duplicating a terminal `2` on a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem listCap_append_two_two {l' : List ℕ} (hl' : ∀ b ∈ l', b = 1 ∨ b = 2) :
    listCap (l' ++ [2, 2]) = listCap (l' ++ [2]) := by
  have hl2 : ∀ b ∈ l' ++ [2], b = 1 ∨ b = 2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hl' b) (fun h ↦ Or.inr (List.mem_singleton.mp h))
  rw [show l' ++ [2, 2] = (l' ++ [2]) ++ [2] by simp, listCap_append_two_eq hl2,
    listCap_append_two_eq hl', filter_trapped_left_append_singleton]; simp
/-- Inserting `1` before the terminal `2` of `l' ++ [2]` when `2 ∈ l'` adds `1` to `listCap`. -/
theorem listCap_append_one_two {l' : List ℕ} (hl' : ∀ b ∈ l', b = 1 ∨ b = 2) (h2 : 2 ∈ l') :
    listCap (l' ++ [1, 2]) = listCap (l' ++ [2]) + 1 := by
  have hl1 : ∀ b ∈ l' ++ [1], b = 1 ∨ b = 2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hl' b) (fun h ↦ Or.inl (List.mem_singleton.mp h))
  rw [show l' ++ [1, 2] = (l' ++ [1]) ++ [2] by simp, listCap_append_two_eq hl1,
    listCap_append_two_eq hl', filter_trapped_left_append_singleton]
  simp [h2, Finset.singleton_union, Finset.card_insert_of_notMem]
/-- Inserting `m` copies of `1` before the terminal `2` of `l' ++ [2]` when `2 ∈ l'` increases
`listCap` by `m`. -/
theorem listCap_append_replicate_one_two {l' : List ℕ} (hl' : ∀ b ∈ l', b = 1 ∨ b = 2)
    (h2 : 2 ∈ l') (m : ℕ) :
    listCap (l' ++ List.replicate m 1 ++ [2]) = listCap (l' ++ [2]) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlm : ∀ b ∈ l' ++ List.replicate m 1, b = 1 ∨ b = 2 := fun b hb ↦
      (List.mem_append.mp hb).elim (hl' b) (fun h ↦ Or.inl (List.eq_of_mem_replicate h))
    rw [List.replicate_succ', ← List.append_assoc l' (List.replicate m 1) [1],
      List.append_assoc (l' ++ List.replicate m 1) [1] [2],
      show ([1] : List ℕ) ++ [2] = [1, 2] from rfl,
      listCap_append_one_two hlm (List.mem_append_left _ h2), ih, add_assoc]
/-- A `{1, 2}`-list `[2] ++ α ++ [2]` bounded on both ends by `2` has capacity `α.count 1`. -/
theorem listCap_two_append_two {α : List ℕ} (hα : ∀ b ∈ α, b = 1 ∨ b = 2) :
    listCap ([2] ++ α ++ [2]) = α.count 1 := by
  induction α using List.reverseRecOn with
  | nil => decide
  | append_singleton β b ih =>
    have hβ : ∀ x ∈ β, x = 1 ∨ x = 2 := fun x hx ↦ hα x (List.mem_append_left _ hx)
    have h2β : ∀ x ∈ [2] ++ β, x = 1 ∨ x = 2 := fun x hx ↦
      (List.mem_append.mp hx).elim (fun h ↦ Or.inr (List.mem_singleton.mp h)) (hβ x)
    rcases hα b (List.mem_append_right _ (List.mem_singleton_self b)) with rfl | rfl
    · rw [← List.append_assoc [2] β [1], List.append_assoc ([2] ++ β) [1] [2],
        show ([1] : List ℕ) ++ [2] = [1, 2] from rfl,
        listCap_append_one_two h2β (List.mem_append_left _ (List.mem_singleton_self 2)),
        ih hβ, List.count_append, List.count_singleton_self]
    · rw [← List.append_assoc [2] β [2], List.append_assoc ([2] ++ β) [2] [2],
        show ([2] : List ℕ) ++ [2] = [2, 2] from rfl,
        listCap_append_two_two h2β, ih hβ, List.count_append]; simp
/-- Surrounding `[2] ++ α ++ [2]` by outer runs of `1`s preserves capacity `α.count 1`. -/
theorem listCap_two_mid_two {α : List ℕ} (hα : ∀ b ∈ α, b = 1 ∨ b = 2) (x y : ℕ) :
    listCap (List.replicate x 1 ++ [2] ++ α ++ [2] ++ List.replicate y 1) = α.count 1 := by
  have hmid : ∀ b ∈ [2] ++ α ++ [2], b = 1 ∨ b = 2 := by
    intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (rfl | hb') | rfl
    · exact Or.inr rfl
    · exact hα b hb'
    · exact Or.inr rfl
  have hmid_y : ∀ b ∈ ([2] ++ α ++ [2]) ++ List.replicate y 1, b = 1 ∨ b = 2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hmid b) (fun h ↦ Or.inl (List.eq_of_mem_replicate h))
  rw [show List.replicate x 1 ++ [2] ++ α ++ [2] ++ List.replicate y 1 =
      List.replicate x 1 ++ (([2] ++ α ++ [2]) ++ List.replicate y 1) by simp [List.append_assoc],
    listCap_replicate_one_append hmid_y, listCap_append_replicate_one hmid,
    listCap_two_append_two hα]

/-! ### Shifted Fibonacci and Lucas sequences -/
/-- Shifted Fibonacci sequence $f_n = F_{n+1}$ ($f_0 = f_1 = 1$, $f_{n+2} = f_{n+1} + f_n$). -/
def fibSeq (n : ℕ) : ℕ := Nat.fib (n + 1)
/-- Unfolding equation for `fibSeq`. -/
theorem fibSeq_def (n : ℕ) : fibSeq n = Nat.fib (n + 1) := rfl
/-- Initial value $f_0 = 1$. -/
@[simp, grind =] theorem fibSeq_zero : fibSeq 0 = 1 := rfl
/-- Initial value $f_1 = 1$. -/
@[simp, grind =] theorem fibSeq_one : fibSeq 1 = 1 := rfl
/-- Small value $f_2 = 2$. -/
theorem fibSeq_two : fibSeq 2 = 2 := rfl
/-- Small value $f_3 = 3$. -/
theorem fibSeq_three : fibSeq 3 = 3 := rfl
/-- Small value $f_4 = 5$. -/
theorem fibSeq_four : fibSeq 4 = 5 := rfl
/-- Every term `fibSeq n` is strictly positive. -/
theorem fibSeq_pos (n : ℕ) : 0 < fibSeq n := Nat.fib_pos.mpr (Nat.succ_pos n)
/-- Two-step recurrence $f_{n+2} = f_{n+1} + f_n$. -/
theorem fibSeq_add_two (n : ℕ) : fibSeq (n + 2) = fibSeq (n + 1) + fibSeq n := by
  rw [fibSeq_def, show n + 2 + 1 = (n + 1) + 2 from rfl, Nat.fib_add_two, add_comm]; rfl
/-- Prefix sum identity $\sum_{i=0}^n f_i = f_{n+2} - 1$. -/
theorem sum_fibSeq_range (n : ℕ) : ∑ i ∈ Finset.range (n + 1), fibSeq i = fibSeq (n + 2) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : 1 ≤ fibSeq (n + 2) := fibSeq_pos (n + 2)
    have : fibSeq (n + 1 + 2) = fibSeq (n + 2) + fibSeq (n + 1) := fibSeq_add_two (n + 1)
    rw [Finset.sum_range_succ, ih]; omega
/-- Two-sided integer extension $f_n = F_{n+1}$ for $n \in \mathbb{Z}$. -/
def fibSeqZ (n : ℤ) : ℤ := Int.fib (n + 1)
/-- Unfolding equation for `fibSeqZ`. -/
theorem fibSeqZ_def (n : ℤ) : fibSeqZ n = Int.fib (n + 1) := rfl
/-- Agreement of `fibSeqZ` with `fibSeq` on nonnegative integer casts. -/
@[simp, grind =] theorem fibSeqZ_natCast (n : ℕ) : fibSeqZ n = fibSeq n := by
  rw [fibSeqZ_def, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast,
    fibSeq_def]
/-- Initial value $f_0 = 1$ in `ℤ`. -/
@[simp, grind =] theorem fibSeqZ_zero : fibSeqZ 0 = 1 := rfl
/-- Initial value $f_1 = 1$ in `ℤ`. -/
@[simp, grind =] theorem fibSeqZ_one : fibSeqZ 1 = 1 := rfl
/-- Value $f_{-1} = 0$ in `ℤ`. -/
@[simp, grind =] theorem fibSeqZ_neg_one : fibSeqZ (-1) = 0 := rfl
/-- Negative-index reflection law $f_{-m} = (-1)^m f_{m-2}$ for `2 ≤ m`. -/
theorem fibSeqZ_neg_natCast {m : ℕ} (hm : 2 ≤ m) :
    fibSeqZ (-(m : ℤ)) = (-1) ^ m * fibSeq (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [fibSeqZ_def, show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega,
    Int.fib_neg_natCast, show k + 2 - 2 = k by omega, fibSeq_def]
/-- Two-step recurrence $f_{n+2} = f_{n+1} + f_n$ for all `n : ℤ`. -/
theorem fibSeqZ_add_two (n : ℤ) : fibSeqZ (n + 2) = fibSeqZ (n + 1) + fibSeqZ n := by
  rw [fibSeqZ_def, show n + 2 + 1 = (n + 1) + 2 by omega, Int.fib_add_two, add_comm]; rfl
/-- Companion Lucas identity $L_m = f_m + f_{m-2}$ in `ℕ` for `2 ≤ m`. -/
theorem lucas_eq_fibSeq_add {m : ℕ} (hm : 2 ≤ m) : Nat.lucas m = fibSeq m + fibSeq (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.lucas_succ_eq_fib_add_fib_add_two,
    show k + 1 + 1 - 2 = k by omega, fibSeq_def, fibSeq_def, add_comm]
/-- Companion Lucas identity $L_m = f_m + f_{m-2}$ in `ℤ` for `1 ≤ m`. -/
theorem lucas_intCast_eq_fibSeqZ_add {m : ℕ} (hm : 1 ≤ m) :
    (Nat.lucas m : ℤ) = fibSeqZ m + fibSeqZ ((m : ℤ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; cases k with
  | zero => change (Nat.lucas 1 : ℤ) = fibSeqZ 1 + fibSeqZ (-1); simp
  | succ k' =>
    rw [lucas_eq_fibSeq_add (by omega), Nat.cast_add, ← fibSeqZ_natCast,
      show ((k' + 1 + 1 : ℕ) : ℤ) - 2 = (k' : ℤ) by omega,
      show k' + 1 + 1 - 2 = k' by omega, ← fibSeqZ_natCast]
/-- Self-convolution identity $5 \sum_{i=0}^{n-1} f_i f_{n-1-i} = (n + 1) L_{n+1} - f_n$. -/
theorem five_mul_sum_fibSeq_conv (n : ℕ) :
    5 * (∑ i ∈ Finset.range n, (fibSeq i : ℤ) * fibSeq (n - 1 - i)) =
      ((n : ℤ) + 1) * Nat.lucas (n + 1) - fibSeq n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    have hconv : (∑ i ∈ Finset.range (n + 2), (fibSeq i : ℤ) * fibSeq (n + 2 - 1 - i)) =
        (∑ i ∈ Finset.range (n + 1), (fibSeq i : ℤ) * fibSeq (n - i)) +
          (∑ i ∈ Finset.range n, (fibSeq i : ℤ) * fibSeq (n - 1 - i)) + fibSeq (n + 1) := by
      change (∑ i ∈ Finset.range (n + 2), (fibSeq i : ℤ) * fibSeq (n + 1 - i)) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ (fun i ↦ (fibSeq i : ℤ) * fibSeq (n - i))]
      have hsplit : (∑ x ∈ Finset.range n, (fibSeq x : ℤ) * fibSeq (n + 1 - x)) =
          (∑ x ∈ Finset.range n, (fibSeq x : ℤ) * fibSeq (n - x)) +
            (∑ x ∈ Finset.range n, (fibSeq x : ℤ) * fibSeq (n - 1 - x)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [show n + 1 - x = (n - 1 - x) + 2 by omega, show n - x = (n - 1 - x) + 1 by omega,
          fibSeq_add_two, Nat.cast_add, mul_add]
      rw [hsplit]
      simp only [show n + 1 - n = 1 by omega, Nat.sub_self, fibSeq_zero, fibSeq_one, Nat.cast_one,
        mul_one]; ring
    have hL3 : (Nat.lucas (n + 3) : ℤ) = Nat.lucas (n + 1) + Nat.lucas (n + 2) := by
      exact_mod_cast Nat.lucas_add_two (n + 1)
    have hf2 : (fibSeq (n + 2) : ℤ) = fibSeq (n + 1) + fibSeq n := by
      exact_mod_cast fibSeq_add_two n
    have h5f : 2 * (Nat.lucas (n + 1) : ℤ) + Nat.lucas (n + 2) = 5 * fibSeq (n + 1) := by
      have : Nat.lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) :=
        Nat.lucas_succ_eq_fib_add_fib_add_two n
      have : Nat.lucas (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) :=
        Nat.lucas_succ_eq_fib_add_fib_add_two (n + 1)
      have : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      have : fibSeq (n + 1) = Nat.fib (n + 2) := rfl
      exact_mod_cast (show 2 * Nat.lucas (n + 1) + Nat.lucas (n + 2) = 5 * fibSeq (n + 1) by omega)
    have hih1 : 5 * (∑ i ∈ Finset.range (n + 1), (fibSeq i : ℤ) * fibSeq (n - i)) =
        ((n : ℤ) + 2) * Nat.lucas (n + 2) - fibSeq (n + 1) := by simpa [add_assoc] using ih1
    rw [hconv, mul_add, mul_add, hih1, ih0, show n + 2 + 1 = n + 3 from rfl, hL3, hf2]
    push_cast; linarith

/-! ### Binary compositions $\mathcal{B}_n$, capacity fibers, and parity subsets -/
/-- The finite set $\mathcal{B}_n$ of compositions of `n` whose parts all lie in `{1, 2}`. -/
def binCompositions (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun π ↦ ∀ b ∈ π.blocks, b = 1 ∨ b = 2
/-- Unfolding equation for `binCompositions`. -/
theorem binCompositions_def (n : ℕ) :
    binCompositions n = Finset.univ.filter fun π ↦ ∀ b ∈ π.blocks, b = 1 ∨ b = 2 := rfl
/-- Membership characterization for `binCompositions n`. -/
@[simp, grind =] theorem mem_binCompositions_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompositions n ↔ ∀ b ∈ π.blocks, b = 1 ∨ b = 2 := by simp [binCompositions]
private lemma binCompositions_zero : binCompositions 0 = {Composition.ones 0} := by
  ext π; simp only [mem_binCompositions_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Composition.ext (by simp [π.blocks_eq_nil.mpr rfl]), fun h ↦ by subst h; simp⟩
private def binLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | n + 2 => (binLists (n + 1)).map (1 :: ·) ++ (binLists n).map (2 :: ·)
private lemma length_binLists (n : ℕ) : (binLists n).length = fibSeq n := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n ih0 ih1 => simp [binLists, ih0, ih1, fibSeq_add_two]
private lemma nodup_binLists (n : ℕ) : (binLists n).Nodup := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n ih0 ih1 =>
    rw [binLists, List.nodup_append]
    refine ⟨ih1.map (fun _ _ h ↦ List.cons.inj h |>.2),
      ih0.map (fun _ _ h ↦ List.cons.inj h |>.2), fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₁; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₂; simp
private lemma mem_binLists_iff (n : ℕ) (l : List ℕ) :
    l ∈ binLists n ↔ l.sum = n ∧ ∀ b ∈ l, b = 1 ∨ b = 2 := by
  induction n using Nat.twoStepInduction generalizing l with
  | zero =>
    simp only [binLists, List.mem_singleton]; refine ⟨fun h ↦ by subst h; simp, fun ⟨hsum, hb⟩ ↦ ?_⟩
    rcases l with _ | ⟨a, t⟩
    · rfl
    · rcases hb a List.mem_cons_self with rfl | rfl <;> simp at hsum
  | one =>
    simp only [binLists, List.mem_singleton]; refine ⟨fun h ↦ by subst h; simp, fun ⟨hsum, hb⟩ ↦ ?_⟩
    rcases l with _ | ⟨a, _ | ⟨c, u⟩⟩
    · simp at hsum
    · rcases hb a List.mem_cons_self with rfl | rfl <;> simp at hsum; rfl
    · rcases hb a List.mem_cons_self with rfl | rfl <;>
        rcases hb c (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;>
        (simp only [List.sum_cons] at hsum; omega)
  | more n ih0 ih1 =>
    simp only [binLists, List.mem_append, List.mem_map]; refine ⟨?_, fun ⟨hsum, hb⟩ ↦ ?_⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨hsum, hb⟩ := (ih1 t).mp ht
        exact ⟨by simp [hsum]; omega, fun b hb' ↦ (List.mem_cons.mp hb').elim Or.inl (hb b)⟩
      · obtain ⟨hsum, hb⟩ := (ih0 t).mp ht
        exact ⟨by simp [hsum]; omega, fun b hb' ↦ (List.mem_cons.mp hb').elim Or.inr (hb b)⟩
    · rcases l with _ | ⟨a, t⟩
      · simp at hsum
      · have ht_bin : ∀ b ∈ t, b = 1 ∨ b = 2 := fun b hbt ↦ hb b (List.mem_cons_of_mem _ hbt)
        simp only [List.sum_cons] at hsum; rcases hb a List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨t, (ih1 t).mpr ⟨by omega, ht_bin⟩, rfl⟩
        · exact Or.inr ⟨t, (ih0 t).mpr ⟨by omega, ht_bin⟩, rfl⟩
private lemma card_binCompositions_filter_blocks (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((binCompositions n).filter fun π ↦ P π.blocks).card = ((binLists n).filter P).length := by
  rw [← List.toFinset_card_of_nodup ((nodup_binLists n).filter (fun b ↦ decide (P b)))]
  refine Finset.card_bij (fun π _ ↦ π.blocks) ?_ (fun _ _ _ _ h ↦ Composition.ext h) ?_
  · intro π hπ
    simp only [Finset.mem_filter, mem_binCompositions_iff, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_binLists_iff] at hπ ⊢
    exact ⟨⟨π.blocks_sum, hπ.1⟩, hπ.2⟩
  · intro l hl
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_binLists_iff] at hl
    obtain ⟨⟨hsum, hbin⟩, hp⟩ := hl
    have hpos : ∀ b ∈ l, 0 < b := fun b hb ↦ by rcases hbin b hb with rfl | rfl <;> omega
    exact ⟨mkComposition l hpos hsum,
      Finset.mem_filter.mpr ⟨(mem_binCompositions_iff _).mpr hbin, hp⟩, rfl⟩
/-- The number of `{1, 2}`-compositions of `n` is the shifted Fibonacci number `fibSeq n`. -/
@[simp] theorem card_binCompositions (n : ℕ) : (binCompositions n).card = fibSeq n := by
  simpa [length_binLists] using card_binCompositions_filter_blocks n (fun _ ↦ True)
private lemma sum_eq_count_one_add_two_mul_count_two {l : List ℕ}
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) : l.sum = l.count 1 + 2 * l.count 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ b ∈ t, b = 1 ∨ b = 2 := fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    rcases hl a List.mem_cons_self with rfl | rfl <;> (simp [ih ht]; omega)
private lemma listCap_le_count_one {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    listCap l ≤ l.count 1 := by
  rw [listCap_eq_count_trapped_ones hl, ← card_filter_getD_eq l 1]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
/-- Every `{1, 2}`-composition `π ∈ binCompositions n` has water capacity at most `n`. -/
theorem cap_le_self {n : ℕ} {π : Composition n} (hπ : π ∈ binCompositions n) : cap π ≤ n := by
  rw [mem_binCompositions_iff] at hπ
  have := listCap_le_count_one hπ; have := sum_eq_count_one_add_two_mul_count_two hπ
  have := π.blocks_sum; rw [cap_eq_listCap]; omega
/-- Every `{1, 2}`-composition `π ∈ binCompositions n` with `1 ≤ cap π` satisfies
`cap π + 4 ≤ n`. -/
theorem cap_add_four_le_of_pos {n : ℕ} {π : Composition n} (hπ : π ∈ binCompositions n)
    (hpos : 1 ≤ cap π) : cap π + 4 ≤ n := by
  rw [mem_binCompositions_iff] at hπ; rw [cap_eq_listCap] at hpos ⊢
  have := listCap_le_count_one hπ; have := sum_eq_count_one_add_two_mul_count_two hπ
  have := π.blocks_sum
  have hc2 : 2 ≤ π.blocks.count 2 := by
    by_contra! hc; have := listCap_eq_zero_of_count_two_le_one hπ (by omega); omega
  omega
/-- The subset $\mathcal{B}_{n,k}$ of `{1, 2}`-compositions of `n` having water capacity `k`. -/
def binCompositionsCap (n k : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ cap π = k
/-- Unfolding equation for `binCompositionsCap`. -/
theorem binCompositionsCap_def (n k : ℕ) :
    binCompositionsCap n k = (binCompositions n).filter fun π ↦ cap π = k := rfl
/-- Membership characterization for `binCompositionsCap n k`. -/
@[simp, grind =] theorem mem_binCompositionsCap_iff {n k : ℕ} (π : Composition n) :
    π ∈ binCompositionsCap n k ↔ π ∈ binCompositions n ∧ cap π = k := by simp [binCompositionsCap]
/-- The number $w(n, k) = |\mathcal{B}_{n,k}|$ of `{1, 2}`-compositions of `n` with capacity `k`. -/
def w (n k : ℕ) : ℕ := (binCompositionsCap n k).card
/-- Unfolding equation for `w`. -/
theorem w_def (n k : ℕ) : w n k = (binCompositionsCap n k).card := rfl
/-- Subset $\mathcal{B}_n^{(e)}$ of `{1, 2}`-compositions of `n` with even water capacity. -/
def binCompositionsEven (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ Even (cap π)
/-- Unfolding equation for `binCompositionsEven`. -/
theorem binCompositionsEven_def (n : ℕ) :
    binCompositionsEven n = (binCompositions n).filter fun π ↦ Even (cap π) := rfl
/-- Membership characterization for `binCompositionsEven n`. -/
@[simp, grind =] theorem mem_binCompositionsEven_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompositionsEven n ↔ π ∈ binCompositions n ∧ Even (cap π) := by
  simp [binCompositionsEven]
/-- Subset $\mathcal{B}_n^{(o)}$ of `{1, 2}`-compositions of `n` with odd water capacity. -/
def binCompositionsOdd (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ Odd (cap π)
/-- Unfolding equation for `binCompositionsOdd`. -/
theorem binCompositionsOdd_def (n : ℕ) :
    binCompositionsOdd n = (binCompositions n).filter fun π ↦ Odd (cap π) := rfl
/-- Membership characterization for `binCompositionsOdd n`. -/
@[simp, grind =] theorem mem_binCompositionsOdd_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompositionsOdd n ↔ π ∈ binCompositions n ∧ Odd (cap π) := by simp [binCompositionsOdd]
/-- For `n < k`, no `{1, 2}`-composition of `n` has capacity `k`, so `w n k = 0`. -/
theorem w_eq_zero_of_gt {n k : ℕ} (h : n < k) : w n k = 0 := by
  rw [w_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro π hπ
  have := cap_le_self (mem_binCompositionsCap_iff π |>.mp hπ).1
  have := (mem_binCompositionsCap_iff π |>.mp hπ).2; omega
/-- For `1 ≤ k` and `n < k + 4`, no `{1, 2}`-composition of `n` has capacity `k`, so `w n k = 0`. -/
theorem w_eq_zero_of_pos_of_lt {n k : ℕ} (hk : 1 ≤ k) (hn : n < k + 4) : w n k = 0 := by
  rw [w_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro π hπ
  rw [mem_binCompositionsCap_iff] at hπ
  have := cap_add_four_le_of_pos hπ.1 (hπ.2 ▸ hk); omega
/-- Partitioning $\mathcal{B}_n$ by capacity gives $\sum_{k=0}^n w(n, k) = f_n$. -/
theorem sum_w_Icc (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, w n k = fibSeq n := by
  rw [← card_binCompositions n,
    Finset.card_eq_sum_card_fiberwise (f := cap) (t := Finset.Icc 0 n)]
  · rfl
  · exact fun π hπ ↦ by simp [cap_le_self hπ]
/-- Weighted capacity sum
$\sum_{k=1}^n k w(n, k) = \sum_{\pi \in \mathcal{B}_n} \mathrm{cap}(\pi)$. -/
theorem sum_mul_w_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * w n k = ∑ π ∈ binCompositions n, cap π := by
  have h0 : ∑ k ∈ Finset.Icc 0 n, k * w n k = ∑ π ∈ binCompositions n, cap π := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cap) (t := Finset.Icc 0 n)
      (fun π hπ ↦ by simp [cap_le_self hπ])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← binCompositionsCap_def, show ∑ π ∈ binCompositionsCap n k, cap π =
      ∑ _π ∈ binCompositionsCap n k, k from
        Finset.sum_congr rfl fun π hπ ↦ (mem_binCompositionsCap_iff π |>.mp hπ).2,
      Finset.sum_const, smul_eq_mul, mul_comm, w_def]
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), zero_mul, zero_add] at h0; exact h0

/-! ### Capacity distribution polynomials, bivariate series, and $\partial / \partial y$ -/
/-- Capacity distribution polynomial $b_n(y) = \sum_{\pi \in \mathcal{B}_n} y^{\mathrm{cap}(\pi)}$
over a commutative semiring `R`. -/
noncomputable def capDistPoly (R : Type*) [CommSemiring R] (n : ℕ) : Polynomial R :=
  ∑ π ∈ binCompositions n, Polynomial.X ^ cap π
/-- Unfolding equation for `capDistPoly`. -/
theorem capDistPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    capDistPoly R n = ∑ π ∈ binCompositions n, Polynomial.X ^ cap π := rfl
/-- For `n ≤ 4`, every `{1, 2}`-composition has capacity `0`, so `b_n(y) = f_n`. -/
theorem capDistPoly_of_le_four (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≤ 4) :
    capDistPoly R n = (fibSeq n : Polynomial R) := by
  rw [capDistPoly_def, show ∑ π ∈ binCompositions n, (Polynomial.X : Polynomial R) ^ cap π =
    ∑ _π ∈ binCompositions n, (1 : Polynomial R) from Finset.sum_congr rfl fun π hπ ↦ by
      have hc : cap π = 0 := by
        by_contra h0; have := cap_add_four_le_of_pos hπ (Nat.pos_of_ne_zero h0); omega
      rw [hc, pow_zero], Finset.sum_const, nsmul_one, card_binCompositions]
/-- Initial polynomial $b_0(y) = 1$. -/
@[simp] theorem capDistPoly_zero (R : Type*) [CommSemiring R] : capDistPoly R 0 = 1 := by
  simpa using capDistPoly_of_le_four R (n := 0) (by omega)
/-- Initial polynomial $b_1(y) = 1$. -/
theorem capDistPoly_one (R : Type*) [CommSemiring R] : capDistPoly R 1 = 1 := by
  simpa using capDistPoly_of_le_four R (n := 1) (by omega)
/-- Initial polynomial $b_2(y) = 2$. -/
theorem capDistPoly_two (R : Type*) [CommSemiring R] : capDistPoly R 2 = 2 := by
  simpa [fibSeq_two] using capDistPoly_of_le_four R (n := 2) (by omega)
/-- Initial polynomial $b_3(y) = 3$. -/
theorem capDistPoly_three (R : Type*) [CommSemiring R] : capDistPoly R 3 = 3 := by
  simpa [fibSeq_three] using capDistPoly_of_le_four R (n := 3) (by omega)
/-- Expansion $b_n(y) = \sum_{k=0}^n w(n, k) y^k$ in `Polynomial R`. -/
theorem capDistPoly_eq_sum_w (R : Type*) [CommSemiring R] (n : ℕ) :
    capDistPoly R n = ∑ k ∈ Finset.Icc 0 n, (w n k : Polynomial R) * Polynomial.X ^ k := by
  rw [capDistPoly_def, ← Finset.sum_fiberwise_of_maps_to (g := cap) (t := Finset.Icc 0 n)
    (fun π hπ ↦ by simp [cap_le_self hπ])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← binCompositionsCap_def,
    show ∑ π ∈ binCompositionsCap n k, (Polynomial.X : Polynomial R) ^ cap π =
      ∑ _π ∈ binCompositionsCap n k, (Polynomial.X : Polynomial R) ^ k from
        Finset.sum_congr rfl fun π hπ ↦ by rw [(mem_binCompositionsCap_iff π |>.mp hπ).2],
    Finset.sum_const, nsmul_eq_mul, w_def]
/-- The degree-`k` coefficient of `capDistPoly R n` is `w n k`. -/
@[simp] theorem coeff_capDistPoly (R : Type*) [CommSemiring R] (n k : ℕ) :
    (capDistPoly R n).coeff k = w n k := by
  rw [capDistPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_X_pow]
  have hsum : (∑ x ∈ binCompositions n, if k = cap x then (1 : R) else 0) =
      ((binCompositions n).filter fun x ↦ cap x = k).card := by
    rw [Finset.sum_boole]; congr 2; ext x; simp [eq_comm]
  rw [hsum, ← binCompositionsCap_def, ← w_def]
/-- Evaluating $b_n(y)$ at $y = 1$ yields the Fibonacci number `fibSeq n`. -/
theorem eval_one_capDistPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (capDistPoly R n).eval 1 = fibSeq n := by
  rw [capDistPoly_def, Polynomial.eval_finsetSum]; simp [card_binCompositions]
/-- Evaluating $b_n(y)$ at $y = -1$ over a commutative ring `R` yields the sign balance
$|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}|$. -/
theorem eval_neg_one_capDistPoly (R : Type*) [CommRing R] (n : ℕ) : (capDistPoly R n).eval (-1) =
      ((binCompositionsEven n).card : R) - (binCompositionsOdd n).card := by
  rw [capDistPoly_def, Polynomial.eval_finsetSum]
  have hunion : binCompositions n = binCompositionsEven n ∪ binCompositionsOdd n := by
    ext π; simp only [mem_binCompositionsEven_iff, mem_binCompositionsOdd_iff, Finset.mem_union]
    exact ⟨fun h ↦ (Nat.even_or_odd (cap π)).elim (fun he ↦ Or.inl ⟨h, he⟩)
      (fun ho ↦ Or.inr ⟨h, ho⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (binCompositionsEven n) (binCompositionsOdd n) :=
    Finset.disjoint_left.mpr fun π he ho ↦
      (Nat.not_odd_iff_even.mpr (mem_binCompositionsEven_iff π |>.mp he).2)
        (mem_binCompositionsOdd_iff π |>.mp ho).2
  rw [hunion, Finset.sum_union hdisj]
  have hev : ∑ π ∈ binCompositionsEven n, ((Polynomial.X : Polynomial R) ^ cap π).eval (-1) =
      (binCompositionsEven n).card :=
    (Finset.sum_congr (g := fun _ ↦ (1 : R)) rfl fun π hπ ↦ by
      rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact (mem_binCompositionsEven_iff π |>.mp hπ).2.neg_one_pow).trans (by simp)
  have hod : ∑ π ∈ binCompositionsOdd n, ((Polynomial.X : Polynomial R) ^ cap π).eval (-1) =
      -(binCompositionsOdd n).card :=
    (Finset.sum_congr (g := fun _ ↦ (-1 : R)) rfl fun π hπ ↦ by
      rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact (mem_binCompositionsOdd_iff π |>.mp hπ).2.neg_one_pow).trans (by simp)
  rw [hev, hod, sub_eq_add_neg]
/-- Sign-balance identity $|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}| =
\sum_{k=0}^n (-1)^k w(n, k)$. -/
theorem card_binCompositionsEven_sub_odd (n : ℕ) :
    ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ k * w n k := by
  rw [← eval_neg_one_capDistPoly ℤ n, capDistPoly_eq_sum_w, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
/-- Evaluating $\frac{d}{dy} b_n(y)$ at $y = 1$ yields $\sum_{k=1}^n k w(n, k)$ cast to `R`. -/
theorem eval_one_derivative_capDistPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (capDistPoly R n).derivative.eval 1 = ∑ k ∈ Finset.Icc 1 n, (k : R) * w n k := by
  rw [capDistPoly_def, map_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ π ∈ binCompositions n,
      (Polynomial.derivative ((Polynomial.X : Polynomial R) ^ cap π)).eval 1 = (cap π : R) := by
    intro π _; rcases cap π with _ | m <;> simp
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← sum_mul_w_Icc, Nat.cast_sum]; simp
/-- Bivariate capacity generating series $F(x, y) = \sum_{n \ge 0} b_n(y) x^n$. -/
noncomputable def capBivGenSeries (R : Type*) [CommSemiring R] : PowerSeries (Polynomial R) :=
  PowerSeries.mk (capDistPoly R)
/-- Unfolding equation for `capBivGenSeries`. -/
theorem capBivGenSeries_def (R : Type*) [CommSemiring R] :
    capBivGenSeries R = PowerSeries.mk (capDistPoly R) := rfl
/-- Extracting `[x^n] F(x, y)` yields `capDistPoly R n`. -/
@[simp, grind =] theorem coeff_capBivGenSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (capBivGenSeries R) = capDistPoly R n :=
  PowerSeries.coeff_mk n (capDistPoly R)
/-- Coefficientwise partial derivative $\partial / \partial y$ on `PowerSeries (Polynomial R)`. -/
noncomputable def partialDerivY (R : Type*) [CommSemiring R] :
    PowerSeries (Polynomial R) →ₗ[R] PowerSeries (Polynomial R) where
  toFun f := PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).derivative
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp
/-- Unfolding equation for `partialDerivY`. -/
theorem partialDerivY_def (R : Type*) [CommSemiring R] (f : PowerSeries (Polynomial R)) :
    partialDerivY R f = PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).derivative := rfl
/-- The `n`-th coefficient of `partialDerivY R f` is `(PowerSeries.coeff n f).derivative`. -/
@[simp, grind =] theorem coeff_partialDerivY (R : Type*) [CommSemiring R]
    (f : PowerSeries (Polynomial R)) (n : ℕ) :
    PowerSeries.coeff n (partialDerivY R f) = (PowerSeries.coeff n f).derivative := by
  rw [partialDerivY_def, PowerSeries.coeff_mk]
/-- Action of `partialDerivY` on `PowerSeries.C p`. -/
@[simp] theorem partialDerivY_C (R : Type*) [CommSemiring R] (p : Polynomial R) :
    partialDerivY R (PowerSeries.C p) = PowerSeries.C p.derivative := by ext n; cases n <;> simp
/-- Action of `partialDerivY` on `PowerSeries.X`. -/
@[simp] theorem partialDerivY_X (R : Type*) [CommSemiring R] :
    partialDerivY R PowerSeries.X = 0 := by
  ext n; rw [coeff_partialDerivY, PowerSeries.coeff_X]; split_ifs <;> simp
/-- Leibniz product rule for `partialDerivY` on `PowerSeries (Polynomial R)`. -/
theorem partialDerivY_mul (R : Type*) [CommSemiring R] (f g : PowerSeries (Polynomial R)) :
    partialDerivY R (f * g) = partialDerivY R f * g + f * partialDerivY R g := by
  ext n; simp only [coeff_partialDerivY, map_add, PowerSeries.coeff_mul, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

/-! ### Statistics $\tau$ and $\sigma$, refined fibers, and joint generating functions -/
/-- The statistic $\tau(\pi)$ counting parts equal to `1` in `π`. -/
def tau {n : ℕ} (π : Composition n) : ℕ := π.blocks.count 1
/-- Unfolding equation for `tau`. -/
theorem tau_def {n : ℕ} (π : Composition n) : tau π = π.blocks.count 1 := rfl
/-- For every `π ∈ binCompositions n`, $\tau(\pi) + 2 \cdot (\text{number of } 2\text{'s}) = n$. -/
theorem tau_add_two_mul_count_two {n : ℕ} {π : Composition n} (hπ : π ∈ binCompositions n) :
    tau π + 2 * π.blocks.count 2 = n := by
  rw [mem_binCompositions_iff] at hπ
  rw [tau_def, ← sum_eq_count_one_add_two_mul_count_two hπ, π.blocks_sum]
/-- The statistic $\sigma(\pi) = r + \sum_{j=1}^r \sum_{k=1}^{i_j - 1} \pi_k$, where
$1 \le i_1 < \dots < i_r \le m$ are the positions of parts of size `2` in `π`. -/
def sigma {n : ℕ} (π : Composition n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin π.length ↦ π.blocksFun j = 2),
    (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin π.length ↦ k < j), π.blocksFun k)
/-- Unfolding equation for `sigma`. -/
theorem sigma_def {n : ℕ} (π : Composition n) :
    sigma π = ∑ j ∈ Finset.univ.filter (fun j : Fin π.length ↦ π.blocksFun j = 2),
      (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin π.length ↦ k < j), π.blocksFun k) := rfl
/-- List-level version of $\sigma$, summing `1 + (l.take j).sum` over `j` with `l[j] = 2`. -/
def listSigma (l : List ℕ) : ℕ :=
  ∑ j ∈ (Finset.range l.length).filter (fun j ↦ l.getD j 0 = 2), (1 + (l.take j).sum)
/-- Unfolding equation for `listSigma`. -/
theorem listSigma_def (l : List ℕ) : listSigma l =
      ∑ j ∈ (Finset.range l.length).filter (fun j ↦ l.getD j 0 = 2), (1 + (l.take j).sum) := rfl
/-- Base value `listSigma [] = 0`. -/
@[simp, grind =] theorem listSigma_nil : listSigma [] = 0 := rfl
private lemma listSigma_append_singleton (l : List ℕ) (b : ℕ) :
    listSigma (l ++ [b]) = if b = 2 then listSigma l + l.sum + 1 else listSigma l := by
  rw [listSigma_def, List.length_append, List.length_singleton, Finset.range_add_one,
    Finset.filter_insert, show (l ++ [b]).getD l.length 0 = b by simp [List.getD_eq_getElem?_getD]]
  have hrest : (∑ j ∈ (Finset.range l.length).filter (fun j ↦ (l ++ [b]).getD j 0 = 2),
      (1 + ((l ++ [b]).take j).sum)) = listSigma l := by
    rw [listSigma_def]; refine Finset.sum_congr ?_ fun j hj ↦ ?_
    · ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hlt ↦ by rw [getD_append_left hlt]
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hj.1)]
  split_ifs with hb2
  · rw [Finset.sum_insert (by simp), hrest, List.take_left]; omega
  · exact hrest
/-- Appending `1` to a list leaves `listSigma` unchanged. -/
@[simp, grind =] theorem listSigma_append_one (l : List ℕ) :
    listSigma (l ++ [1]) = listSigma l := by simp [listSigma_append_singleton]
/-- Appending `2` to a list adds `l.sum + 1` to `listSigma l`. -/
@[simp, grind =] theorem listSigma_append_two (l : List ℕ) :
    listSigma (l ++ [2]) = listSigma l + l.sum + 1 := by simp [listSigma_append_singleton]
/-- For every composition `π`, `sigma π` equals `listSigma π.blocks`. -/
theorem sigma_eq_listSigma {n : ℕ} (π : Composition n) : sigma π = listSigma π.blocks := by
  rw [sigma_def, listSigma_def]
  refine Finset.sum_bij (fun (j : Fin π.length) _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    exact ⟨j.2, by simpa [Composition.blocksFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem j.2] using hj⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj; refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Composition.blocksFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj.1] using hj.2
  · intro j _; congr 1
    have htake : ∀ m ≤ π.length, (π.blocks.take m).sum =
        ∑ k ∈ Finset.univ.filter (fun k : Fin π.length ↦ (k : ℕ) < m), π.blocksFun k := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < π.length := Nat.lt_of_succ_le hm
        have hfilt : Finset.univ.filter (fun k : Fin π.length ↦ (k : ℕ) < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun k : Fin π.length ↦ (k : ℕ) < m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [List.sum_take_succ _ _ hm_lt, ih (Nat.le_of_lt hm_lt), hfilt,
          Finset.sum_insert (by simp), add_comm]; rfl
    exact (htake j.1 (Nat.le_of_lt j.2)).symm
/-- Subset $\mathcal{B}_{n,k,j}$ of `{1, 2}`-compositions of `n` with capacity `k` and `j` `1`s. -/
def binCompositionsCapOnes (n k j : ℕ) : Finset (Composition n) :=
  (binCompositionsCap n k).filter fun π ↦ tau π = j
/-- Unfolding equation for `binCompositionsCapOnes`. -/
theorem binCompositionsCapOnes_def (n k j : ℕ) :
    binCompositionsCapOnes n k j = (binCompositionsCap n k).filter fun π ↦ tau π = j := rfl
/-- Membership characterization for `binCompositionsCapOnes n k j`. -/
@[simp, grind =] theorem mem_binCompositionsCapOnes_iff {n k j : ℕ} (π : Composition n) :
    π ∈ binCompositionsCapOnes n k j ↔ π ∈ binCompositionsCap n k ∧ tau π = j := by
  simp [binCompositionsCapOnes]
/-- Joint distribution $\mathbf{b}_n(y; p, q) = \sum_{\pi \in \mathcal{B}_n} p^{\tau(\pi)}
q^{\sigma(\pi)} y^{\mathrm{cap}(\pi)}$. -/
def jointDist {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) : R :=
  ∑ π ∈ binCompositions n, p ^ tau π * q ^ sigma π * y ^ cap π
/-- Unfolding equation for `jointDist`. -/
theorem jointDist_def {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    jointDist y p q n = ∑ π ∈ binCompositions n, p ^ tau π * q ^ sigma π * y ^ cap π := rfl
/-- Initial value $\mathbf{b}_0(y; p, q) = 1$. -/
@[simp, grind =] theorem jointDist_zero {R : Type*} [CommSemiring R] (y p q : R) :
    jointDist y p q 0 = 1 := by
  rw [jointDist_def, binCompositions_zero, Finset.sum_singleton, tau_def, sigma_eq_listSigma,
    cap_eq_listCap]; simp
/-- Specializing $p = q = 1$ in `jointDist y p q n` recovers `(capDistPoly R n).eval y`. -/
theorem jointDist_one_one {R : Type*} [CommSemiring R] (y : R) (n : ℕ) :
    jointDist y 1 1 n = (capDistPoly R n).eval y := by
  rw [jointDist_def, capDistPoly_def, Polynomial.eval_finsetSum]; simp
/-- Formal power series $F(x, y; p, q) = \sum_{n \ge 0} \mathbf{b}_n(y; p, q) x^n$. -/
def jointGenSeries {R : Type*} [CommSemiring R] (y p q : R) : PowerSeries R :=
  PowerSeries.mk (jointDist y p q)
/-- Unfolding equation for `jointGenSeries`. -/
theorem jointGenSeries_def {R : Type*} [CommSemiring R] (y p q : R) :
    jointGenSeries y p q = PowerSeries.mk (jointDist y p q) := rfl
/-- Extracting `[x^n] F(x, y; p, q)` yields `jointDist y p q n`. -/
@[simp, grind =] theorem coeff_jointGenSeries {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    PowerSeries.coeff n (jointGenSeries y p q) = jointDist y p q n :=
  PowerSeries.coeff_mk n (jointDist y p q)

/-! ### Shifted Fibonacci polynomials and `p`-colored `{1, 2}`-compositions -/
/-- Shifted Fibonacci polynomial $F_n(p) = \mathrm{fibonacciPoly}_{n+1}(p)$ satisfying $F_0 = 1$,
$F_1 = p$, and $F_{n+2} = p F_{n+1} + F_n$. -/
noncomputable def fibPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  Polynomial.fibonacciPoly R (n + 1)
/-- Unfolding equation for `fibPoly`. -/
theorem fibPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    fibPoly R n = Polynomial.fibonacciPoly R (n + 1) := rfl
/-- Initial polynomial $F_0(p) = 1$. -/
@[simp, grind =] theorem fibPoly_zero (R : Type*) [Semiring R] : fibPoly R 0 = 1 :=
  Polynomial.fibonacciPoly_one R
/-- Initial polynomial $F_1(p) = p$. -/
@[simp, grind =] theorem fibPoly_one (R : Type*) [Semiring R] : fibPoly R 1 = Polynomial.X :=
  Polynomial.fibonacciPoly_two R
/-- Three-term recurrence $F_{n+2}(p) = p F_{n+1}(p) + F_n(p)$. -/
theorem fibPoly_add_two (R : Type*) [Semiring R] (n : ℕ) :
    fibPoly R (n + 2) = Polynomial.X * fibPoly R (n + 1) + fibPoly R n :=
  Polynomial.fibonacciPoly_add_two R (n + 1)
/-- Evaluating `fibPoly R n` at `1` yields `fibSeq n` cast into `R`. -/
@[simp] theorem eval_one_fibPoly (R : Type*) [Semiring R] (n : ℕ) :
    (fibPoly R n).eval 1 = fibSeq n := Polynomial.eval_one_fibonacciPoly R (n + 1)
/-- Mapping `fibPoly` along a semiring homomorphism preserves it. -/
@[simp] theorem map_fibPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (fibPoly R n).map f = fibPoly S n := Polynomial.map_fibonacciPoly f (n + 1)
/-- Two-sided integer-indexed Fibonacci polynomials $F_n(p)$ with $F_{-1}(p) = 0$. -/
noncomputable def fibPolyZ (R : Type*) [CommRing R] (n : ℤ) : Polynomial R :=
  Polynomial.fibonacciPolyZ R (n + 1)
/-- Unfolding equation for `fibPolyZ`. -/
theorem fibPolyZ_def (R : Type*) [CommRing R] (n : ℤ) :
    fibPolyZ R n = Polynomial.fibonacciPolyZ R (n + 1) := rfl
/-- Agreement of `fibPolyZ` with `fibPoly` on nonnegative integer casts. -/
@[simp, grind =] theorem fibPolyZ_natCast (R : Type*) [CommRing R] (n : ℕ) :
    fibPolyZ R n = fibPoly R n := by
  rw [fibPolyZ_def, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    Polynomial.fibonacciPolyZ_natCast, fibPoly_def]
/-- Initial value $F_0(p) = 1$ in `fibPolyZ`. -/
@[simp, grind =] theorem fibPolyZ_zero (R : Type*) [CommRing R] : fibPolyZ R 0 = 1 :=
  Polynomial.fibonacciPolyZ_one R
/-- Initial value $F_1(p) = p$ in `fibPolyZ`. -/
@[simp, grind =] theorem fibPolyZ_one (R : Type*) [CommRing R] : fibPolyZ R 1 = Polynomial.X := by
  change Polynomial.fibonacciPolyZ R ((2 : ℕ) : ℤ) = Polynomial.X
  rw [Polynomial.fibonacciPolyZ_natCast, Polynomial.fibonacciPoly_two]
/-- Value $F_{-1}(p) = 0$ in `fibPolyZ`. -/
@[simp, grind =] theorem fibPolyZ_neg_one (R : Type*) [CommRing R] : fibPolyZ R (-1) = 0 :=
  Polynomial.fibonacciPolyZ_zero R
/-- Two-step recurrence $F_{n+2}(p) = p F_{n+1}(p) + F_n(p)$ for all `n : ℤ`. -/
theorem fibPolyZ_add_two (R : Type*) [CommRing R] (n : ℤ) :
    fibPolyZ R (n + 2) = Polynomial.X * fibPolyZ R (n + 1) + fibPolyZ R n := by
  rw [fibPolyZ_def, show n + 2 + 1 = (n + 1) + 2 by omega, Polynomial.fibonacciPolyZ_add_two]; rfl
/-- A composition `comp ∈ binCompositions n` equipped with a `Fin p`-coloring of its `1`-parts. -/
@[ext]
structure ColoredBinComposition (n p : ℕ) where
  /-- The underlying `{1, 2}`-composition of `n`. -/
  comp : Composition n
  /-- Proof that `comp` belongs to `binCompositions n`. -/
  mem_bin : comp ∈ binCompositions n
  /-- Coloring assigning one of `p` colors to each block of size `1`. -/
  color : {i : Fin comp.length // comp.blocksFun i = 1} → Fin p
  deriving DecidableEq
/-- Canonical equivalence decomposing `ColoredBinComposition n p` as a dependent pair. -/
def coloredBinCompositionEquiv (n p : ℕ) : ColoredBinComposition n p ≃
      (π : {π // π ∈ binCompositions n}) ×
        ({i : Fin π.1.length // π.1.blocksFun i = 1} → Fin p) where
  toFun c := ⟨⟨c.comp, c.mem_bin⟩, c.color⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Finite-type instance for `ColoredBinComposition n p`. -/
instance instFintypeColoredBinComposition (n p : ℕ) : Fintype (ColoredBinComposition n p) :=
  Fintype.ofEquiv _ (coloredBinCompositionEquiv n p).symm
/-- The number of indices `i : Fin π.length` with `π.blocksFun i = 1` equals `tau π`. -/
theorem card_subtype_blocksFun_eq_one {n : ℕ} (π : Composition n) :
    Fintype.card {i : Fin π.length // π.blocksFun i = 1} = tau π := by
  rw [Fintype.card_subtype, tau_def, ← card_filter_getD_eq π.blocks 1]
  refine Finset.card_bij (fun (i : Fin π.length) _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact ⟨i.2, by simpa [Composition.blocksFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.2] using hi⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Composition.blocksFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi.1] using hi.2

/-! ### Concrete bargraph and distribution benchmarks -/
/-- Benchmark composition of `30` with blocks `[1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 2, 3, 2, 1]`,
repairing the 12th part (`x = 110`) from `3` to `2` in Figure 1 (`\label{fig1}`, `main.tex:79`) so
that $\pi \in \mathcal{C}_{30}$, `cap π = 10`, and `(11, 2)` is a water cell (`main.tex:65, 86,
89`). -/
def fig1Composition : Composition 30 :=
  mkComposition [1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 2, 3, 2, 1] (by decide) (by decide)
/-- Block list of `fig1Composition`. -/
@[simp] theorem blocks_fig1Composition :
    fig1Composition.blocks = [1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 2, 3, 2, 1] := rfl
/-- `fig1Composition` has `15` parts. -/
@[simp] theorem length_fig1Composition : fig1Composition.length = 15 := rfl
/-- `fig1Composition` has capacity `10`. -/
theorem cap_fig1Composition : cap fig1Composition = 10 := by
  rw [cap_eq_listCap, blocks_fig1Composition, listCap_eq_sum_columns]; decide
/-- Literal `\picture` column-height composition `[1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 3, 3, 2, 1]`
from Figure 1 (`main.tex:74–81`), which sums to `31` due to `3` cells at `x = 110`. -/
def fig1RawComposition : Composition 31 :=
  mkComposition [1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 3, 3, 2, 1] (by decide) (by decide)
/-- Block list of `fig1RawComposition`. -/
@[simp] theorem blocks_fig1RawComposition :
    fig1RawComposition.blocks = [1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 3, 3, 2, 1] := rfl
/-- Counterexample witnessing the Case-1 drawing discrepancy in Figure 1 (`\label{fig1}`,
`main.tex:79` vs `main.tex:65, 86, 89`, `arXiv:2501.09931v1`): the literal `\picture` heights sum
to `31 ≠ 30`, yield capacity `9 ≠ 10`, and place `(11, 2)` inside the bargraph rather than in
`waterCells`, whereas the repaired `fig1Composition` has `(11, 2) ∈ waterCells`. -/
theorem fig1RawComposition_counterexample :
    fig1RawComposition.blocks.sum = 31 ∧
      cap fig1RawComposition = 9 ∧
      (11, 2) ∈ bargraph fig1RawComposition ∧
      (11, 2) ∉ waterCells fig1RawComposition ∧
      (11, 2) ∈ waterCells fig1Composition := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [cap_eq_listCap, blocks_fig1RawComposition, listCap_eq_sum_columns]; decide
  · rw [mem_bargraph_iff]; exact ⟨by decide, by decide⟩
  · rw [mem_waterCells_iff, isWaterCell_iff]
    rintro ⟨⟨_, hle⟩, _⟩
    have h3 : fig1RawComposition.blocks[11] = 3 := rfl
    dsimp only at hle
    omega
  · rw [mem_waterCells_iff, isWaterCell_iff]
    exact ⟨⟨by decide, by decide⟩, ⟨8, by decide, by decide, by decide⟩,
      ⟨12, by decide, by decide, by decide⟩⟩
/-- The unique `{1, 2}`-composition `212` of `5` having water capacity `1`. -/
def fig2Comp5 : Composition 5 := mkComposition [2, 1, 2] (by decide) (by decide)
/-- First `{1, 2}`-composition `211212` of `9` having water capacity `3`. -/
def fig2Comp9a : Composition 9 := mkComposition [2, 1, 1, 2, 1, 2] (by decide) (by decide)
/-- Second `{1, 2}`-composition `221112` of `9` having water capacity `3`. -/
def fig2Comp9b : Composition 9 := mkComposition [2, 2, 1, 1, 1, 2] (by decide) (by decide)
/-- $\mathcal{B}_{5,1}$ consists solely of the composition `212`. -/
theorem binCompositionsCap_five_one :
    binCompositionsCap 5 1 = {mkComposition [2, 1, 2] (by decide) (by decide)} := by
  ext π; simp only [mem_binCompositionsCap_iff, Finset.mem_singleton]; refine ⟨?_, ?_⟩
  · rintro ⟨hbin, hcap⟩; rw [mem_binCompositions_iff] at hbin
    rw [cap_eq_listCap, listCap_eq_sum_columns] at hcap
    have hmem : π.blocks ∈ (binLists 5).filter (fun l ↦ (∑ i ∈ Finset.range l.length,
        (min ((l.take i).foldr max 0) ((l.drop (i + 1)).foldr max 0) - l.getD i 0)) = 1) :=
      List.mem_filter.mpr ⟨(mem_binLists_iff 5 _).mpr ⟨π.blocks_sum, hbin⟩, decide_eq_true hcap⟩
    have heval : (binLists 5).filter (fun l ↦ (∑ i ∈ Finset.range l.length,
        (min ((l.take i).foldr max 0) ((l.drop (i + 1)).foldr max 0) - l.getD i 0)) = 1) =
        [[2, 1, 2]] := by decide
    rw [heval, List.mem_singleton] at hmem; exact Composition.ext hmem
  · rintro rfl
    rw [mem_binCompositions_iff, blocks_mkComposition, cap_eq_listCap, blocks_mkComposition]
    exact ⟨by decide, listCap_two_append_two (α := [1]) (by decide)⟩
/-- Benchmark value $w(5, 1) = 1$. -/
theorem w_five_one : w 5 1 = 1 := by rw [w_def, binCompositionsCap_five_one, Finset.card_singleton]
/-- Benchmark membership `211212 ∈ binCompositionsCap 9 3`. -/
theorem fig2Comp9a_mem_binCompositionsCap :
    mkComposition [2, 1, 1, 2, 1, 2] (by decide) (by decide) ∈ binCompositionsCap 9 3 := by
  rw [mem_binCompositionsCap_iff, mem_binCompositions_iff, cap_eq_listCap, blocks_mkComposition]
  exact ⟨by decide, listCap_two_append_two (α := [1, 1, 2, 1]) (by decide)⟩
/-- Benchmark membership `221112 ∈ binCompositionsCap 9 3`. -/
theorem fig2Comp9b_mem_binCompositionsCap :
    mkComposition [2, 2, 1, 1, 1, 2] (by decide) (by decide) ∈ binCompositionsCap 9 3 := by
  rw [mem_binCompositionsCap_iff, mem_binCompositions_iff, cap_eq_listCap, blocks_mkComposition]
  exact ⟨by decide, listCap_two_append_two (α := [2, 1, 1, 1]) (by decide)⟩
/-- Benchmark polynomial $b_6(y) = 10 + 2 y + y^2$ over any commutative semiring `R`. -/
theorem capDistPoly_six (R : Type*) [CommSemiring R] :
    capDistPoly R 6 = 10 + 2 * Polynomial.X + Polynomial.X ^ 2 := by
  have hw : ∀ k, w 6 k = ((binLists 6).filter fun l ↦ (∑ i ∈ Finset.range l.length,
      (min ((l.take i).foldr max 0) ((l.drop (i + 1)).foldr max 0) - l.getD i 0)) = k).length :=
    fun k ↦ by simpa [w_def, binCompositionsCap_def, cap_eq_listCap, listCap_eq_sum_columns] using
      card_binCompositions_filter_blocks 6 (fun l ↦ listCap l = k)
  have hw0 : w 6 0 = 10 := by rw [hw]; decide
  have hw12 : w 6 1 = 2 ∧ w 6 2 = 1 := ⟨by rw [hw]; decide, by rw [hw]; decide⟩
  have hgt : ∀ k, 3 ≤ k → w 6 k = 0 := fun k _ ↦ w_eq_zero_of_pos_of_lt (by omega) (by omega)
  rw [capDistPoly_eq_sum_w, show Finset.Icc (0 : ℕ) 6 = {0, 1, 2, 3, 4, 5, 6} by decide]
  simp [hw0, hw12.1, hw12.2, hgt 3 (by omega), hgt 4 (by omega), hgt 5 (by omega),
    hgt 6 (by omega), add_assoc]
/-- Integer specialization $b_6(y) = 10 + 2 y + y^2$ in `Polynomial ℤ`. -/
theorem capDistPoly_int_six :
    capDistPoly ℤ 6 = 10 + 2 * Polynomial.X + Polynomial.X ^ 2 := capDistPoly_six ℤ

end Papers.arxiv_2501_09931
