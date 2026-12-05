module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Certain positive $q$-series and inequalities for two-color partitions", arXiv:2507.09276 (v1),
   https://arxiv.org/abs/2507.09276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09276.Defs
public import PaperLib.Combinatorics.Enumerative.ColoredPartition

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Two-Color Partition Models, Generating Functions, and Coefficient Bridges

Combinatorial two-color integer partition models, unsigned and signed complex-analytic generating
functions, and coefficient bridges to $C'(k, m, n)$ and $D'(k, m, n)$ for George E. Andrews and
Mohamed El Bachraoui, *"Certain positive $q$-series and inequalities for two-color partitions"*
(`arXiv:2507.09276v1`), proved under standard Lean axioms.

On the canonical carrier `Combinatorics.ColoredPartition (fun _ ↦ 2) n` (`blueColor = 0`,
`greenColor = 1`), we define the smallest-part statistic $s(\pi)$ (`smallestPart`), the even-part
statistics `evenPartCount` and `evenPartsGtCount`, the odd-smallest-part family
$\mathcal{C}(k, m, n)$ (`oddSmallestPartitions`) with parity counts $C_0, C_1$, and the
even-smallest-part family $\mathcal{D}(k, m, n)$ (`evenSmallestPartitions`) with parity counts
$D_0, D_1$. Via a unified prefix-stripping and color/parity decomposition, we establish both
unsigned and signed generating functions on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for
$k, m \ge 1$, prove $C'(k, m, n) = C_0(k, m, n) - C_1(k, m, n)$ and
$D'(k, m, n) = D_0(k, m, n) - D_1(k, m, n)$, and characterize series positivity by
$C_1 \le C_0$ and $D_1 \le D_0$.

## Main declarations

* `Papers.arxiv_2507_09276.TwoColorPartition`, `Papers.arxiv_2507_09276.blueColor`,
  `Papers.arxiv_2507_09276.greenColor`, `Papers.arxiv_2507_09276.smallestPart`,
  `Papers.arxiv_2507_09276.evenPartCount`, `Papers.arxiv_2507_09276.evenPartsGtCount`:
  two-color partition carrier and statistics, with `smallestPart_pos_of_ne_zero`,
  `exists_mem_parts_smallestPart`, `smallestPart_le_of_mem_parts`, and `smallestPart_eq_iff`.
* `Papers.arxiv_2507_09276.oddSmallestPartitions`, `Papers.arxiv_2507_09276.countC0`,
  `Papers.arxiv_2507_09276.countC1`,
  `Papers.arxiv_2507_09276.hasSum_card_oddSmallestPartitions`,
  `Papers.arxiv_2507_09276.hasSum_countC0_sub_countC1`,
  `Papers.arxiv_2507_09276.coeffC_eq_countC0_sub_countC1`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_iff_countC1_le_countC0`:
  $\mathcal{C}(k, m, n)$, unsigned/signed generating functions, and bridge to `coeffC`.
* `Papers.arxiv_2507_09276.evenSmallestPartitions`, `Papers.arxiv_2507_09276.countD0`,
  `Papers.arxiv_2507_09276.countD1`,
  `Papers.arxiv_2507_09276.hasSum_card_evenSmallestPartitions`,
  `Papers.arxiv_2507_09276.hasSum_countD0_sub_countD1`,
  `Papers.arxiv_2507_09276.coeffD_eq_countD0_sub_countD1`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffD_iff_countD1_le_countD0`:
  $\mathcal{D}(k, m, n)$, unsigned/signed generating functions, and bridge to `coeffD`.

## Source correspondence

Corresponds to Definition 1 (Section 2, lines 156--183, `\eqref{gen C'}`) and Definition 2
(Section 3, lines 267--296, `\eqref{gen D'}`) of
`GEAMELp7positivity.tex`.

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries

namespace Papers.arxiv_2507_09276

/-! ### Canonical two-color partition carrier and statistics -/

/-- A two-color integer partition of $n$, represented via `Combinatorics.ColoredPartition` with
color multiplicity $2$ (blue $= 0$, green $= 1$) at every positive part size. -/
abbrev TwoColorPartition (n : ℕ) : Type := Combinatorics.ColoredPartition (fun _ ↦ 2) n

/-- The blue part color index ($0$) in a two-color partition. -/
def blueColor : ℕ := 0

/-- Definitional unfolding of `blueColor`. -/
@[simp, grind =] theorem blueColor_def : blueColor = 0 := rfl

/-- The green part color index ($1$) in a two-color partition. -/
def greenColor : ℕ := 1

/-- Definitional unfolding of `greenColor`. -/
@[simp, grind =] theorem greenColor_def : greenColor = 1 := rfl

private lemma color_eq_blue_or_green {c : ℕ} (hc : c < 2) : c = blueColor ∨ c = greenColor := by
  rw [blueColor_def, greenColor_def]; omega

/-- A two-color partition of $n$ has empty multiset of parts if and only if $n = 0$. -/
theorem parts_eq_zero_iff {n : ℕ} (π : TwoColorPartition n) : π.parts = 0 ↔ n = 0 :=
  ⟨fun h ↦ by rw [← π.parts_sum, h, Multiset.map_zero, Multiset.sum_zero],
    by rintro rfl; rw [Combinatorics.ColoredPartition.eq_empty π]; rfl⟩

/-- The smallest part size $s(\pi)$ occurring in a two-color partition $\pi$ of $n$, defaulting to
$0$ when $\pi$ is the empty partition of $0$. -/
def smallestPart {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  if h : (π.parts.map Prod.fst).toFinset.Nonempty then
    (π.parts.map Prod.fst).toFinset.min' h
  else 0

/-- Definitional unfolding of `smallestPart`. -/
theorem smallestPart_def {n : ℕ} (π : TwoColorPartition n) :
    smallestPart π = if h : (π.parts.map Prod.fst).toFinset.Nonempty then
      (π.parts.map Prod.fst).toFinset.min' h else 0 := rfl

private lemma smallestPart_eq_min' {n : ℕ} {π : TwoColorPartition n}
    (hne : (π.parts.map Prod.fst).toFinset.Nonempty) :
    smallestPart π = (π.parts.map Prod.fst).toFinset.min' hne := by
  rw [smallestPart_def]; split_ifs; rfl

/-- If $\pi$ has no parts, its `smallestPart` is $0$. -/
@[simp, grind =]
theorem smallestPart_of_parts_eq_zero {n : ℕ} {π : TwoColorPartition n} (h : π.parts = 0) :
    smallestPart π = 0 := by
  rw [smallestPart_def]; split_ifs with hne <;> [exact absurd hne (by simp [h]); rfl]

/-- The unique two-color partition of $0$ has `smallestPart` equal to $0$. -/
@[simp, grind =]
theorem smallestPart_zero (π : TwoColorPartition 0) : smallestPart π = 0 :=
  smallestPart_of_parts_eq_zero ((parts_eq_zero_iff π).mpr rfl)

/-- Every nonempty two-color partition $\pi$ contains $(s(\pi), c)$ for some color $c < 2$. -/
theorem exists_mem_parts_smallestPart {n : ℕ} {π : TwoColorPartition n} (h : π.parts ≠ 0) :
    ∃ c < 2, (smallestPart π, c) ∈ π.parts := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  have hne : (π.parts.map Prod.fst).toFinset.Nonempty :=
    ⟨p.1, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.fst hp)⟩
  have hmem : smallestPart π ∈ (π.parts.map Prod.fst).toFinset := by
    rw [smallestPart_eq_min' hne]; exact Finset.min'_mem _ hne
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨⟨a, c⟩, hq, rfl⟩ := hmem
  exact ⟨c, π.parts_color hq, hq⟩

/-- Every nonempty two-color partition $\pi$ satisfies $0 < s(\pi)$. -/
theorem smallestPart_pos_of_ne_zero {n : ℕ} {π : TwoColorPartition n} (h : π.parts ≠ 0) :
    0 < smallestPart π := by
  obtain ⟨c, _, hc⟩ := exists_mem_parts_smallestPart h
  exact π.parts_pos hc

/-- Every colored part $p \in \pi.\mathrm{parts}$ has size at least $s(\pi)$. -/
theorem smallestPart_le_of_mem_parts {n : ℕ} {π : TwoColorPartition n} {p : ℕ × ℕ}
    (hp : p ∈ π.parts) : smallestPart π ≤ p.1 := by
  have hp_mem : p.1 ∈ (π.parts.map Prod.fst).toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.fst hp)
  rw [smallestPart_eq_min' ⟨p.1, hp_mem⟩]
  exact Finset.min'_le _ p.1 hp_mem

/-- Nonemptiness and smallest-part characterization: $\pi.\mathrm{parts} \ne 0$ and $s(\pi) = s$
hold if and only if $s$ occurs in $\pi$ in some color and every part of $\pi$ has size $\ge s$. -/
theorem ne_zero_and_smallestPart_eq_iff {n : ℕ} (π : TwoColorPartition n) (s : ℕ) :
    (π.parts ≠ 0 ∧ smallestPart π = s) ↔
      (∃ c, (s, c) ∈ π.parts) ∧ ∀ p ∈ π.parts, s ≤ p.1 := by
  constructor
  · rintro ⟨h0, rfl⟩
    obtain ⟨c, _, hc⟩ := exists_mem_parts_smallestPart h0
    exact ⟨⟨c, hc⟩, fun p hp ↦ smallestPart_le_of_mem_parts hp⟩
  · rintro ⟨⟨c, hsc⟩, hle⟩
    have h0 : π.parts ≠ 0 := Multiset.ne_zero_iff_exists_mem.mpr ⟨(s, c), hsc⟩
    obtain ⟨c', _, hc'⟩ := exists_mem_parts_smallestPart h0
    exact ⟨h0, le_antisymm (smallestPart_le_of_mem_parts hsc) (hle _ hc')⟩

/-- For $s > 0$, $s(\pi) = s$ holds if and only if $s$ occurs in $\pi$ in some color and every
part of $\pi$ has size at least $s$. -/
theorem smallestPart_eq_iff {n s : ℕ} (hs : 0 < s) (π : TwoColorPartition n) :
    smallestPart π = s ↔ (∃ c, (s, c) ∈ π.parts) ∧ ∀ p ∈ π.parts, s ≤ p.1 := by
  rw [← ne_zero_and_smallestPart_eq_iff]
  refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, h⟩, And.right⟩
  rw [smallestPart_of_parts_eq_zero h0] at h; omega

/-- Total number of even parts in a two-color partition $\pi$, counted with multiplicity across
both colors. -/
def evenPartCount {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  (π.parts.filter fun p ↦ Even p.1).card

/-- Definitional unfolding of `evenPartCount`. -/
theorem evenPartCount_def {n : ℕ} (π : TwoColorPartition n) :
    evenPartCount π = (π.parts.filter fun p ↦ Even p.1).card := rfl

/-- Total number of even parts strictly greater than $s(\pi)$ in a two-color partition $\pi$,
counted with multiplicity across both colors. -/
def evenPartsGtCount {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  (π.parts.filter fun p ↦ smallestPart π < p.1 ∧ Even p.1).card

/-- Definitional unfolding of `evenPartsGtCount`. -/
theorem evenPartsGtCount_def {n : ℕ} (π : TwoColorPartition n) :
    evenPartsGtCount π = (π.parts.filter fun p ↦ smallestPart π < p.1 ∧ Even p.1).card := rfl

/-! ### Partition families $\mathcal{C}(k, m, n)$ and $\mathcal{D}(k, m, n)$ and parity counts -/

/-- The finite set $\mathcal{C}(k, m, n)$ of nonempty two-color partitions $\pi$ of $n$ in which:
1. the smallest part $s(\pi)$ is odd and occurs at least $m$ times in blue,
2. every even blue part is at least $s(\pi) + (2k - 1)$, and
3. even parts of the same color are distinct. -/
noncomputable def oddSmallestPartitions (k m n : ℕ) : Finset (TwoColorPartition n) :=
  @Finset.filter (TwoColorPartition n)
    (fun π ↦ π.parts ≠ 0 ∧ Odd (smallestPart π) ∧
      m ≤ Multiset.count (smallestPart π, blueColor) π.parts ∧
      (∀ b : ℕ, (b, blueColor) ∈ π.parts → Even b → smallestPart π + (2 * k - 1) ≤ b) ∧
      (∀ a c : ℕ, Even a → Multiset.count (a, c) π.parts ≤ 1))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `oddSmallestPartitions`. -/
theorem oddSmallestPartitions_def (k m n : ℕ) :
    oddSmallestPartitions k m n =
      @Finset.filter (TwoColorPartition n)
        (fun π ↦ π.parts ≠ 0 ∧ Odd (smallestPart π) ∧
          m ≤ Multiset.count (smallestPart π, blueColor) π.parts ∧
          (∀ b : ℕ, (b, blueColor) ∈ π.parts → Even b → smallestPart π + (2 * k - 1) ≤ b) ∧
          (∀ a c : ℕ, Even a → Multiset.count (a, c) π.parts ≤ 1))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `oddSmallestPartitions k m n`. -/
@[simp, grind =]
theorem mem_oddSmallestPartitions {k m n : ℕ} {π : TwoColorPartition n} :
    π ∈ oddSmallestPartitions k m n ↔
      π.parts ≠ 0 ∧ Odd (smallestPart π) ∧
        m ≤ Multiset.count (smallestPart π, blueColor) π.parts ∧
        (∀ b : ℕ, (b, blueColor) ∈ π.parts → Even b → smallestPart π + (2 * k - 1) ≤ b) ∧
        (∀ a c : ℕ, Even a → Multiset.count (a, c) π.parts ≤ 1) := by
  simp only [oddSmallestPartitions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At weight $n = 0$, $\mathcal{C}(k, m, 0)$ is empty. -/
@[simp, grind =]
theorem oddSmallestPartitions_zero_right (k m : ℕ) : oddSmallestPartitions k m 0 = ∅ := by
  ext π; simp [(parts_eq_zero_iff π).mpr rfl]

/-- Number $C_0(k, m, n)$ of partitions in $\mathcal{C}(k, m, n)$ having an even total number of
even parts. -/
noncomputable def countC0 (k m n : ℕ) : ℕ :=
  ((oddSmallestPartitions k m n).filter fun π ↦ Even (evenPartCount π)).card

/-- Definitional unfolding of `countC0`. -/
theorem countC0_def (k m n : ℕ) :
    countC0 k m n =
      ((oddSmallestPartitions k m n).filter fun π ↦ Even (evenPartCount π)).card := rfl

/-- Number $C_1(k, m, n)$ of partitions in $\mathcal{C}(k, m, n)$ having an odd total number of
even parts. -/
noncomputable def countC1 (k m n : ℕ) : ℕ :=
  ((oddSmallestPartitions k m n).filter fun π ↦ Odd (evenPartCount π)).card

/-- Definitional unfolding of `countC1`. -/
theorem countC1_def (k m n : ℕ) :
    countC1 k m n =
      ((oddSmallestPartitions k m n).filter fun π ↦ Odd (evenPartCount π)).card := rfl

/-- Exhaustive parity partition $C_0(k, m, n) + C_1(k, m, n) = |\mathcal{C}(k, m, n)|$. -/
theorem countC0_add_countC1 (k m n : ℕ) :
    countC0 k m n + countC1 k m n = (oddSmallestPartitions k m n).card := by
  rw [countC0_def, countC1_def,
    Finset.filter_congr (s := oddSmallestPartitions k m n) (fun _ _ ↦ Nat.not_even_iff_odd.symm)]
  exact Finset.card_filter_add_card_filter_not _

/-- At weight $n = 0$, $C_0(k, m, 0) = 0$. -/
@[simp, grind =]
theorem countC0_zero_right (k m : ℕ) : countC0 k m 0 = 0 := by simp [countC0_def]

/-- At weight $n = 0$, $C_1(k, m, 0) = 0$. -/
@[simp, grind =]
theorem countC1_zero_right (k m : ℕ) : countC1 k m 0 = 0 := by simp [countC1_def]

/-- The finite set $\mathcal{D}(k, m, n)$ of nonempty two-color partitions $\pi$ of $n$ in which:
1. the smallest part $s(\pi)$ is even, occurs only in blue, and has multiplicity exactly $m$,
2. every even blue part strictly greater than $s(\pi)$ is at least $s(\pi) + 2k$, and
3. even parts strictly greater than $s(\pi)$ of the same color are distinct. -/
noncomputable def evenSmallestPartitions (k m n : ℕ) : Finset (TwoColorPartition n) :=
  @Finset.filter (TwoColorPartition n)
    (fun π ↦ π.parts ≠ 0 ∧ Even (smallestPart π) ∧
      Multiset.count (smallestPart π, blueColor) π.parts = m ∧
      Multiset.count (smallestPart π, greenColor) π.parts = 0 ∧
      (∀ b : ℕ, (b, blueColor) ∈ π.parts → smallestPart π < b → Even b →
        smallestPart π + 2 * k ≤ b) ∧
      (∀ a c : ℕ, smallestPart π < a → Even a → Multiset.count (a, c) π.parts ≤ 1))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `evenSmallestPartitions`. -/
theorem evenSmallestPartitions_def (k m n : ℕ) :
    evenSmallestPartitions k m n =
      @Finset.filter (TwoColorPartition n)
        (fun π ↦ π.parts ≠ 0 ∧ Even (smallestPart π) ∧
          Multiset.count (smallestPart π, blueColor) π.parts = m ∧
          Multiset.count (smallestPart π, greenColor) π.parts = 0 ∧
          (∀ b : ℕ, (b, blueColor) ∈ π.parts → smallestPart π < b → Even b →
            smallestPart π + 2 * k ≤ b) ∧
          (∀ a c : ℕ, smallestPart π < a → Even a → Multiset.count (a, c) π.parts ≤ 1))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `evenSmallestPartitions k m n`. -/
@[simp, grind =]
theorem mem_evenSmallestPartitions {k m n : ℕ} {π : TwoColorPartition n} :
    π ∈ evenSmallestPartitions k m n ↔
      π.parts ≠ 0 ∧ Even (smallestPart π) ∧
        Multiset.count (smallestPart π, blueColor) π.parts = m ∧
        Multiset.count (smallestPart π, greenColor) π.parts = 0 ∧
        (∀ b : ℕ, (b, blueColor) ∈ π.parts → smallestPart π < b → Even b →
          smallestPart π + 2 * k ≤ b) ∧
        (∀ a c : ℕ, smallestPart π < a → Even a → Multiset.count (a, c) π.parts ≤ 1) := by
  simp only [evenSmallestPartitions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At weight $n = 0$, $\mathcal{D}(k, m, 0)$ is empty. -/
@[simp, grind =]
theorem evenSmallestPartitions_zero_right (k m : ℕ) : evenSmallestPartitions k m 0 = ∅ := by
  ext π; simp [(parts_eq_zero_iff π).mpr rfl]

/-- Number $D_0(k, m, n)$ of partitions in $\mathcal{D}(k, m, n)$ having an even number of even
parts strictly greater than $s(\pi)$. -/
noncomputable def countD0 (k m n : ℕ) : ℕ :=
  ((evenSmallestPartitions k m n).filter fun π ↦ Even (evenPartsGtCount π)).card

/-- Definitional unfolding of `countD0`. -/
theorem countD0_def (k m n : ℕ) :
    countD0 k m n =
      ((evenSmallestPartitions k m n).filter fun π ↦ Even (evenPartsGtCount π)).card := rfl

/-- Number $D_1(k, m, n)$ of partitions in $\mathcal{D}(k, m, n)$ having an odd number of even
parts strictly greater than $s(\pi)$. -/
noncomputable def countD1 (k m n : ℕ) : ℕ :=
  ((evenSmallestPartitions k m n).filter fun π ↦ Odd (evenPartsGtCount π)).card

/-- Definitional unfolding of `countD1`. -/
theorem countD1_def (k m n : ℕ) :
    countD1 k m n =
      ((evenSmallestPartitions k m n).filter fun π ↦ Odd (evenPartsGtCount π)).card := rfl

/-- Exhaustive parity partition $D_0(k, m, n) + D_1(k, m, n) = |\mathcal{D}(k, m, n)|$. -/
theorem countD0_add_countD1 (k m n : ℕ) :
    countD0 k m n + countD1 k m n = (evenSmallestPartitions k m n).card := by
  rw [countD0_def, countD1_def,
    Finset.filter_congr (s := evenSmallestPartitions k m n) (fun _ _ ↦ Nat.not_even_iff_odd.symm)]
  exact Finset.card_filter_add_card_filter_not _

/-- At weight $n = 0$, $D_0(k, m, 0) = 0$. -/
@[simp, grind =]
theorem countD0_zero_right (k m : ℕ) : countD0 k m 0 = 0 := by simp [countD0_def]

/-- At weight $n = 0$, $D_1(k, m, 0) = 0$. -/
@[simp, grind =]
theorem countD1_zero_right (k m : ℕ) : countD1 k m 0 = 0 := by simp [countD1_def]

/-! ### Unified fiber decomposition into distinct even sets and 2-color odd partitions -/

private lemma sum_neg_one_pow_eq_sub_card {α : Type*} (F : Finset α) (stat : α → ℕ) :
    (∑ x ∈ F, (-1 : ℤ) ^ stat x) =
      ((F.filter fun x ↦ Even (stat x)).card : ℤ) -
        ((F.filter fun x ↦ Odd (stat x)).card : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x ↦ Even (stat x)),
    Finset.filter_congr (s := F) (fun _ _ ↦ Nat.not_even_iff_odd)]
  have hev : (∑ x ∈ F.filter (fun x ↦ Even (stat x)), (-1 : ℤ) ^ stat x) =
      ((F.filter fun x ↦ Even (stat x)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow]; simp
  have hod : (∑ x ∈ F.filter (fun x ↦ Odd (stat x)), (-1 : ℤ) ^ stat x) =
      -((F.filter fun x ↦ Odd (stat x)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow]; simp
  rw [hev, hod, sub_eq_add_neg]

private def distinctEvenFinsets (b w : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc (2 * b) w).filter Even).powerset).filter fun S ↦ S.sum id = w

private lemma mem_distinctEvenFinsets {b w : ℕ} {S : Finset ℕ} :
    S ∈ distinctEvenFinsets b w ↔ (∀ x ∈ S, 2 * b ≤ x ∧ Even x) ∧ S.sum id = w := by
  simp only [distinctEvenFinsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Icc]
  refine ⟨fun ⟨hsub, hsum⟩ ↦ ⟨fun x hx ↦ ⟨(hsub hx).1.1, (hsub hx).2⟩, hsum⟩,
    fun ⟨hge, hsum⟩ ↦ ⟨fun x hx ↦ ⟨⟨(hge x hx).1, ?_⟩, (hge x hx).2⟩, hsum⟩⟩
  exact hsum ▸ Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx

private lemma card_distinctEvenFinsets_le {b : ℕ} (hb : 0 < b) (w : ℕ) :
    (distinctEvenFinsets b w).card ≤ Combinatorics.weightedPartitionCount (fun _ ↦ 1) w := by
  rw [← Combinatorics.card_coloredPartition (fun _ ↦ 1) w, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun S : {S // S ∈ distinctEvenFinsets b w} ↦
      { parts := S.1.val.map (·, 0)
        parts_pos := fun hp ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
          have := ((mem_distinctEvenFinsets.mp S.2).1 x hx).1; omega
        parts_color := fun hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact Nat.zero_lt_one
        parts_sum := by rw [Multiset.map_map]; simpa using (mem_distinctEvenFinsets.mp S.2).2 })
    fun S₁ S₂ h ↦ by
      have hp := congrArg (fun Λ ↦ Λ.parts.map Prod.fst) h
      simp only [Multiset.map_map, Function.comp_def, Multiset.map_id'] at hp
      exact Subtype.ext (Finset.val_inj.mp hp)

private def distinctEvenWeightSeries (ε : ℤ) (b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun w ↦ ∑ S ∈ distinctEvenFinsets b w, ε ^ S.card

private lemma coeff_distinctEvenWeightSeries (ε : ℤ) (b w : ℕ) :
    PowerSeries.coeff w (distinctEvenWeightSeries ε b) =
      ∑ S ∈ distinctEvenFinsets b w, ε ^ S.card :=
  PowerSeries.coeff_mk w _

private lemma abs_coeff_distinctEvenWeightSeries_le {ε : ℤ} (hε : |ε| ≤ 1) {b : ℕ} (hb : 0 < b)
    (w : ℕ) :
    |PowerSeries.coeff w (distinctEvenWeightSeries ε b)| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) w : ℤ) := by
  rw [coeff_distinctEvenWeightSeries]
  calc |∑ S ∈ distinctEvenFinsets b w, ε ^ S.card|
      ≤ ∑ S ∈ distinctEvenFinsets b w, |ε ^ S.card| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ distinctEvenFinsets b w, (1 : ℤ) :=
        Finset.sum_le_sum fun S _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ε) hε
    _ ≤ (Combinatorics.weightedPartitionCount (fun _ ↦ 1) w : ℤ) := by
        simpa using card_distinctEvenFinsets_le hb w

private lemma abs_coeff_mul_le_add_weight {F G : PowerSeries ℤ} {c₁ c₂ : ℕ}
    (hF : ∀ u : ℕ,
      |PowerSeries.coeff u F| ≤ (Combinatorics.weightedPartitionCount (fun _ ↦ c₁) u : ℤ))
    (hG : ∀ v : ℕ,
      |PowerSeries.coeff v G| ≤ (Combinatorics.weightedPartitionCount (fun _ ↦ c₂) v : ℤ))
    (d : ℕ) :
    |PowerSeries.coeff d (F * G)| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ c₁ + c₂) d : ℤ) := by
  rw [← PowerSeries.coeff_weightedPartitionSeries ℤ (fun _ ↦ c₁ + c₂) d,
    PowerSeries.weightedPartitionSeries_add ℤ (fun _ ↦ c₁) (fun _ ↦ c₂),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
  rw [abs_mul, PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_weightedPartitionSeries]
  exact mul_le_mul (hF uv.1) (hG uv.2) (abs_nonneg _) (Int.natCast_nonneg _)

private lemma abs_coeff_signed_core_le {ε : ℤ} (hε : |ε| ≤ 1) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (r d : ℕ) :
    |PowerSeries.coeff d
        (distinctEvenWeightSeries ε b₁ * distinctEvenWeightSeries ε b₂ * invOddStepProdSq r)| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 4) d : ℤ) :=
  abs_coeff_mul_le_add_weight (c₁ := 2) (c₂ := 2)
    (abs_coeff_mul_le_add_weight (c₁ := 1) (c₂ := 1)
      (abs_coeff_distinctEvenWeightSeries_le hε hb₁)
      (abs_coeff_distinctEvenWeightSeries_le hε hb₂))
    (abs_coeff_invOddStepProdSq_le r) d

private def oddAlpha (r t : ℕ) : ℕ := if 2 * r + 1 ≤ t ∧ Odd t then 2 else 0

private lemma lt_oddAlpha_iff {r t c : ℕ} :
    c < oddAlpha r t ↔ 2 * r + 1 ≤ t ∧ Odd t ∧ c < 2 := by
  dsimp only [oddAlpha]; split_ifs with h
  · exact ⟨fun hc ↦ ⟨h.1, h.2, hc⟩, fun ⟨_, _, hc⟩ ↦ hc⟩
  · exact ⟨fun hc ↦ absurd hc (Nat.not_lt_zero c), fun ⟨h1, h2, _⟩ ↦ absurd ⟨h1, h2⟩ h⟩

private noncomputable def evenOnlyPartitions (b₁ b₂ u : ℕ) : Finset (TwoColorPartition u) :=
  @Finset.filter (TwoColorPartition u)
    (fun ρ ↦ (∀ p ∈ ρ.parts, Even p.1) ∧
      (∀ a : ℕ, (a, greenColor) ∈ ρ.parts → 2 * b₁ ≤ a) ∧
      (∀ a : ℕ, (a, blueColor) ∈ ρ.parts → 2 * b₂ ≤ a) ∧
      (∀ a c : ℕ, Multiset.count (a, c) ρ.parts ≤ 1))
    (Classical.decPred _) Finset.univ

private lemma mem_evenOnlyPartitions {b₁ b₂ u : ℕ} {ρ : TwoColorPartition u} :
    ρ ∈ evenOnlyPartitions b₁ b₂ u ↔
      (∀ p ∈ ρ.parts, Even p.1) ∧
        (∀ a : ℕ, (a, greenColor) ∈ ρ.parts → 2 * b₁ ≤ a) ∧
        (∀ a : ℕ, (a, blueColor) ∈ ρ.parts → 2 * b₂ ≤ a) ∧
        (∀ a c : ℕ, Multiset.count (a, c) ρ.parts ≤ 1) := by
  simp only [evenOnlyPartitions, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma count_val_map_color (S : Finset ℕ) (c₀ a c : ℕ) :
    Multiset.count (a, c) (S.val.map (·, c₀)) = if a ∈ S ∧ c = c₀ then 1 else 0 := by
  have hnodup : (S.val.map (·, c₀)).Nodup := S.nodup.map fun _ _ h ↦ (Prod.mk.inj h).1
  by_cases h : a ∈ S ∧ c = c₀
  · rcases h with ⟨ha, rfl⟩
    rw [ite_eq_left ⟨ha, rfl⟩]
    exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup (a, c))
      (Multiset.count_pos.mpr (Multiset.mem_map_of_mem (·, c) ha))
  · rw [ite_eq_right h]
    refine Multiset.count_eq_zero.mpr fun hmem ↦ h ?_
    obtain ⟨x, hx, heq⟩ := Multiset.mem_map.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hx, rfl⟩

private def colorSet (c₀ : ℕ) {u : ℕ} (ρ : TwoColorPartition u) : Finset ℕ :=
  ((ρ.parts.filter fun p ↦ p.2 = c₀).map Prod.fst).toFinset

private lemma mem_colorSet {c₀ u a : ℕ} {ρ : TwoColorPartition u} :
    a ∈ colorSet c₀ ρ ↔ (a, c₀) ∈ ρ.parts := by
  simp only [colorSet, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a', c', ⟨hm, hc'⟩, ha'⟩ ↦ ha' ▸ hc' ▸ hm, fun hm ↦ ⟨a, c₀, ⟨hm, rfl⟩, rfl⟩⟩

private lemma parts_eq_green_add_blue_of_evenOnly {b₁ b₂ u : ℕ} {ρ : TwoColorPartition u}
    (hρ : ρ ∈ evenOnlyPartitions b₁ b₂ u) :
    (colorSet greenColor ρ).val.map (·, greenColor) +
      (colorSet blueColor ρ).val.map (·, blueColor) = ρ.parts := by
  obtain ⟨_, _, _, hcnt⟩ := mem_evenOnlyPartitions.mp hρ
  rw [Multiset.ext]; rintro ⟨a, c⟩
  rw [Multiset.count_add, count_val_map_color, count_val_map_color]
  by_cases hc : c < 2
  · rcases color_eq_blue_or_green hc with rfl | rfl
    · have hne : blueColor ≠ greenColor := by decide
      simp only [hne, and_false, ↓reduceIte, zero_add, and_true, mem_colorSet]
      by_cases hm : (a, blueColor) ∈ ρ.parts
      · rw [ite_eq_left hm]; exact le_antisymm (Multiset.count_pos.mpr hm) (hcnt a blueColor)
      · rw [ite_eq_right hm, Multiset.count_eq_zero.mpr hm]
    · have hne : greenColor ≠ blueColor := by decide
      simp only [hne, and_false, ↓reduceIte, add_zero, and_true, mem_colorSet]
      by_cases hm : (a, greenColor) ∈ ρ.parts
      · rw [ite_eq_left hm]; exact le_antisymm (Multiset.count_pos.mpr hm) (hcnt a greenColor)
      · rw [ite_eq_right hm, Multiset.count_eq_zero.mpr hm]
  · have hnot : (a, c) ∉ ρ.parts := fun hm ↦ hc (ρ.parts_color hm)
    have hne₁ : c ≠ 1 := by omega
    have hne₂ : c ≠ 0 := by omega
    simp [greenColor_def, blueColor_def, hne₁, hne₂, Multiset.count_eq_zero.mpr hnot]

private lemma sum_evenOnlyPartitions_eq_coeff_mul (ε : ℤ) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (u : ℕ) :
    (∑ ρ ∈ evenOnlyPartitions b₁ b₂ u, ε ^ (evenPartCount ρ)) =
      PowerSeries.coeff u (distinctEvenWeightSeries ε b₁ * distinctEvenWeightSeries ε b₂) := by
  rw [PowerSeries.coeff_mul]; simp_rw [coeff_distinctEvenWeightSeries]
  have hmaps : ∀ ρ ∈ evenOnlyPartitions b₁ b₂ u,
      ((colorSet greenColor ρ).sum id, (colorSet blueColor ρ).sum id) ∈
        Finset.antidiagonal u := fun ρ hρ ↦ by
    have hs := congrArg (fun m : Multiset (ℕ × ℕ) ↦ (m.map Prod.fst).sum)
      (parts_eq_green_add_blue_of_evenOnly hρ)
    rw [Finset.mem_antidiagonal]; simpa [Multiset.map_add, Multiset.map_map, ρ.parts_sum] using hs
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨u₁, u₂⟩ huv ↦ ?_
  dsimp only at huv ⊢
  rw [Finset.mem_antidiagonal] at huv
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun ρ _ ↦ (colorSet greenColor ρ, colorSet blueColor ρ))
    (fun ρ hρ ↦ ?_) (fun ρ₁ hρ₁ ρ₂ hρ₂ heq ↦ ?_) (fun ⟨S₁, S₂⟩ hS ↦ ?_) (fun ρ hρ ↦ ?_)
  · obtain ⟨hρ_mem, hsums⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hu₁, hu₂⟩ := Prod.mk.inj hsums
    obtain ⟨hev, hg_ge, hb_ge, _⟩ := mem_evenOnlyPartitions.mp hρ_mem
    refine Finset.mem_product.mpr
      ⟨mem_distinctEvenFinsets.mpr ⟨fun x hx ↦ ⟨hg_ge x (mem_colorSet.mp hx),
        hev _ (mem_colorSet.mp hx)⟩, hu₁⟩,
       mem_distinctEvenFinsets.mpr ⟨fun x hx ↦ ⟨hb_ge x (mem_colorSet.mp hx),
        hev _ (mem_colorSet.mp hx)⟩, hu₂⟩⟩
  · obtain ⟨hS₁, hS₂⟩ := Prod.mk.inj heq
    ext1; rw [← parts_eq_green_add_blue_of_evenOnly (Finset.mem_filter.mp hρ₁).1,
      ← parts_eq_green_add_blue_of_evenOnly (Finset.mem_filter.mp hρ₂).1, hS₁, hS₂]
  · obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hS
    obtain ⟨hS₁_ge, hS₁_sum⟩ := mem_distinctEvenFinsets.mp hS₁
    obtain ⟨hS₂_ge, hS₂_sum⟩ := mem_distinctEvenFinsets.mp hS₂
    let ρ : TwoColorPartition u :=
      { parts := S₁.val.map (·, greenColor) + S₂.val.map (·, blueColor)
        parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim
          (fun h ↦ by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h; have := (hS₁_ge x hx).1; omega)
          (fun h ↦ by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h; have := (hS₂_ge x hx).1; omega)
        parts_color := fun hp ↦ (Multiset.mem_add.mp hp).elim
          (fun h ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h; simp)
          (fun h ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h; simp)
        parts_sum := by
          simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Multiset.map_id',
            Multiset.sum_add, Finset.sum_val, hS₁_sum, hS₂_sum, huv] }
    have hrec₁ : colorSet greenColor ρ = S₁ := by
      ext x; rw [mem_colorSet, ← Multiset.count_pos]
      dsimp only [ρ]; rw [Multiset.count_add, count_val_map_color, count_val_map_color]
      simp only [greenColor_def, blueColor_def]; split_ifs <;> simp_all
    have hrec₂ : colorSet blueColor ρ = S₂ := by
      ext x; rw [mem_colorSet, ← Multiset.count_pos]
      dsimp only [ρ]; rw [Multiset.count_add, count_val_map_color, count_val_map_color]
      simp only [greenColor_def, blueColor_def]; split_ifs <;> simp_all
    have hρ_mem : ρ ∈ evenOnlyPartitions b₁ b₂ u := by
      refine mem_evenOnlyPartitions.mpr ⟨fun p hp ↦ ?_,
        fun a ha ↦ (hS₁_ge a (hrec₁ ▸ mem_colorSet.mpr ha)).1,
        fun a ha ↦ (hS₂_ge a (hrec₂ ▸ mem_colorSet.mpr ha)).1, fun a c ↦ ?_⟩
      · rcases Multiset.mem_add.mp hp with hp₁ | hp₂
        · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp₁; exact (hS₁_ge x hx).2
        · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp₂; exact (hS₂_ge x hx).2
      · dsimp only [ρ]; rw [Multiset.count_add, count_val_map_color, count_val_map_color]
        have hne : ¬(c = greenColor ∧ c = blueColor) := by rw [greenColor_def, blueColor_def]; omega
        split_ifs <;> omega
    exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ_mem, by rw [hrec₁, hrec₂, hS₁_sum, hS₂_sum]⟩,
      Prod.ext hrec₁ hrec₂⟩
  · have hρ_mem := (Finset.mem_filter.mp hρ).1
    rw [evenPartCount_def, Multiset.filter_eq_self.mpr (mem_evenOnlyPartitions.mp hρ_mem).1,
      ← parts_eq_green_add_blue_of_evenOnly hρ_mem, Multiset.card_add, Multiset.card_map,
      Multiset.card_map]
    exact pow_add ε _ _

private noncomputable def remainderPartitions (b₁ b₂ r w : ℕ) : Finset (TwoColorPartition w) :=
  @Finset.filter (TwoColorPartition w)
    (fun ρ ↦ (∀ p ∈ ρ.parts, Odd p.1 → 2 * r + 1 ≤ p.1) ∧
      (∀ a : ℕ, (a, greenColor) ∈ ρ.parts → Even a → 2 * b₁ ≤ a) ∧
      (∀ a : ℕ, (a, blueColor) ∈ ρ.parts → Even a → 2 * b₂ ≤ a) ∧
      (∀ a c : ℕ, Even a → Multiset.count (a, c) ρ.parts ≤ 1))
    (Classical.decPred _) Finset.univ

private lemma mem_remainderPartitions {b₁ b₂ r w : ℕ} {ρ : TwoColorPartition w} :
    ρ ∈ remainderPartitions b₁ b₂ r w ↔
      (∀ p ∈ ρ.parts, Odd p.1 → 2 * r + 1 ≤ p.1) ∧
        (∀ a : ℕ, (a, greenColor) ∈ ρ.parts → Even a → 2 * b₁ ≤ a) ∧
        (∀ a : ℕ, (a, blueColor) ∈ ρ.parts → Even a → 2 * b₂ ≤ a) ∧
        (∀ a c : ℕ, Even a → Multiset.count (a, c) ρ.parts ≤ 1) := by
  simp only [remainderPartitions, Finset.mem_filter, Finset.mem_univ, true_and]

private def evenOddWeightPair {w : ℕ} (ρ : TwoColorPartition w) : ℕ × ℕ :=
  (((ρ.parts.filter fun p ↦ Even p.1).map Prod.fst).sum,
    ((ρ.parts.filter fun p ↦ ¬Even p.1).map Prod.fst).sum)

private lemma sum_remainderPartitions_eq_coeff (ε : ℤ) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (r w : ℕ) :
    (∑ ρ ∈ remainderPartitions b₁ b₂ r w, ε ^ (evenPartCount ρ)) =
      PowerSeries.coeff w
        (distinctEvenWeightSeries ε b₁ * distinctEvenWeightSeries ε b₂ * invOddStepProdSq r) := by
  rw [PowerSeries.coeff_mul]
  have hmaps : ∀ ρ ∈ remainderPartitions b₁ b₂ r w,
      evenOddWeightPair ρ ∈ Finset.antidiagonal w := fun ρ _ ↦ by
    rw [Finset.mem_antidiagonal, evenOddWeightPair, ← Multiset.sum_add, ← Multiset.map_add,
      Multiset.filter_add_not, ρ.parts_sum]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  dsimp only at huv ⊢
  rw [Finset.mem_antidiagonal] at huv
  rw [← sum_evenOnlyPartitions_eq_coeff_mul ε hb₁ hb₂ u, coeff_invOddStepProdSq_eq]
  change _ = (∑ ρ_e ∈ evenOnlyPartitions b₁ b₂ u, ε ^ (evenPartCount ρ_e)) *
    (Combinatorics.weightedPartitionCount (oddAlpha r) v : ℤ)
  rw [← Combinatorics.card_coloredPartition (oddAlpha r) v, ← Finset.card_univ]
  have hprod_sum :
      (∑ ρ_e ∈ evenOnlyPartitions b₁ b₂ u, ε ^ (evenPartCount ρ_e)) *
          ((Finset.univ : Finset (Combinatorics.ColoredPartition (oddAlpha r) v)).card : ℤ) =
        ∑ z ∈ evenOnlyPartitions b₁ b₂ u ×ˢ
          (Finset.univ : Finset (Combinatorics.ColoredPartition (oddAlpha r) v)),
          ε ^ (evenPartCount z.1) := by
    rw [Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hprod_sum]
  refine Finset.sum_bij
    (fun ρ hρ ↦
      have hfilt := Finset.mem_filter.mp hρ
      have hrem := mem_remainderPartitions.mp hfilt.1
      have hpair := Prod.mk.inj hfilt.2
      ( { parts := ρ.parts.filter fun p ↦ Even p.1
          parts_pos := fun hp ↦ ρ.parts_pos (Multiset.mem_of_mem_filter hp)
          parts_color := fun hp ↦ ρ.parts_color (Multiset.mem_of_mem_filter hp)
          parts_sum := hpair.1 },
        { parts := ρ.parts.filter fun p ↦ ¬Even p.1
          parts_pos := fun hp ↦ ρ.parts_pos (Multiset.mem_of_mem_filter hp)
          parts_color := fun hp ↦ by
            obtain ⟨hp_mem, hp_ne⟩ := Multiset.mem_filter.mp hp
            have hp_odd : Odd _ := Nat.not_even_iff_odd.mp hp_ne
            exact lt_oddAlpha_iff.mpr ⟨hrem.1 _ hp_mem hp_odd, hp_odd, ρ.parts_color hp_mem⟩
          parts_sum := hpair.2 } ))
    (fun ρ hρ ↦ ?_) (fun ρ₁ _ ρ₂ _ heq ↦ ?_) (fun ⟨ρ_e, Λ_o⟩ hz ↦ ?_) (fun ρ _ ↦ ?_)
  · obtain ⟨hρ_mem, _⟩ := Finset.mem_filter.mp hρ
    obtain ⟨_, hg, hb, hcnt⟩ := mem_remainderPartitions.mp hρ_mem
    refine Finset.mem_product.mpr ⟨mem_evenOnlyPartitions.mpr
      ⟨fun _ hp ↦ (Multiset.mem_filter.mp hp).2, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a c ↦ ?_⟩,
      Finset.mem_univ _⟩
    · obtain ⟨hm, hev⟩ := Multiset.mem_filter.mp ha; exact hg a hm hev
    · obtain ⟨hm, hev⟩ := Multiset.mem_filter.mp ha; exact hb a hm hev
    · dsimp only; rw [Multiset.count_filter]; split_ifs with hev
      · exact hcnt a c hev
      · exact Nat.zero_le 1
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hm_e := congrArg Combinatorics.ColoredPartition.parts h1
    have hm_o := congrArg Combinatorics.ColoredPartition.parts h2
    dsimp only at hm_e hm_o; ext1
    rw [← Multiset.filter_add_not (fun p : ℕ × ℕ ↦ Even p.1) ρ₁.parts,
      ← Multiset.filter_add_not (fun p : ℕ × ℕ ↦ Even p.1) ρ₂.parts, hm_e, hm_o]
  · obtain ⟨hρ_e, _⟩ := Finset.mem_product.mp hz
    obtain ⟨hev_e, hg_e, hb_e, hcnt_e⟩ := mem_evenOnlyPartitions.mp hρ_e
    let ρ : TwoColorPartition w :=
      { parts := ρ_e.parts + Λ_o.parts
        parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim ρ_e.parts_pos Λ_o.parts_pos
        parts_color := fun hp ↦ (Multiset.mem_add.mp hp).elim ρ_e.parts_color
          fun h ↦ (lt_oddAlpha_iff.mp (Λ_o.parts_color h)).2.2
        parts_sum := by
          rw [Multiset.map_add, Multiset.sum_add, ρ_e.parts_sum, Λ_o.parts_sum, huv] }
    have hfilt_e : ρ.parts.filter (fun p ↦ Even p.1) = ρ_e.parts := by
      dsimp only [ρ]
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hev_e,
        Multiset.filter_eq_nil.mpr (fun p hp hev ↦
          Nat.not_even_iff_odd.mpr (lt_oddAlpha_iff.mp (Λ_o.parts_color hp)).2.1 hev), add_zero]
    have hfilt_o : ρ.parts.filter (fun p ↦ ¬Even p.1) = Λ_o.parts := by
      dsimp only [ρ]
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun p hp hne ↦ hne (hev_e p hp)),
        Multiset.filter_eq_self.mpr (fun p hp ↦
          Nat.not_even_iff_odd.mpr (lt_oddAlpha_iff.mp (Λ_o.parts_color hp)).2.1), zero_add]
    have hρ_mem : ρ ∈ remainderPartitions b₁ b₂ r w := by
      refine mem_remainderPartitions.mpr ⟨fun p hp hodd ↦ ?_, fun a ha hev ↦ ?_,
        fun a ha hev ↦ ?_, fun a c hev ↦ ?_⟩
      · rcases Multiset.mem_add.mp hp with hp_e | hp_o
        · exact absurd (hev_e p hp_e) (Nat.not_even_iff_odd.mpr hodd)
        · exact (lt_oddAlpha_iff.mp (Λ_o.parts_color hp_o)).1
      · rcases Multiset.mem_add.mp ha with ha_e | ha_o
        · exact hg_e a ha_e
        · exact absurd hev
            (Nat.not_even_iff_odd.mpr (lt_oddAlpha_iff.mp (Λ_o.parts_color ha_o)).2.1)
      · rcases Multiset.mem_add.mp ha with ha_e | ha_o
        · exact hb_e a ha_e
        · exact absurd hev
            (Nat.not_even_iff_odd.mpr (lt_oddAlpha_iff.mp (Λ_o.parts_color ha_o)).2.1)
      · have hcnt_eq := congrArg (Multiset.count (a, c)) hfilt_e
        rw [Multiset.count_filter, ite_eq_left hev] at hcnt_eq
        exact hcnt_eq ▸ hcnt_e a c
    have hpair : evenOddWeightPair ρ = (u, v) := by
      rw [evenOddWeightPair, hfilt_e, hfilt_o, ρ_e.parts_sum, Λ_o.parts_sum]
    exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ_mem, hpair⟩,
      Prod.ext (Combinatorics.ColoredPartition.ext hfilt_e)
        (Combinatorics.ColoredPartition.ext hfilt_o)⟩
  · dsimp only [evenPartCount]; rw [Multiset.filter_filter]; simp

/-! ### Prefix-stripping helpers and fiber identities for $\mathcal{C}$ and $\mathcal{D}$ -/

private lemma replicate_le_iff_le_count {m : ℕ} {p : ℕ × ℕ} {M : Multiset (ℕ × ℕ)} :
    Multiset.replicate m p ≤ M ↔ m ≤ Multiset.count p M := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h ↦ by simpa using h p, fun hm q ↦ ?_⟩
  rw [Multiset.count_replicate]
  split_ifs with h
  · exact h ▸ hm
  · exact Nat.zero_le _

private lemma mul_le_of_le_count {n m s₀ c : ℕ} {π : TwoColorPartition n}
    (hcnt : m ≤ Multiset.count (s₀, c) π.parts) : m * s₀ ≤ n := by
  have hs := congrArg (fun x : Multiset (ℕ × ℕ) ↦ (x.map Prod.fst).sum)
    (Multiset.sub_add_cancel (replicate_le_iff_le_count.mpr hcnt))
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, π.parts_sum] at hs
  omega

private def stripBluePrefix {N m s₀ : ℕ} (π : TwoColorPartition N)
    (hcnt : m ≤ Multiset.count (s₀, blueColor) π.parts) : TwoColorPartition (N - m * s₀) where
  parts := π.parts - Multiset.replicate m (s₀, blueColor)
  parts_pos hp := π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
  parts_color hp := π.parts_color (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
  parts_sum := by
    have hs := congrArg (fun x : Multiset (ℕ × ℕ) ↦ (x.map Prod.fst).sum)
      (Multiset.sub_add_cancel (replicate_le_iff_le_count.mpr hcnt))
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul, π.parts_sum] at hs
    omega

private def prependBluePrefix {N m s₀ : ℕ} (hs₀ : 0 < s₀) (hle : m * s₀ ≤ N)
    (ρ : TwoColorPartition (N - m * s₀)) : TwoColorPartition N where
  parts := Multiset.replicate m (s₀, blueColor) + ρ.parts
  parts_pos hp := (Multiset.mem_add.mp hp).elim
    (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; exact hs₀) ρ.parts_pos
  parts_color hp := (Multiset.mem_add.mp hp).elim
    (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; simp) ρ.parts_color
  parts_sum := by
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul, ρ.parts_sum, Nat.add_sub_of_le hle]

private lemma stripBluePrefix_inj {N m s₀ : ℕ} {π₁ π₂ : TwoColorPartition N}
    (hc₁ : m ≤ Multiset.count (s₀, blueColor) π₁.parts)
    (hc₂ : m ≤ Multiset.count (s₀, blueColor) π₂.parts)
    (heq : stripBluePrefix π₁ hc₁ = stripBluePrefix π₂ hc₂) : π₁ = π₂ := by
  have hp := congrArg Combinatorics.ColoredPartition.parts heq
  dsimp only [stripBluePrefix] at hp; ext1
  rw [← Multiset.sub_add_cancel (replicate_le_iff_le_count.mpr hc₁),
    ← Multiset.sub_add_cancel (replicate_le_iff_le_count.mpr hc₂), hp]

private lemma sum_oddSmallestPartitions_fiber_eq (ε : ℤ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (j N : ℕ) :
    (∑ π ∈ (oddSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 1),
        ε ^ (evenPartCount π)) =
      PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * j + 1)) *
          (distinctEvenWeightSeries ε (j + 1) * distinctEvenWeightSeries ε (j + k) *
            invOddStepProdSq j)) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : m * (2 * j + 1) ≤ N
  · rw [ite_eq_left hle,
      ← sum_remainderPartitions_eq_coeff ε (Nat.succ_pos j) (by omega) j (N - m * (2 * j + 1))]
    have hcnt_of : ∀ {π : TwoColorPartition N},
        π ∈ (oddSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 1) →
          m ≤ Multiset.count (2 * j + 1, blueColor) π.parts := fun hπ ↦ by
      obtain ⟨h1, hs⟩ := Finset.mem_filter.mp hπ
      have hc := (mem_oddSmallestPartitions.mp h1).2.2.1; rwa [hs] at hc
    refine Finset.sum_bij (fun π hπ ↦ stripBluePrefix π (hcnt_of hπ))
      (fun π hπ ↦ ?_) (fun _ hπ₁ _ hπ₂ h ↦ stripBluePrefix_inj (hcnt_of hπ₁) (hcnt_of hπ₂) h)
      (fun ρ hρ ↦ ?_) (fun π hπ ↦ ?_)
    · obtain ⟨hπ_mem, hs_eq⟩ := Finset.mem_filter.mp hπ
      obtain ⟨_, _, _, hb_ge, hcnt⟩ := mem_oddSmallestPartitions.mp hπ_mem
      refine mem_remainderPartitions.mpr ⟨fun p hp _ ↦ ?_, fun a ha hev ↦ ?_,
        fun a ha hev ↦ ?_, fun a c hev ↦ ?_⟩
      · have := smallestPart_le_of_mem_parts (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
        omega
      · have := smallestPart_le_of_mem_parts (Multiset.mem_of_le (Multiset.sub_le_self ..) ha)
        obtain ⟨_, rfl⟩ := hev; omega
      · have := hb_ge a (Multiset.mem_of_le (Multiset.sub_le_self ..) ha) hev; omega
      · exact (Multiset.count_le_of_le _ (Multiset.sub_le_self ..)).trans (hcnt a c hev)
    · obtain ⟨ho_ge, hg_ge, hb_ge, hcnt⟩ := mem_remainderPartitions.mp hρ
      let π := prependBluePrefix (Nat.succ_pos (2 * j)) hle ρ
      have hs₀_mem : (2 * j + 1, blueColor) ∈ π.parts :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm.ne', rfl⟩))
      have hall_ge : ∀ p ∈ π.parts, 2 * j + 1 ≤ p.1 := fun ⟨a, c⟩ hp ↦ by
        rcases Multiset.mem_add.mp hp with hp_p | hp_r
        · rw [(Multiset.mem_replicate.mp hp_p).2]
        · rcases Nat.even_or_odd a with hev | hod
          · rcases color_eq_blue_or_green (ρ.parts_color hp_r) with rfl | rfl
            · have := hb_ge a hp_r hev; omega
            · have := hg_ge a hp_r hev; omega
          · exact ho_ge (a, c) hp_r hod
      obtain ⟨hπ_ne, hs_eq⟩ := (ne_zero_and_smallestPart_eq_iff π (2 * j + 1)).mpr
        ⟨⟨blueColor, hs₀_mem⟩, hall_ge⟩
      have hπ_mem : π ∈ oddSmallestPartitions k m N := by
        refine mem_oddSmallestPartitions.mpr ⟨hπ_ne, hs_eq ▸ ⟨j, rfl⟩, ?_,
          fun b hb hev ↦ ?_, fun a c hev ↦ ?_⟩
        · rw [hs_eq]; dsimp only [π, prependBluePrefix]
          rw [Multiset.count_add, Multiset.count_replicate_self]; omega
        · rcases Multiset.mem_add.mp hb with hb_p | hb_r
          · have hb_eq : b = 2 * j + 1 := (Prod.mk.inj (Multiset.mem_replicate.mp hb_p).2).1
            exact absurd (hb_eq ▸ hev) (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)
          · have := hb_ge b hb_r hev; rw [hs_eq]; omega
        · dsimp only [π, prependBluePrefix]
          have hne : (2 * j + 1, blueColor) ≠ (a, c) := fun h ↦
            Nat.not_even_iff_odd.mpr ⟨j, rfl⟩ ((Prod.mk.inj h).1 ▸ hev)
          rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, zero_add]
          exact hcnt a c hev
      refine ⟨π, Finset.mem_filter.mpr ⟨hπ_mem, hs_eq⟩, ?_⟩
      ext1; dsimp only [stripBluePrefix, π, prependBluePrefix]
      rw [Multiset.add_comm, Multiset.add_sub_cancel_right]
    · have hle_p := replicate_le_iff_le_count.mpr (hcnt_of hπ)
      have hp_filt : (Multiset.replicate m (2 * j + 1, blueColor)).filter (fun p ↦ Even p.1) = 0 :=
        Multiset.filter_eq_nil.mpr fun p hp hev ↦ by
          rw [(Multiset.mem_replicate.mp hp).2] at hev
          exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩ hev
      have heq_cnt : evenPartCount π = evenPartCount (stripBluePrefix π (hcnt_of hπ)) := by
        rw [evenPartCount_def, evenPartCount_def]; dsimp only [stripBluePrefix]
        conv_lhs => rw [← Multiset.sub_add_cancel hle_p]
        rw [Multiset.filter_add, hp_filt, add_zero]
      rw [heq_cnt]
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun π hπ ↦ absurd ?_ hle
    obtain ⟨hπ_mem, hs_eq⟩ := Finset.mem_filter.mp hπ
    have hc := (mem_oddSmallestPartitions.mp hπ_mem).2.2.1; rw [hs_eq] at hc
    exact mul_le_of_le_count hc

private lemma sum_oddSmallestPartitions_eq (ε : ℤ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (N : ℕ) :
    (∑ π ∈ oddSmallestPartitions k m N, ε ^ (evenPartCount π)) =
      ∑ j ∈ Finset.range (N + 1),
        PowerSeries.coeff N
          ((PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * j + 1)) *
            (distinctEvenWeightSeries ε (j + 1) * distinctEvenWeightSeries ε (j + k) *
              invOddStepProdSq j)) := by
  have hmaps : ∀ π ∈ oddSmallestPartitions k m N, smallestPart π / 2 ∈ Finset.range (N + 1) :=
    fun π hπ ↦ by
      obtain ⟨c, _, hc⟩ := exists_mem_parts_smallestPart (mem_oddSmallestPartitions.mp hπ).1
      have := π.le_of_mem_parts hc; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (oddSmallestPartitions k m N).filter (fun π ↦ smallestPart π / 2 = j) =
      (oddSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 1) :=
    Finset.filter_congr fun π hπ ↦ by
      obtain ⟨_, ⟨r, hr⟩, _⟩ := mem_oddSmallestPartitions.mp hπ; omega
  rw [hfilt]; exact sum_oddSmallestPartitions_fiber_eq ε hk hm j N

private lemma sum_evenSmallestPartitions_fiber_eq (ε : ℤ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (j N : ℕ) :
    (∑ π ∈ (evenSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 2),
        ε ^ (evenPartsGtCount π)) =
      PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * j + 2)) *
          (distinctEvenWeightSeries ε (j + 2) * distinctEvenWeightSeries ε (j + 1 + k) *
            invOddStepProdSq (j + 1))) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : m * (2 * j + 2) ≤ N
  · rw [ite_eq_left hle,
      ← sum_remainderPartitions_eq_coeff ε (by omega) (by omega) (j + 1) (N - m * (2 * j + 2))]
    have hcnt_of : ∀ {π : TwoColorPartition N},
        π ∈ (evenSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 2) →
          m ≤ Multiset.count (2 * j + 2, blueColor) π.parts := fun hπ ↦ by
      obtain ⟨h1, hs⟩ := Finset.mem_filter.mp hπ
      have hc := (mem_evenSmallestPartitions.mp h1).2.2.1; rw [hs] at hc; exact hc.ge
    have hgt_of : ∀ {π : TwoColorPartition N}
        (hπ : π ∈ (evenSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 2))
        {p : ℕ × ℕ}, p ∈ (stripBluePrefix π (hcnt_of hπ)).parts → 2 * j + 2 < p.1 := by
      intro π hπ ⟨a, c⟩ hp
      obtain ⟨h1, hs_eq⟩ := Finset.mem_filter.mp hπ
      obtain ⟨_, _, hcnt_b, hcnt_g, _, _⟩ := mem_evenSmallestPartitions.mp h1
      have hp' : (a, c) ∈ π.parts := Multiset.mem_of_le (Multiset.sub_le_self ..) hp
      have hge := smallestPart_le_of_mem_parts hp'; rw [hs_eq] at hge hcnt_b hcnt_g
      by_contra hnot
      have ha_eq : a = 2 * j + 2 := by omega
      subst ha_eq
      have hpos := Multiset.count_pos.mpr hp
      dsimp only [stripBluePrefix] at hpos; rw [Multiset.count_sub] at hpos
      rcases color_eq_blue_or_green (π.parts_color hp') with rfl | rfl
      · rw [hcnt_b, Multiset.count_replicate_self] at hpos; omega
      · rw [hcnt_g] at hpos; omega
    refine Finset.sum_bij (fun π hπ ↦ stripBluePrefix π (hcnt_of hπ))
      (fun π hπ ↦ ?_) (fun _ hπ₁ _ hπ₂ h ↦ stripBluePrefix_inj (hcnt_of hπ₁) (hcnt_of hπ₂) h)
      (fun ρ hρ ↦ ?_) (fun π hπ ↦ ?_)
    · obtain ⟨hπ_mem, hs_eq⟩ := Finset.mem_filter.mp hπ
      obtain ⟨_, _, _, _, hb_ge, hcnt⟩ := mem_evenSmallestPartitions.mp hπ_mem
      refine mem_remainderPartitions.mpr ⟨fun p hp hodd ↦ ?_, fun a ha hev ↦ ?_,
        fun a ha hev ↦ ?_, fun a c hev ↦ ?_⟩
      · have := hgt_of hπ hp; obtain ⟨_, ht⟩ := hodd; omega
      · have := hgt_of hπ ha; obtain ⟨_, rfl⟩ := hev; omega
      · have ha' : (a, blueColor) ∈ π.parts := Multiset.mem_of_le (Multiset.sub_le_self ..) ha
        have hlt : smallestPart π < a := hs_eq.symm ▸ hgt_of hπ ha
        have := hb_ge a ha' hlt hev; omega
      · by_cases hm : (a, c) ∈ (stripBluePrefix π (hcnt_of hπ)).parts
        · have hlt : smallestPart π < a := hs_eq.symm ▸ hgt_of hπ hm
          exact (Multiset.count_le_of_le _ (Multiset.sub_le_self ..)).trans (hcnt a c hlt hev)
        · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le 1
    · obtain ⟨ho_ge, hg_ge, hb_ge, hcnt⟩ := mem_remainderPartitions.mp hρ
      have hρ_gt : ∀ p ∈ ρ.parts, 2 * j + 2 < p.1 := fun ⟨a, c⟩ hp ↦ by
        rcases Nat.even_or_odd a with hev | hod
        · rcases color_eq_blue_or_green (ρ.parts_color hp) with rfl | rfl
          · have := hb_ge a hp hev; omega
          · have := hg_ge a hp hev; omega
        · have := ho_ge (a, c) hp hod; omega
      let π := prependBluePrefix (by omega : 0 < 2 * j + 2) hle ρ
      have hs₀_mem : (2 * j + 2, blueColor) ∈ π.parts :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm.ne', rfl⟩))
      have hall_ge : ∀ p ∈ π.parts, 2 * j + 2 ≤ p.1 := fun p hp ↦
        (Multiset.mem_add.mp hp).elim (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2])
          fun h ↦ (hρ_gt p h).le
      obtain ⟨hπ_ne, hs_eq⟩ := (ne_zero_and_smallestPart_eq_iff π (2 * j + 2)).mpr
        ⟨⟨blueColor, hs₀_mem⟩, hall_ge⟩
      have hρ_no : ∀ c : ℕ, Multiset.count (2 * j + 2, c) ρ.parts = 0 := fun c ↦
        Multiset.count_eq_zero.mpr fun hm ↦ (hρ_gt (2 * j + 2, c) hm).ne rfl
      have hπ_mem : π ∈ evenSmallestPartitions k m N := by
        refine mem_evenSmallestPartitions.mpr ⟨hπ_ne, ?_, ?_, ?_, fun b hb hlt hev ↦ ?_,
          fun a c hlt hev ↦ ?_⟩
        · rw [hs_eq]; exact ⟨j + 1, by omega⟩
        · rw [hs_eq]; dsimp only [π, prependBluePrefix]
          rw [Multiset.count_add, Multiset.count_replicate_self, hρ_no, add_zero]
        · rw [hs_eq]; dsimp only [π, prependBluePrefix]
          have hne : (2 * j + 2, blueColor) ≠ (2 * j + 2, greenColor) := by simp
          rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, hρ_no, add_zero]
        · rw [hs_eq] at hlt ⊢
          rcases Multiset.mem_add.mp hb with hb_p | hb_r
          · have := (Prod.mk.inj (Multiset.mem_replicate.mp hb_p).2).1; omega
          · have := hb_ge b hb_r hev; omega
        · rw [hs_eq] at hlt; dsimp only [π, prependBluePrefix]
          have hne : (2 * j + 2, blueColor) ≠ (a, c) := fun h ↦ hlt.ne (Prod.mk.inj h).1
          rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, zero_add]
          exact hcnt a c hev
      refine ⟨π, Finset.mem_filter.mpr ⟨hπ_mem, hs_eq⟩, ?_⟩
      ext1; dsimp only [stripBluePrefix, π, prependBluePrefix]
      rw [Multiset.add_comm, Multiset.add_sub_cancel_right]
    · have hs_eq := (Finset.mem_filter.mp hπ).2
      have hle_p := replicate_le_iff_le_count.mpr (hcnt_of hπ)
      have hp_filt : (Multiset.replicate m (2 * j + 2, blueColor)).filter
          (fun p ↦ smallestPart π < p.1 ∧ Even p.1) = 0 :=
        Multiset.filter_eq_nil.mpr fun p hp hcond ↦ by
          rw [(Multiset.mem_replicate.mp hp).2, hs_eq] at hcond; exact lt_irrefl _ hcond.1
      have hrem_filt : (stripBluePrefix π (hcnt_of hπ)).parts.filter
          (fun p ↦ smallestPart π < p.1 ∧ Even p.1) =
          (stripBluePrefix π (hcnt_of hπ)).parts.filter (fun p ↦ Even p.1) :=
        Multiset.filter_congr fun p hp ↦
          ⟨And.right, fun hev ↦ ⟨hs_eq.symm ▸ hgt_of hπ hp, hev⟩⟩
      have heq_cnt : evenPartsGtCount π = evenPartCount (stripBluePrefix π (hcnt_of hπ)) := by
        rw [evenPartsGtCount_def, evenPartCount_def, ← hrem_filt]
        conv_lhs => rw [← Multiset.sub_add_cancel hle_p]
        dsimp only [stripBluePrefix]
        rw [Multiset.filter_add, hp_filt, add_zero]
      rw [heq_cnt]
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun π hπ ↦ absurd ?_ hle
    obtain ⟨hπ_mem, hs_eq⟩ := Finset.mem_filter.mp hπ
    have hc := (mem_evenSmallestPartitions.mp hπ_mem).2.2.1; rw [hs_eq] at hc
    exact mul_le_of_le_count hc.ge

private lemma sum_evenSmallestPartitions_eq (ε : ℤ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (N : ℕ) :
    (∑ π ∈ evenSmallestPartitions k m N, ε ^ (evenPartsGtCount π)) =
      ∑ j ∈ Finset.range (N + 1),
        PowerSeries.coeff N
          ((PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * j + 2)) *
            (distinctEvenWeightSeries ε (j + 2) * distinctEvenWeightSeries ε (j + 1 + k) *
              invOddStepProdSq (j + 1))) := by
  have hmaps : ∀ π ∈ evenSmallestPartitions k m N,
      smallestPart π / 2 - 1 ∈ Finset.range (N + 1) := fun π hπ ↦ by
    obtain ⟨c, _, hc⟩ := exists_mem_parts_smallestPart (mem_evenSmallestPartitions.mp hπ).1
    have := π.le_of_mem_parts hc; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (evenSmallestPartitions k m N).filter (fun π ↦ smallestPart π / 2 - 1 = j) =
      (evenSmallestPartitions k m N).filter (fun π ↦ smallestPart π = 2 * j + 2) :=
    Finset.filter_congr fun π hπ ↦ by
      obtain ⟨h0, ⟨r, hr⟩, _⟩ := mem_evenSmallestPartitions.mp hπ
      have := smallestPart_pos_of_ne_zero h0; omega
  rw [hfilt]; exact sum_evenSmallestPartitions_fiber_eq ε hk hm j N

/-! ### Complex analytic evaluation of signed distinct-even series and Fubini engine -/

private lemma summable_norm_distinctEvenWeightSeries {ε : ℤ} (hε : |ε| ≤ 1) {b : ℕ} (hb : 0 < b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun w : ℕ ↦
      ‖((PowerSeries.coeff w (distinctEvenWeightSeries ε b) : ℤ) : ℂ) * q ^ w‖ := by
  refine (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun w ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
  have hle : ((|PowerSeries.coeff w (distinctEvenWeightSeries ε b)| : ℤ) : ℝ) ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) w : ℝ) := by
    exact_mod_cast abs_coeff_distinctEvenWeightSeries_le hε hb w
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma hasSum_distinctEvenWeightSeries {ε : ℤ} (hε : |ε| ≤ 1) {b : ℕ} (hb : 0 < b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun w : ℕ ↦ ((PowerSeries.coeff w (distinctEvenWeightSeries ε b) : ℤ) : ℂ) * q ^ w)
      (TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b)) (q ^ 2)) := by
  suffices htsum : (∑' w : ℕ,
      ((PowerSeries.coeff w (distinctEvenWeightSeries ε b) : ℤ) : ℂ) * q ^ w) =
      TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b)) (q ^ 2) from
    htsum ▸ (summable_norm_distinctEvenWeightSeries hε hb hq).of_norm.hasSum
  let evenRange : ℕ → Finset ℕ := fun M ↦ (Finset.range M).image fun j ↦ 2 * b + 2 * j
  let truncSet : ℕ → ℕ → Finset (Finset ℕ) := fun M w ↦
    (distinctEvenFinsets b w).filter fun S ↦ ∀ x ∈ S, x < 2 * b + 2 * M
  have hmem_evenRange : ∀ {M x : ℕ}, x ∈ evenRange M ↔ 2 * b ≤ x ∧ x < 2 * b + 2 * M ∧ Even x := by
    intro M x; simp only [evenRange, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun ⟨h1, h2, ⟨t, ht⟩⟩ ↦ ⟨t - b, by omega, by omega⟩⟩
    rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega, ⟨b + j, by ring⟩⟩
  have hpow_filt : ∀ M w : ℕ, ((evenRange M).powerset.filter fun S ↦ S.sum id = w) =
      truncSet M w := fun M w ↦ by
    ext S; simp only [truncSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      mem_distinctEvenFinsets, hmem_evenRange]
    exact ⟨fun ⟨hsub, hw⟩ ↦ ⟨⟨fun x hx ↦ ⟨(hsub hx).1, (hsub hx).2.2⟩, hw⟩,
        fun x hx ↦ (hsub hx).2.1⟩,
      fun ⟨⟨hge, hw⟩, hlt⟩ ↦ ⟨fun x hx ↦ ⟨(hge x hx).1, hlt x hx, (hge x hx).2⟩, hw⟩⟩
  have hqPoch_eq : ∀ M : ℕ, TauCeti.qPochhammer (-(ε : ℂ) * q ^ (2 * b)) (q ^ 2) M =
      ∑' w : ℕ, ((∑ S ∈ truncSet M w, ε ^ S.card : ℤ) : ℂ) * q ^ w := fun M ↦ by
    have hinj : Set.InjOn (fun j : ℕ ↦ 2 * b + 2 * j) (Finset.range M) :=
      fun _ _ _ _ h ↦ by dsimp only at h; omega
    have h1 : TauCeti.qPochhammer (-(ε : ℂ) * q ^ (2 * b)) (q ^ 2) M =
        ∏ x ∈ evenRange M, (1 + (ε : ℂ) * q ^ x) := by
      rw [TauCeti.qPochhammer_def, Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_assoc, ← pow_add]; ring
    rw [h1, Finset.prod_one_add]
    simp_rw [show ∀ S : Finset ℕ, (∏ x ∈ S, ((ε : ℂ) * q ^ x)) =
        (ε : ℂ) ^ S.card * q ^ (S.sum id) from fun S ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]; rfl]
    let B := M * (2 * b + 2 * M) + 1
    have hmaps : ∀ S ∈ (evenRange M).powerset, S.sum id ∈ Finset.range B := fun S hS ↦ by
      rw [Finset.mem_powerset] at hS
      have hcard : S.card ≤ M :=
        (Finset.card_le_card hS).trans (Finset.card_image_le.trans (by simp))
      have hsum_le : S.sum id ≤ S.card * (2 * b + 2 * M) :=
        (Finset.sum_le_sum fun x hx ↦ (hmem_evenRange.mp (hS hx)).2.1.le).trans (by simp)
      have := Nat.mul_le_mul_right (2 * b + 2 * M) hcard; rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, tsum_eq_sum (s := Finset.range B) fun w hw ↦ by
      have hemp : truncSet M w = ∅ := by
        rw [← hpow_filt, Finset.filter_eq_empty_iff]; exact fun S hS hs ↦ hw (hs ▸ hmaps S hS)
      simp [hemp]]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← hpow_filt, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2, Int.cast_pow]
  have hdom := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one hq
  have htend1 : Tendsto
      (fun M : ℕ ↦ ∑' w : ℕ, ((∑ S ∈ truncSet M w, ε ^ S.card : ℤ) : ℂ) * q ^ w) atTop
      (𝓝 (∑' w : ℕ, ((PowerSeries.coeff w (distinctEvenWeightSeries ε b) : ℤ) : ℂ) * q ^ w)) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun w ↦ ?_)
      (Eventually.of_forall fun M w ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop w] with M hM
      have htr : truncSet M w = distinctEvenFinsets b w :=
        Finset.filter_eq_self.mpr fun S hS x hx ↦ by
          have hle : id x ≤ S.sum id := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
          rw [(mem_distinctEvenFinsets.mp hS).2] at hle
          change x ≤ w at hle
          omega
      rw [htr, coeff_distinctEvenWeightSeries]
    · rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
      have hbound : |∑ S ∈ truncSet M w, ε ^ S.card| ≤
          (Combinatorics.weightedPartitionCount (fun _ ↦ 1) w : ℤ) := by
        calc |∑ S ∈ truncSet M w, ε ^ S.card|
            ≤ ∑ S ∈ truncSet M w, |ε ^ S.card| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S ∈ truncSet M w, (1 : ℤ) :=
              Finset.sum_le_sum fun S _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ε) hε
          _ = ((truncSet M w).card : ℤ) := by simp
          _ ≤ (Combinatorics.weightedPartitionCount (fun _ ↦ 1) w : ℤ) :=
              Int.ofNat_le.mpr <| (Finset.card_le_card (Finset.filter_subset _ _)).trans
                (card_distinctEvenFinsets_le hb w)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (norm_nonneg _)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  exact tendsto_nhds_unique htend1
    ((TauCeti.tendsto_qPochhammer hq2 (-(ε : ℂ) * q ^ (2 * b))).congr hqPoch_eq)

private lemma analytic_signed_triple_series {ε : ℤ} (hε : |ε| ≤ 1)
    {s b₁ b₂ r : ℕ → ℕ} (hs : ∀ j : ℕ, j + 1 ≤ s j)
    (hb₁ : ∀ j : ℕ, 0 < b₁ j) (hb₂ : ∀ j : ℕ, 0 < b₂ j) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦
        ((∑ j ∈ Finset.range (N + 1),
            PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ (s j) *
              (distinctEvenWeightSeries ε (b₁ j) * distinctEvenWeightSeries ε (b₂ j) *
                invOddStepProdSq (r j))) : ℤ) : ℂ) * q ^ N)
      (∑' j : ℕ, q ^ (s j) *
        (TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₁ j)) (q ^ 2) *
          TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₂ j)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * r j + 1)) (q ^ 2) ^ 2)) := by
  let core := fun j ↦
    distinctEvenWeightSeries ε (b₁ j) * distinctEvenWeightSeries ε (b₂ j) * invOddStepProdSq (r j)
  let term := fun j ↦ (PowerSeries.X : PowerSeries ℤ) ^ (s j) * core j
  let coeffSeq := fun N ↦ ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff N (term j)
  let rhs := fun j ↦ q ^ (s j) *
    (TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₁ j)) (q ^ 2) *
      TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₂ j)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ (2 * r j + 1)) (q ^ 2) ^ 2)
  let F : ℕ → ℕ → ℂ := fun j N ↦ ((PowerSeries.coeff N (term j) : ℤ) : ℂ) * q ^ N
  have hW4 := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const 4) hq
  set Cq : ℝ := ∑' d : ℕ, ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 4) d : ℂ) * q ^ d‖
  have hsup_zero : ∀ j N : ℕ, N ∉ Set.range (fun d : ℕ ↦ d + s j) → F j N = 0 := fun j N hN ↦ by
    have hlt : N < s j := by
      by_contra hge; exact hN ⟨N - s j, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
    dsimp only [F, term]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero, zero_mul]
  have hrow_hasSum : ∀ j : ℕ, HasSum (F j) (rhs j) := fun j ↦ by
    have hcore_h : HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d (core j) : ℤ) : ℂ) * q ^ d)
        (TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₁ j)) (q ^ 2) *
          TauCeti.qPochhammerInf (-(ε : ℂ) * q ^ (2 * b₂ j)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * r j + 1)) (q ^ 2) ^ 2) := by
      rw [div_eq_mul_inv]
      exact hasSum_coeff_mul
        (hasSum_coeff_mul (hasSum_distinctEvenWeightSeries hε (hb₁ j) hq)
          (hasSum_distinctEvenWeightSeries hε (hb₂ j) hq)
          (summable_norm_distinctEvenWeightSeries hε (hb₁ j) hq)
          (summable_norm_distinctEvenWeightSeries hε (hb₂ j) hq))
        (hasSum_coeff_invOddStepProdSq (r j) hq)
        (summable_norm_coeff_mul (summable_norm_distinctEvenWeightSeries hε (hb₁ j) hq)
          (summable_norm_distinctEvenWeightSeries hε (hb₂ j) hq))
        (summable_norm_coeff_invOddStepProdSq (r j) hq)
    rw [← (add_left_injective (s j)).hasSum_iff (hsup_zero j)]
    refine (hcore_h.mul_left (q ^ (s j))).congr_fun fun d ↦ ?_
    dsimp only [Function.comp_apply, F, term]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (s j) d),
      Nat.add_sub_cancel, pow_add]; ring
  have hrow_norm : ∀ j : ℕ, (Summable fun N : ℕ ↦ ‖F j N‖) ∧
      (∑' N : ℕ, ‖F j N‖) ≤ ‖q‖ ^ (s j) * Cq := fun j ↦ by
    have hcore_le : ∀ d : ℕ, ‖((PowerSeries.coeff d (core j) : ℤ) : ℂ) * q ^ d‖ ≤
        ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 4) d : ℂ) * q ^ d‖ := fun d ↦ by
      rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast abs_coeff_signed_core_le hε (hb₁ j) (hb₂ j) (r j) d) (norm_nonneg _)
    have hcore_sum := hW4.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcore_le
    have hhasSum_F : HasSum (fun N : ℕ ↦ ‖F j N‖)
        (‖q‖ ^ (s j) * ∑' d : ℕ, ‖((PowerSeries.coeff d (core j) : ℤ) : ℂ) * q ^ d‖) := by
      rw [← (add_left_injective (s j)).hasSum_iff fun N hN ↦ by simp [hsup_zero j N hN]]
      refine (hcore_sum.hasSum.mul_left (‖q‖ ^ (s j))).congr_fun fun d ↦ ?_
      dsimp only [Function.comp_apply, F, term]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (s j) d), Nat.add_sub_cancel,
        show ((PowerSeries.coeff d (core j) : ℤ) : ℂ) * q ^ (d + s j) =
          q ^ (s j) * (((PowerSeries.coeff d (core j) : ℤ) : ℂ) * q ^ d) by rw [pow_add]; ring,
        norm_mul, norm_pow]
    exact ⟨hhasSum_F.summable, hhasSum_F.tsum_eq ▸ mul_le_mul_of_nonneg_left
      (hcore_sum.tsum_le_tsum hcore_le hW4) (pow_nonneg (norm_nonneg q) _)⟩
  have hsum_rows : Summable fun j : ℕ ↦ ∑' N : ℕ, ‖F j N‖ := by
    have hgeom : Summable fun j : ℕ ↦ ‖q‖ ^ (j + 1) * Cq :=
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_right Cq |>
        Summable.congr <| fun j ↦ by rw [pow_succ']
    refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun j ↦
      (hrow_norm j).2.trans <| mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hs j)) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun j ↦ (hrow_norm j).1, hsum_rows⟩
  have hswap_norm := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_norm.prod_symm
  have hcol_eq : ∀ N : ℕ, (∑' j : ℕ, F j N) = (coeffSeq N : ℂ) * q ^ N := fun N ↦ by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun j hj ↦ hsup_zero j N fun ⟨d, hd⟩ ↦ by
      dsimp only at hd
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hj); have := hs j; omega]
    dsimp only [coeffSeq, F]; rw [Int.cast_sum, Finset.sum_mul]
  have hcol_norm_sum : Summable fun N : ℕ ↦ ‖(coeffSeq N : ℂ) * q ^ N‖ :=
    hswap_norm.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦
      hcol_eq N ▸ norm_tsum_le_tsum_norm (hswap_norm.1 N)
  have htsum_eq : (∑' N : ℕ, (coeffSeq N : ℂ) * q ^ N) = ∑' j : ℕ, rhs j := by
    simp_rw [← hcol_eq]
    rw [hprod_norm.of_norm.tsum_comm' (fun j ↦ (hrow_norm j).1.of_norm)
      (fun N ↦ (hswap_norm.1 N).of_norm)]
    exact tsum_congr fun j ↦ (hrow_hasSum j).tsum_eq
  exact htsum_eq ▸ hcol_norm_sum.of_norm.hasSum

private lemma summable_of_int_abs_le_twoColor {a : ℕ → ℤ}
    (ha : ∀ n : ℕ, |a n| ≤ (Combinatorics.weightedPartitionCount (fun _ ↦ 2) n : ℤ))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (a n : ℂ) * q ^ n := by
  refine (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const 2) hq).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha n) (norm_nonneg _)

private lemma abs_natCast_sub_le {x y z : ℕ} (hxy : x + y = z) {B : ℕ} (hz : z ≤ B) :
    |(x : ℤ) - (y : ℤ)| ≤ (B : ℤ) := by
  rw [abs_le]; omega

/-! ### Generating functions and coefficient bridges for $\mathcal{C}(k, m, n)$ -/

/-- Summability of the unsigned generating series $\sum_{n \ge 0} |\mathcal{C}(k, m, n)|\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_card_oddSmallestPartitions {k m : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((oddSmallestPartitions k m n).card : ℂ) * q ^ n := by
  refine (summable_of_int_abs_le_twoColor (a := fun n ↦ ((oddSmallestPartitions k m n).card : ℤ))
    (fun n ↦ ?_) hq).congr fun _ ↦ by push_cast; rfl
  rw [abs_of_nonneg (Int.natCast_nonneg _), ← Combinatorics.card_coloredPartition (fun _ ↦ 2) n]
  exact Int.ofNat_le.mpr (Finset.card_le_univ _)

/-- Unsigned complex-analytic generating function for $\mathcal{C}(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ ($k, m \ge 1$):
$\sum_{n \ge 0} |\mathcal{C}(k, m, n)|\, q^n = \sum_{n \ge 0} q^{m(2n + 1)}
\frac{(-q^{2n + 2}, -q^{2n + 2k}; q^2)_\infty}{(q^{2n + 1}; q^2)_\infty^2}$. -/
theorem hasSum_card_oddSmallestPartitions {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((oddSmallestPartitions k m n).card : ℂ) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)) := by
  have h := analytic_signed_triple_series (ε := 1) (by norm_num)
    (s := fun j ↦ m * (2 * j + 1)) (b₁ := fun j ↦ j + 1) (b₂ := fun j ↦ j + k) (r := fun j ↦ j)
    (fun j ↦ (by omega : j + 1 ≤ 2 * j + 1).trans (Nat.le_mul_of_pos_left _ hm))
    (fun j ↦ Nat.succ_pos j) (fun _ ↦ by omega) hq
  have hrhs : (∑' j : ℕ, q ^ (m * (2 * j + 1)) *
      (TauCeti.qPochhammerInf (-((1 : ℤ) : ℂ) * q ^ (2 * (j + 1))) (q ^ 2) *
        TauCeti.qPochhammerInf (-((1 : ℤ) : ℂ) * q ^ (2 * (j + k))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) ^ 2)) =
      ∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) :=
    tsum_congr fun n ↦ by
      rw [Int.cast_one, neg_one_mul, neg_one_mul, show 2 * (n + 1) = 2 * n + 2 by omega,
        show 2 * (n + k) = 2 * n + 2 * k by omega]
  rw [← hrhs]
  refine h.congr_fun fun N ↦ ?_
  have hcard : ((oddSmallestPartitions k m N).card : ℤ) =
      ∑ π ∈ oddSmallestPartitions k m N, (1 : ℤ) ^ (evenPartCount π) := by simp
  rw [← sum_oddSmallestPartitions_eq 1 hk hm N, ← hcard, Int.cast_natCast]

/-- `tsum` form of `hasSum_card_oddSmallestPartitions` on $\lVert q \rVert < 1$ for $k, m \ge 1$. -/
theorem tsum_card_oddSmallestPartitions_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((oddSmallestPartitions k m n).card : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) :=
  (hasSum_card_oddSmallestPartitions hk hm hq).tsum_eq

/-- Summability of the signed generating series $\sum_{n \ge 0} (C_0(k, m, n) - C_1(k, m, n))\, q^n$
on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_countC0_sub_countC1 {k m : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((countC0 k m n : ℂ) - (countC1 k m n : ℂ)) * q ^ n := by
  refine (summable_of_int_abs_le_twoColor
    (a := fun n ↦ (countC0 k m n : ℤ) - (countC1 k m n : ℤ)) (fun n ↦ ?_) hq).congr
    fun _ ↦ by push_cast; rfl
  refine abs_natCast_sub_le (countC0_add_countC1 k m n) ?_
  rw [← Combinatorics.card_coloredPartition (fun _ ↦ 2) n]; exact Finset.card_le_univ _

/-- Signed complex-analytic generating function for $C_0(k, m, n) - C_1(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ ($k, m \ge 1$):
$\sum_{n \ge 0} (C_0(k, m, n) - C_1(k, m, n))\, q^n = \sum_{n \ge 0} q^{m(2n + 1)}
\frac{(q^{2n + 2}, q^{2n + 2k}; q^2)_\infty}{(q^{2n + 1}; q^2)_\infty^2}$. -/
theorem hasSum_countC0_sub_countC1 {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((countC0 k m n : ℂ) - (countC1 k m n : ℂ)) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)) := by
  have h := analytic_signed_triple_series (ε := -1) (by norm_num)
    (s := fun j ↦ m * (2 * j + 1)) (b₁ := fun j ↦ j + 1) (b₂ := fun j ↦ j + k) (r := fun j ↦ j)
    (fun j ↦ (by omega : j + 1 ≤ 2 * j + 1).trans (Nat.le_mul_of_pos_left _ hm))
    (fun j ↦ Nat.succ_pos j) (fun _ ↦ by omega) hq
  have hrhs : (∑' j : ℕ, q ^ (m * (2 * j + 1)) *
      (TauCeti.qPochhammerInf (-((-1 : ℤ) : ℂ) * q ^ (2 * (j + 1))) (q ^ 2) *
        TauCeti.qPochhammerInf (-((-1 : ℤ) : ℂ) * q ^ (2 * (j + k))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) ^ 2)) =
      ∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) :=
    tsum_congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul, one_mul,
        show 2 * (n + 1) = 2 * n + 2 by omega, show 2 * (n + k) = 2 * n + 2 * k by omega]
  rw [← hrhs]
  refine h.congr_fun fun N ↦ ?_
  rw [← sum_oddSmallestPartitions_eq (-1) hk hm N, sum_neg_one_pow_eq_sub_card,
    ← countC0_def, ← countC1_def]
  push_cast; rfl

/-- `tsum` form of `hasSum_countC0_sub_countC1` on $\lVert q \rVert < 1$ for $k, m \ge 1$. -/
theorem tsum_countC0_sub_countC1_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((countC0 k m n : ℂ) - (countC1 k m n : ℂ)) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) :=
  (hasSum_countC0_sub_countC1 hk hm hq).tsum_eq

/-- Exact combinatorial identity $C'(k, m, n) = C_0(k, m, n) - C_1(k, m, n)$ for $k, m \ge 1$ and
every $n \in \mathbb{N}$. -/
theorem coeffC_eq_countC0_sub_countC1 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    coeffC k m n = (countC0 k m n : ℤ) - (countC1 k m n : ℤ) := by
  refine congrFun (intCast_eq_of_tsum_pow_eq_on_unitBall
    (b := fun r ↦ (countC0 k m r : ℤ) - (countC1 k m r : ℤ))
    (fun hq ↦ (summable_norm_coeffC k hm hq).of_norm)
    (fun hq ↦ (summable_countC0_sub_countC1 (k := k) (m := m) hq).congr fun _ ↦ by push_cast; rfl)
    fun hq ↦ ?_) n
  rw [tsum_coeffC_eq k hm hq, ← tsum_countC0_sub_countC1_eq hk hm hq]
  exact tsum_congr fun _ ↦ by push_cast; rfl

/-- For $k, m \ge 1$ and $n \in \mathbb{N}$, $0 \le C'(k, m, n)$ holds if and only if
$C_1(k, m, n) \le C_0(k, m, n)$. -/
theorem nonneg_coeffC_iff_countC1_le_countC0 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    0 ≤ coeffC k m n ↔ countC1 k m n ≤ countC0 k m n := by
  rw [coeffC_eq_countC0_sub_countC1 hk hm n]; omega

/-- For $k, m \ge 1$, positivity of the series $\sum_{n \ge 0} C'(k, m, n)\, q^n$ is equivalent to
the partition inequality $C_1(k, m, n) \le C_0(k, m, n)$ for all $n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_iff_countC1_le_countC0 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    IsPositiveSeries (coeffC k m) ↔ ∀ n : ℕ, countC1 k m n ≤ countC0 k m n := by
  rw [isPositiveSeries_iff]
  exact forall_congr' fun n ↦ nonneg_coeffC_iff_countC1_le_countC0 hk hm n

/-! ### Generating functions and coefficient bridges for $\mathcal{D}(k, m, n)$ -/

/-- Summability of the unsigned generating series $\sum_{n \ge 0} |\mathcal{D}(k, m, n)|\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_card_evenSmallestPartitions {k m : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((evenSmallestPartitions k m n).card : ℂ) * q ^ n := by
  refine (summable_of_int_abs_le_twoColor (a := fun n ↦ ((evenSmallestPartitions k m n).card : ℤ))
    (fun n ↦ ?_) hq).congr fun _ ↦ by push_cast; rfl
  rw [abs_of_nonneg (Int.natCast_nonneg _), ← Combinatorics.card_coloredPartition (fun _ ↦ 2) n]
  exact Int.ofNat_le.mpr (Finset.card_le_univ _)

/-- Unsigned complex-analytic generating function for $\mathcal{D}(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ ($k, m \ge 1$):
$\sum_{n \ge 0} |\mathcal{D}(k, m, n)|\, q^n = \sum_{n \ge 0} q^{m(2n + 2)}
\frac{(-q^{2n + 4}, -q^{2n + 2 + 2k}; q^2)_\infty}{(q^{2n + 3}; q^2)_\infty^2}$. -/
theorem hasSum_card_evenSmallestPartitions {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((evenSmallestPartitions k m n).card : ℂ) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)) := by
  have h := analytic_signed_triple_series (ε := 1) (by norm_num)
    (s := fun j ↦ m * (2 * j + 2)) (b₁ := fun j ↦ j + 2) (b₂ := fun j ↦ j + 1 + k)
    (r := fun j ↦ j + 1)
    (fun j ↦ (by omega : j + 1 ≤ 2 * j + 2).trans (Nat.le_mul_of_pos_left _ hm))
    (fun _ ↦ by omega) (fun _ ↦ by omega) hq
  have hrhs : (∑' j : ℕ, q ^ (m * (2 * j + 2)) *
      (TauCeti.qPochhammerInf (-((1 : ℤ) : ℂ) * q ^ (2 * (j + 2))) (q ^ 2) *
        TauCeti.qPochhammerInf (-((1 : ℤ) : ℂ) * q ^ (2 * (j + 1 + k))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * (j + 1) + 1)) (q ^ 2) ^ 2)) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
    tsum_congr fun n ↦ by
      rw [Int.cast_one, neg_one_mul, neg_one_mul, show 2 * (n + 2) = 2 * n + 4 by omega,
        show 2 * (n + 1 + k) = 2 * n + 2 + 2 * k by omega,
        show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  rw [← hrhs]
  refine h.congr_fun fun N ↦ ?_
  have hcard : ((evenSmallestPartitions k m N).card : ℤ) =
      ∑ π ∈ evenSmallestPartitions k m N, (1 : ℤ) ^ (evenPartsGtCount π) := by simp
  rw [← sum_evenSmallestPartitions_eq 1 hk hm N, ← hcard, Int.cast_natCast]

/-- `tsum` form of `hasSum_card_evenSmallestPartitions` on $\lVert q \rVert < 1$ for
$k, m \ge 1$. -/
theorem tsum_card_evenSmallestPartitions_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((evenSmallestPartitions k m n).card : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
  (hasSum_card_evenSmallestPartitions hk hm hq).tsum_eq

/-- Summability of the signed generating series $\sum_{n \ge 0} (D_0(k, m, n) - D_1(k, m, n))\, q^n$
on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_countD0_sub_countD1 {k m : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((countD0 k m n : ℂ) - (countD1 k m n : ℂ)) * q ^ n := by
  refine (summable_of_int_abs_le_twoColor
    (a := fun n ↦ (countD0 k m n : ℤ) - (countD1 k m n : ℤ)) (fun n ↦ ?_) hq).congr
    fun _ ↦ by push_cast; rfl
  refine abs_natCast_sub_le (countD0_add_countD1 k m n) ?_
  rw [← Combinatorics.card_coloredPartition (fun _ ↦ 2) n]; exact Finset.card_le_univ _

/-- Signed complex-analytic generating function for $D_0(k, m, n) - D_1(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ ($k, m \ge 1$):
$\sum_{n \ge 0} (D_0(k, m, n) - D_1(k, m, n))\, q^n = \sum_{n \ge 0} q^{m(2n + 2)}
\frac{(q^{2n + 4}, q^{2n + 2 + 2k}; q^2)_\infty}{(q^{2n + 3}; q^2)_\infty^2}$. -/
theorem hasSum_countD0_sub_countD1 {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((countD0 k m n : ℂ) - (countD1 k m n : ℂ)) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)) := by
  have h := analytic_signed_triple_series (ε := -1) (by norm_num)
    (s := fun j ↦ m * (2 * j + 2)) (b₁ := fun j ↦ j + 2) (b₂ := fun j ↦ j + 1 + k)
    (r := fun j ↦ j + 1)
    (fun j ↦ (by omega : j + 1 ≤ 2 * j + 2).trans (Nat.le_mul_of_pos_left _ hm))
    (fun _ ↦ by omega) (fun _ ↦ by omega) hq
  have hrhs : (∑' j : ℕ, q ^ (m * (2 * j + 2)) *
      (TauCeti.qPochhammerInf (-((-1 : ℤ) : ℂ) * q ^ (2 * (j + 2))) (q ^ 2) *
        TauCeti.qPochhammerInf (-((-1 : ℤ) : ℂ) * q ^ (2 * (j + 1 + k))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * (j + 1) + 1)) (q ^ 2) ^ 2)) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
    tsum_congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul, one_mul,
        show 2 * (n + 2) = 2 * n + 4 by omega,
        show 2 * (n + 1 + k) = 2 * n + 2 + 2 * k by omega,
        show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  rw [← hrhs]
  refine h.congr_fun fun N ↦ ?_
  rw [← sum_evenSmallestPartitions_eq (-1) hk hm N, sum_neg_one_pow_eq_sub_card,
    ← countD0_def, ← countD1_def]
  push_cast; rfl

/-- `tsum` form of `hasSum_countD0_sub_countD1` on $\lVert q \rVert < 1$ for $k, m \ge 1$. -/
theorem tsum_countD0_sub_countD1_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((countD0 k m n : ℂ) - (countD1 k m n : ℂ)) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
  (hasSum_countD0_sub_countD1 hk hm hq).tsum_eq

/-- Exact combinatorial identity $D'(k, m, n) = D_0(k, m, n) - D_1(k, m, n)$ for $k, m \ge 1$ and
every $n \in \mathbb{N}$. -/
theorem coeffD_eq_countD0_sub_countD1 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    coeffD k m n = (countD0 k m n : ℤ) - (countD1 k m n : ℤ) := by
  refine congrFun (intCast_eq_of_tsum_pow_eq_on_unitBall
    (b := fun r ↦ (countD0 k m r : ℤ) - (countD1 k m r : ℤ))
    (fun hq ↦ (summable_norm_coeffD k hm hq).of_norm)
    (fun hq ↦ (summable_countD0_sub_countD1 (k := k) (m := m) hq).congr fun _ ↦ by push_cast; rfl)
    fun hq ↦ ?_) n
  rw [tsum_coeffD_eq k hm hq, ← tsum_countD0_sub_countD1_eq hk hm hq]
  exact tsum_congr fun _ ↦ by push_cast; rfl

/-- For $k, m \ge 1$ and $n \in \mathbb{N}$, $0 \le D'(k, m, n)$ holds if and only if
$D_1(k, m, n) \le D_0(k, m, n)$. -/
theorem nonneg_coeffD_iff_countD1_le_countD0 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    0 ≤ coeffD k m n ↔ countD1 k m n ≤ countD0 k m n := by
  rw [coeffD_eq_countD0_sub_countD1 hk hm n]; omega

/-- For $k, m \ge 1$, positivity of the series $\sum_{n \ge 0} D'(k, m, n)\, q^n$ is equivalent to
the partition inequality $D_1(k, m, n) \le D_0(k, m, n)$ for all $n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffD_iff_countD1_le_countD0 {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    IsPositiveSeries (coeffD k m) ↔ ∀ n : ℕ, countD1 k m n ≤ countD0 k m n := by
  rw [isPositiveSeries_iff]
  exact forall_congr' fun n ↦ nonneg_coeffD_iff_countD1_le_countD0 hk hm n

private def singletonBlue (a : ℕ) (ha : 0 < a) : TwoColorPartition a where
  parts := {(a, blueColor)}
  parts_pos hp := by rw [Multiset.mem_singleton.mp hp]; exact ha
  parts_color hp := by rw [Multiset.mem_singleton.mp hp]; simp
  parts_sum := by simp

private lemma smallestPart_singletonBlue {a : ℕ} (ha : 0 < a) :
    smallestPart (singletonBlue a ha) = a :=
  (smallestPart_eq_iff ha _).mpr ⟨⟨blueColor, Multiset.mem_singleton_self _⟩,
    fun _ hp ↦ by rw [Multiset.mem_singleton.mp hp]⟩

private lemma count_singletonBlue_le_one {a : ℕ} (ha : 0 < a) (x c : ℕ) :
    Multiset.count (x, c) (singletonBlue a ha).parts ≤ 1 := by
  dsimp only [singletonBlue]; rw [Multiset.count_singleton]; split_ifs <;> omega

/-- Non-vacuity witness: $C_0(1, 1, 1) > 0$ and $\mathcal{C}(1, 1, 1)$ is nonempty. -/
theorem countC0_one_one_one_pos :
    0 < countC0 1 1 1 ∧ (oddSmallestPartitions 1 1 1).Nonempty := by
  let π := singletonBlue 1 Nat.one_pos
  have hs : smallestPart π = 1 := smallestPart_singletonBlue Nat.one_pos
  have hmem : π ∈ oddSmallestPartitions 1 1 1 :=
    mem_oddSmallestPartitions.mpr ⟨by simp [π, singletonBlue], by rw [hs]; exact odd_one,
      by rw [hs]; dsimp only [π, singletonBlue]; simp,
      fun b hb hev ↦ absurd ((Prod.mk.inj (Multiset.mem_singleton.mp hb)).1 ▸ hev) (by decide),
      fun x c _ ↦ count_singletonBlue_le_one Nat.one_pos x c⟩
  have hev : Even (evenPartCount π) := by
    rw [evenPartCount_def]; dsimp only [π, singletonBlue]
    rw [Multiset.filter_singleton, ite_eq_right (by decide)]; exact Even.zero
  exact ⟨Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hmem, hev⟩⟩, ⟨π, hmem⟩⟩

/-- Non-vacuity witness: $D_0(1, 1, 2) > 0$ and $\mathcal{D}(1, 1, 2)$ is nonempty. -/
theorem countD0_one_one_two_pos :
    0 < countD0 1 1 2 ∧ (evenSmallestPartitions 1 1 2).Nonempty := by
  let π := singletonBlue 2 (by decide)
  have hs : smallestPart π = 2 := smallestPart_singletonBlue (by decide)
  have hmem : π ∈ evenSmallestPartitions 1 1 2 :=
    mem_evenSmallestPartitions.mpr ⟨by simp [π, singletonBlue], by rw [hs]; exact even_two,
      by rw [hs]; dsimp only [π, singletonBlue]; simp,
      by rw [hs]; dsimp only [π, singletonBlue]; rw [Multiset.count_singleton]; simp,
      fun b hb hlt _ ↦ absurd (Prod.mk.inj (Multiset.mem_singleton.mp hb)).1 (hs ▸ hlt).ne',
      fun x c _ _ ↦ count_singletonBlue_le_one (by decide) x c⟩
  have hev : Even (evenPartsGtCount π) := by
    rw [evenPartsGtCount_def, hs]; dsimp only [π, singletonBlue]
    rw [Multiset.filter_singleton, ite_eq_right (by decide)]; exact Even.zero
  exact ⟨Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hmem, hev⟩⟩, ⟨π, hmem⟩⟩

end Papers.arxiv_2507_09276
