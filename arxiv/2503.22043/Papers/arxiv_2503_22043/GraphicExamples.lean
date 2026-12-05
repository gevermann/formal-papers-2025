module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22043.GraphicCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Benchmark Examples of Ordered Nest-Free Graphs on Twins

This module formalizes Section 2.2 (`\label{ter}`, `\label{small1}`, `\label{small2}`) of
`Shuffle_Squares_final.tex` under standard Lean axioms, proving
canonical twins of length $5$ and non-shuffle-squareness for the ternary word $111223331223$,
shuffle-squareness for the swapped ternary word $111223122333$, non-shuffle-squareness and exact
deletion distance $g(111001000110) = 2$ for the twelve-bit binary word, and shuffle-squareness
for the thirty-bit binary word $1^2 0^5 1 0^6 1^3 0^4 1^2 0^7$.

## Main declarations

- `ternaryNonSquareWord`, `ternaryNonSquareLeft`, `ternaryNonSquareRight`,
  `exists_isCanonicalTwins_five_ternaryNonSquareWord`, `not_isShuffleSquare_ternaryNonSquareWord`,
  `maxTwinLen_ternaryNonSquareWord`: Example 5 (`\label{ter}`), negative part.
- `ternarySquareWord`, `isShuffleSquare_ternarySquareWord`: Example 5 (`\label{ter}`), positive
  part.
- `not_isShuffleSquare_twelveBitWord`, `maxTwinLen_twelveBitWord`, `deletionDist_twelveBitWord`:
  Example 6 (`\label{small1}`), graphic proof that $111001000110$ is not a shuffle square.
- `thirtyBitRunSpec`, `thirtyBitWord`, `thirtyBitMultiplicity`,
  `isShuffleSquareGraph_thirtyBitWord`, `isShuffleSquare_thirtyBitWord`: Example 7
  (`\label{small2}`), proving $1^2 0^5 1 0^6 1^3 0^4 1^2 0^7$ is a shuffle square.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 2.2 (lines 370–636, Examples 5–7 `\label{ter}`, `\label{small1}`, `\label{small2}`):
    `ternaryNonSquareWord`, `not_isShuffleSquare_ternaryNonSquareWord`,
    `maxTwinLen_ternaryNonSquareWord`, `ternarySquareWord`, `isShuffleSquare_ternarySquareWord`,
    `not_isShuffleSquare_twelveBitWord`, `maxTwinLen_twelveBitWord`, `thirtyBitWord`,
    `isShuffleSquareGraph_thirtyBitWord`, and `isShuffleSquare_thirtyBitWord`.
-/

public section

namespace Papers.arxiv_2503_22043

open Combinatorics

private theorem runLetter_cast_eq {α : Type*} [DecidableEq α] {us : List (α × ℕ)}
    (hus : IsRunSpec us) {w : List α} (hw : w = wordOfRuns us)
    {n : ℕ} (hn : n = (runs w).length) (i : Fin n) (hi : i.1 < us.length) :
    runLetter w (Fin.castOrderIso hn i) = (us[i.1]'hi).1 := by
  subst hw
  exact runLetter_wordOfRuns hus (Fin.castOrderIso hn i)

private theorem runLen_cast_eq {α : Type*} [DecidableEq α] {us : List (α × ℕ)}
    (hus : IsRunSpec us) {w : List α} (hw : w = wordOfRuns us)
    {n : ℕ} (hn : n = (runs w).length) (i : Fin n) (hi : i.1 < us.length) :
    runLen w (Fin.castOrderIso hn i) = (us[i.1]'hi).2 := by
  subst hw
  exact runLen_wordOfRuns hus (Fin.castOrderIso hn i)

/-- The ternary word $111223331223$ over `Fin 3`, which admits canonical twins of length $5$ but is
not a shuffle square. -/
def ternaryNonSquareWord : List (Fin 3) :=
  [0, 0, 0, 1, 1, 2, 2, 2, 0, 1, 1, 2]

/-- Unfolding characterization of `ternaryNonSquareWord`. -/
theorem ternaryNonSquareWord_def :
    ternaryNonSquareWord = ([0, 0, 0, 1, 1, 2, 2, 2, 0, 1, 1, 2] : List (Fin 3)) := by rfl

/-- Length of `ternaryNonSquareWord`. -/
@[simp, grind =]
theorem length_ternaryNonSquareWord : ternaryNonSquareWord.length = 12 := by rfl

/-- Left support $\{0, 1, 3, 4, 5\}$ of length-$5$ canonical twins in `ternaryNonSquareWord`. -/
def ternaryNonSquareLeft : Finset (Fin 12) := {0, 1, 3, 4, 5}

/-- Unfolding characterization of `ternaryNonSquareLeft`. -/
theorem ternaryNonSquareLeft_def :
    ternaryNonSquareLeft = ({0, 1, 3, 4, 5} : Finset (Fin 12)) := by rfl

/-- Right support $\{2, 8, 9, 10, 11\}$ of length-$5$ canonical twins in `ternaryNonSquareWord`. -/
def ternaryNonSquareRight : Finset (Fin 12) := {2, 8, 9, 10, 11}

/-- Unfolding characterization of `ternaryNonSquareRight`. -/
theorem ternaryNonSquareRight_def :
    ternaryNonSquareRight = ({2, 8, 9, 10, 11} : Finset (Fin 12)) := by rfl

/-- `ternaryNonSquareWord` admits canonical twins of length $5$, constructed from its $5$-edge
ordered nest-free run graph. -/
theorem exists_isCanonicalTwins_five_ternaryNonSquareWord :
    ∃ I J : Finset (Fin ternaryNonSquareWord.length),
      IsCanonicalTwins ternaryNonSquareWord I J ∧ I.card = 5 := by
  let us : List (Fin 3 × ℕ) := [(0, 3), (1, 2), (2, 3), (0, 1), (1, 2), (2, 1)]
  have hus : IsRunSpec us := by decide
  have hw : ternaryNonSquareWord = wordOfRuns us := by
    rw [ternaryNonSquareWord_def, wordOfRuns_def]; simp [us]
  let μ : Fin 6 → Fin 6 → ℕ := fun i j ↦
    if (i.1, j.1) = (0, 0) then 1
    else if (i.1, j.1) = (0, 3) then 1
    else if (i.1, j.1) = (1, 4) then 2
    else if (i.1, j.1) = (2, 5) then 1
    else 0
  have hruns : 6 = (runs ternaryNonSquareWord).length := by
    rw [hw, length_runs_wordOfRuns hus]; rfl
  let iso : Fin 6 ≃o Fin (runs ternaryNonSquareWord).length := Fin.castOrderIso hruns
  let G := (multigraphOfWeight 6 μ).map iso
  have hlet6 : ∀ i j : Fin 6, i ≤ j → 0 < μ i j → (us[i.1]).1 = (us[j.1]).1 := by decide
  have hcap6 : ∀ i : Fin 6, (multigraphOfWeight 6 μ).degree i ≤ (us[i.1]).2 := by
    intro i; rw [degree_multigraphOfWeight]; revert i; decide
  have hsum6 : ∑ i : Fin 6, (multigraphOfWeight 6 μ).degree i = 10 := by
    simp_rw [degree_multigraphOfWeight]; decide
  have hval : IsTwinsRunGraph ternaryNonSquareWord G := by
    rw [isTwinsRunGraph_iff]
    refine ⟨by simpa [G] using finite_edgeSet_multigraphOfWeight 6 μ, ?_, ?_,
      ((isNestFree_multigraphOfWeight_iff 6 μ).mpr (by decide)).map_of_monotone iso.monotone⟩
    · rintro ⟨a, b, k⟩ u v hlink
      rw [Graph.map_isLink] at hlink; obtain ⟨i, j, hij, rfl, rfl⟩ := hlink
      obtain ⟨hab, hk, hsym⟩ := multigraphOfWeight_isLink.mp hij
      have heq := hlet6 a b hab (Nat.zero_lt_of_lt hk)
      rw [runLetter_cast_eq hus hw hruns i i.2, runLetter_cast_eq hus hw hruns j j.2]
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq
      · exact heq.symm
    · intro u
      let i := iso.symm u
      rw [← iso.apply_symm_apply u,
        degree_map_orderIso (finite_edgeSet_multigraphOfWeight 6 μ) iso i,
        runLen_cast_eq hus hw hruns i i.2]
      exact hcap6 i
  have hsumG : ∑ u : Fin (runs ternaryNonSquareWord).length, G.degree u = 10 := by
    rw [← hsum6]
    exact Fintype.sum_equiv iso.symm _ _ fun u ↦ by
      conv_lhs => rw [← iso.apply_symm_apply u]
      exact degree_map_orderIso (finite_edgeSet_multigraphOfWeight 6 μ) iso (iso.symm u)
  have hcard := hval.two_mul_card_graphLeftSupport
  rw [hsumG] at hcard
  exact ⟨graphLeftSupport ternaryNonSquareWord G, graphRightSupport ternaryNonSquareWord G,
    hval.isCanonicalTwins, by omega⟩

private theorem degree_multigraphOfWeight_six (μ : Fin 6 → Fin 6 → ℕ) (i : Fin 6) :
    (multigraphOfWeight 6 μ).degree i =
      ((if i ≤ 0 then μ i 0 else 0) + (if i ≤ 1 then μ i 1 else 0) +
        (if i ≤ 2 then μ i 2 else 0) + (if i ≤ 3 then μ i 3 else 0) +
        (if i ≤ 4 then μ i 4 else 0) + (if i ≤ 5 then μ i 5 else 0)) +
      ((if 0 ≤ i then μ 0 i else 0) + (if 1 ≤ i then μ 1 i else 0) +
        (if 2 ≤ i then μ 2 i else 0) + (if 3 ≤ i then μ 3 i else 0) +
        (if 4 ≤ i then μ 4 i else 0) + (if 5 ≤ i then μ 5 i else 0)) := by
  rw [degree_multigraphOfWeight, Fin.sum_univ_six, Fin.sum_univ_six]

/-- The ternary word $111223331223$ is not a shuffle square, proved via the graphic
characterization: run $u_5$ forces edge $(u_2, u_5)$, blocking a loop at $u_4$, which forces edge
$(u_1, u_4)$, blocking a loop at $u_2$ and leaving $\deg(u_2) = 1 \neq 3$. -/
theorem not_isShuffleSquare_ternaryNonSquareWord : ¬ IsShuffleSquare ternaryNonSquareWord := by
  let us : List (Fin 3 × ℕ) := [(0, 3), (1, 2), (2, 3), (0, 1), (1, 2), (2, 1)]
  have hus : IsRunSpec us := by decide
  have hw : ternaryNonSquareWord = wordOfRuns us := by
    rw [ternaryNonSquareWord_def, wordOfRuns_def]; simp [us]
  rw [hw, isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  rintro ⟨μ, hlet, hdeg, hnf⟩
  have hnf' := (isNestFree_multigraphOfWeight_iff 6 μ).mp hnf
  have hdiff : ∀ i j : Fin 6, i ≤ j → (us[i.1]).1 ≠ (us[j.1]).1 → μ i j = 0 := by
    intro i j hij hne; by_contra h; exact hne (hlet i j hij (Nat.pos_of_ne_zero h))
  have h05 := hdiff 0 5 (by decide) (by decide)
  have h15 := hdiff 1 5 (by decide) (by decide)
  have h35 := hdiff 3 5 (by decide) (by decide)
  have h45 := hdiff 4 5 (by decide) (by decide)
  have h04 := hdiff 0 4 (by decide) (by decide)
  have h24 := hdiff 2 4 (by decide) (by decide)
  have h34 := hdiff 3 4 (by decide) (by decide)
  have h02 := hdiff 0 2 (by decide) (by decide)
  have h12 := hdiff 1 2 (by decide) (by decide)
  have h23 := hdiff 2 3 (by decide) (by decide)
  have hd5 : μ 0 5 + μ 1 5 + μ 2 5 + μ 3 5 + μ 4 5 + 2 * μ 5 5 = 1 := by
    have h := (degree_multigraphOfWeight_six μ 5).symm.trans (hdeg 5)
    simp only [show ¬ ((5 : Fin 6) ≤ 0) by decide, show ¬ ((5 : Fin 6) ≤ 1) by decide,
      show ¬ ((5 : Fin 6) ≤ 2) by decide, show ¬ ((5 : Fin 6) ≤ 3) by decide,
      show ¬ ((5 : Fin 6) ≤ 4) by decide, show (5 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 5 by decide, show (1 : Fin 6) ≤ 5 by decide,
      show (2 : Fin 6) ≤ 5 by decide, show (3 : Fin 6) ≤ 5 by decide,
      show (4 : Fin 6) ≤ 5 by decide, ↓reduceIte] at h
    change _ = 1 at h; omega
  have h44 : μ 4 4 = 0 := by
    by_contra h
    exact hnf' 2 5 4 4 (by decide) (by decide) (by omega) (Nat.pos_of_ne_zero h)
      ⟨by decide, by decide⟩
  have hd4 : μ 0 4 + μ 1 4 + μ 2 4 + μ 3 4 + 2 * μ 4 4 + μ 4 5 = 2 := by
    have h := (degree_multigraphOfWeight_six μ 4).symm.trans (hdeg 4)
    simp only [show ¬ ((4 : Fin 6) ≤ 0) by decide, show ¬ ((4 : Fin 6) ≤ 1) by decide,
      show ¬ ((4 : Fin 6) ≤ 2) by decide, show ¬ ((4 : Fin 6) ≤ 3) by decide,
      show (4 : Fin 6) ≤ 4 by decide, show (4 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 4 by decide, show (1 : Fin 6) ≤ 4 by decide,
      show (2 : Fin 6) ≤ 4 by decide, show (3 : Fin 6) ≤ 4 by decide,
      show ¬ ((5 : Fin 6) ≤ 4) by decide, ↓reduceIte] at h
    change _ = 2 at h; omega
  have h22 : μ 2 2 = 0 := by
    by_contra h
    exact hnf' 1 4 2 2 (by decide) (by decide) (by omega) (Nat.pos_of_ne_zero h)
      ⟨by decide, by decide⟩
  have hd2 : μ 0 2 + μ 1 2 + 2 * μ 2 2 + μ 2 3 + μ 2 4 + μ 2 5 = 3 := by
    have h := (degree_multigraphOfWeight_six μ 2).symm.trans (hdeg 2)
    simp only [show ¬ ((2 : Fin 6) ≤ 0) by decide, show ¬ ((2 : Fin 6) ≤ 1) by decide,
      show (2 : Fin 6) ≤ 2 by decide, show (2 : Fin 6) ≤ 3 by decide,
      show (2 : Fin 6) ≤ 4 by decide, show (2 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 2 by decide, show (1 : Fin 6) ≤ 2 by decide,
      show ¬ ((3 : Fin 6) ≤ 2) by decide, show ¬ ((4 : Fin 6) ≤ 2) by decide,
      show ¬ ((5 : Fin 6) ≤ 2) by decide, ↓reduceIte] at h
    change _ = 3 at h; omega
  omega

/-- The maximum twin length of `ternaryNonSquareWord` is $5$. -/
theorem maxTwinLen_ternaryNonSquareWord : maxTwinLen ternaryNonSquareWord = 5 := by
  obtain ⟨I, J, hcan, hcard⟩ := exists_isCanonicalTwins_five_ternaryNonSquareWord
  have hge : 5 ≤ maxTwinLen ternaryNonSquareWord := hcard ▸ hcan.isTwins.card_le_maxTwinLen
  have hle6 : 2 * maxTwinLen ternaryNonSquareWord ≤ 12 :=
    two_mul_maxTwinLen_le_length ternaryNonSquareWord
  have hne6 : 2 * maxTwinLen ternaryNonSquareWord ≠ 12 :=
    mt (maxTwinLen_eq_half_iff_isShuffleSquare ternaryNonSquareWord).mp
      not_isShuffleSquare_ternaryNonSquareWord
  omega

/-- Swapped ternary word $111223122333$ over `Fin 3`, which is a shuffle square. -/
def ternarySquareWord : List (Fin 3) :=
  [0, 0, 0, 1, 1, 2, 0, 1, 1, 2, 2, 2]

/-- Unfolding characterization of `ternarySquareWord`. -/
theorem ternarySquareWord_def :
    ternarySquareWord = ([0, 0, 0, 1, 1, 2, 0, 1, 1, 2, 2, 2] : List (Fin 3)) := by rfl

/-- The swapped ternary word $111223122333$ is a shuffle square, witnessed by a nest-free ordered
multigraph on its $6$ runs. -/
theorem isShuffleSquare_ternarySquareWord : IsShuffleSquare ternarySquareWord := by
  let us : List (Fin 3 × ℕ) := [(0, 3), (1, 2), (2, 1), (0, 1), (1, 2), (2, 3)]
  have hus : IsRunSpec us := by decide
  have hw : ternarySquareWord = wordOfRuns us := by
    rw [ternarySquareWord_def, wordOfRuns_def]; simp [us]
  let μ : Fin us.length → Fin us.length → ℕ := fun i j ↦
    if (i.1, j.1) = (0, 0) then 1
    else if (i.1, j.1) = (0, 3) then 1
    else if (i.1, j.1) = (1, 4) then 2
    else if (i.1, j.1) = (2, 5) then 1
    else if (i.1, j.1) = (5, 5) then 1
    else 0
  rw [hw]
  exact isShuffleSquare_wordOfRuns_of_multigraphOfWeight hus μ (by decide) (by decide) (by decide)

/-- The length-$12$ even binary word $111001000110$ (`twelveBitWord`) is not a shuffle square,
proved via the graphic characterization: connecting $u_0$ to $u_4$ would force all bottom edges into
$u_5$, while $\mu(0,4) = 0$ forces $\mu(0,2) = 1$, $\mu(2,4) = 0$, and hence a loop at $u_4$ that
isolates $u_5$. -/
theorem not_isShuffleSquare_twelveBitWord : ¬ IsShuffleSquare twelveBitWord := by
  let us : List (Bool × ℕ) :=
    [(true, 3), (false, 2), (true, 1), (false, 3), (true, 2), (false, 1)]
  have hus : IsRunSpec us := by decide
  have hw : twelveBitWord = wordOfRuns us := by
    rw [twelveBitWord_def, wordOfRuns_def]; simp [us]
  rw [hw, isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  rintro ⟨μ, hlet, hdeg, hnf⟩
  have hnf' := (isNestFree_multigraphOfWeight_iff 6 μ).mp hnf
  have hdiff : ∀ i j : Fin 6, i ≤ j → (us[i.1]).1 ≠ (us[j.1]).1 → μ i j = 0 := by
    intro i j hij hne; by_contra h; exact hne (hlet i j hij (Nat.pos_of_ne_zero h))
  have h01 := hdiff 0 1 (by decide) (by decide)
  have h03 := hdiff 0 3 (by decide) (by decide)
  have h05 := hdiff 0 5 (by decide) (by decide)
  have h12 := hdiff 1 2 (by decide) (by decide)
  have h14 := hdiff 1 4 (by decide) (by decide)
  have h23 := hdiff 2 3 (by decide) (by decide)
  have h25 := hdiff 2 5 (by decide) (by decide)
  have h34 := hdiff 3 4 (by decide) (by decide)
  have h45 := hdiff 4 5 (by decide) (by decide)
  have hd0 : 2 * μ 0 0 + μ 0 2 + μ 0 4 = 3 := by
    have h := (degree_multigraphOfWeight_six μ 0).symm.trans (hdeg 0)
    simp only [show (0 : Fin 6) ≤ 0 by decide, show (0 : Fin 6) ≤ 1 by decide,
      show (0 : Fin 6) ≤ 2 by decide, show (0 : Fin 6) ≤ 3 by decide,
      show (0 : Fin 6) ≤ 4 by decide, show (0 : Fin 6) ≤ 5 by decide,
      show ¬ ((1 : Fin 6) ≤ 0) by decide, show ¬ ((2 : Fin 6) ≤ 0) by decide,
      show ¬ ((3 : Fin 6) ≤ 0) by decide, show ¬ ((4 : Fin 6) ≤ 0) by decide,
      show ¬ ((5 : Fin 6) ≤ 0) by decide, ↓reduceIte] at h
    change _ = 3 at h; omega
  have hd1 : 2 * μ 1 1 + μ 1 3 + μ 1 5 = 2 := by
    have h := (degree_multigraphOfWeight_six μ 1).symm.trans (hdeg 1)
    simp only [show ¬ ((1 : Fin 6) ≤ 0) by decide, show (1 : Fin 6) ≤ 1 by decide,
      show (1 : Fin 6) ≤ 2 by decide, show (1 : Fin 6) ≤ 3 by decide,
      show (1 : Fin 6) ≤ 4 by decide, show (1 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 1 by decide, show ¬ ((2 : Fin 6) ≤ 1) by decide,
      show ¬ ((3 : Fin 6) ≤ 1) by decide, show ¬ ((4 : Fin 6) ≤ 1) by decide,
      show ¬ ((5 : Fin 6) ≤ 1) by decide, ↓reduceIte] at h
    change _ = 2 at h; omega
  have hd2 : μ 0 2 + 2 * μ 2 2 + μ 2 4 = 1 := by
    have h := (degree_multigraphOfWeight_six μ 2).symm.trans (hdeg 2)
    simp only [show ¬ ((2 : Fin 6) ≤ 0) by decide, show ¬ ((2 : Fin 6) ≤ 1) by decide,
      show (2 : Fin 6) ≤ 2 by decide, show (2 : Fin 6) ≤ 3 by decide,
      show (2 : Fin 6) ≤ 4 by decide, show (2 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 2 by decide, show (1 : Fin 6) ≤ 2 by decide,
      show ¬ ((3 : Fin 6) ≤ 2) by decide, show ¬ ((4 : Fin 6) ≤ 2) by decide,
      show ¬ ((5 : Fin 6) ≤ 2) by decide, ↓reduceIte] at h
    change _ = 1 at h; omega
  have hd4 : μ 0 4 + μ 2 4 + 2 * μ 4 4 = 2 := by
    have h := (degree_multigraphOfWeight_six μ 4).symm.trans (hdeg 4)
    simp only [show ¬ ((4 : Fin 6) ≤ 0) by decide, show ¬ ((4 : Fin 6) ≤ 1) by decide,
      show ¬ ((4 : Fin 6) ≤ 2) by decide, show ¬ ((4 : Fin 6) ≤ 3) by decide,
      show (4 : Fin 6) ≤ 4 by decide, show (4 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 4 by decide, show (1 : Fin 6) ≤ 4 by decide,
      show (2 : Fin 6) ≤ 4 by decide, show (3 : Fin 6) ≤ 4 by decide,
      show ¬ ((5 : Fin 6) ≤ 4) by decide, ↓reduceIte] at h
    change _ = 2 at h; omega
  have hd5 : μ 1 5 + μ 3 5 + 2 * μ 5 5 = 1 := by
    have h := (degree_multigraphOfWeight_six μ 5).symm.trans (hdeg 5)
    simp only [show ¬ ((5 : Fin 6) ≤ 0) by decide, show ¬ ((5 : Fin 6) ≤ 1) by decide,
      show ¬ ((5 : Fin 6) ≤ 2) by decide, show ¬ ((5 : Fin 6) ≤ 3) by decide,
      show ¬ ((5 : Fin 6) ≤ 4) by decide, show (5 : Fin 6) ≤ 5 by decide,
      show (0 : Fin 6) ≤ 5 by decide, show (1 : Fin 6) ≤ 5 by decide,
      show (2 : Fin 6) ≤ 5 by decide, show (3 : Fin 6) ≤ 5 by decide,
      show (4 : Fin 6) ≤ 5 by decide, ↓reduceIte] at h
    change _ = 1 at h; omega
  have h04 : μ 0 4 = 0 := by
    by_contra h
    have hpos : 0 < μ 0 4 := Nat.pos_of_ne_zero h
    have h11 : μ 1 1 = 0 := by
      by_contra h'; exact hnf' 0 4 1 1 (by decide) (by decide) hpos (Nat.pos_of_ne_zero h')
        ⟨by decide, by decide⟩
    have h13 : μ 1 3 = 0 := by
      by_contra h'; exact hnf' 0 4 1 3 (by decide) (by decide) hpos (Nat.pos_of_ne_zero h')
        ⟨by decide, by decide⟩
    omega
  have h44_pos : 0 < μ 4 4 := by omega
  have h15 : μ 1 5 = 0 := by
    by_contra h
    exact hnf' 1 5 4 4 (by decide) (by decide) (Nat.pos_of_ne_zero h) h44_pos ⟨by decide, by decide⟩
  have h35 : μ 3 5 = 0 := by
    by_contra h
    exact hnf' 3 5 4 4 (by decide) (by decide) (Nat.pos_of_ne_zero h) h44_pos ⟨by decide, by decide⟩
  omega

/-- Exact maximum twin length of `twelveBitWord`. -/
theorem maxTwinLen_twelveBitWord : maxTwinLen twelveBitWord = 5 := by
  have hdel_le := deletionDist_twelveBitWord_le_two
  rw [shuffleDeletionDist_def, length_twelveBitWord] at hdel_le
  have hle6 : 2 * maxTwinLen twelveBitWord ≤ 12 := by
    simpa using two_mul_maxTwinLen_le_length twelveBitWord
  have hne6 : 2 * maxTwinLen twelveBitWord ≠ 12 := by
    simpa using mt (maxTwinLen_eq_half_iff_isShuffleSquare twelveBitWord).mp
      not_isShuffleSquare_twelveBitWord
  omega

/-- Exact deletion distance of `twelveBitWord`. -/
theorem deletionDist_twelveBitWord : shuffleDeletionDist twelveBitWord = 2 := by
  rw [shuffleDeletionDist_def, length_twelveBitWord, maxTwinLen_twelveBitWord]

/-- Run specification of the length-$30$ binary word $1^2 0^5 1 0^6 1^3 0^4 1^2 0^7$. -/
def thirtyBitRunSpec : List (Bool × ℕ) :=
  [(true, 2), (false, 5), (true, 1), (false, 6), (true, 3), (false, 4), (true, 2), (false, 7)]

/-- Unfolding characterization of `thirtyBitRunSpec`. -/
theorem thirtyBitRunSpec_def :
    thirtyBitRunSpec =
      [(true, 2), (false, 5), (true, 1), (false, 6), (true, 3), (false, 4),
        (true, 2), (false, 7)] := by rfl

/-- `thirtyBitRunSpec` is a valid $8$-run specification. -/
theorem isRunSpec_thirtyBitRunSpec : IsRunSpec thirtyBitRunSpec := by decide

/-- The length-$30$ binary word $1^2 0^5 1 0^6 1^3 0^4 1^2 0^7$. -/
def thirtyBitWord : List Bool := wordOfRuns thirtyBitRunSpec

/-- Unfolding characterization of `thirtyBitWord`. -/
theorem thirtyBitWord_def : thirtyBitWord = wordOfRuns thirtyBitRunSpec := by rfl

/-- Explicit block concatenation form of `thirtyBitWord`. -/
theorem thirtyBitWord_eq_append :
    thirtyBitWord =
      List.replicate 2 true ++ List.replicate 5 false ++ List.replicate 1 true ++
        List.replicate 6 false ++ List.replicate 3 true ++ List.replicate 4 false ++
        List.replicate 2 true ++ List.replicate 7 false := by
  rw [thirtyBitWord_def, wordOfRuns_def, thirtyBitRunSpec_def]
  simp

/-- Length of `thirtyBitWord`. -/
@[simp, grind =]
theorem length_thirtyBitWord : thirtyBitWord.length = 30 := by
  rw [thirtyBitWord_def, length_wordOfRuns, thirtyBitRunSpec_def]
  decide

/-- Multiplicity table on `Fin 8` witnessing the nest-free run multigraph of `thirtyBitWord`. -/
def thirtyBitMultiplicity (i j : Fin 8) : ℕ :=
  if (i.1, j.1) = (0, 0) then 1
  else if (i.1, j.1) = (1, 3) then 5
  else if (i.1, j.1) = (2, 4) then 1
  else if (i.1, j.1) = (3, 5) then 1
  else if (i.1, j.1) = (4, 6) then 2
  else if (i.1, j.1) = (5, 7) then 3
  else if (i.1, j.1) = (7, 7) then 2
  else 0

/-- Unfolding characterization of `thirtyBitMultiplicity`. -/
theorem thirtyBitMultiplicity_def (i j : Fin 8) :
    thirtyBitMultiplicity i j =
      if (i.1, j.1) = (0, 0) then 1
      else if (i.1, j.1) = (1, 3) then 5
      else if (i.1, j.1) = (2, 4) then 1
      else if (i.1, j.1) = (3, 5) then 1
      else if (i.1, j.1) = (4, 6) then 2
      else if (i.1, j.1) = (5, 7) then 3
      else if (i.1, j.1) = (7, 7) then 2
      else 0 := by rfl

/-- The ordered $8$-vertex multigraph built from `thirtyBitMultiplicity` is a shuffle-square graph
for `thirtyBitWord` (via its $8$-run equivalence). -/
theorem isShuffleSquareGraph_thirtyBitWord :
    IsShuffleSquareGraph thirtyBitWord
      ((multigraphOfWeight 8 thirtyBitMultiplicity).map
        (Fin.castOrderIso (by
          rw [thirtyBitWord_def, length_runs_wordOfRuns isRunSpec_thirtyBitRunSpec]
          rfl : 8 = (runs thirtyBitWord).length))) := by
  have hruns : 8 = (runs thirtyBitWord).length := by
    rw [thirtyBitWord_def, length_runs_wordOfRuns isRunSpec_thirtyBitRunSpec]; rfl
  let iso : Fin 8 ≃o Fin (runs thirtyBitWord).length := Fin.castOrderIso hruns
  have hlet8 : ∀ i j : Fin 8, i ≤ j → 0 < thirtyBitMultiplicity i j →
      (thirtyBitRunSpec[i.1]).1 = (thirtyBitRunSpec[j.1]).1 := by decide
  have hdeg8 : ∀ i : Fin 8,
      (multigraphOfWeight 8 thirtyBitMultiplicity).degree i = (thirtyBitRunSpec[i.1]).2 := by
    intro i; rw [degree_multigraphOfWeight]; revert i; decide
  have hnf8 : IsNestFree (multigraphOfWeight 8 thirtyBitMultiplicity) :=
    (isNestFree_multigraphOfWeight_iff 8 thirtyBitMultiplicity).mpr (by decide)
  rw [isShuffleSquareGraph_iff]
  refine ⟨?_, ?_, hnf8.map_of_monotone iso.monotone⟩
  · rintro ⟨a, b, k⟩ u v hlink
    rw [Graph.map_isLink] at hlink; obtain ⟨i, j, hij, rfl, rfl⟩ := hlink
    obtain ⟨hab, hk, hsym⟩ := multigraphOfWeight_isLink.mp hij
    have heq := hlet8 a b hab (Nat.zero_lt_of_lt hk)
    rw [runLetter_cast_eq isRunSpec_thirtyBitRunSpec thirtyBitWord_def hruns i i.2,
      runLetter_cast_eq isRunSpec_thirtyBitRunSpec thirtyBitWord_def hruns j j.2]
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · exact heq.symm
  · intro u
    let i := iso.symm u
    rw [← iso.apply_symm_apply u,
      degree_map_orderIso (finite_edgeSet_multigraphOfWeight 8 thirtyBitMultiplicity) iso i,
      hdeg8 i, runLen_cast_eq isRunSpec_thirtyBitRunSpec thirtyBitWord_def hruns i i.2]
    rfl

/-- The length-$30$ binary word $1^2 0^5 1 0^6 1^3 0^4 1^2 0^7$ (`thirtyBitWord`) is a shuffle
square, proved via `IsShuffleSquareGraph.isShuffleSquare` on its $8$-run multigraph. -/
theorem isShuffleSquare_thirtyBitWord : IsShuffleSquare thirtyBitWord :=
  isShuffleSquareGraph_thirtyBitWord.isShuffleSquare

end Papers.arxiv_2503_22043
