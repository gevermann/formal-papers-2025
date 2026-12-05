module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrej Dujella and László Szalay, "Four squares from three numbers", arXiv:2506.14013
   (2025-06-16), https://arxiv.org/abs/2506.14013. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RegularQuadruple
public import Papers.arxiv_2506_14013.Construction
public import Papers.arxiv_2506_14013.Sequences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitely Many Four-Square Diophantine Triples (`arXiv:2506.14013`)

This module formalizes the main theorem, introductory examples and
constructions, regular Diophantine triple properties, numerical witnesses, and index-mismatch
errata disproofs from Andrej Dujella and László Szalay, *Four squares from three numbers*
(`arXiv:2506.14013`, `four-squares.tex`).

## Main declarations

- **Four-square property predicate**: `Papers.arxiv_2506_14013.IsFourSquareTriple`,
  `isFourSquareTriple_def`, `isFourSquareTriple_iff`, `isFourSquareTriple_iff_squares`
  (automatic distinctness from `1 < a, 1 < b, 1 < c` and pairwise squares), together with
  bridges `isFourSquareTriple_iff_isDiophantineTuple` (`Finset.IsDiophantineTuple _ 1 3`),
  `isFourSquare_one_iff_isDiophantineTuple` ($a = 1$ degeneration), and
  `Finset.IsEulerRegularTriple _ 1`.
- **Introductory families and examples**:
  - `isDiophantineTuple_quadruple_family_one`: Fermat's quadruple `{1, 3, 8, 120}` and the
    infinite family `{k, k + 2, 4k + 4, 16k^3 + 48k^2 + 44k + 12}` ($k \ge 1$) via
    `PaperLib.NumberTheory.DiophantineTuple.Basic`.
  - `isDiophantineTuple_degenerate_one`: degenerate `a = 1` family `{1, k^2 - 1, (k + 1)^2 - 1}`
    ($k \ge 2$) and its infinitude.
  - `isFourSquareTriple_brown_examples`: verification of all 10 triples from Section 14.5 of
    Brown's book cited in the introduction.
  - `isFourSquareTriple_observed_examples`: verification of all 15 observed $(A^2 + 4, b, c)$
    triples in Section 2.
- **Constructed infinite family and Theorem 1**:
  - `fourSqTripleA`, `fourSqTripleR`, `fourSqTripleB`, `fourSqTripleC`, `fourSqTripleK`:
    natural-number coordinates along $(x, y) = (P_{n+1}, P_n)$ for $n \in \mathbb{N}$.
  - `fourSqTriple_sequence_formulas`: agreement with $A_n^2 + 4$ and
    $A_n^2 R_n + A_{n+1} - 2$.
  - `isFourSquareTriple_fourSqTriple`: every $n \in \mathbb{N}$ yields a four-square triple with
    $1 < a_n < b_n < c_n$, which is also an Euler-regular `D(1)`-triple.
  - `isFourSquareTriple_small_family`: smaller-triple family
    $r_{\mathrm{small}} = A_n^2 R_{n-1} - A_{n-1} - 2$ ($n \ge 1$).
  - `infinite_isFourSquareTriple`, `infinite_finset_isFourSquareTriple`: infinitude of
    four-square triples of integers greater than `1`, both as ordered triples and
    as `Finset ℕ` `D(1)`-triples.
- **Concrete $n = 4$ vs $n = 5$ example and errata disproofs**:
  - `fourSqTriple_four_eq`, `fourSqTriple_five_eq`: exact values at $n = 4$ and $n = 5$
    (showing the printed values on lines 186–188 occur at $n = 5$, $(x, y) = (780, 209)$, rather
    than $n = 4$, $(x, y) = (209, 56)$), plus the `n = 4` non-equality disproof
    `not_fourSqTriple_four_eq_printed`, and the negative-index notation disproofs
    `not_neg_fourSqA_neg_indices` and `not_fourSqR_neg_indices`.

## Source correspondence

* `four-squares.tex`:
  * Section 1, lines 70–72: `Finset.isDiophantineTuple_fermat`,
    `isDiophantineTuple_quadruple_family_one`.
  * Section 1, lines 86–96: `IsFourSquareTriple`, `isDiophantineTuple_degenerate_one`,
    `infinite_degenerate_one_triples`, `isFourSquareTriple_brown_examples`.
  * Section 1, Theorem 1 (`\label{tm1}`, lines 100–103): `infinite_isFourSquareTriple`,
    `infinite_finset_isFourSquareTriple`.
  * Section 2, lines 107–130: `isEulerRegularTriple_of_regular`,
    `isFourSquareTriple_observed_examples`.
  * Section 2, lines 136, 142–146, 165–188: `fourSqTripleA`, `fourSqTripleB`,
    `fourSqTripleC`, `fourSqTriple_sequence_formulas`, `isFourSquareTriple_fourSqTriple`,
    `isFourSquareTriple_small_family`, `fourSqTriple_four_eq`, `fourSqTriple_five_eq`,
    `not_fourSqTriple_four_eq_printed`, `not_neg_fourSqA_neg_indices`,
    `not_fourSqR_neg_indices`.

## Formalization Notes

See `README.md#formalization-notes` for the $n = 4$ vs $n = 5$ example index shift on lines
186–188 and the negative-index notation notes on lines 136 and 145.
-/

@[expose] public section

namespace Papers.arxiv_2506_14013

/-! ### Four-square Diophantine triple predicate -/

/-- A triple `(a, b, c) : ℕ × ℕ × ℕ` is a four-square Diophantine triple (with elements greater
than `1`) if `1 < a`, `1 < b`, `1 < c`, `a`, `b`, `c` are pairwise distinct, and `a * b + 1`,
`a * c + 1`, `b * c + 1`, and `a * b * c + 1` are all perfect squares. -/
def IsFourSquareTriple (a b c : ℕ) : Prop :=
  1 < a ∧ 1 < b ∧ 1 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1) ∧
    IsSquare (a * b * c + 1)

/-- Defining formula for `IsFourSquareTriple`. -/
theorem isFourSquareTriple_def (a b c : ℕ) :
    IsFourSquareTriple a b c =
      (1 < a ∧ 1 < b ∧ 1 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1) ∧
        IsSquare (a * b * c + 1)) := rfl

/-- Unfolding characterization of `IsFourSquareTriple`. -/
@[simp, grind =]
theorem isFourSquareTriple_iff {a b c : ℕ} :
    IsFourSquareTriple a b c ↔
      1 < a ∧ 1 < b ∧ 1 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1) ∧
        IsSquare (a * b * c + 1) := Iff.rfl

private lemma isSquare_nat_of_int {n : ℕ} {z : ℤ} (h : (n : ℤ) = z ^ 2) : IsSquare n := by
  refine ⟨z.natAbs, ?_⟩
  have hz : (n : ℤ) = (z.natAbs : ℤ) * (z.natAbs : ℤ) := by
    rw [h, sq, ← Int.natAbs_mul_self]
    rfl
  exact_mod_cast hz

/-- Equivalence between `IsFourSquareTriple a b c` and
`({a, b, c} : Finset ℕ).IsDiophantineTuple 1 3` together with `1 < a`, `1 < b`, `1 < c`, and
`IsSquare (a * b * c + 1)`. -/
theorem isFourSquareTriple_iff_isDiophantineTuple {a b c : ℕ} :
    IsFourSquareTriple a b c ↔
      1 < a ∧ 1 < b ∧ 1 < c ∧ PaperLib.Finset.IsDiophantineTuple {a, b, c} 1 3 ∧
        IsSquare (a * b * c + 1) := by
  rw [isFourSquareTriple_iff, PaperLib.Finset.isDiophantineTuple_triple_iff]
  refine ⟨fun ⟨ha, hb, hc, hab, hac, hbc, h1, h2, h3, h4⟩ ↦
    ⟨ha, hb, hc, ⟨by omega, by omega, by omega, hab, hac, hbc, ?_, ?_, ?_⟩, h4⟩,
    fun ⟨ha, hb, hc, ⟨_, _, _, hab, hac, hbc, h1, h2, h3⟩, h4⟩ ↦
      ⟨ha, hb, hc, hab, hac, hbc, ?_, ?_, ?_, h4⟩⟩
  · rcases h1 with ⟨r, hr⟩; exact ⟨r, by exact_mod_cast hr⟩
  · rcases h2 with ⟨s, hs⟩; exact ⟨s, by exact_mod_cast hs⟩
  · rcases h3 with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
  · rcases h1 with ⟨r, hr⟩
    exact isSquare_nat_of_int (z := r) (by rw [sq]; exact_mod_cast hr)
  · rcases h2 with ⟨s, hs⟩
    exact isSquare_nat_of_int (z := s) (by rw [sq]; exact_mod_cast hs)
  · rcases h3 with ⟨t, ht⟩
    exact isSquare_nat_of_int (z := t) (by rw [sq]; exact_mod_cast ht)

private lemma ne_of_mul_add_one_isSquare {a b : ℕ} (ha : 0 < a) (h : IsSquare (a * b + 1)) :
    a ≠ b := by
  rintro rfl
  rcases h with ⟨r, hr⟩
  have hlt : a * a < r * r := by omega
  have har : a < r := by
    by_contra hle
    have hmul := Nat.mul_le_mul (not_lt.mp hle) (not_lt.mp hle)
    omega
  have hsq : (a + 1) * (a + 1) ≤ r * r := Nat.mul_le_mul har har
  have hexp : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  omega

/-- Pairwise distinctness of `a`, `b`, `c` is automatic whenever `1 < a`, `1 < b`, `1 < c`
and `a * b + 1`, `a * c + 1`, `b * c + 1` are perfect squares. -/
theorem isFourSquareTriple_iff_squares {a b c : ℕ} :
    IsFourSquareTriple a b c ↔
      1 < a ∧ 1 < b ∧ 1 < c ∧
        IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1) ∧
        IsSquare (a * b * c + 1) := by
  rw [isFourSquareTriple_iff]
  refine ⟨fun ⟨ha, hb, hc, _, _, _, h1, h2, h3, h4⟩ ↦ ⟨ha, hb, hc, h1, h2, h3, h4⟩,
    fun ⟨ha, hb, hc, h1, h2, h3, h4⟩ ↦
      ⟨ha, hb, hc, ne_of_mul_add_one_isSquare (by omega) h1,
        ne_of_mul_add_one_isSquare (by omega) h2,
        ne_of_mul_add_one_isSquare (by omega) h3, h1, h2, h3, h4⟩⟩

/-- For `a = 1` and distinct `b, c > 1`, the four square conditions on `(1, b, c)`
degenerate to the three conditions that `b + 1`, `c + 1`, and `b * c + 1` are squares, i.e.,
that `{1, b, c}` is a `D(1)`-triple. -/
theorem isFourSquare_one_iff_isDiophantineTuple {b c : ℕ} (hb : 1 < b) (hc : 1 < c)
    (hbc : b ≠ c) :
    (IsSquare (1 * b + 1) ∧ IsSquare (1 * c + 1) ∧ IsSquare (b * c + 1) ∧
      IsSquare (1 * b * c + 1)) ↔
      PaperLib.Finset.IsDiophantineTuple {1, b, c} 1 3 := by
  rw [PaperLib.Finset.isDiophantineTuple_triple_iff]
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦
    ⟨by decide, by omega, by omega, by omega, by omega, hbc, ?_, ?_, ?_⟩,
    fun ⟨_, _, _, _, _, _, h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases h1 with ⟨r, hr⟩; exact ⟨r, by exact_mod_cast hr⟩
  · rcases h2 with ⟨s, hs⟩; exact ⟨s, by exact_mod_cast hs⟩
  · rcases h3 with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
  · rcases h1 with ⟨r, hr⟩
    exact isSquare_nat_of_int (z := r) (by rw [sq]; exact_mod_cast hr)
  · rcases h2 with ⟨s, hs⟩
    exact isSquare_nat_of_int (z := s) (by rw [sq]; exact_mod_cast hs)
  · rcases h3 with ⟨t, ht⟩
    exact isSquare_nat_of_int (z := t) (by rw [sq]; exact_mod_cast ht)
  · rcases h3 with ⟨t, ht⟩
    rw [one_mul]
    exact isSquare_nat_of_int (z := t) (by rw [sq]; exact_mod_cast ht)

/-- Any regular Diophantine triple `c = a + b + 2 * r` with `a * b + 1 = r ^ 2` and
`0 < a < b` is an Euler-regular `D(1)`-triple (`Finset.IsEulerRegularTriple`). -/
theorem isEulerRegularTriple_of_regular {a b r : ℕ}
    (ha : 0 < a) (hab : a < b) (hr : a * b + 1 = r ^ 2) :
    PaperLib.Finset.IsEulerRegularTriple {a, b, a + b + 2 * r} 1 :=
  PaperLib.Finset.isEulerRegularTriple_euler_triple ha (ha.trans hab) hab.ne
    (by exact_mod_cast hr)

private lemma isFourSquareTriple_of_witnesses {a b c r k : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hreg : c = a + b + 2 * r) (hk : a * b * c + 1 = k ^ 2) :
    IsFourSquareTriple a b c := by
  rw [isFourSquareTriple_iff]
  refine ⟨ha, hb, hc, hab, hac, hbc, ⟨r, by rw [hr, sq]⟩, ⟨a + r, ?_⟩, ⟨b + r, ?_⟩,
    ⟨k, by rw [hk, sq]⟩⟩
  · have h : a * c + 1 = (a + r) * (a + r) := by rw [hreg]; nlinarith
    exact h
  · have h : b * c + 1 = (b + r) * (b + r) := by rw [hreg]; nlinarith
    exact h

/-! ### Introductory facts and numerical examples -/

/-- Infinite family `{k, k + 2, 4k + 4, 16k^3 + 48k^2 + 44k + 12}` of Diophantine quadruples
for `k ≥ 1`, bridged to `Finset.isDiophantineTuple_quadruple_family`. -/
theorem isDiophantineTuple_quadruple_family_one {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.Finset.IsDiophantineTuple
      {k, k + 2, 4 * k + 4, 16 * k ^ 3 + 48 * k ^ 2 + 44 * k + 12} 1 4 :=
  PaperLib.Finset.isDiophantineTuple_quadruple_family hk

/-- Degenerate `a = 1` triples `{1, k^2 - 1, (k + 1)^2 - 1}` for `k ≥ 2`: `b + 1`, `c + 1`,
and `b * c + 1` are all perfect squares, forming a `D(1)`-triple. -/
theorem isDiophantineTuple_degenerate_one {k : ℕ} (hk : 2 ≤ k) :
    PaperLib.Finset.IsDiophantineTuple {1, k ^ 2 - 1, (k + 1) ^ 2 - 1} 1 3 ∧
      IsSquare ((k ^ 2 - 1) + 1) ∧ IsSquare (((k + 1) ^ 2 - 1) + 1) ∧
      IsSquare ((k ^ 2 - 1) * ((k + 1) ^ 2 - 1) + 1) := by
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hk12 : 9 ≤ (k + 1) ^ 2 := by nlinarith
  have h1 : k ^ 2 - 1 + 1 = k ^ 2 := by omega
  have h2 : (k + 1) ^ 2 - 1 + 1 = (k + 1) ^ 2 := by omega
  have hge : 1 ≤ k ^ 2 + k := by nlinarith
  have h3 : (k ^ 2 - 1) * ((k + 1) ^ 2 - 1) + 1 = (k ^ 2 + k - 1) ^ 2 := by
    zify [show 1 ≤ k ^ 2 by omega, show 1 ≤ (k + 1) ^ 2 by omega, hge]
    ring
  refine ⟨?_, ⟨k, by rw [h1, sq]⟩, ⟨k + 1, by rw [h2, sq]⟩, ⟨k ^ 2 + k - 1, by rw [h3, sq]⟩⟩
  rw [PaperLib.Finset.isDiophantineTuple_triple_iff]
  refine ⟨by decide, by omega, by omega, by omega, by omega, by nlinarith,
    ⟨(k : ℤ), by push_cast [one_mul]; rw [← sq]; exact_mod_cast h1⟩,
    ⟨(k + 1 : ℤ), by push_cast [one_mul]; rw [← sq]; exact_mod_cast h2⟩,
    ⟨((k ^ 2 + k - 1 : ℕ) : ℤ), by rw [← sq]; exact_mod_cast h3⟩⟩

/-- Infinitely many degenerate `D(1)`-triples `{1, b, c}` exist. -/
theorem infinite_degenerate_one_triples :
    {p : ℕ × ℕ | PaperLib.Finset.IsDiophantineTuple {1, p.1, p.2} 1 3 ∧
      1 < p.1 ∧ 1 < p.2}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ ↦ ((j + 2) ^ 2 - 1, (j + 3) ^ 2 - 1)) ?_ ?_
  · intro i j hij
    have h1 : (i + 2) ^ 2 - 1 = (j + 2) ^ 2 - 1 := congrArg Prod.fst hij
    have hi : 4 ≤ (i + 2) ^ 2 := by
      have : (i + 2) ^ 2 = i * i + 4 * i + 4 := by ring
      omega
    have hj : 4 ≤ (j + 2) ^ 2 := by
      have : (j + 2) ^ 2 = j * j + 4 * j + 4 := by ring
      omega
    have hsq : (i + 2) ^ 2 = (j + 2) ^ 2 := by omega
    nlinarith [hsq]
  · intro j
    have hj0 : 4 ≤ (j + 2) ^ 2 := by
      have : (j + 2) ^ 2 = j * j + 4 * j + 4 := by ring
      omega
    have hj2 : 9 ≤ (j + 3) ^ 2 := by
      have : (j + 3) ^ 2 = j * j + 6 * j + 9 := by ring
      omega
    have h := (isDiophantineTuple_degenerate_one (k := j + 2) (by omega)).1
    exact ⟨by simpa [Nat.add_assoc] using h, by omega, by omega⟩

/-- All ten triples from Brown's list satisfy `IsFourSquareTriple`. -/
theorem isFourSquareTriple_brown_examples :
    IsFourSquareTriple 5 7 24 ∧
    IsFourSquareTriple 8 45 91 ∧
    IsFourSquareTriple 8 105 171 ∧
    IsFourSquareTriple 3 133 176 ∧
    IsFourSquareTriple 11 105 184 ∧
    IsFourSquareTriple 20 84 186 ∧
    IsFourSquareTriple 44 102 280 ∧
    IsFourSquareTriple 40 119 297 ∧
    IsFourSquareTriple 24 301 495 ∧
    IsFourSquareTriple 24 477 715 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isFourSquareTriple_of_witnesses (r := 6) (k := 29)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 19) (k := 181)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 29) (k := 379)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 20) (k := 265)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 34) (k := 461)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 41) (k := 559)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 67) (k := 1121)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 69) (k := 1189)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 85) (k := 1891)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 107) (k := 2861)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)

/-- All fifteen observed triples of the form $(A^2 + 4, b, c)$ satisfy
`IsFourSquareTriple`. -/
theorem isFourSquareTriple_observed_examples :
    IsFourSquareTriple 8 45 91 ∧
    IsFourSquareTriple 8 105 171 ∧
    IsFourSquareTriple 20 84 186 ∧
    IsFourSquareTriple 40 119 297 ∧
    IsFourSquareTriple 40 2387 3045 ∧
    IsFourSquareTriple 85 672 1235 ∧
    IsFourSquareTriple 85 11859 13952 ∧
    IsFourSquareTriple 533 33475 42456 ∧
    IsFourSquareTriple 533 509736 543235 ∧
    IsFourSquareTriple 1160 165627 194509 ∧
    IsFourSquareTriple 1160 2449135 2556897 ∧
    IsFourSquareTriple 7400 7102165 7568067 ∧
    IsFourSquareTriple 7400 101263737 103002439 ∧
    IsFourSquareTriple 16133 34117191 35617120 ∧
    IsFourSquareTriple 16133 482768440 488366151 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isFourSquareTriple_brown_examples.2.1
  · exact isFourSquareTriple_brown_examples.2.2.1
  · exact isFourSquareTriple_brown_examples.2.2.2.2.2.1
  · exact isFourSquareTriple_brown_examples.2.2.2.2.2.2.2.1
  · exact isFourSquareTriple_of_witnesses (r := 309) (k := 17051)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 239) (k := 8399)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 1004) (k := 118591)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 4224) (k := 870349)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 16483) (k := 12148709)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 13861) (k := 6113141)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 53301) (k := 85229899)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 229251) (k := 630672251)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 865651) (k := 8785502149)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 741898) (k := 4427653231)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isFourSquareTriple_of_witnesses (r := 2790789) (k := 61673668211)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)

/-! ### Constructed infinite family and Theorem 1 -/

/-- First coordinate $a_n$ of the infinite four-square triple family evaluated at
$(x, y) = (P_{n+1}, P_n)$. -/
def fourSqTripleA (n : ℕ) : ℕ :=
  (fourSqPolyA (fourSqP (n + 1)) (fourSqP n)).natAbs

/-- Defining formula for `fourSqTripleA`. -/
theorem fourSqTripleA_def (n : ℕ) :
    fourSqTripleA n = (fourSqPolyA (fourSqP (n + 1)) (fourSqP n)).natAbs := rfl

/-- Regular square-root parameter $r_n$ of the infinite four-square triple family evaluated at
$(x, y) = (P_{n+1}, P_n)$. -/
def fourSqTripleR (n : ℕ) : ℕ :=
  (fourSqPolyR (fourSqP (n + 1)) (fourSqP n)).natAbs

/-- Defining formula for `fourSqTripleR`. -/
theorem fourSqTripleR_def (n : ℕ) :
    fourSqTripleR n = (fourSqPolyR (fourSqP (n + 1)) (fourSqP n)).natAbs := rfl

/-- Second coordinate $b_n$ of the infinite four-square triple family evaluated at
$(x, y) = (P_{n+1}, P_n)$. -/
def fourSqTripleB (n : ℕ) : ℕ :=
  (fourSqPolyB (fourSqP (n + 1)) (fourSqP n)).natAbs

/-- Defining formula for `fourSqTripleB`. -/
theorem fourSqTripleB_def (n : ℕ) :
    fourSqTripleB n = (fourSqPolyB (fourSqP (n + 1)) (fourSqP n)).natAbs := rfl

/-- Third coordinate $c_n$ of the infinite four-square triple family evaluated at
$(x, y) = (P_{n+1}, P_n)$. -/
def fourSqTripleC (n : ℕ) : ℕ :=
  (fourSqPolyC (fourSqP (n + 1)) (fourSqP n)).natAbs

/-- Defining formula for `fourSqTripleC`. -/
theorem fourSqTripleC_def (n : ℕ) :
    fourSqTripleC n = (fourSqPolyC (fourSqP (n + 1)) (fourSqP n)).natAbs := rfl

/-- Fourth square-root witness $k_n$ satisfying $a_n b_n c_n + 1 = k_n^2$. -/
def fourSqTripleK (n : ℕ) : ℕ :=
  (fourSqPolyK (fourSqP (n + 1)) (fourSqP n)).natAbs

/-- Defining formula for `fourSqTripleK`. -/
theorem fourSqTripleK_def (n : ℕ) :
    fourSqTripleK n = (fourSqPolyK (fourSqP (n + 1)) (fourSqP n)).natAbs := rfl

private lemma fourSqTriple_ordered_int (n : ℕ) :
    1 < fourSqPolyA (fourSqP (n + 1)) (fourSqP n) ∧
      fourSqPolyA (fourSqP (n + 1)) (fourSqP n) <
        fourSqPolyB (fourSqP (n + 1)) (fourSqP n) ∧
      fourSqPolyB (fourSqP (n + 1)) (fourSqP n) <
        fourSqPolyC (fourSqP (n + 1)) (fourSqP n) ∧
      0 < fourSqPolyR (fourSqP (n + 1)) (fourSqP n) := by
  refine one_lt_fourSqPoly_ordered (fourSqP_hom n) (fourSqP_natCast_nonneg n) ?_
  simpa [Nat.cast_add, Nat.cast_one] using three_mul_fourSqP_lt_succ n

/-- Integer casts of `fourSqTripleA`, `fourSqTripleR`, `fourSqTripleB`, `fourSqTripleC` equal
the corresponding `fourSqPoly*` values for every $n \in \mathbb{N}$. -/
theorem fourSqTriple_coe (n : ℕ) :
    (fourSqTripleA n : ℤ) = fourSqPolyA (fourSqP (n + 1)) (fourSqP n) ∧
      (fourSqTripleR n : ℤ) = fourSqPolyR (fourSqP (n + 1)) (fourSqP n) ∧
      (fourSqTripleB n : ℤ) = fourSqPolyB (fourSqP (n + 1)) (fourSqP n) ∧
      (fourSqTripleC n : ℤ) = fourSqPolyC (fourSqP (n + 1)) (fourSqP n) := by
  obtain ⟨ha, hab, hbc, hr⟩ := fourSqTriple_ordered_int n
  refine ⟨Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega),
    Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)⟩

/-- Sequence-form formulas $a_n = A_n^2 + 4$ and $r_n = A_n^2 R_n + A_{n+1} - 2$ for every
$n \in \mathbb{N}$. -/
theorem fourSqTriple_sequence_formulas (n : ℕ) :
    (fourSqTripleA n : ℤ) = fourSqA n ^ 2 + 4 ∧
      (fourSqTripleR n : ℤ) = fourSqA n ^ 2 * fourSqR n + fourSqA (n + 1) - 2 := by
  obtain ⟨ha, hr, _, _⟩ := fourSqTriple_coe n
  have hhom : (fourSqP (n + 1) : ℚ) ^ 2 -
      4 * (fourSqP (n + 1) : ℚ) * (fourSqP n : ℚ) + (fourSqP n : ℚ) ^ 2 = 1 := by
    exact_mod_cast fourSqP_hom n
  have ha_rat := fourSqARat_eq_sq_add_four hhom
  rw [← coe_fourSqPolyA] at ha_rat
  have haZ : fourSqPolyA (fourSqP (n + 1)) (fourSqP n) =
      (fourSqP (n + 1) + 2 * fourSqP n) ^ 2 + 4 := by
    exact_mod_cast ha_rat
  have hr_rat := fourSqRRat_eq_sequence_form hhom
  rw [← coe_fourSqPolyR (fourSqP_hom n)] at hr_rat
  have hR_rat := coe_fourSqR_eq_rat n
  have hAn : fourSqA n = fourSqP (n + 1) + 2 * fourSqP n :=
    fourSqA_eq_fourSqP n
  have hAn1 : fourSqA (n + 1) = 6 * fourSqP (n + 1) - fourSqP n := by
    rw [fourSqA_eq_fourSqP]
    have hp := fourSqP_succ (n + 1)
    rw [show (n + 1 : ℤ) + 1 = (n : ℤ) + 2 by ring,
      show (n + 1 : ℤ) - 1 = (n : ℤ) by ring] at hp
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
    linarith
  refine ⟨by rw [ha, haZ, hAn], ?_⟩
  have hq : ((fourSqTripleR n : ℤ) : ℚ) =
      ((fourSqA n ^ 2 * fourSqR n + fourSqA (n + 1) - 2 : ℤ) : ℚ) := by
    rw [hr, hr_rat, ← hR_rat, hAn, hAn1]
    push_cast
    ring
  exact_mod_cast hq

/-- Every stage $n \in \mathbb{N}$ of the constructed family satisfies $1 < a_n < b_n < c_n$,
`IsFourSquareTriple (fourSqTripleA n) (fourSqTripleB n) (fourSqTripleC n)`, and
`Finset.IsEulerRegularTriple {fourSqTripleA n, fourSqTripleB n, fourSqTripleC n} 1`. -/
theorem isFourSquareTriple_fourSqTriple (n : ℕ) :
    1 < fourSqTripleA n ∧ fourSqTripleA n < fourSqTripleB n ∧
      fourSqTripleB n < fourSqTripleC n ∧
      IsFourSquareTriple (fourSqTripleA n) (fourSqTripleB n) (fourSqTripleC n) ∧
      PaperLib.Finset.IsEulerRegularTriple
        {fourSqTripleA n, fourSqTripleB n, fourSqTripleC n} 1 := by
  obtain ⟨ha_lt, hab_lt, hbc_lt, hr_pos⟩ := fourSqTriple_ordered_int n
  obtain ⟨ha_eq, hr_eq, hb_eq, hc_eq⟩ := fourSqTriple_coe n
  have ha1 : 1 < fourSqTripleA n := by omega
  have hab : fourSqTripleA n < fourSqTripleB n := by omega
  have hbc : fourSqTripleB n < fourSqTripleC n := by omega
  have hc_reg : fourSqTripleC n = fourSqTripleA n + fourSqTripleB n + 2 * fourSqTripleR n := by
    have hZ := fourSqPolyC_eq_add_add_two_mul (fourSqP_hom n)
    omega
  have hab1 : fourSqTripleA n * fourSqTripleB n + 1 = fourSqTripleR n ^ 2 := by
    have hZ := fourSqPolyA_mul_B_add_one (fourSqP_hom n)
    zify
    rw [ha_eq, hb_eq, hr_eq]
    exact hZ
  have habc1 : fourSqTripleA n * fourSqTripleB n * fourSqTripleC n + 1 =
      fourSqTripleK n ^ 2 := by
    have hZ := fourSqPolyA_mul_B_mul_C_add_one (fourSqP_hom n)
    have hKsq : (fourSqPolyK (fourSqP (n + 1)) (fourSqP n)) ^ 2 =
        (fourSqTripleK n : ℤ) ^ 2 := by
      rw [fourSqTripleK_def, sq, sq, ← Int.natAbs_mul_self]
      rfl
    zify
    rw [ha_eq, hb_eq, hc_eq, ← hKsq]
    exact hZ
  refine ⟨ha1, hab, hbc, ?_, ?_⟩
  · exact isFourSquareTriple_of_witnesses ha1 (ha1.trans hab) ((ha1.trans hab).trans hbc)
      hab.ne (hab.trans hbc).ne hbc.ne hab1 hc_reg habc1
  · rw [hc_reg]
    exact isEulerRegularTriple_of_regular (by omega) hab hab1

/-- Strict monotonicity of $n \mapsto a_n = \mathrm{fourSqTripleA}\,n$ on $\mathbb{N}$. -/
theorem strictMono_fourSqTripleA : StrictMono fourSqTripleA := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hA0 := (fourSqTriple_sequence_formulas n).1
  have hA1 := (fourSqTriple_sequence_formulas (n + 1)).1
  have hAn : fourSqA n = fourSqP (n + 1) + 2 * fourSqP n :=
    fourSqA_eq_fourSqP n
  have hAn1 : fourSqA ((n : ℤ) + 1) =
      fourSqP ((n : ℤ) + 2) + 2 * fourSqP ((n : ℤ) + 1) := by
    rw [fourSqA_eq_fourSqP, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
  have hnn := fourSqP_natCast_nonneg n
  have hp1 := three_mul_fourSqP_lt_succ n
  have hp2 : 3 * fourSqP ((n : ℤ) + 1) < fourSqP ((n : ℤ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using three_mul_fourSqP_lt_succ (n + 1)
  have hpos1 : 0 < fourSqA n := by omega
  have hltA : fourSqA n < fourSqA (((n + 1 : ℕ) : ℤ)) := by
    have hlt' : fourSqA n < fourSqA ((n : ℤ) + 1) := by omega
    simpa [Nat.cast_add, Nat.cast_one] using hlt'
  have hsq : fourSqA n ^ 2 < fourSqA (((n + 1 : ℕ) : ℤ)) ^ 2 := by nlinarith
  omega

/-- Smaller-triple construction ($r = A_n^2 R_{n-1} - A_{n-1} - 2$): for every $n \ge 1$,
evaluating `fourSqARat`, `fourSqBSmallRat`, `fourSqCSmallRat` at $(x, y) = (P_{n+1}, P_n)$
yields a four-square Diophantine triple satisfying the exact sequence formula for
$r_{\mathrm{small}}$. -/
theorem isFourSquareTriple_small_family {n : ℕ} (hn : 1 ≤ n) :
    ∃ a b c r k : ℕ,
      (a : ℚ) = fourSqARat (fourSqP (n + 1)) (fourSqP n) ∧
      (b : ℚ) = fourSqBSmallRat (fourSqP (n + 1)) (fourSqP n) ∧
      (c : ℚ) = fourSqCSmallRat (fourSqP (n + 1)) (fourSqP n) ∧
      (r : ℤ) = fourSqA n ^ 2 * fourSqR ((n : ℤ) - 1) -
        fourSqA ((n : ℤ) - 1) - 2 ∧
      (r : ℚ) = fourSqRSmallRat (fourSqP (n + 1)) (fourSqP n) ∧
      (k : ℚ) = fourSqKSmallRat (fourSqP (n + 1)) (fourSqP n) ∧
      1 < a ∧ a < b ∧ b < c ∧ IsFourSquareTriple a b c := by
  let x : ℤ := fourSqP (n + 1)
  let y : ℤ := fourSqP n
  have hhomZ : x ^ 2 - 4 * x * y + y ^ 2 = 1 := fourSqP_hom n
  have hhomQ : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast hhomZ
  let rZ : ℤ := fourSqA n ^ 2 * fourSqR ((n : ℤ) - 1) - fourSqA ((n : ℤ) - 1) - 2
  let aZ : ℤ := fourSqPolyA x y
  have hR_prev : (fourSqR ((n : ℤ) - 1) : ℚ) = (3 * (x : ℚ) - 7 * y - 1) / 2 := by
    have hRn1 := coe_fourSqR_eq_rat ((n : ℤ) - 1)
    have hp := fourSqP_succ n
    have hp' : fourSqP ((n : ℤ) - 1) = 4 * y - x := by
      have hp1 : fourSqP ((n : ℤ) + 1) = x := rfl
      have hp0 : fourSqP (n : ℤ) = y := rfl
      linarith
    rw [show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, hp'] at hRn1
    rw [hRn1]
    have hp0q : (fourSqP (n : ℤ) : ℚ) = y := rfl
    rw [hp0q]
    push_cast
    ring
  have hA_prev : fourSqA ((n : ℤ) - 1) = 9 * y - 2 * x := by
    rw [fourSqA_eq_fourSqP, show (n : ℤ) - 1 + 1 = (n : ℤ) by ring]
    have hp := fourSqP_succ n
    have hp1 : fourSqP ((n : ℤ) + 1) = x := rfl
    have hp0 : fourSqP (n : ℤ) = y := rfl
    linarith
  have hr_eq_rat : (rZ : ℚ) = fourSqRSmallRat x y := by
    have hAn : fourSqA n = x + 2 * y := fourSqA_eq_fourSqP n
    have hrQ := fourSqRSmallRat_eq_sequence_form hhomQ
    rw [hrQ]
    dsimp [rZ]
    push_cast
    rw [hR_prev, hA_prev, hAn]
    push_cast
    ring
  have hy_pos : 0 < y := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm := fourSqP_natCast_succ_pos m
    change 0 < fourSqP ((m + 1 : ℕ) : ℤ)
    rwa [Nat.cast_add, Nat.cast_one]
  have hxy : 3 * y < x := by
    simpa [x, y, Nat.cast_add, Nat.cast_one] using three_mul_fourSqP_lt_succ n
  have hr_int : fourSqRSmallRat x y = (rZ : ℚ) := hr_eq_rat.symm
  have hab_sq := fourSqARat_mul_BSmallRat_add_one hhomQ
  have hdenB : 2 * fourSqBSmallRat x y =
      ((7 * x ^ 4 - 41 * x ^ 3 * y + 111 * x ^ 2 * y ^ 2 - 166 * x * y ^ 3 + 136 * y ^ 4 -
        7 * x ^ 3 + 29 * x ^ 2 * y - 60 * x * y ^ 2 + 46 * y ^ 3 : ℤ) : ℚ) := by
    rw [fourSqBSmallRat_def]
    push_cast
    ring
  have hpar : (x + y) % 2 = 1 := by
    have hmod : (x ^ 2 - 4 * x * y + y ^ 2) % 2 = 1 % 2 := by rw [hhomZ]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
      simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hx, hy] at hmod ⊢
  have h2dvdB : 2 ∣ (7 * x ^ 4 - 41 * x ^ 3 * y + 111 * x ^ 2 * y ^ 2 - 166 * x * y ^ 3 +
      136 * y ^ 4 - 7 * x ^ 3 + 29 * x ^ 2 * y - 60 * x * y ^ 2 + 46 * y ^ 3) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
      simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, hx, hy] at hpar ⊢
  rcases h2dvdB with ⟨bVal, hbVal⟩
  have hbQ : (bVal : ℚ) = fourSqBSmallRat x y := by
    have h2 : (2 : ℚ) * bVal = 2 * fourSqBSmallRat x y := by
      rw [hdenB]; exact_mod_cast hbVal.symm
    linarith
  have hk2dvd : 2 ∣ (2 * x ^ 5 + 15 * x ^ 4 * y - 124 * x ^ 3 * y ^ 2 + 408 * x ^ 2 * y ^ 3 -
      616 * x * y ^ 4 + 362 * y ^ 5) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
      simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, hx, hy] at hpar ⊢
  rcases hk2dvd with ⟨kVal, hkVal⟩
  have hkQ : (kVal : ℚ) = fourSqKSmallRat x y := by
    have h2 : (2 : ℚ) * kVal = 2 * fourSqKSmallRat x y := by
      rw [fourSqKSmallRat_def]
      have hkValQ : (2 * kVal : ℤ) =
          2 * x ^ 5 + 15 * x ^ 4 * y - 124 * x ^ 3 * y ^ 2 + 408 * x ^ 2 * y ^ 3 -
            616 * x * y ^ 4 + 362 * y ^ 5 := hkVal.symm
      have hkValQ' : (2 : ℚ) * kVal =
          2 * (x : ℚ) ^ 5 + 15 * (x : ℚ) ^ 4 * y - 124 * (x : ℚ) ^ 3 * y ^ 2 +
            408 * (x : ℚ) ^ 2 * y ^ 3 - 616 * (x : ℚ) * y ^ 4 + 362 * (y : ℚ) ^ 5 := by
        exact_mod_cast hkValQ
      linarith
    linarith
  let cVal : ℤ := aZ + bVal + 2 * rZ
  have haQ : (aZ : ℚ) = fourSqARat x y := coe_fourSqPolyA x y
  have hcQ : (cVal : ℚ) = fourSqCSmallRat x y := by
    rw [fourSqCSmallRat_def]
    dsimp [cVal]
    push_cast
    rw [haQ, hbQ, hr_eq_rat]
  have ha4 : 4 < aZ := four_lt_fourSqPolyA hhomZ
  have hr_pos : 0 < rZ := by
    have hq : (2 * rZ : ℚ) =
        7 * (x : ℚ) ^ 3 - 29 * x ^ 2 * y + 60 * x * y ^ 2 - 46 * y ^ 3 - 5 * x ^ 2 +
          12 * x * y - 8 * y ^ 2 := by
      have h1 : (rZ : ℚ) = fourSqRSmallRat x y := hr_eq_rat
      rw [h1, fourSqRSmallRat_def]
      ring
    have hZ : 2 * rZ = 7 * x ^ 3 - 29 * x ^ 2 * y + 60 * x * y ^ 2 - 46 * y ^ 3 -
        5 * x ^ 2 + 12 * x * y - 8 * y ^ 2 := by
      exact_mod_cast hq
    have hm1 : 0 ≤ (x - 3 * y - 1) * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
    have hm2 : 0 ≤ (x - 3 * y - 1) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
    have hpos : 0 < 2 * rZ := by nlinarith
    omega
  have ha_lt_r : aZ < rZ := by
    have hq : (2 * (rZ - aZ) : ℚ) =
        7 * (x : ℚ) ^ 3 - 29 * x ^ 2 * y + 60 * x * y ^ 2 - 46 * y ^ 3 - 15 * x ^ 2 +
          36 * x * y - 24 * y ^ 2 := by
      have h1 : (rZ : ℚ) = fourSqRSmallRat x y := hr_eq_rat
      rw [h1, haQ, fourSqRSmallRat_def, fourSqARat_def]
      ring
    have h2 : 2 * (rZ - aZ) =
        7 * x ^ 3 - 29 * x ^ 2 * y + 60 * x * y ^ 2 - 46 * y ^ 3 - 15 * x ^ 2 +
          36 * x * y - 24 * y ^ 2 := by
      exact_mod_cast hq
    have hm1 : 0 ≤ (x - 3 * y - 1) * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
    have hm2 : 0 ≤ (x - 3 * y - 1) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
    have hpos : 0 < 2 * (rZ - aZ) := by nlinarith
    omega
  have habZ : aZ * bVal + 1 = rZ ^ 2 := by
    have hq := hab_sq
    rw [← haQ, ← hbQ, hr_int] at hq
    exact_mod_cast hq
  have ha_lt_b : aZ < bVal := by nlinarith
  have hbcZ : bVal < cVal := by dsimp [cVal]; omega
  have habcZ : aZ * bVal * cVal + 1 = kVal ^ 2 := by
    have hq := fourSqARat_mul_BSmallRat_mul_CSmallRat_add_one_eq_sq hhomQ
    rw [← haQ, ← hbQ, ← hcQ, ← hkQ] at hq
    exact_mod_cast hq
  have hk_nn : 0 ≤ kVal := by
    have hdecomp : 2 * kVal =
        2 * (x - 3 * y) ^ 5 + 45 * y * (x - 3 * y) ^ 4 + 236 * y ^ 2 * (x - 3 * y) ^ 3 +
          642 * y ^ 3 * (x - 3 * y) ^ 2 + 914 * y ^ 4 * (x - 3 * y) + 539 * y ^ 5 := by
      rw [← hkVal]; ring
    have hd : 0 < x - 3 * y := by omega
    have hterm5 : 0 ≤ 2 * (x - 3 * y) ^ 5 := by positivity
    have hterm4 : 0 ≤ 45 * y * (x - 3 * y) ^ 4 := by positivity
    have hterm3 : 0 ≤ 236 * y ^ 2 * (x - 3 * y) ^ 3 := by positivity
    have hterm2 : 0 ≤ 642 * y ^ 3 * (x - 3 * y) ^ 2 := by positivity
    have hterm1 : 0 ≤ 914 * y ^ 4 * (x - 3 * y) := by positivity
    have hterm0 : 0 ≤ 539 * y ^ 5 := by positivity
    omega
  have haNat : (aZ.natAbs : ℤ) = aZ := Int.natAbs_of_nonneg (by omega)
  have hbNat : (bVal.natAbs : ℤ) = bVal := Int.natAbs_of_nonneg (by omega)
  have hcNat : (cVal.natAbs : ℤ) = cVal := Int.natAbs_of_nonneg (by omega)
  have hrNat : (rZ.natAbs : ℤ) = rZ := Int.natAbs_of_nonneg (by omega)
  have hkNat : (kVal.natAbs : ℤ) = kVal := Int.natAbs_of_nonneg hk_nn
  refine ⟨aZ.natAbs, bVal.natAbs, cVal.natAbs, rZ.natAbs, kVal.natAbs, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega, by omega, ?_⟩
  · exact (congrArg Int.cast haNat).trans haQ
  · exact (congrArg Int.cast hbNat).trans hbQ
  · exact (congrArg Int.cast hcNat).trans hcQ
  · exact hrNat
  · exact (congrArg Int.cast hrNat).trans hr_eq_rat
  · exact (congrArg Int.cast hkNat).trans hkQ
  · refine isFourSquareTriple_of_witnesses (r := rZ.natAbs) (k := kVal.natAbs)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · exact_mod_cast
        show (aZ.natAbs : ℤ) * bVal.natAbs + 1 = (rZ.natAbs : ℤ) ^ 2 by
          rw [haNat, hbNat, hrNat]; exact habZ
    · exact_mod_cast
        show (cVal.natAbs : ℤ) = aZ.natAbs + bVal.natAbs + 2 * rZ.natAbs by
          rw [hcNat, haNat, hbNat, hrNat]
    · exact_mod_cast
        show (aZ.natAbs : ℤ) * bVal.natAbs * cVal.natAbs + 1 = (kVal.natAbs : ℤ) ^ 2 by
          rw [haNat, hbNat, hcNat, hkNat]; exact habcZ

/-- There are infinitely many triples of positive integers $a, b, c > 1$ such that
$a b + 1$, $a c + 1$, $b c + 1$, and $a b c + 1$ are all perfect squares. -/
theorem infinite_isFourSquareTriple :
    {t : ℕ × ℕ × ℕ | IsFourSquareTriple t.1 t.2.1 t.2.2}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (fourSqTripleA n, fourSqTripleB n, fourSqTripleC n)) ?_ ?_
  · intro i j hij
    exact strictMono_fourSqTripleA.injective (congrArg Prod.fst hij)
  · intro n
    exact (isFourSquareTriple_fourSqTriple n).2.2.2.1

/-- Set-based `Finset.IsDiophantineTuple` formulation of the main existence theorem: there are
infinitely many classical Diophantine triples $\{a, b, c\}$ with all elements $> 1$ and
$a b c + 1$ a perfect square. -/
theorem infinite_finset_isFourSquareTriple :
    {S : Finset ℕ | PaperLib.Finset.IsDiophantineTuple S 1 3 ∧ (∀ x ∈ S, 1 < x) ∧
      IsSquare ((∏ x ∈ S, x) + 1)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ({fourSqTripleA n, fourSqTripleB n, fourSqTripleC n} : Finset ℕ)) ?_ ?_
  · intro i j hij
    have hij' : ({fourSqTripleA i, fourSqTripleB i, fourSqTripleC i} : Finset ℕ) =
        {fourSqTripleA j, fourSqTripleB j, fourSqTripleC j} := hij
    have hmem : fourSqTripleA i ∈
        ({fourSqTripleA j, fourSqTripleB j, fourSqTripleC j} : Finset ℕ) := by
      rw [← hij']; simp
    have hi := isFourSquareTriple_fourSqTriple i
    have hj := isFourSquareTriple_fourSqTriple j
    have hmin_i : ∀ x ∈ ({fourSqTripleA i, fourSqTripleB i, fourSqTripleC i} : Finset ℕ),
        fourSqTripleA i ≤ x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hmin_j : ∀ x ∈ ({fourSqTripleA j, fourSqTripleB j, fourSqTripleC j} : Finset ℕ),
        fourSqTripleA j ≤ x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hle1 : fourSqTripleA j ≤ fourSqTripleA i := hmin_j _ hmem
    have hmem2 : fourSqTripleA j ∈
        ({fourSqTripleA i, fourSqTripleB i, fourSqTripleC i} : Finset ℕ) := by
      rw [hij']; simp
    have hle2 : fourSqTripleA i ≤ fourSqTripleA j := hmin_i _ hmem2
    exact strictMono_fourSqTripleA.injective (le_antisymm hle2 hle1)
  · intro n
    obtain ⟨ha1, hab, hbc, hfs, hreg⟩ := isFourSquareTriple_fourSqTriple n
    refine ⟨hreg.isDiophantineTuple, fun x hx ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · have hprod : ∏ x ∈ ({fourSqTripleA n, fourSqTripleB n, fourSqTripleC n} : Finset ℕ), x =
          fourSqTripleA n * fourSqTripleB n * fourSqTripleC n := by
        rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
          Finset.prod_singleton]
        ring
      rw [hprod]
      exact (isFourSquareTriple_iff.mp hfs).2.2.2.2.2.2.2.2.2

/-! ### Numerical verification at $n = 4$ and $n = 5$ (and Section 2 example disproof) -/

/-- Exact values of the constructed sequence at $n = 4$ ($x = P_5 = 209$, $y = P_4 = 56$):
$a_4 = 103045$, $r_4 = 45133154$, $b_4 = 19768077927$, $c_4 = 19858447280$, and
$a_4 b_4 c_4 + 1 = 6360164202601^2$. -/
theorem fourSqTriple_four_eq :
    fourSqP 5 = 209 ∧ fourSqP 4 = 56 ∧
      fourSqTripleA 4 = 103045 ∧ fourSqTripleR 4 = 45133154 ∧
      fourSqTripleB 4 = 19768077927 ∧ fourSqTripleC 4 = 19858447280 ∧
      fourSqTripleA 4 * fourSqTripleB 4 * fourSqTripleC 4 + 1 = 6360164202601 ^ 2 := by
  have hp5 : fourSqP 5 = 209 := by decide
  have hp4 : fourSqP 4 = 56 := by decide
  obtain ⟨ha_eq, hr_eq, hb_eq, hc_eq⟩ := fourSqTriple_coe 4
  have h5 : fourSqP ((4 : ℕ) + 1 : ℤ) = 209 := hp5
  have h4 : fourSqP (4 : ℕ) = 56 := hp4
  rw [h5, h4] at ha_eq hr_eq hb_eq hc_eq
  have h1 : (fourSqTripleA 4 : ℤ) = 103045 := ha_eq.trans (by decide)
  have h2 : (fourSqTripleR 4 : ℤ) = 45133154 := hr_eq.trans (by decide)
  have h3 : (fourSqTripleB 4 : ℤ) = 19768077927 := hb_eq.trans (by decide)
  have h4' : (fourSqTripleC 4 : ℤ) = 19858447280 := hc_eq.trans (by decide)
  have ha4 : fourSqTripleA 4 = 103045 := by omega
  have hr4 : fourSqTripleR 4 = 45133154 := by omega
  have hb4 : fourSqTripleB 4 = 19768077927 := by omega
  have hc4 : fourSqTripleC 4 = 19858447280 := by omega
  refine ⟨hp5, hp4, ha4, hr4, hb4, hc4, ?_⟩
  rw [ha4, hb4, hc4]
  norm_num

/-- Exact values of the constructed sequence at $n = 5$ ($x = P_6 = 780$, $y = P_5 = 209$):
$a_5 = 1435208$, $r_5 = 2347998213$, $b_5 = 3841321681771$, $c_5 = 3846019113405$, and
$a_5 b_5 c_5 + 1 = 4604722693427179^2$. -/
theorem fourSqTriple_five_eq :
    fourSqP 6 = 780 ∧ fourSqP 5 = 209 ∧
      fourSqTripleA 5 = 1435208 ∧ fourSqTripleR 5 = 2347998213 ∧
      fourSqTripleB 5 = 3841321681771 ∧ fourSqTripleC 5 = 3846019113405 ∧
      fourSqTripleA 5 * fourSqTripleB 5 * fourSqTripleC 5 + 1 = 4604722693427179 ^ 2 := by
  have hp6 : fourSqP 6 = 780 := by decide
  have hp5 : fourSqP 5 = 209 := by decide
  obtain ⟨ha_eq, hr_eq, hb_eq, hc_eq⟩ := fourSqTriple_coe 5
  have h6 : fourSqP ((5 : ℕ) + 1 : ℤ) = 780 := hp6
  have h5 : fourSqP (5 : ℕ) = 209 := hp5
  rw [h6, h5] at ha_eq hr_eq hb_eq hc_eq
  have h1 : (fourSqTripleA 5 : ℤ) = 1435208 := ha_eq.trans (by decide)
  have h2 : (fourSqTripleR 5 : ℤ) = 2347998213 := hr_eq.trans (by decide)
  have h3 : (fourSqTripleB 5 : ℤ) = 3841321681771 := hb_eq.trans (by decide)
  have h4 : (fourSqTripleC 5 : ℤ) = 3846019113405 := hc_eq.trans (by decide)
  have ha5 : fourSqTripleA 5 = 1435208 := by omega
  have hr5 : fourSqTripleR 5 = 2347998213 := by omega
  have hb5 : fourSqTripleB 5 = 3841321681771 := by omega
  have hc5 : fourSqTripleC 5 = 3846019113405 := by omega
  refine ⟨hp6, hp5, ha5, hr5, hb5, hc5, ?_⟩
  rw [ha5, hb5, hc5]
  norm_num

/-- At $n = 4$ we have $x = P_5 = 209$ and $y = P_4 = 56$, producing $a_4 = 103045 \ne 1435208$,
whereas $(x, y) = (P_6, P_5) = (780, 209)$ at $n = 5$ produces $a_5 = 1435208$. -/
theorem not_fourSqTriple_four_eq_printed :
    fourSqTripleA 4 ≠ 1435208 ∧
      (fourSqPolyA 209 56 ≠ 1435208 ∧ fourSqPolyA 780 209 = 1435208) := by
  have h4 := fourSqTriple_four_eq.2.2.1
  refine ⟨by omega, by decide, by decide⟩

/-- Negative-index sign check for `fourSqA`: at $n = -1$, $-A_{-(-1)} = -A_1 = -6 \ne 2$,
whereas $-A_{-1} = 2$. -/
theorem not_neg_fourSqA_neg_indices :
    -fourSqA (-(-1)) ≠ 2 ∧ -fourSqA (-1) = 2 := by
  decide

/-- Negative-index sign check for `fourSqR`: at $n = -1$, $R_{-(-1)} = R_1 = 8 \ne 1$,
whereas $R_{-1} = 1$. -/
theorem not_fourSqR_neg_indices :
    fourSqR (-(-1)) ≠ 1 ∧ fourSqR (-1) = 1 := by
  decide

end Papers.arxiv_2506_14013
