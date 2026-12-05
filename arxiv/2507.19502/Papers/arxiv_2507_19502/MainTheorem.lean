module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson J. Chen, Vincent Nguyen, "A series
   involving a product of four consecutive harmonic numbers", arXiv:2507.19502,
   https://arxiv.org/abs/2507.19502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.ChowlaMilnor
public import Papers.arxiv_2507_19502.Subseries

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Transcendental.Apery

/-!
# Evaluation of the Four-Factor Consecutive Harmonic Series and Conjectural Connections

This module completes the formalization of `arXiv:2507.19502` ("A Series Involving a Product of
Four Consecutive Harmonic Numbers", by Wilson J. Chen and Vincent Nguyen):
* proves summability and evaluates the main series
  $\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)} =
  -\frac{4}{9}\mathrm{Re}\,\zeta(2) - \frac{1}{6}\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) -
  \frac{7}{24}\mathrm{Re}\,\zeta(3) + \frac{191}{144}\mathrm{Re}\,\zeta(4) +
  \frac{1}{2}\mathrm{Re}\,\zeta(5)$ (`tsum_fourConsecHarmonicTerm_succ`,
  `tsum_fourConsecHarmonicTerm`);
* derives the two factored representations grouping $\mathrm{Re}\,\zeta(2)$ and
  $\mathrm{Re}\,\zeta(3)$ and deduces from Apéry's theorem (`Real.irrational_riemannZeta_three`)
  and the irrationality of $\zeta(2)$ (`Real.irrational_riemannZeta_two`) that both resulting
  coefficients are irrational (`irrational_fourConsec_zeta2_coeff`,
  `irrational_fourConsec_zeta3_coeff`);
* formalizes the Furdui–Sîntămărian conjecture (`FurduiSintamarianConjectureAt`,
  `FurduiSintamarianConjecture`), verifies its $q = 1$ and $q = 2$ cases, proves that its $q = 3$
  instance is equivalent to $\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) \in
  \mathrm{span}_{\mathbb{Q}}\{\mathrm{Re}\,\zeta(2), \mathrm{Re}\,\zeta(3), \mathrm{Re}\,\zeta(4),
  \mathrm{Re}\,\zeta(5)\}$ (`furduiSintamarianConjectureAt_three_iff_mem_span`), and connects this
  span criterion to rational-multiple-of-$\pi^n$ hypotheses, the Chowla–Milnor conjecture
  (`HurwitzZeta.ChowlaMilnorConjecture`), and the Gun–Murty–Rath equivalence at modulus $4$
  (`gun_murty_rath_proposition`).

## Main declarations

- `Papers.arxiv_2507_19502.summable_fourConsecHarmonicTerm_succ`,
  `summable_fourConsecHarmonicTerm`, `tsum_fourConsecHarmonicTerm_succ`,
  `tsum_fourConsecHarmonicTerm`: summability and exact closed-form evaluation of the four-factor
  consecutive harmonic series
- `tsum_fourConsecHarmonicTerm_factor_zeta2`, `tsum_fourConsecHarmonicTerm_factor_zeta3`,
  `irrational_fourConsec_zeta2_coeff`, `irrational_fourConsec_zeta3_coeff`: factored forms and
  irrationality of the grouped $\mathrm{Re}\,\zeta(2)$ and $\mathrm{Re}\,\zeta(3)$ coefficients
- `consecHarmonicProdTerm`, `consecHarmonicProdTerm_def`, `FurduiSintamarianConjectureAt`,
  `furduiSintamarianConjectureAt_def`, `furduiSintamarianConjectureAt_iff`,
  `FurduiSintamarianConjecture`, `furduiSintamarianConjecture_def`,
  `furduiSintamarianConjecture_iff`: the Furdui–Sîntămărian conjecture on consecutive harmonic
  product series
- `furduiSintamarianConjectureAt_one`, `furduiSintamarianConjectureAt_two`: unconditional
  verification of the Furdui–Sîntămărian conjecture for $q = 1$ and $q = 2$
- `zetaBasisSet`, `zetaBasisSet_def`, `furduiSintamarianConjectureAt_three_iff_mem_span`,
  `furduiSintamarianConjectureAt_three_of_rat_mul_pi_pow`: $\mathbb{Q}$-span characterization of
  the $q = 3$ Furdui–Sîntămărian conjecture and sufficiency of rational $\pi^3, \pi^5$ multiples
- `gun_murty_rath_proposition`, `not_exists_rat_mul_pi_pow_of_chowlaMilnor`,
  `not_chowlaMilnorConjecture_of_rat_mul_pi_pow`: connection to the Chowla–Milnor conjecture and
  the Gun–Murty–Rath proposition

## Source correspondence (`arXiv:2507.19502`)

- `main.tex`, Conjecture:
  `consecHarmonicProdTerm`, `FurduiSintamarianConjectureAt`, `FurduiSintamarianConjecture`,
  `furduiSintamarianConjectureAt_one`, `furduiSintamarianConjectureAt_two`
- `main.tex`, Theorem:
  `summable_fourConsecHarmonicTerm_succ`, `summable_fourConsecHarmonicTerm`,
  `tsum_fourConsecHarmonicTerm_succ`, `tsum_fourConsecHarmonicTerm`
- `main.tex`, Equation and Section 2
  discussion: `tsum_fourConsecHarmonicTerm_factor_zeta2`,
  `tsum_fourConsecHarmonicTerm_factor_zeta3`, `irrational_fourConsec_zeta2_coeff`,
  `irrational_fourConsec_zeta3_coeff`, `zetaBasisSet`,
  `furduiSintamarianConjectureAt_three_iff_mem_span`,
  `furduiSintamarianConjectureAt_three_of_rat_mul_pi_pow`
- `main.tex`, Conjecture and
  Proposition: `gun_murty_rath_proposition`,
  `not_exists_rat_mul_pi_pow_of_chowlaMilnor`, `not_chowlaMilnorConjecture_of_rat_mul_pi_pow`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19502

open Finset

/-! ### Main Theorem: Evaluation of the Four-Factor Consecutive Harmonic Series -/

private lemma hasSum_fourConsecHarmonicTerm_succ :
    HasSum (fun k : ℕ ↦ fourConsecHarmonicTerm (k + 1))
      (-(4 / 9) * (riemannZeta 2).re - 1 / 6 * (riemannZeta 2).re * (riemannZeta 3).re -
        7 / 24 * (riemannZeta 3).re + 191 / 144 * (riemannZeta 4).re +
        1 / 2 * (riemannZeta 5).re) := by
  have hs1 := summable_subseriesTerm1.hasSum.mul_left (1 / 12)
  have hs2 := summable_subseriesTerm2.hasSum.mul_left (1 / 9)
  have hs3 := summable_subseriesTerm3.hasSum.mul_left (1 / 6)
  have hs4 := summable_subseriesTerm4.hasSum.mul_left (1 / 6)
  have hs5 := summable_subseriesTerm5.hasSum.mul_left (1 / 3)
  have hs6 := summable_subseriesTerm6.hasSum.mul_left (13 / 6)
  have hs7 := summable_subseriesTerm7.hasSum.mul_left (1 / 2)
  have hs8 := summable_subseriesTerm8.hasSum.mul_left (1 / 2)
  have hs9 := summable_subseriesTerm9.hasSum.mul_left (1 / 3)
  have hs10 := summable_subseriesTerm10.hasSum.mul_left (1 / 6)
  have hs11 := summable_subseriesTerm11.hasSum.mul_left (1 / 4)
  have hs12 := summable_subseriesTerm12.hasSum.mul_left (1 / 2)
  have hs13 := summable_subseriesTerm13.hasSum
  have hall :=
    ((((((((((((hs1.add hs2).add hs3).add hs4).add hs5).add hs6).add hs7).add hs8).add
      hs9).add hs10).add hs11).add hs12).add hs13)
  have heq : (fun k : ℕ ↦ fourConsecHarmonicTerm (k + 1)) = _ := funext fun k ↦ by
    rw [fourConsecHarmonicTerm_succ_eq_subseries]
  have hval :
      1 / 12 * (∑' k : ℕ, subseriesTerm1 (k + 1)) +
        1 / 9 * (∑' k : ℕ, subseriesTerm2 (k + 1)) +
        1 / 6 * (∑' k : ℕ, subseriesTerm3 (k + 1)) +
        1 / 6 * (∑' k : ℕ, subseriesTerm4 (k + 1)) +
        1 / 3 * (∑' k : ℕ, subseriesTerm5 (k + 1)) +
        13 / 6 * (∑' k : ℕ, subseriesTerm6 (k + 1)) +
        1 / 2 * (∑' k : ℕ, subseriesTerm7 (k + 1)) +
        1 / 2 * (∑' k : ℕ, subseriesTerm8 (k + 1)) +
        1 / 3 * (∑' k : ℕ, subseriesTerm9 (k + 1)) +
        1 / 6 * (∑' k : ℕ, subseriesTerm10 (k + 1)) +
        1 / 4 * (∑' k : ℕ, subseriesTerm11 (k + 1)) +
        1 / 2 * (∑' k : ℕ, subseriesTerm12 (k + 1)) +
        (∑' k : ℕ, subseriesTerm13 (k + 1)) =
      -(4 / 9) * (riemannZeta 2).re - 1 / 6 * (riemannZeta 2).re * (riemannZeta 3).re -
        7 / 24 * (riemannZeta 3).re + 191 / 144 * (riemannZeta 4).re +
        1 / 2 * (riemannZeta 5).re := by
    rw [tsum_subseriesTerm1, tsum_subseriesTerm2, tsum_subseriesTerm3, tsum_subseriesTerm4,
      tsum_subseriesTerm5, tsum_subseriesTerm6, tsum_subseriesTerm7, tsum_subseriesTerm8,
      tsum_subseriesTerm9, tsum_subseriesTerm10, tsum_subseriesTerm11, tsum_subseriesTerm12,
      tsum_subseriesTerm13]
    ring
  rw [heq, ← hval]
  exact hall

/-- Summability of the shifted four-factor consecutive harmonic product series
$k \mapsto \frac{H_{k+1} H_{k+2} H_{k+3} H_{k+4}}{(k+1)(k+2)(k+3)(k+4)}$. -/
theorem summable_fourConsecHarmonicTerm_succ :
    Summable (fun k : ℕ ↦ fourConsecHarmonicTerm (k + 1)) :=
  hasSum_fourConsecHarmonicTerm_succ.summable

/-- Summability of `fourConsecHarmonicTerm` over all $k \in \mathbb{N}$. -/
theorem summable_fourConsecHarmonicTerm : Summable fourConsecHarmonicTerm :=
  (summable_nat_add_iff 1).mp summable_fourConsecHarmonicTerm_succ

/-- **Main Theorem**: closed-form evaluation of the four-factor consecutive harmonic product
series:
$$\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)} =
-\frac{4}{9}\mathrm{Re}\,\zeta(2) - \frac{1}{6}\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) -
\frac{7}{24}\mathrm{Re}\,\zeta(3) + \frac{191}{144}\mathrm{Re}\,\zeta(4) +
\frac{1}{2}\mathrm{Re}\,\zeta(5).$$ -/
theorem tsum_fourConsecHarmonicTerm_succ :
    (∑' k : ℕ, fourConsecHarmonicTerm (k + 1)) =
      -(4 / 9) * (riemannZeta 2).re - 1 / 6 * (riemannZeta 2).re * (riemannZeta 3).re -
        7 / 24 * (riemannZeta 3).re + 191 / 144 * (riemannZeta 4).re +
        1 / 2 * (riemannZeta 5).re :=
  hasSum_fourConsecHarmonicTerm_succ.tsum_eq

/-- Closed-form evaluation of `fourConsecHarmonicTerm` summed over all $k \in \mathbb{N}$
(using `fourConsecHarmonicTerm 0 = 0`). -/
theorem tsum_fourConsecHarmonicTerm :
    (∑' k : ℕ, fourConsecHarmonicTerm k) =
      -(4 / 9) * (riemannZeta 2).re - 1 / 6 * (riemannZeta 2).re * (riemannZeta 3).re -
        7 / 24 * (riemannZeta 3).re + 191 / 144 * (riemannZeta 4).re +
        1 / 2 * (riemannZeta 5).re := by
  rw [← (summable_fourConsecHarmonicTerm.sum_add_tsum_nat_add 1), Finset.sum_range_one,
    fourConsecHarmonicTerm_zero, zero_add, tsum_fourConsecHarmonicTerm_succ]

/-! ### Grouped Forms and Irrationality of the Zeta Coefficients -/

/-- First grouped form of the main series factoring $\mathrm{Re}\,\zeta(2)$:
$\mathfrak{S} = -\left(\frac{4}{9} + \frac{1}{6}\mathrm{Re}\,\zeta(3)\right)\mathrm{Re}\,\zeta(2) -
\frac{7}{24}\mathrm{Re}\,\zeta(3) + \frac{191}{144}\mathrm{Re}\,\zeta(4) +
\frac{1}{2}\mathrm{Re}\,\zeta(5)$. -/
theorem tsum_fourConsecHarmonicTerm_factor_zeta2 :
    (∑' k : ℕ, fourConsecHarmonicTerm (k + 1)) =
      -(4 / 9 + 1 / 6 * (riemannZeta 3).re) * (riemannZeta 2).re -
        7 / 24 * (riemannZeta 3).re + 191 / 144 * (riemannZeta 4).re +
        1 / 2 * (riemannZeta 5).re := by
  rw [tsum_fourConsecHarmonicTerm_succ]
  ring

/-- Second grouped form of the main series factoring $\mathrm{Re}\,\zeta(3)$:
$\mathfrak{S} = -\frac{4}{9}\mathrm{Re}\,\zeta(2) -
\left(\frac{1}{6}\mathrm{Re}\,\zeta(2) + \frac{7}{24}\right)\mathrm{Re}\,\zeta(3) +
\frac{191}{144}\mathrm{Re}\,\zeta(4) + \frac{1}{2}\mathrm{Re}\,\zeta(5)$. -/
theorem tsum_fourConsecHarmonicTerm_factor_zeta3 :
    (∑' k : ℕ, fourConsecHarmonicTerm (k + 1)) =
      -(4 / 9) * (riemannZeta 2).re -
        (1 / 6 * (riemannZeta 2).re + 7 / 24) * (riemannZeta 3).re +
        191 / 144 * (riemannZeta 4).re + 1 / 2 * (riemannZeta 5).re := by
  rw [tsum_fourConsecHarmonicTerm_succ]
  ring

/-- By Apéry's theorem (`Real.irrational_riemannZeta_three`), the grouped coefficient
$-\left(\frac{4}{9} + \frac{1}{6}\mathrm{Re}\,\zeta(3)\right)$ of $\mathrm{Re}\,\zeta(2)$ is
irrational. -/
theorem irrational_fourConsec_zeta2_coeff :
    Irrational (-(4 / 9 + 1 / 6 * (riemannZeta 3).re)) := by
  have h1 : Irrational ((1 / 6 : ℚ) * (riemannZeta 3).re) :=
    Real.irrational_riemannZeta_three.ratCast_mul (by norm_num)
  have h2 : Irrational ((4 / 9 : ℚ) + (1 / 6 : ℚ) * (riemannZeta 3).re) :=
    h1.ratCast_add (4 / 9 : ℚ)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h2.neg

/-- By the irrationality of $\zeta(2)$ (`Real.irrational_riemannZeta_two`), the grouped
coefficient $-\left(\frac{1}{6}\mathrm{Re}\,\zeta(2) + \frac{7}{24}\right)$ of
$\mathrm{Re}\,\zeta(3)$ is irrational. -/
theorem irrational_fourConsec_zeta3_coeff :
    Irrational (-(1 / 6 * (riemannZeta 2).re + 7 / 24)) := by
  have h1 : Irrational ((1 / 6 : ℚ) * (riemannZeta 2).re) :=
    Real.irrational_riemannZeta_two.ratCast_mul (by norm_num)
  have h2 : Irrational ((1 / 6 : ℚ) * (riemannZeta 2).re + (7 / 24 : ℚ)) :=
    h1.add_ratCast (7 / 24 : ℚ)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h2.neg

/-! ### The Furdui–Sîntămărian Conjecture and $\mathbb{Q}$-Span Characterization -/

/-- The general $k$-th summand $\frac{H_k H_{k+1} \cdots H_{k+q}}{k(k+1)\cdots(k+q)}$ of the
consecutive $(q + 1)$-factor harmonic product series. -/
noncomputable def consecHarmonicProdTerm (q k : ℕ) : ℝ :=
  ∏ j ∈ range (q + 1), (harmonic (k + j) : ℝ) / ((k : ℝ) + j)

/-- Unfolding identity for `consecHarmonicProdTerm`. -/
theorem consecHarmonicProdTerm_def (q k : ℕ) :
    consecHarmonicProdTerm q k =
      ∏ j ∈ range (q + 1), (harmonic (k + j) : ℝ) / ((k : ℝ) + j) := rfl

private lemma consecHarmonicProdTerm_one_eq (k : ℕ) :
    consecHarmonicProdTerm 1 (k + 1) =
      (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [consecHarmonicProdTerm_def, prod_range_succ, prod_range_one]
  push_cast
  field_simp
  ring

private lemma consecHarmonicProdTerm_two_eq (k : ℕ) :
    consecHarmonicProdTerm 2 (k + 1) = threeConsecHarmonicTerm (k + 1) := by
  rw [consecHarmonicProdTerm_def, threeConsecHarmonicTerm_def, prod_range_succ, prod_range_succ,
    prod_range_one]
  push_cast
  field_simp
  ring

private lemma consecHarmonicProdTerm_three_eq (k : ℕ) :
    consecHarmonicProdTerm 3 (k + 1) = fourConsecHarmonicTerm (k + 1) := by
  rw [consecHarmonicProdTerm_def, fourConsecHarmonicTerm_def, prod_range_succ, prod_range_succ,
    prod_range_succ, prod_range_one]
  push_cast
  field_simp
  ring

/-- The **Furdui–Sîntămărian conjecture** at parameter $q \in \mathbb{N}$: the series
$\sum_{k=1}^\infty \frac{H_k H_{k+1} \cdots H_{k+q}}{k(k+1)\cdots(k+q)}$ is a rational linear
combination $\sum_{j=2}^{q+2} \alpha_{q,j}\,\mathrm{Re}\,\zeta(j)$. -/
def FurduiSintamarianConjectureAt (q : ℕ) : Prop :=
  ∃ α : ℕ → ℚ,
    (∑' k : ℕ, consecHarmonicProdTerm q (k + 1)) =
      ∑ j ∈ Icc 2 (q + 2), (α j : ℝ) * (riemannZeta (j : ℂ)).re

/-- Definitional unfolding of `FurduiSintamarianConjectureAt`. -/
theorem furduiSintamarianConjectureAt_def (q : ℕ) :
    FurduiSintamarianConjectureAt q =
      ∃ α : ℕ → ℚ,
        (∑' k : ℕ, consecHarmonicProdTerm q (k + 1)) =
          ∑ j ∈ Icc 2 (q + 2), (α j : ℝ) * (riemannZeta (j : ℂ)).re := rfl

/-- Unfolding equivalence for `FurduiSintamarianConjectureAt`. -/
theorem furduiSintamarianConjectureAt_iff (q : ℕ) :
    FurduiSintamarianConjectureAt q ↔
      ∃ α : ℕ → ℚ,
        (∑' k : ℕ, consecHarmonicProdTerm q (k + 1)) =
          ∑ j ∈ Icc 2 (q + 2), (α j : ℝ) * (riemannZeta (j : ℂ)).re := Iff.rfl

/-- The full **Furdui–Sîntămărian conjecture**: for every integer $q \ge 1$,
`FurduiSintamarianConjectureAt q` holds. -/
def FurduiSintamarianConjecture : Prop :=
  ∀ q : ℕ, 1 ≤ q → FurduiSintamarianConjectureAt q

/-- Definitional unfolding of `FurduiSintamarianConjecture`. -/
theorem furduiSintamarianConjecture_def :
    FurduiSintamarianConjecture = ∀ q : ℕ, 1 ≤ q → FurduiSintamarianConjectureAt q := rfl

/-- Unfolding equivalence for `FurduiSintamarianConjecture`. -/
theorem furduiSintamarianConjecture_iff :
    FurduiSintamarianConjecture ↔ ∀ q : ℕ, 1 ≤ q → FurduiSintamarianConjectureAt q := Iff.rfl

/-- The Furdui–Sîntămărian conjecture holds at $q = 1$ with $(\alpha_{1,2}, \alpha_{1,3}) = (1, 2)$.
-/
theorem furduiSintamarianConjectureAt_one : FurduiSintamarianConjectureAt 1 := by
  refine ⟨fun j ↦ if j = 2 then 1 else if j = 3 then 2 else 0, ?_⟩
  have hIcc : Icc (2 : ℕ) (1 + 2) = {2, 3} := by decide
  rw [hIcc, sum_insert (by decide), sum_singleton]
  simp only [consecHarmonicProdTerm_one_eq, Harmonic.tsum_harmonic_mul_succ_div, ↓reduceIte,
    Rat.cast_one, one_mul, show (3 : ℕ) ≠ 2 by decide, Rat.cast_ofNat, Nat.cast_ofNat]

/-- The Furdui–Sîntămărian conjecture holds at $q = 2$ with
$(\alpha_{2,2}, \alpha_{2,3}, \alpha_{2,4}) = (-1/2, 5/4, 5/8)$. -/
theorem furduiSintamarianConjectureAt_two : FurduiSintamarianConjectureAt 2 := by
  refine ⟨fun j ↦ if j = 2 then -1 / 2 else if j = 3 then 5 / 4 else if j = 4 then 5 / 8 else 0,
    ?_⟩
  have hIcc : Icc (2 : ℕ) (2 + 2) = {2, 3, 4} := by decide
  rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [consecHarmonicProdTerm_two_eq, tsum_threeConsecHarmonicTerm_succ, ↓reduceIte,
    show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
    Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat]
  ring

/-- The four-element zeta set $\mathcal{A} = \{\mathrm{Re}\,\zeta(2), \mathrm{Re}\,\zeta(3),
\mathrm{Re}\,\zeta(4), \mathrm{Re}\,\zeta(5)\} \subseteq \mathbb{R}$. -/
noncomputable def zetaBasisSet : Set ℝ :=
  {(riemannZeta 2).re, (riemannZeta 3).re, (riemannZeta 4).re, (riemannZeta 5).re}

/-- Definitional unfolding of `zetaBasisSet`. -/
theorem zetaBasisSet_def :
    zetaBasisSet =
      {(riemannZeta 2).re, (riemannZeta 3).re, (riemannZeta 4).re, (riemannZeta 5).re} := rfl

private lemma mem_span_zetaBasisSet_iff {x : ℝ} :
    x ∈ Submodule.span ℚ zetaBasisSet ↔
      ∃ c2 c3 c4 c5 : ℚ,
        x = (c2 : ℝ) * (riemannZeta 2).re + (c3 : ℝ) * (riemannZeta 3).re +
          (c4 : ℝ) * (riemannZeta 4).re + (c5 : ℝ) * (riemannZeta 5).re := by
  rw [zetaBasisSet_def, Submodule.mem_span_insert]
  constructor
  · rintro ⟨c2, y3, hy3, rfl⟩
    rw [Submodule.mem_span_insert] at hy3
    rcases hy3 with ⟨c3, y4, hy4, rfl⟩
    rw [Submodule.mem_span_insert] at hy4
    rcases hy4 with ⟨c4, y5, hy5, rfl⟩
    rw [Submodule.mem_span_singleton] at hy5
    rcases hy5 with ⟨c5, rfl⟩
    exact ⟨c2, c3, c4, c5, by simp only [Rat.smul_def]; ring⟩
  · rintro ⟨c2, c3, c4, c5, rfl⟩
    refine ⟨c2, (c3 : ℝ) * (riemannZeta 3).re + (c4 : ℝ) * (riemannZeta 4).re +
      (c5 : ℝ) * (riemannZeta 5).re, ?_, by simp only [Rat.smul_def]; ring⟩
    rw [Submodule.mem_span_insert]
    refine ⟨c3, (c4 : ℝ) * (riemannZeta 4).re + (c5 : ℝ) * (riemannZeta 5).re, ?_,
      by simp only [Rat.smul_def]; ring⟩
    rw [Submodule.mem_span_insert]
    refine ⟨c4, (c5 : ℝ) * (riemannZeta 5).re, ?_, by simp only [Rat.smul_def]⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨c5, rfl⟩

/-- **Span Equivalence**: the $q = 3$ case of the Furdui–Sîntămărian conjecture holds if and only
if $\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) \in \mathrm{span}_{\mathbb{Q}}(\mathcal{A})$. -/
theorem furduiSintamarianConjectureAt_three_iff_mem_span :
    FurduiSintamarianConjectureAt 3 ↔
      (riemannZeta 2).re * (riemannZeta 3).re ∈ Submodule.span ℚ zetaBasisSet := by
  have hIcc : Icc (2 : ℕ) (3 + 2) = {2, 3, 4, 5} := by decide
  constructor
  · rintro ⟨α, hα⟩
    rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton] at hα
    simp only [consecHarmonicProdTerm_three_eq, tsum_fourConsecHarmonicTerm_succ,
      Nat.cast_ofNat] at hα
    rw [mem_span_zetaBasisSet_iff]
    refine ⟨-6 * α 2 - 8 / 3, -6 * α 3 - 7 / 4, -6 * α 4 + 191 / 24, -6 * α 5 + 3, ?_⟩
    push_cast
    linarith
  · intro hmem
    rw [mem_span_zetaBasisSet_iff] at hmem
    rcases hmem with ⟨c2, c3, c4, c5, hprod⟩
    refine ⟨fun j ↦ if j = 2 then -4 / 9 - 1 / 6 * c2
      else if j = 3 then -7 / 24 - 1 / 6 * c3
      else if j = 4 then 191 / 144 - 1 / 6 * c4
      else if j = 5 then 1 / 2 - 1 / 6 * c5 else 0, ?_⟩
    rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    simp only [consecHarmonicProdTerm_three_eq, tsum_fourConsecHarmonicTerm_succ, ↓reduceIte,
      show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
      Nat.cast_ofNat]
    push_cast
    linarith

/-- If both $\mathrm{Re}\,\zeta(3)$ and $\mathrm{Re}\,\zeta(5)$ are rational multiples of $\pi^3$
and $\pi^5$ respectively, then `FurduiSintamarianConjectureAt 3` holds. -/
theorem furduiSintamarianConjectureAt_three_of_rat_mul_pi_pow
    (h3 : ∃ r3 : ℚ, (riemannZeta 3).re = (r3 : ℝ) * Real.pi ^ 3)
    (h5 : ∃ r5 : ℚ, (riemannZeta 5).re = (r5 : ℝ) * Real.pi ^ 5) :
    FurduiSintamarianConjectureAt 3 := by
  rcases h3 with ⟨r3, hr3⟩
  rcases h5 with ⟨r5, hr5⟩
  have hz5_pos : 0 < (riemannZeta 5).re := by
    simpa using Harmonic.riemannZeta_nat_re_pos (n := 5) (by omega)
  have hr5_ne : r5 ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, zero_mul] at hr5
    linarith
  have hpi5 : Real.pi ^ 5 = (r5⁻¹ : ℝ) * (riemannZeta 5).re := by
    rw [hr5, ← mul_assoc, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hr5_ne), one_mul]
  have hprod : (riemannZeta 2).re * (riemannZeta 3).re =
      (((r3 / 6) * r5⁻¹ : ℚ) : ℝ) * (riemannZeta 5).re := by
    rw [Harmonic.riemannZeta_two_re, hr3,
      show Real.pi ^ 2 / 6 * ((r3 : ℝ) * Real.pi ^ 3) = ((r3 : ℝ) / 6) * Real.pi ^ 5 by ring,
      hpi5, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_ofNat]
    ring
  rw [furduiSintamarianConjectureAt_three_iff_mem_span, mem_span_zetaBasisSet_iff]
  exact ⟨0, 0, 0, (r3 / 6) * r5⁻¹, by simp [hprod]⟩

/-! ### Connection to the Chowla–Milnor Conjecture and Gun–Murty–Rath Proposition -/

/-- **Gun–Murty–Rath Proposition**: the Chowla–Milnor conjecture for the spaces $V_{2n+1}(4)$
($n \ge 1$) is equivalent to the irrationality of $\mathrm{Re}\,\zeta(2n + 1) / \pi^{2n + 1}$ for
every integer $n \ge 1$. -/
theorem gun_murty_rath_proposition :
    (∀ n : ℕ, 1 ≤ n → HurwitzZeta.ChowlaMilnorConjectureAt (2 * n + 1) 4) ↔
      (∀ n : ℕ, 1 ≤ n →
        Irrational ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1))) :=
  HurwitzZeta.forall_chowlaMilnorConjectureAt_odd_four_iff

/-- Under the Chowla–Milnor conjecture, no odd zeta value $\mathrm{Re}\,\zeta(2n + 1)$ ($n \ge 1$)
is a rational multiple of $\pi^{2n + 1}$, eliminating the $\pi^3, \pi^5$ rational-multiple
mechanism for `FurduiSintamarianConjectureAt 3`. -/
theorem not_exists_rat_mul_pi_pow_of_chowlaMilnor (hcm : HurwitzZeta.ChowlaMilnorConjecture)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ r : ℚ, (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re = (r : ℝ) * Real.pi ^ (2 * n + 1) := by
  have hirr := HurwitzZeta.irrational_riemannZeta_odd_div_pi_of_chowlaMilnor hcm n hn
  rintro ⟨r, hr⟩
  have hpi : Real.pi ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  exact hirr.ne_rat r (by rw [hr, mul_div_cancel_right₀ _ hpi])

/-- Conversely, if for some $n \ge 1$ (in particular $n = 1$ or $n = 2$),
$\mathrm{Re}\,\zeta(2n + 1)$ is a rational multiple of $\pi^{2n + 1}$, then the Chowla–Milnor
conjecture fails. -/
theorem not_chowlaMilnorConjecture_of_rat_mul_pi_pow {n : ℕ} (hn : 1 ≤ n) {r : ℚ}
    (hr : (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re = (r : ℝ) * Real.pi ^ (2 * n + 1)) :
    ¬ HurwitzZeta.ChowlaMilnorConjecture :=
  fun hcm ↦ not_exists_rat_mul_pi_pow_of_chowlaMilnor hcm hn ⟨r, hr⟩

end Papers.arxiv_2507_19502
