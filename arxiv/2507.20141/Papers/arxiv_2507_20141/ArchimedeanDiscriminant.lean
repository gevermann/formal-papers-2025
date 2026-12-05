module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2507_20141.Defs
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.Height.Resultant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Archimedean Height-Discriminant Inequality

This module establishes Northcott's finiteness theorem, nonvanishing of the discriminant of the
primitive minimal polynomial `TauCeti.primitiveMinpoly α`, Mahler's discriminant upper bound
`|D(m_α)| ≤ d^d M(α)^{2d-2}`, and the resulting lower bound on `h(α)` in terms of
`log |D(m_α)|`, corresponding to Preliminaries §2 (Theorems `Northcott`, `mahler`, and the
following height inequality) of Anup B. Dixit and Sushant Kala,
*A $p$-adic criterion for Lehmer's conjecture* (`arXiv:2507.20141`).

## Main declarations

* `Papers.arxiv_2507_20141.northcott_finite`: finiteness of algebraic elements of bounded degree
  and bounded absolute logarithmic Weil height.
* `Papers.arxiv_2507_20141.discr_primitiveMinpoly_ne_zero`: nonvanishing of `D(m_α)`.
* `Papers.arxiv_2507_20141.abs_discr_primitiveMinpoly_le`: Mahler's discriminant inequality
  `|D(m_α)| ≤ d ^ d * M(α) ^ (2 * d - 2)`.
* `Papers.arxiv_2507_20141.natDegree_mul_absLogHeight₁_ge_of_discr`:
  `d * h(α) ≥ log |D(m_α)| / (2 d) - log d / 2`.
* `Papers.arxiv_2507_20141.absLogHeight₁_ge_of_discr`:
  `h(α) ≥ (log |D(m_α)| / d ^ 2 - log d / d) / 2`.

## Source correspondence

* Section 2 (`p-adic.tex`, lines 259–286): Theorem `\ref{Northcott}`,
  Theorem `\ref{mahler}`, and Equation `(3)`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2507_20141

section ArchimedeanDiscriminant

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar]

/-- **Northcott's finiteness theorem:** for any degree bound `d : ℕ` and height bound `H : ℝ`,
only finitely many algebraic elements `α : Kbar` satisfy `(minpoly ℚ α).natDegree ≤ d` and
`NumberField.absLogHeight₁ α ≤ H`. -/
theorem northcott_finite (d : ℕ) (H : ℝ) :
    {α : Kbar | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
      NumberField.absLogHeight₁ α ≤ H}.Finite := by
  have hsub :
      {α : Kbar | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
        NumberField.absLogHeight₁ α ≤ H} ⊆
      {α : Kbar | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
        NumberField.absMulHeight₁ α ≤ Real.exp H} := by
    rintro α ⟨halg, hdeg, hH⟩
    refine ⟨halg, hdeg, ?_⟩
    have hpos : 0 < NumberField.absMulHeight₁ α :=
      zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ α)
    exact (Real.log_le_iff_le_exp hpos).mp hH
  exact (TauCeti.finite_setOf_absMulHeight₁_le d (Real.exp H)).subset hsub

/-- The discriminant of the primitive minimal polynomial of an algebraic element over `ℚ` is
nonzero. -/
theorem discr_primitiveMinpoly_ne_zero {α : Kbar} (hα : IsAlgebraic ℚ α) :
    (TauCeti.primitiveMinpoly α).discr ≠ 0 :=
  (TauCeti.irreducible_primitiveMinpoly hα).squarefree.discr_ne_zero

/-- **Mahler's discriminant inequality:** for an algebraic element `α` of degree `d` over `ℚ`, the
discriminant of its primitive minimal polynomial satisfies
`|D(m_α)| ≤ d ^ d * M(α) ^ (2 * d - 2)`. -/
theorem abs_discr_primitiveMinpoly_le {α : Kbar} (hα : IsAlgebraic ℚ α) :
    |((TauCeti.primitiveMinpoly α).discr : ℝ)| ≤
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree *
        TauCeti.mahlerMeasure α ^ (2 * (minpoly ℚ α).natDegree - 2) := by
  let m : ℤ[X] := TauCeti.primitiveMinpoly α
  let mc : ℂ[X] := m.map (Int.castRingHom ℂ)
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  have hdeg_mc : mc.natDegree = m.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) m
  have hdeg_m : m.natDegree = d := TauCeti.natDegree_primitiveMinpoly α
  have hnorm_discr : ‖mc.discr‖ = |(m.discr : ℝ)| := by
    rw [Polynomial.discr_map_of_natDegree_eq (Int.castRingHom ℂ) hdeg_mc,
      Int.coe_castRingHom, Complex.norm_intCast]
  have hmahler := Polynomial.norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow
    (f := mc) (by omega)
  have hM_def : mc.mahlerMeasure = TauCeti.mahlerMeasure α := (TauCeti.mahlerMeasure_def α).symm
  rw [hnorm_discr, hdeg_mc, hdeg_m, hM_def] at hmahler
  exact hmahler

/-- Lower bound on `d * h(α)` in terms of the discriminant of the primitive minimal polynomial:
`d * h(α) ≥ log |D(m_α)| / (2 * d) - log d / 2`. -/
theorem natDegree_mul_absLogHeight₁_ge_of_discr {α : Kbar} (hα : IsAlgebraic ℚ α) :
    ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α ≥
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
        (2 * ((minpoly ℚ α).natDegree : ℝ)) -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / 2 := by
  let m : ℤ[X] := TauCeti.primitiveMinpoly α
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdiscr_ne : m.discr ≠ 0 := discr_primitiveMinpoly_ne_zero hα
  have habs_ge_one : (1 : ℝ) ≤ |(m.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hdiscr_ne
  have habs_pos : (0 : ℝ) < |(m.discr : ℝ)| := zero_lt_one.trans_le habs_ge_one
  have hmahler := abs_discr_primitiveMinpoly_le hα
  have hM_ge_one : 1 ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hlogM_nonneg : 0 ≤ Real.log (TauCeti.mahlerMeasure α) := Real.log_nonneg hM_ge_one
  have hlog := Real.log_le_log habs_pos hmahler
  rw [Real.log_mul (pow_ne_zero _ hdR_pos.ne')
      (pow_ne_zero _ (zero_lt_one.trans_le hM_ge_one).ne'),
    Real.log_pow, Real.log_pow] at hlog
  have hexp_le : ((2 * d - 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
    have hnat : 2 * d - 2 ≤ 2 * d := Nat.sub_le _ _
    exact_mod_cast hnat
  have hlog_bound : Real.log |(m.discr : ℝ)| ≤
      (d : ℝ) * Real.log (d : ℝ) + 2 * (d : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
    nlinarith
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α] at hlog_bound
  change Real.log |(m.discr : ℝ)| / (2 * (d : ℝ)) - Real.log (d : ℝ) / 2 ≤
    (d : ℝ) * NumberField.absLogHeight₁ α
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- Lower bound on the absolute logarithmic Weil height in terms of the discriminant of the
primitive minimal polynomial: `h(α) ≥ (log |D(m_α)| / d ^ 2 - log d / d) / 2`. -/
theorem absLogHeight₁_ge_of_discr {α : Kbar} (hα : IsAlgebraic ℚ α) :
    NumberField.absLogHeight₁ α ≥
      (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
        ((minpoly ℚ α).natDegree : ℝ) ^ 2 -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) / 2 := by
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmul : Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (2 * (d : ℝ)) -
      Real.log (d : ℝ) / 2 ≤ (d : ℝ) * NumberField.absLogHeight₁ α :=
    natDegree_mul_absLogHeight₁_ge_of_discr hα
  change (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (d : ℝ) ^ 2 -
      Real.log (d : ℝ) / (d : ℝ)) / 2 ≤ NumberField.absLogHeight₁ α
  rw [mul_comm (d : ℝ) _, ← div_le_iff₀ hdR_pos] at hmul
  calc (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (d : ℝ) ^ 2 -
          Real.log (d : ℝ) / (d : ℝ)) / 2
      = (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (2 * (d : ℝ)) -
          Real.log (d : ℝ) / 2) / (d : ℝ) := by field_simp
    _ ≤ NumberField.absLogHeight₁ α := hmul

end ArchimedeanDiscriminant

end Papers.arxiv_2507_20141
