module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "Generalized Gregorian
   quadrature, including end-corrected weights for the midpoint rule", arXiv:2512.15806 (v1),
   https://arxiv.org/abs/2512.15806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.Gregory
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Definitions and Core Algebraic API for Generalized Gregorian Quadrature

Core definitions and algebraic identities for Putland's generalized Gregorian quadrature rule
(`arXiv:2512.15806v1`, `midpoint.tex`):

1. Forward-difference coefficients `diffCoeff α k` (eq. (25) `e-bk`), their uniqueness, rational
   computable companion `diffCoeffRat`, and their falling-factorial integral representation
   `diffCoeff α k = -∫ u in (-α)..(1 - α), (choosePoly ℝ (k + 1)).eval u`.
2. Endpoint correction weights `endCorrection α m i` (eq. (15) `e-ci`), the invertible upper-
   triangular transformation between `c_i` and `b_k`, and the forward-difference sum identity
   (eqs. (12)–(13) `e-csum`, `e-asum`).
3. The general endpoint-corrected quadrature operator `genQuad` (eq. (1) `e-cd`), the canonical
   generalized Gregorian rule `gregorianQuad`, unified integer-indexed weights `gregorianWeight`,
   non-overlapping regrouping (eq. (2)), reversal symmetry (eq. (7) `e-cdswap`), symmetric form
   (eq. (8) `e-cdsym`), and polynomial-in-`h` structure.

## Main declarations

* `Papers.arxiv_2512_15806.diffCoeff`, `Papers.arxiv_2512_15806.diffCoeffRat`,
  `Papers.arxiv_2512_15806.diffCoeff_recurrence`, `Papers.arxiv_2512_15806.diffCoeff_unique`,
  `Papers.arxiv_2512_15806.diffCoeff_eq_integral_choosePoly`.
* `Papers.arxiv_2512_15806.endCorrection`, `Papers.arxiv_2512_15806.endCorrectionRat`,
  `Papers.arxiv_2512_15806.endCorrection_upper_triangular_iff`,
  `Papers.arxiv_2512_15806.sum_endCorrection_eq_sum_diffCoeff_fwdDiff`.
* `Papers.arxiv_2512_15806.genQuad`, `Papers.arxiv_2512_15806.gregorianQuad`,
  `Papers.arxiv_2512_15806.genQuadWeight`, `Papers.arxiv_2512_15806.gregorianWeight`,
  `Papers.arxiv_2512_15806.genQuad_eq_nonoverlap`, `Papers.arxiv_2512_15806.genQuad_rev`,
  `Papers.arxiv_2512_15806.genQuad_symm`, `Papers.arxiv_2512_15806.genQuad_eq_poly_in_h`.

## Source correspondence

* `midpoint.tex`: Section 1 (`\label{e-cd}`, eq. (2), degree-`m+1`
  in `h`), Section 2, Section 3.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2512_15806

/-! ### Generalized binomial helper and forward-difference coefficients (`e-bk`) -/

/-- Computable generalized binomial coefficient `\binom{r}{n}` over `ℚ`. -/
@[expose] def ratChoose (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratChoose r n * (r - n) / ((n : ℚ) + 1)

/-- Definitional unfolding of `ratChoose`. -/
theorem ratChoose_def (r : ℚ) (n : ℕ) :
    ratChoose r n = match n with
      | 0 => 1
      | k + 1 => ratChoose r k * (r - k) / ((k : ℚ) + 1) := by
  cases n <;> rfl

private theorem ring_choose_succ {F : Type*} [Field F] [CharZero F] (x : F) (n : ℕ) :
    Ring.choose x (n + 1) = Ring.choose x n * (x - n) / ((n : F) + 1) := by
  have h := Ring.choose_smul_choose x (show n ≤ n + 1 by omega)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  have hn1 : ((n : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [eq_div_iff hn1, mul_comm (Ring.choose x (n + 1))]
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- For rational `r : ℚ`, `(ratChoose r n : ℝ) = Ring.choose (r : ℝ) n`. -/
@[simp]
theorem ratChoose_ratCast (r : ℚ) (n : ℕ) :
    (ratChoose r n : ℝ) = Ring.choose (r : ℝ) n := by
  induction n with
  | zero => simp [ratChoose]
  | succ n ih =>
    rw [ratChoose, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, ih, ring_choose_succ]

/-- Forward-difference coefficient `b_i(α)` solving the lower-triangular unit-diagonal system
(eq. (25) `e-bk`):
`∑ k ≤ i, ((-1)^(i - k) / (i - k + 1)) * b_k = (-1)^(i + 1) / (i + 2) - Ring.choose (-α) (i + 1)`.
-/
@[expose] noncomputable def diffCoeff (α : ℝ) : ℕ → ℝ
  | i =>
      (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1) -
        ∑ k : Fin i, ((-1 : ℝ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℝ)) * diffCoeff α k.1
termination_by i => i
decreasing_by exact k.isLt

/-- Computable rational forward-difference coefficient `b_i(α)` for `α : ℚ`. -/
@[expose] def diffCoeffRat (α : ℚ) : ℕ → ℚ
  | i =>
      (-1 : ℚ) ^ (i + 1) / ((i : ℚ) + 2) - ratChoose (-α) (i + 1) -
        ∑ k : Fin i, ((-1 : ℚ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℚ)) * diffCoeffRat α k.1
termination_by i => i
decreasing_by exact k.isLt

/-- Definitional unfolding of `diffCoeff`. -/
theorem diffCoeff_def (α : ℝ) (i : ℕ) :
    diffCoeff α i =
      (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1) -
        ∑ k : Fin i,
          ((-1 : ℝ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℝ)) * diffCoeff α k.1 := by
  rw [diffCoeff]

/-- Definitional unfolding of `diffCoeffRat`. -/
theorem diffCoeffRat_def (α : ℚ) (i : ℕ) :
    diffCoeffRat α i =
      (-1 : ℚ) ^ (i + 1) / ((i : ℚ) + 2) - ratChoose (-α) (i + 1) -
        ∑ k : Fin i,
          ((-1 : ℚ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℚ)) * diffCoeffRat α k.1 := by
  rw [diffCoeffRat]

/-- For rational `α : ℚ`, `diffCoeff (α : ℝ) i` equals `(diffCoeffRat α i : ℝ)`. -/
@[simp]
theorem diffCoeff_ratCast (α : ℚ) (i : ℕ) : diffCoeff (α : ℝ) i = (diffCoeffRat α i : ℝ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [diffCoeff_def, diffCoeffRat_def]
    push_cast
    rw [show Ring.choose (-(α : ℝ)) (i + 1) = (ratChoose (-α) (i + 1) : ℝ) by simp]
    have hsum : ∑ k : Fin i,
        ((-1 : ℝ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℝ)) * diffCoeff (α : ℝ) k.1 =
        ∑ k : Fin i,
          ((-1 : ℝ) ^ (i - k.1) / ((i - k.1 : ℕ) + 1 : ℝ)) * (diffCoeffRat α k.1 : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ih k.1 k.isLt]
    rw [hsum]

/-- Explicit value `b_0(α) = α - 1 / 2`. -/
@[simp]
theorem diffCoeff_zero_idx (α : ℝ) : diffCoeff α 0 = α - 1 / 2 := by
  rw [diffCoeff_def, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Ring.choose_one_right]
  norm_num; ring

/-- **Lower-triangular linear system (eq. (25) `e-bk`)**: for every `α : ℝ` and `i : ℕ`,
`∑ k ∈ Finset.range (i + 1), ((-1)^(i - k) / (i - k + 1)) * diffCoeff α k =
  (-1)^(i + 1) / (i + 2) - Ring.choose (-α) (i + 1)`. -/
theorem diffCoeff_recurrence (α : ℝ) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ (i - k) / ((i - k : ℕ) + 1 : ℝ)) * diffCoeff α k =
      (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.cast_zero, zero_add, div_one, one_mul,
    ← Fin.sum_univ_eq_sum_range (fun k ↦
      ((-1 : ℝ) ^ (i - k) / ((i - k : ℕ) + 1 : ℝ)) * diffCoeff α k),
    diffCoeff_def]
  ring

/-- **Uniqueness of the forward-difference coefficients**: any sequence `b : ℕ → ℝ` solving
eq. (25) (`e-bk`) for all `i ≤ m` agrees with `diffCoeff α` on `[0 .. m]`. -/
theorem diffCoeff_unique (α : ℝ) (m : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i ≤ m,
      ∑ k ∈ Finset.range (i + 1), ((-1 : ℝ) ^ (i - k) / ((i - k : ℕ) + 1 : ℝ)) * b k =
        (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1)) :
    ∀ k ≤ m, b k = diffCoeff α k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h1 := hb k hk
    have h2 := diffCoeff_recurrence α k
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.cast_zero, zero_add, div_one,
      one_mul] at h1 h2
    have hsum : ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ (k - j) / ((k - j : ℕ) + 1 : ℝ)) * b j =
        ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ (k - j) / ((k - j : ℕ) + 1 : ℝ)) * diffCoeff α j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [ih j hjk (hjk.le.trans hk)]
    linarith

private theorem eval_choosePoly_eq_ring_choose {F : Type*} [Field F] [CharZero F]
    (n : ℕ) (x : F) : (Quadrature.choosePoly F n).eval x = Ring.choose x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Quadrature.choosePoly_apply, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hev : (descPochhammer F n).eval x / (n.factorial : F) = Ring.choose x n := by
      simpa [Quadrature.choosePoly_apply] using ih
    rw [ring_choose_succ, ← hev]
    have hfac : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hfac, hn1]

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- **Falling-factorial integral representation of `diffCoeff`**: for all `α : ℝ` and `k : ℕ`,
`diffCoeff α k = -∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (k + 1)).eval u`. -/
theorem diffCoeff_eq_integral_choosePoly (α : ℝ) (k : ℕ) :
    diffCoeff α k = -∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (k + 1)).eval u := by
  let b : ℕ → ℝ := fun j ↦ -∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (j + 1)).eval u
  suffices h : ∀ i ≤ k,
      ∑ j ∈ Finset.range (i + 1), ((-1 : ℝ) ^ (i - j) / ((i - j : ℕ) + 1 : ℝ)) * b j =
        (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1) from
    (diffCoeff_unique α k b h k le_rfl).symm
  intro i _
  have hderiv := Quadrature.derivative_choosePoly_succ (F := ℝ) (i + 1)
  have hftc : ∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (i + 2)).derivative.eval u =
      (Quadrature.choosePoly ℝ (i + 2)).eval (1 - α) -
        (Quadrature.choosePoly ℝ (i + 2)).eval (-α) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (Quadrature.choosePoly ℝ (i + 2)).hasDerivAt x)
      ((poly_continuous _).intervalIntegrable _ _)
  rw [eval_choosePoly_eq_ring_choose, eval_choosePoly_eq_ring_choose,
    show (1 - α) = (-α) + 1 by ring, Ring.choose_succ_succ, add_sub_cancel_right,
    show (-α + 1 : ℝ) = 1 - α by ring] at hftc
  have hsplit : (Quadrature.choosePoly ℝ (i + 2)).derivative =
      ∑ r ∈ Finset.range (i + 2),
        ((-1 : ℝ) ^ (i + 1 - r) / ((i + 1 - r : ℕ) + 1 : ℝ)) • Quadrature.choosePoly ℝ r := by
    rw [hderiv, ← Finset.sum_range_reflect
      (fun j ↦ ((-1 : ℝ) ^ j / ((j : ℝ) + 1)) • Quadrature.choosePoly ℝ (i + 1 - j)) (i + 2)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show i + 2 - 1 = i + 1 from rfl, Nat.sub_sub_self hr_le, Nat.cast_sub hr_le]
  have hint_eq : ∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (i + 2)).derivative.eval u =
      ∑ r ∈ Finset.range (i + 2),
        ((-1 : ℝ) ^ (i + 1 - r) / ((i + 1 - r : ℕ) + 1 : ℝ)) *
          ∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ r).eval u := by
    rw [hsplit]
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum
      (f := fun r u ↦ ((-1 : ℝ) ^ (i + 1 - r) / ((i + 1 - r : ℕ) + 1 : ℝ)) *
        (Quadrature.choosePoly ℝ r).eval u)
      (fun r _ ↦ Continuous.intervalIntegrable
        (continuous_const.mul (poly_continuous (Quadrature.choosePoly ℝ r))) _ _)]
    exact Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hint_eq, Finset.sum_range_succ', Quadrature.choosePoly_zero] at hftc
  simp only [Polynomial.eval_one, intervalIntegral.integral_const, sub_neg_eq_add,
    smul_eq_mul, mul_one, show 1 - α + α = 1 by ring] at hftc
  have h0 : i + 1 - 0 = i + 1 := rfl
  rw [h0] at hftc
  have hshift : ∑ r ∈ Finset.range (i + 1),
      ((-1 : ℝ) ^ (i + 1 - (r + 1)) / ((i + 1 - (r + 1) : ℕ) + 1 : ℝ)) *
        ∫ u in (-α)..(1 - α), (Quadrature.choosePoly ℝ (r + 1)).eval u =
      -∑ j ∈ Finset.range (i + 1), ((-1 : ℝ) ^ (i - j) / ((i - j : ℕ) + 1 : ℝ)) * b j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, Nat.add_sub_add_right]
    ring
  rw [hshift, show ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 by push_cast; ring] at hftc
  linarith

/-- At `α = 0`, `diffCoeff 0 k` equals `-Quadrature.gregoryCoeff (k + 1)`. -/
theorem diffCoeff_zero_eq_neg_gregoryCoeff (k : ℕ) :
    diffCoeff 0 k = -(Quadrature.gregoryCoeff (k + 1) : ℝ) := by
  rw [diffCoeff_eq_integral_choosePoly, neg_zero, sub_zero,
    Quadrature.gregoryCoeff_eq_integral_descPochhammer]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ Quadrature.choosePoly_apply ℝ (k + 1) u

/-- Relation to classical Gregory coefficients:
`diffCoeff α k = (∫ u in (-α)..0, (Quadrature.choosePoly ℝ k).eval u) - gregoryCoeff (k + 1)`. -/
theorem diffCoeff_succ_eq_sub_gregoryCoeff (α : ℝ) (k : ℕ) :
    diffCoeff α k =
      (∫ u in (-α)..0, (Quadrature.choosePoly ℝ k).eval u) -
        (Quadrature.gregoryCoeff (k + 1) : ℝ) := by
  rw [diffCoeff_eq_integral_choosePoly,
    sub_eq_add_neg (∫ u in (-α)..0, (Quadrature.choosePoly ℝ k).eval u)
      (Quadrature.gregoryCoeff (k + 1) : ℝ),
    ← diffCoeff_zero_eq_neg_gregoryCoeff,
    diffCoeff_eq_integral_choosePoly 0 k, neg_zero, sub_zero]
  have hpascal : ∀ u : ℝ,
      (Quadrature.choosePoly ℝ (k + 1)).eval (u + 1) - (Quadrature.choosePoly ℝ (k + 1)).eval u =
        (Quadrature.choosePoly ℝ k).eval u := fun u ↦ by
    rw [eval_choosePoly_eq_ring_choose, eval_choosePoly_eq_ring_choose,
      eval_choosePoly_eq_ring_choose, Ring.choose_succ_succ]
    ring
  have hshift : ∫ u in (-α)..0, (Quadrature.choosePoly ℝ (k + 1)).eval (u + 1) =
      ∫ v in (1 - α)..1, (Quadrature.choosePoly ℝ (k + 1)).eval v := by
    have h := intervalIntegral.integral_comp_add_right
      (fun v ↦ (Quadrature.choosePoly ℝ (k + 1)).eval v) (1 : ℝ) (a := -α) (b := 0)
    simpa [add_comm (1 : ℝ), sub_eq_add_neg] using h
  have hsplit : (∫ v in (1 - α)..1, (Quadrature.choosePoly ℝ (k + 1)).eval v) -
      ∫ u in (-α)..0, (Quadrature.choosePoly ℝ (k + 1)).eval u =
      ∫ u in (-α)..0, (Quadrature.choosePoly ℝ k).eval u := by
    rw [← hshift, ← intervalIntegral.integral_sub
      (f := fun u ↦ (Quadrature.choosePoly ℝ (k + 1)).eval (u + 1))
      (g := fun u ↦ (Quadrature.choosePoly ℝ (k + 1)).eval u)
      (((poly_continuous _).comp (continuous_id.add continuous_const)).intervalIntegrable (-α) 0)
      ((poly_continuous _).intervalIntegrable (-α) 0)]
    exact intervalIntegral.integral_congr fun u _ ↦ hpascal u
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    ((poly_continuous (Quadrature.choosePoly ℝ (k + 1))).intervalIntegrable
      (μ := MeasureTheory.volume) (-α) 0)
    ((poly_continuous (Quadrature.choosePoly ℝ (k + 1))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (1 - α))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    ((poly_continuous (Quadrature.choosePoly ℝ (k + 1))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (1 - α))
    ((poly_continuous (Quadrature.choosePoly ℝ (k + 1))).intervalIntegrable
      (μ := MeasureTheory.volume) (1 - α) 1)
  linarith

/-! ### Endpoint corrections (`e-ci`) and forward-difference transform (`e-csum`, `e-asum`) -/

/-- Endpoint correction weight `c_i(α, m)` for `i ≤ m` (eq. (15) `e-ci`), returning `0` for `i > m`:
`c_i = ∑ k ∈ Finset.Icc i m, Nat.choose k i * (-1)^(k - i) * diffCoeff α k`. -/
@[expose] noncomputable def endCorrection (α : ℝ) (m i : ℕ) : ℝ :=
  if i ≤ m then
    ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * diffCoeff α k
  else 0

/-- Computable rational endpoint correction weight `c_i(α, m)` for `α : ℚ`. -/
@[expose] def endCorrectionRat (α : ℚ) (m i : ℕ) : ℚ :=
  if i ≤ m then
    ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℚ) * (-1 : ℚ) ^ (k - i) * diffCoeffRat α k
  else 0

/-- Definitional unfolding of `endCorrection`. -/
theorem endCorrection_def (α : ℝ) (m i : ℕ) :
    endCorrection α m i =
      if i ≤ m then
        ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * diffCoeff α k
      else 0 := rfl

/-- Definitional unfolding of `endCorrectionRat`. -/
theorem endCorrectionRat_def (α : ℚ) (m i : ℕ) :
    endCorrectionRat α m i =
      if i ≤ m then
        ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℚ) * (-1 : ℚ) ^ (k - i) * diffCoeffRat α k
      else 0 := rfl

@[simp]
theorem endCorrection_of_le (α : ℝ) {m i : ℕ} (hi : i ≤ m) :
    endCorrection α m i =
      ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * diffCoeff α k := by
  simp [endCorrection_def, hi]

@[simp]
theorem endCorrection_of_gt (α : ℝ) {m i : ℕ} (hi : m < i) : endCorrection α m i = 0 := by
  simp [endCorrection_def, hi]

/-- For rational `α : ℚ`, `endCorrection (α : ℝ) m i = (endCorrectionRat α m i : ℝ)`. -/
@[simp]
theorem endCorrection_ratCast (α : ℚ) (m i : ℕ) :
    endCorrection (α : ℝ) m i = (endCorrectionRat α m i : ℝ) := by
  by_cases hi : i ≤ m
  · simp [endCorrectionRat_def, hi]
  · rw [endCorrection_of_gt _ (Nat.lt_of_not_le hi), endCorrectionRat_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    simp

/-- At `m = 0`, `endCorrection α 0 0 = α - 1 / 2`. -/
theorem endCorrection_zero_zero (α : ℝ) : endCorrection α 0 0 = α - 1 / 2 := by
  simp [endCorrection_of_le]

private theorem binomial_inversion_sum {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.Icc j k,
        (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i)) =
      if j = k then 1 else 0 := by
  have h1 : ∀ i ∈ Finset.Icc j k,
      (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i)) =
        (Nat.choose k j : ℝ) * ((Nat.choose (k - j) (i - j) : ℝ) * (-1 : ℝ) ^ (k - i)) := by
    intro i hi
    have hij : j ≤ i := (Finset.mem_Icc.mp hi).1
    have hnat : Nat.choose k i * Nat.choose i j =
        Nat.choose k j * Nat.choose (k - j) (i - j) := Nat.choose_mul hij
    have hreal : (Nat.choose i j : ℝ) * (Nat.choose k i : ℝ) =
        (Nat.choose k j : ℝ) * (Nat.choose (k - j) (i - j) : ℝ) := by
      have h' : Nat.choose i j * Nat.choose k i =
          Nat.choose k j * Nat.choose (k - j) (i - j) := by
        simpa [Nat.mul_comm] using hnat
      exact_mod_cast h'
    calc (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i))
        = ((Nat.choose i j : ℝ) * (Nat.choose k i : ℝ)) * (-1 : ℝ) ^ (k - i) := by ring
      _ = ((Nat.choose k j : ℝ) * (Nat.choose (k - j) (i - j) : ℝ)) * (-1 : ℝ) ^ (k - i) := by
          rw [hreal]
      _ = (Nat.choose k j : ℝ) * ((Nat.choose (k - j) (i - j) : ℝ) * (-1 : ℝ) ^ (k - i)) := by
          ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hbij : ∑ i ∈ Finset.Icc j k,
      (Nat.choose (k - j) (i - j) : ℝ) * (-1 : ℝ) ^ (k - i) =
      ∑ r ∈ Finset.range (k - j + 1),
        (1 : ℝ) ^ r * (-1 : ℝ) ^ ((k - j) - r) * (Nat.choose (k - j) r : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ i - j)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun r hr ↦ ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
        by omega⟩)
      (fun i hi ↦ by
        have := Finset.mem_Icc.mp hi
        rw [one_pow, one_mul, show k - j - (i - j) = k - i by omega]; ring)
  rw [hbij, ← add_pow (1 : ℝ) (-1 : ℝ) (k - j)]
  simp only [add_neg_cancel, zero_pow_eq]
  split_ifs with h1 h2 h2
  · have heq : j = k := by omega
    subst heq; simp
  · exfalso; omega
  · exfalso; omega
  · ring

private theorem binomial_inversion_sum' {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.Icc j k,
        (Nat.choose i j : ℝ) * (-1 : ℝ) ^ (i - j) * (Nat.choose k i : ℝ) =
      if j = k then 1 else 0 := by
  have h := binomial_inversion_sum hjk
  have hcongr : ∑ i ∈ Finset.Icc j k,
      (Nat.choose i j : ℝ) * (-1 : ℝ) ^ (i - j) * (Nat.choose k i : ℝ) =
      (-1 : ℝ) ^ (k - j) *
        ∑ i ∈ Finset.Icc j k,
          (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : j ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hsign : (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - i) := by
      rw [← pow_add, show k - j + (k - i) = (i - j) + 2 * (k - i) by omega, pow_add, pow_mul]
      norm_num
    rw [hsign]; ring
  rw [hcongr, h]
  split_ifs with heq
  · subst heq; simp
  · ring

/-- **Invertibility of the upper-triangular system (eq. (15) `e-ci`)**:
`c_i = ∑ k ∈ Icc i m, C(k, i) * (-1)^(k - i) * b_k` for all `i ≤ m` if and only if
`b_k = ∑ i ∈ Icc k m, C(i, k) * c_i` for all `k ≤ m`. -/
theorem endCorrection_upper_triangular_iff (m : ℕ) (c b : ℕ → ℝ) :
    (∀ i ≤ m, c i = ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k) ↔
      (∀ k ≤ m, b k = ∑ i ∈ Finset.Icc k m, (Nat.choose i k : ℝ) * c i) := by
  constructor
  · intro hc j hj
    have hsub : ∑ i ∈ Finset.Icc j m, (Nat.choose i j : ℝ) * c i =
        ∑ i ∈ Finset.Icc j m,
          ∑ k ∈ Finset.Icc i m,
            (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him := (Finset.mem_Icc.mp hi).2
      rw [hc i him, Finset.mul_sum]
    rw [hsub]
    have hswap : ∑ i ∈ Finset.Icc j m,
        ∑ k ∈ Finset.Icc i m,
          (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k) =
        ∑ k ∈ Finset.Icc j m,
          (∑ i ∈ Finset.Icc j k,
            (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i))) * b k := by
      have hf1 : ∑ i ∈ Finset.Icc j m, ∑ k ∈ Finset.Icc i m,
          (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k) =
          ∑ i ∈ Finset.Icc j m, ∑ k ∈ Finset.Icc j m,
            if i ≤ k then
              (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k)
            else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hij := (Finset.mem_Icc.mp hi).1
          have him := (Finset.mem_Icc.mp hi).2
          rw [← Finset.sum_filter, show Finset.filter (i ≤ ·) (Finset.Icc j m) =
            Finset.Icc i m from by ext k; simp; omega]
      rw [hf1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk := (Finset.mem_Icc.mp hk).1
      have hkm := (Finset.mem_Icc.mp hk).2
      rw [Finset.sum_mul, ← Finset.sum_filter, show Finset.filter (· ≤ k) (Finset.Icc j m) =
        Finset.Icc j k from by ext i; simp; omega]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap]
    have hdiag : ∀ k ∈ Finset.Icc j m,
        (∑ i ∈ Finset.Icc j k,
          (Nat.choose i j : ℝ) * ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i))) * b k =
          if k = j then b j else 0 := fun k hk ↦ by
      have hjk := (Finset.mem_Icc.mp hk).1
      rw [binomial_inversion_sum hjk]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exfalso; exact h2 h1.symm
      · exfalso; exact h1 h2.symm
      · simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp [hj]
  · intro hb i hi
    have hsub : ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k =
        ∑ k ∈ Finset.Icc i m,
          ∑ j ∈ Finset.Icc k m,
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * ((Nat.choose j k : ℝ) * c j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hb k (Finset.mem_Icc.mp hk).2, Finset.mul_sum]
    rw [hsub]
    have hswap : ∑ k ∈ Finset.Icc i m,
        ∑ j ∈ Finset.Icc k m,
          (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * ((Nat.choose j k : ℝ) * c j) =
        ∑ j ∈ Finset.Icc i m,
          (∑ k ∈ Finset.Icc i j,
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * (Nat.choose j k : ℝ)) * c j := by
      have hf1 : ∑ k ∈ Finset.Icc i m, ∑ j ∈ Finset.Icc k m,
          (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * ((Nat.choose j k : ℝ) * c j) =
          ∑ k ∈ Finset.Icc i m, ∑ j ∈ Finset.Icc i m,
            if k ≤ j then
              (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * ((Nat.choose j k : ℝ) * c j)
            else 0 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hik := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          rw [← Finset.sum_filter, show Finset.filter (k ≤ ·) (Finset.Icc i m) =
            Finset.Icc k m from by ext j; simp; omega]
      rw [hf1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij := (Finset.mem_Icc.mp hj).1
      have hjm := (Finset.mem_Icc.mp hj).2
      rw [Finset.sum_mul, ← Finset.sum_filter, show Finset.filter (· ≤ j) (Finset.Icc i m) =
        Finset.Icc i j from by ext k; simp; omega]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have hdiag : ∀ j ∈ Finset.Icc i m,
        (∑ k ∈ Finset.Icc i j,
          (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * (Nat.choose j k : ℝ)) * c j =
          if j = i then c i else 0 := fun j hj ↦ by
      rw [binomial_inversion_sum' (Finset.mem_Icc.mp hj).1]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exfalso; exact h2 h1.symm
      · exfalso; exact h1 h2.symm
      · simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp [hi]

/-- Inverse relation for `diffCoeff` and `endCorrection`: for `k ≤ m`,
`diffCoeff α k = ∑ i ∈ Finset.Icc k m, Nat.choose i k * endCorrection α m i`. -/
theorem diffCoeff_eq_sum_endCorrection (α : ℝ) {m k : ℕ} (hk : k ≤ m) :
    diffCoeff α k = ∑ i ∈ Finset.Icc k m, (Nat.choose i k : ℝ) * endCorrection α m i :=
  (endCorrection_upper_triangular_iff m (endCorrection α m) (diffCoeff α)).mp
    (fun _ hi ↦ endCorrection_of_le α hi) k hk

/-- **Forward-difference basis transformation (eqs. (12)–(14))**: if `c` and `b` are related by
eq. (15), then `∑ i ≤ m, c i * f (t + i * h) = ∑ k ≤ m, b k * (fwdDiff h)^[k] f t`. -/
theorem sum_corr_eq_sum_diff_fwdDiff {m : ℕ} (c b : ℕ → ℝ)
    (hcb : ∀ i ≤ m,
      c i = ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * b k)
    (h t : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range (m + 1), c i * f (t + (i : ℝ) * h) =
      ∑ k ∈ Finset.range (m + 1), b k * (fwdDiff h)^[k] f t := by
  have h1 : ∑ k ∈ Finset.range (m + 1), b k * (fwdDiff h)^[k] f t =
      ∑ k ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (k + 1),
          b k * ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * f (t + (i : ℝ) * h)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [nsmul_eq_mul, zsmul_eq_mul]
  rw [h1]
  have hf1 : ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1),
      b k * ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * f (t + (i : ℝ) * h)) =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        if i ≤ k then
          b k * ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * f (t + (i : ℝ) * h))
        else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter, show Finset.filter (· ≤ k) (Finset.range (m + 1)) =
        Finset.range (k + 1) from by ext i; simp; omega]
  rw [hf1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_filter, show Finset.filter (i ≤ ·) (Finset.range (m + 1)) =
    Finset.Icc i m from by ext k; simp; omega]
  rw [hcb i him, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical specialization of `sum_corr_eq_sum_diff_fwdDiff` to `endCorrection α m` and
`diffCoeff α`. -/
theorem sum_endCorrection_eq_sum_diffCoeff_fwdDiff (α : ℝ) (m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range (m + 1), endCorrection α m i * f ((i : ℝ) * h) =
      ∑ k ∈ Finset.range (m + 1), diffCoeff α k * (fwdDiff h)^[k] f 0 := by
  simpa using sum_corr_eq_sum_diff_fwdDiff (endCorrection α m) (diffCoeff α)
    (fun _ hi ↦ endCorrection_of_le α hi) h 0 f

/-! ### Generalized Gregorian quadrature operator and algebraic regroupings -/

/-- General endpoint-corrected equispaced quadrature operator (eq. (1) `e-cd`):
`h * ∑_{i=0}^n f(ih) + h * ∑_{i=0}^m c_i f(ih) + h * ∑_{i=0}^m d_i f((n - i)h)`. -/
@[expose] def genQuad (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  h * (∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h)) +
    h * (∑ i ∈ Finset.range (m + 1), c i * f ((i : ℝ) * h)) +
    h * (∑ i ∈ Finset.range (m + 1), d i * f (((n : ℝ) - (i : ℝ)) * h))

/-- Definitional unfolding of `genQuad`. -/
theorem genQuad_def (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    genQuad c d n m h f =
      h * (∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h)) +
        h * (∑ i ∈ Finset.range (m + 1), c i * f ((i : ℝ) * h)) +
        h * (∑ i ∈ Finset.range (m + 1), d i * f (((n : ℝ) - (i : ℝ)) * h)) := rfl

/-- Canonical generalized Gregorian quadrature rule with endpoint parameters `α, β : ℝ` (eq. (1)
`e-cd` with `c_i = endCorrection α m i` and `d_i = endCorrection β m i`), approximating
`∫ t in (-α * h)..((n + β) * h), f t`. -/
@[expose] noncomputable def gregorianQuad (α β : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  genQuad (endCorrection α m) (endCorrection β m) n m h f

/-- Definitional unfolding of `gregorianQuad`. -/
theorem gregorianQuad_def (α β : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α β n m h f = genQuad (endCorrection α m) (endCorrection β m) n m h f := rfl

@[simp]
theorem genQuad_zero_step (c d : ℕ → ℝ) (n m : ℕ) (f : ℝ → ℝ) :
    genQuad c d n m 0 f = 0 := by simp [genQuad_def]

@[simp]
theorem gregorianQuad_zero_step (α β : ℝ) (n m : ℕ) (f : ℝ → ℝ) :
    gregorianQuad α β n m 0 f = 0 := by simp [gregorianQuad_def]

@[simp]
theorem genQuad_const_zero (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) :
    genQuad c d n m h (fun _ ↦ 0) = 0 := by simp [genQuad_def]

@[simp]
theorem gregorianQuad_const_zero (α β : ℝ) (n m : ℕ) (h : ℝ) :
    gregorianQuad α β n m h (fun _ ↦ 0) = 0 := by simp [gregorianQuad_def]

@[simp]
theorem genQuad_add (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    genQuad c d n m h (fun t ↦ f t + g t) = genQuad c d n m h f + genQuad c d n m h g := by
  simp only [genQuad_def, mul_add, Finset.sum_add_distrib]
  ring

@[simp]
theorem gregorianQuad_add (α β : ℝ) (n m : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    gregorianQuad α β n m h (fun t ↦ f t + g t) =
      gregorianQuad α β n m h f + gregorianQuad α β n m h g :=
  genQuad_add _ _ n m h f g

@[simp]
theorem genQuad_smul (c d : ℕ → ℝ) (n m : ℕ) (h a : ℝ) (f : ℝ → ℝ) :
    genQuad c d n m h (fun t ↦ a * f t) = a * genQuad c d n m h f := by
  simp only [genQuad_def, ← Finset.mul_sum]
  simp only [show ∀ x y : ℝ, x * (a * y) = a * (x * y) from fun _ _ ↦ by ring, ← Finset.mul_sum]
  ring

@[simp]
theorem gregorianQuad_smul (α β : ℝ) (n m : ℕ) (h a : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α β n m h (fun t ↦ a * f t) = a * gregorianQuad α β n m h f :=
  genQuad_smul _ _ n m h a f

@[simp]
theorem genQuad_neg (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    genQuad c d n m h (fun t ↦ -f t) = -genQuad c d n m h f := by
  simpa using genQuad_smul c d n m h (-1) f

@[simp]
theorem gregorianQuad_neg (α β : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α β n m h (fun t ↦ -f t) = -gregorianQuad α β n m h f :=
  genQuad_neg _ _ n m h f

@[simp]
theorem genQuad_sub (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    genQuad c d n m h (fun t ↦ f t - g t) = genQuad c d n m h f - genQuad c d n m h g := by
  simp only [sub_eq_add_neg, genQuad_add, genQuad_neg]

@[simp]
theorem gregorianQuad_sub (α β : ℝ) (n m : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    gregorianQuad α β n m h (fun t ↦ f t - g t) =
      gregorianQuad α β n m h f - gregorianQuad α β n m h g :=
  genQuad_sub _ _ n m h f g

theorem genQuad_congr (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) {f g : ℝ → ℝ}
    (hf : ∀ j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m),
      f ((j : ℝ) * h) = g ((j : ℝ) * h)) :
    genQuad c d n m h f = genQuad c d n m h g := by
  simp only [genQuad_def]
  have h1 : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      ∑ i ∈ Finset.range (n + 1), g ((i : ℝ) * h) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmem : (i : ℤ) ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m) :=
        Finset.mem_Icc.mpr ⟨min_le_of_left_le (Int.natCast_nonneg i),
          le_max_of_le_left (Int.ofNat_le.mpr hi_le)⟩
      simpa using hf (i : ℤ) hmem
  have h2 : ∑ i ∈ Finset.range (m + 1), c i * f ((i : ℝ) * h) =
      ∑ i ∈ Finset.range (m + 1), c i * g ((i : ℝ) * h) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmem : (i : ℤ) ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m) :=
        Finset.mem_Icc.mpr ⟨min_le_of_left_le (Int.natCast_nonneg i),
          le_max_of_le_right (Int.ofNat_le.mpr hi_le)⟩
      congr 1; simpa using hf (i : ℤ) hmem
  have h3 : ∑ i ∈ Finset.range (m + 1), d i * f (((n : ℝ) - (i : ℝ)) * h) =
      ∑ i ∈ Finset.range (m + 1), d i * g (((n : ℝ) - (i : ℝ)) * h) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmem : (n : ℤ) - i ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m) :=
        Finset.mem_Icc.mpr ⟨min_le_of_right_le (by omega), le_max_of_le_left (by omega)⟩
      have heq := hf ((n : ℤ) - i) hmem
      simp only [Int.cast_sub, Int.cast_natCast] at heq
      rw [heq]
  rw [h1, h2, h3]

/-- Combined integer-indexed node weight for `genQuad c d n m h`, including additive overlap and
overshoot corrections added to `0` instead of `1` when `j < 0` or `n < j`. -/
@[expose] def genQuadWeight (c d : ℕ → ℝ) (n m : ℕ) (j : ℤ) : ℝ :=
  (if 0 ≤ j ∧ j ≤ n then 1 else 0) +
    (if 0 ≤ j ∧ j ≤ m then c j.toNat else 0) +
    (if 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m then d ((n : ℤ) - j).toNat else 0)

/-- Combined integer-indexed node weight for `gregorianQuad α β n m h`. -/
@[expose] noncomputable def gregorianWeight (α β : ℝ) (n m : ℕ) (j : ℤ) : ℝ :=
  genQuadWeight (endCorrection α m) (endCorrection β m) n m j

/-- Definitional unfolding of `genQuadWeight`. -/
theorem genQuadWeight_def (c d : ℕ → ℝ) (n m : ℕ) (j : ℤ) :
    genQuadWeight c d n m j =
      (if 0 ≤ j ∧ j ≤ n then 1 else 0) +
        (if 0 ≤ j ∧ j ≤ m then c j.toNat else 0) +
        (if 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m then d ((n : ℤ) - j).toNat else 0) := rfl

/-- Definitional unfolding of `gregorianWeight`. -/
theorem gregorianWeight_def (α β : ℝ) (n m : ℕ) (j : ℤ) :
    gregorianWeight α β n m j = genQuadWeight (endCorrection α m) (endCorrection β m) n m j := rfl

/-- `genQuadWeight` vanishes outside `[min 0 (n - m), max n m]`. -/
theorem genQuadWeight_eq_zero_of_not_mem (c d : ℕ → ℝ) (n m : ℕ) {j : ℤ}
    (hj : j ∉ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m)) :
    genQuadWeight c d n m j = 0 := by
  simp only [Finset.mem_Icc, min_le_iff, le_max_iff, not_and_or, not_or, not_le] at hj
  simp only [genQuadWeight_def]
  rcases hj with hlo | hhi
  · have h1 : ¬(0 ≤ j ∧ j ≤ n) := by omega
    have h2 : ¬(0 ≤ j ∧ j ≤ m) := by omega
    have h3 : ¬(0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3]
    ring
  · have h1 : ¬(0 ≤ j ∧ j ≤ n) := by omega
    have h2 : ¬(0 ≤ j ∧ j ≤ m) := by omega
    have h3 : ¬(0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3]
    ring

/-- Representation of `genQuad c d n m h f` as a single sum over
`j ∈ Icc (min 0 (n - m)) (max n m)` with combined weights `genQuadWeight c d n m j`
(covering overlap and overshoot additivity). -/
theorem genQuad_eq_sum_genQuadWeight (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    genQuad c d n m h f =
      h * ∑ j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m),
        genQuadWeight c d n m j * f ((j : ℝ) * h) := by
  let S : Finset ℤ := Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m)
  have h1 : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      ∑ j ∈ S, (if 0 ≤ j ∧ j ≤ n then (1 : ℝ) else 0) * f ((j : ℝ) * h) := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ (i : ℤ))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩, by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨j.toNat, Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hj).2; omega), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun i _ ↦ by simp)
  have h2 : ∑ i ∈ Finset.range (m + 1), c i * f ((i : ℝ) * h) =
      ∑ j ∈ S, (if 0 ≤ j ∧ j ≤ m then c j.toNat else 0) * f ((j : ℝ) * h) := by
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ (i : ℤ))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩, by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨j.toNat, Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hj).2; omega), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun i _ ↦ by simp)
  have h3 : ∑ i ∈ Finset.range (m + 1), d i * f (((n : ℝ) - (i : ℝ)) * h) =
      ∑ j ∈ S, (if 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ m then d ((n : ℤ) - j).toNat else 0) *
        f ((j : ℝ) * h) := by
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ (n : ℤ) - i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega, by omega⟩, by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨((n : ℤ) - j).toNat, Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hj).2; omega), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun i _ ↦ by simp)
  rw [genQuad_def, h1, h2, h3]
  simp_rw [← mul_add, ← Finset.sum_add_distrib, genQuadWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Canonical version of `genQuad_eq_sum_genQuadWeight` for `gregorianQuad`. -/
theorem gregorianQuad_eq_sum_gregorianWeight (α β : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α β n m h f =
      h * ∑ j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m),
        gregorianWeight α β n m j * f ((j : ℝ) * h) :=
  genQuad_eq_sum_genQuadWeight _ _ n m h f

/-- **Non-overlapping regrouping (eq. (2))**: when `2 * m + 1 ≤ n` (in particular when
`n > 2m + 2`), the left and right corrections do not overlap and `genQuad` splits into unit
interior weights and end-corrected boundary weights `1 + c i` and `1 + d i`. -/
theorem genQuad_eq_nonoverlap (c d : ℕ → ℝ) {n m : ℕ} (hnm : 2 * m + 1 ≤ n) (h : ℝ)
    (f : ℝ → ℝ) :
    genQuad c d n m h f =
      h * ((∑ i ∈ Finset.Icc (m + 1) (n - m - 1), f ((i : ℝ) * h)) +
        (∑ i ∈ Finset.range (m + 1), (1 + c i) * f ((i : ℝ) * h)) +
        (∑ i ∈ Finset.range (m + 1), (1 + d i) * f (((n : ℝ) - (i : ℝ)) * h))) := by
  have hsplit1 : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      (∑ i ∈ Finset.range (m + 1), f ((i : ℝ) * h)) +
      (∑ i ∈ Finset.Icc (m + 1) (n - m - 1), f ((i : ℝ) * h)) +
      (∑ i ∈ Finset.Icc (n - m) n, f ((i : ℝ) * h)) := by
    rw [Finset.range_eq_Ico]
    have hsplitA : Finset.Ico 0 (n + 1) =
        Finset.Ico 0 (m + 1) ∪ Finset.Ico (m + 1) (n - m) ∪ Finset.Ico (n - m) (n + 1) := by
      ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplitA, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at hi1 hi2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Finset.mem_Ico] at hi1 hi2; omega)]
    rw [Finset.range_eq_Ico]
    congr 1
    congr 1
    refine Finset.sum_congr (by ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  have hrev : ∑ i ∈ Finset.Icc (n - m) n, f ((i : ℝ) * h) =
      ∑ i ∈ Finset.range (m + 1), f (((n : ℝ) - (i : ℝ)) * h) := by
    refine Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega), by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega⟩)
      (fun i hi ↦ by
        have := (Finset.mem_Icc.mp hi).2
        rw [Nat.cast_sub this]; congr 1; ring)
  rw [genQuad_def, hsplit1, hrev]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  ring

/-- **Reversal symmetry (eq. (7) `e-cdswap`)**: substituting `g(u) = f(nh - u)` swaps `c` and `d`.
-/
theorem genQuad_rev (c d : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    genQuad c d n m h f = genQuad d c n m h (fun u ↦ f ((n : ℝ) * h - u)) := by
  simp only [genQuad_def]
  have hbase : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      ∑ i ∈ Finset.range (n + 1), f ((n : ℝ) * h - (i : ℝ) * h) := by
    refine Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega⟩)
      (fun i hi ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.cast_sub this]; congr 1; ring)
  have hleft : ∑ i ∈ Finset.range (m + 1), c i * f ((i : ℝ) * h) =
      ∑ i ∈ Finset.range (m + 1), c i * f ((n : ℝ) * h - ((n : ℝ) - (i : ℝ)) * h) :=
    Finset.sum_congr rfl fun i _ ↦ by congr 2; ring
  have hright : ∑ i ∈ Finset.range (m + 1), d i * f (((n : ℝ) - (i : ℝ)) * h) =
      ∑ i ∈ Finset.range (m + 1), d i * f ((n : ℝ) * h - (i : ℝ) * h) :=
    Finset.sum_congr rfl fun i _ ↦ by congr 2; ring
  rw [hbase, hleft, hright]
  ring

/-- Reversal symmetry for `gregorianQuad`: `gregorianQuad α β n m h f` equals
`gregorianQuad β α n m h (fun u ↦ f ((n : ℝ) * h - u))`. -/
theorem gregorianQuad_rev (α β : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α β n m h f =
      gregorianQuad β α n m h (fun u ↦ f ((n : ℝ) * h - u)) :=
  genQuad_rev _ _ n m h f

/-- **Symmetrical rule (eq. (8) `e-cdsym`)**: when `d = c`, the endpoint corrections pair up as
`c_i * (f(ih) + f((n - i)h))`. -/
theorem genQuad_symm (c : ℕ → ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    genQuad c c n m h f =
      h * (∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h)) +
        h * ∑ i ∈ Finset.range (m + 1), c i * (f ((i : ℝ) * h) + f (((n : ℝ) - (i : ℝ)) * h)) := by
  simp only [genQuad_def, mul_add, Finset.sum_add_distrib]
  ring

/-- Symmetrical form of `gregorianQuad` when `β = α`. -/
theorem gregorianQuad_symm (α : ℝ) (n m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad α α n m h f =
      h * (∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h)) +
        h * ∑ i ∈ Finset.range (m + 1),
          endCorrection α m i * (f ((i : ℝ) * h) + f (((n : ℝ) - (i : ℝ)) * h)) :=
  genQuad_symm _ n m h f

/-- **Polynomial-in-`h` structure (§1, lines 151–159)**: for any polynomial `p` of degree `≤ m`,
`h ↦ genQuad c d n m h p.eval` is a polynomial in `h` of degree `≤ m + 1` with zero constant term.
-/
theorem genQuad_eq_poly_in_h (c d : ℕ → ℝ) (n m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∃ Q : ℝ[X], Q.natDegree ≤ m + 1 ∧ Q.eval 0 = 0 ∧
      ∀ h : ℝ, genQuad c d n m h (fun t ↦ p.eval t) = Q.eval h := by
  let S : ℝ[X] :=
    (∑ i ∈ Finset.range (n + 1), p.comp (Polynomial.C (i : ℝ) * Polynomial.X)) +
    (∑ i ∈ Finset.range (m + 1),
      Polynomial.C (c i) * p.comp (Polynomial.C (i : ℝ) * Polynomial.X)) +
    (∑ i ∈ Finset.range (m + 1),
      Polynomial.C (d i) * p.comp (Polynomial.C ((n : ℝ) - (i : ℝ)) * Polynomial.X))
  let Q : ℝ[X] := Polynomial.X * S
  have hcomp_deg : ∀ a : ℝ, (p.comp (Polynomial.C a * Polynomial.X)).natDegree ≤ m := fun a ↦
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans
        Polynomial.natDegree_X_le)).trans (by simpa using hp))
  have hsum_deg : S.natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ hcomp_deg (i : ℝ)
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hcomp_deg (i : ℝ))
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hcomp_deg ((n : ℝ) - (i : ℝ)))
  refine ⟨Q, ?_, by simp [Q], fun h ↦ ?_⟩
  · exact (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_X]; omega)
  · simp [Q, S, genQuad_def, Polynomial.eval_finsetSum, Polynomial.eval_comp, mul_add]

/-- For any polynomial `p` of degree `≤ m`, `h ↦ ∫ t in (-α * h)..((n + β) * h), p.eval t` is a
polynomial in `h` of degree `≤ m + 1` with zero constant term (§1, lines 151–159). -/
theorem integral_eq_poly_in_h (α β : ℝ) (n m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∃ P : ℝ[X], P.natDegree ≤ m + 1 ∧ P.eval 0 = 0 ∧
      ∀ h : ℝ, ∫ t in (-α * h)..((n + β) * h), p.eval t = P.eval h := by
  let A : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  let P : ℝ[X] := A.comp (Polynomial.C ((n : ℝ) + β) * Polynomial.X) -
    A.comp (Polynomial.C (-α) * Polynomial.X)
  have hA_deg : A.natDegree ≤ m + 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]
      exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hP_deg : P.natDegree ≤ m + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans
      (by simpa using hA_deg))
  have hA_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ A.eval x) (p.eval t) t := fun t ↦ by
    have hderiv_poly : A.derivative = p := by
      ext k
      simp only [A, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · by_cases hk : k ≤ m
        · have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.add_sub_cancel,
            ↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one]
          field_simp [hk1]
        · have hk_lt : m < k := Nat.lt_of_not_le hk
          have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk_lt)
          simp [h0]
      · intro r _ hne
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.add_sub_cancel]
        split_ifs with h1 <;> [exfalso; simp]
        exact hne h1.symm
      · intro hk_nm
        have hk_not_le : ¬ k ≤ m := fun hk ↦ hk_nm (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_of_not_le hk_not_le))]
    rw [← hderiv_poly]
    exact A.hasDerivAt t
  have hP0 : P.eval 0 = 0 := by simp [P, Polynomial.eval_comp]
  refine ⟨P, hP_deg, hP0, fun h ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hA_deriv x)
    ((poly_continuous p).intervalIntegrable _ _)]
  simp [P, Polynomial.eval_comp, add_mul]

end Papers.arxiv_2512_15806
