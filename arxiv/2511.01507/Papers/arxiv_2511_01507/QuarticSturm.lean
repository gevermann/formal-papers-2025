module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.Sturm.HalfLine
import TauCeti.Analysis.Polynomial.RealRoots.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-! # Case 2 Quartic Elimination and Sturm Root Counting

Algebraic elimination for the Case 2 system of `(2, q)`-Ising-Potts translation-invariant
Gibbs measures, discriminant factorization of the reduced quartic `(aa31)`, 19-term
Sturm certification of its degree-18 discriminant factor `Q(a)`, and exact positive-root
classification across all five parameter regimes `a ∈ (0, A^c_1)`, `a = A^c_1`,
`a ∈ (A^c_1, A^c_2)`, `a = A^c_2`, and `a > A^c_2`.

## Main declarations

- `Papers.«arxiv-2511.01507».caseTwoEq1`, `Papers.«arxiv-2511.01507».caseTwoEq2`,
  `Papers.«arxiv-2511.01507».u2SqFormula`, `Papers.«arxiv-2511.01507».caseTwoF`,
  `Papers.«arxiv-2511.01507».caseTwo_elimination`: Case 2 elimination algebra and
  factorization into `(u₁ - 1)`, the quadratic factor, and the quartic factor `caseTwoF`.
- `Papers.«arxiv-2511.01507».u2Sq_printed_counterexample`,
  `Papers.«arxiv-2511.01507».caseTwoD₁_printed_counterexample`,
  `Papers.«arxiv-2511.01507».quarticP_printed_counterexample`: explicit counterexamples
  witnessing the algebraic typos in the printed equations of the source preprint.
- `Papers.«arxiv-2511.01507».quarticP`, `Papers.«arxiv-2511.01507».discFactorR`,
  `Papers.«arxiv-2511.01507».discPolyQ`, `Papers.«arxiv-2511.01507».discr_quarticP`:
  repaired quartic `(aa31)` and exact discriminant factorization.
- `Papers.«arxiv-2511.01507».critA1`, `Papers.«arxiv-2511.01507».critA2`,
  `Papers.«arxiv-2511.01507».critA1_mem_Ioo`, `Papers.«arxiv-2511.01507».critA2_mem_Ioo`,
  `Papers.«arxiv-2511.01507».discPolyQ_eval_eq_zero_iff_of_pos`: exact isolation of the
  two positive critical parameters `A^c_1 ∈ (2.010, 2.011)` and `A^c_2 ∈ (4.921, 4.922)`.
- `Papers.«arxiv-2511.01507».quarticP_posRootCount_eq_on`,
  `Papers.«arxiv-2511.01507».numPosRoots_quarticP`,
  `Papers.«arxiv-2511.01507».quarticP_critA1_counterexample`,
  `Papers.«arxiv-2511.01507».quarticP_critA2_counterexample`: local constancy and exact
  positive root counts `0, 1, 2, 3, 4` across the five parameter regimes, including the
  endpoint multiplicities `1` and `3` at `A^c_1` and `A^c_2`.

## Source correspondence

- Source preprint `arXiv:2511.01507v1`, Section 3.3, Case 2 (Eqs. (31)–(36)), Lemma 1,
  and the proof of Lemma 1 (`P_2(x)`, `P_3(x)`, `Q(a)`).
-/

@[expose] public section

namespace Papers.arxiv_2511_01507

open Polynomial Topology TauCeti.Sturm

section CaseTwoElimination

/-- First equation of the Case 2 reduced system in parameters `(u₁, u₂, a, b, q)`. -/
def caseTwoEq1 (u₁ u₂ a b q : ℝ) : Prop :=
  u₁ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q - 1) + b * (a + a⁻¹)) =
    (a * u₁ ^ 2 + a⁻¹ * u₂ ^ 2) * (q + b - 2) + (a + a⁻¹)

/-- Second equation of the Case 2 reduced system in parameters `(u₁, u₂, a, b, q)`. -/
def caseTwoEq2 (u₁ u₂ a b q : ℝ) : Prop :=
  u₂ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q - 1) + b * (a + a⁻¹)) =
    (a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q + b - 2) + (a + a⁻¹)

/-- Definitional unfolding of `caseTwoEq1`. -/
theorem caseTwoEq1_def (u₁ u₂ a b q : ℝ) : caseTwoEq1 u₁ u₂ a b q ↔
    u₁ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q - 1) + b * (a + a⁻¹)) =
      (a * u₁ ^ 2 + a⁻¹ * u₂ ^ 2) * (q + b - 2) + (a + a⁻¹) := Iff.rfl

/-- Definitional unfolding of `caseTwoEq2`. -/
theorem caseTwoEq2_def (u₁ u₂ a b q : ℝ) : caseTwoEq2 u₁ u₂ a b q ↔
    u₂ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q - 1) + b * (a + a⁻¹)) =
      (a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * (q + b - 2) + (a + a⁻¹) := Iff.rfl

/-- Numerator of the solved expression for `u₂²` from `caseTwoEq1`. -/
def u2SqNum (u₁ a b q : ℝ) : ℝ :=
  -(q - 1) * u₁ ^ 3 + a ^ 2 * (q + b - 2) * u₁ ^ 2 - (a ^ 2 + 1) * b * u₁ + (a ^ 2 + 1)

/-- Denominator of the solved expression for `u₂²` from `caseTwoEq1`. -/
def u2SqDen (u₁ a b q : ℝ) : ℝ := a ^ 2 * (q - 1) * u₁ - (q + b - 2)

/-- Corrected formula for `u₂²` implied by `caseTwoEq1`. -/
noncomputable def u2SqFormula (u₁ a b q : ℝ) : ℝ := u2SqNum u₁ a b q / u2SqDen u₁ a b q

/-- Definitional unfolding of `u2SqFormula`. -/
theorem u2SqFormula_def (u₁ a b q : ℝ) : u2SqFormula u₁ a b q =
    (-(q - 1) * u₁ ^ 3 + a ^ 2 * (q + b - 2) * u₁ ^ 2 - (a ^ 2 + 1) * b * u₁ + (a ^ 2 + 1)) /
      (a ^ 2 * (q - 1) * u₁ - (q + b - 2)) := rfl

/-- Printed formula for `u₂²` with `+ u₁² + 1` in the trailing term. -/
noncomputable def u2SqFormulaPrinted (u₁ a b q : ℝ) : ℝ :=
  (-(q - 1) * u₁ ^ 3 + a ^ 2 * (q + b - 2) * u₁ ^ 2 - (a ^ 2 + 1) * b * u₁ + u₁ ^ 2 + 1) /
    (a ^ 2 * (q - 1) * u₁ - (q + b - 2))

/-- Clearing denominators in `caseTwoEq1` gives `u₂² * u2SqDen = u2SqNum`. -/
theorem caseTwo_u2Sq_mul_den {u₁ u₂ a b q : ℝ} (ha : a ≠ 0) (h1 : caseTwoEq1 u₁ u₂ a b q) :
    u₂ ^ 2 * u2SqDen u₁ a b q = u2SqNum u₁ a b q := by
  have hmul := congrArg (a * ·) ((caseTwoEq1_def u₁ u₂ a b q).mp h1)
  have hclean : u₁ * ((u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * (q - 1) + b * (a ^ 2 + 1)) =
      (a ^ 2 * u₁ ^ 2 + u₂ ^ 2) * (q + b - 2) + (a ^ 2 + 1) := by
    field_simp [ha] at hmul ⊢; linear_combination hmul
  dsimp only [u2SqDen, u2SqNum]; linear_combination hclean

/-- Wherever `u2SqDen u₁ a b q ≠ 0`, `caseTwoEq1` yields `u₂² = u2SqFormula u₁ a b q`. -/
theorem caseTwo_u2Sq_eq {u₁ u₂ a b q : ℝ} (ha : a ≠ 0) (h1 : caseTwoEq1 u₁ u₂ a b q)
    (hden : u2SqDen u₁ a b q ≠ 0) : u₂ ^ 2 = u2SqFormula u₁ a b q :=
  eq_div_of_mul_eq hden (caseTwo_u2Sq_mul_den ha h1)

/-- Whenever `u2SqNum` is nonzero, the squared denominator factor
`(a² (q - 1) u₁ - (b + q - 2))²` cannot vanish on a solution of `caseTwoEq1`. -/
theorem caseTwo_den_ne_zero_of_num_ne_zero {u₁ u₂ a b q : ℝ} (ha : a ≠ 0)
    (h1 : caseTwoEq1 u₁ u₂ a b q) (hrhs : u2SqNum u₁ a b q ≠ 0) :
    u2SqDen u₁ a b q ≠ 0 ∧ (a ^ 2 * (q - 1) * u₁ - (b + q - 2)) ^ 2 ≠ 0 := by
  have hmul := caseTwo_u2Sq_mul_den ha h1
  have hden : u2SqDen u₁ a b q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hrhs hmul.symm
  exact ⟨hden, pow_ne_zero 2 (by simpa only [u2SqDen, add_comm b q, add_sub_assoc] using hden)⟩

/-- At `(u₁, u₂, a, b, q) = (1, 1, 2, 2, 3)`, `(1, 1)` solves the Case 2 system and
satisfies `u₂² = u2SqFormula`, whereas the printed formula gives `2 / 5 ≠ 1`. -/
theorem u2Sq_printed_counterexample : caseTwoEq1 1 1 2 2 3 ∧ caseTwoEq2 1 1 2 2 3 ∧
    (1 : ℝ) ^ 2 = u2SqFormula 1 2 2 3 ∧ u2SqFormulaPrinted 1 2 2 3 ≠ (1 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [caseTwoEq1_def]; rw [caseTwoEq2_def];
    rw [u2SqFormula_def]; dsimp only [u2SqFormulaPrinted]] <;> norm_num

/-- Leading coefficient `A₁` of `caseTwoF`. -/
def caseTwoA₁ (a b q : ℝ) : ℝ := -(q - 1) ^ 2 * (b + q - 2) ^ 2 * (a ^ 2 - 1) ^ 2
/-- Cubic coefficient `B₁` of `caseTwoF`. -/
def caseTwoB₁ (a b q : ℝ) : ℝ := (q - 1) * (b + q - 2) ^ 3 * (a ^ 2 - 1) ^ 3
/-- Quadratic coefficient `C₁` of `caseTwoF`. -/
def caseTwoC₁ (a b q : ℝ) : ℝ :=
  -(b + q - 2) * (a ^ 2 - 1) *
    ((a ^ 2 - 1) * b ^ 3 + ((q - 1) * a ^ 4 + (2 * q - 5) * a ^ 2 - 5 * q + 8) * b ^ 2 +
      ((q ^ 2 - 3 * q + 2) * a ^ 4 + (2 * q ^ 2 - 9 * q + 10) * a ^ 2 -
        5 * q ^ 2 + 18 * q - 16) * b +
      (q ^ 3 - 4 * q ^ 2 + 8 * q - 6) * a ^ 2 - q ^ 3 + 6 * q ^ 2 - 12 * q + 8)
/-- Corrected linear coefficient `D₁` of `caseTwoF` (with `a² - 1`, not `(a² - 1)²`). -/
def caseTwoD₁ (a b q : ℝ) : ℝ := (q + b - 2) ^ 2 * (a ^ 2 - 1) *
  ((a ^ 2 + 1) * b ^ 2 + (q - 2) * (a ^ 2 + 1) * b + a ^ 2 * (a ^ 2 - 3) * (q - 1))
/-- Printed linear coefficient `D₁` with the extra square `(a² - 1)²`. -/
def caseTwoD₁Printed (a b q : ℝ) : ℝ := (q + b - 2) ^ 2 * (a ^ 2 - 1) ^ 2 *
  ((a ^ 2 + 1) * b ^ 2 + (q - 2) * (a ^ 2 + 1) * b + a ^ 2 * (a ^ 2 - 3) * (q - 1))
/-- Constant term `E₁` of `caseTwoF`. -/
def caseTwoE₁ (a b q : ℝ) : ℝ :=
  -(a ^ 2 + 1) * b ^ 4 + (-a ^ 4 + (-2 * q + 6) * a ^ 2 - 2 * q + 3) * b ^ 3 +
    ((-q + 4) * a ^ 4 + (-q ^ 2 + 12 * q - 18) * a ^ 2 - q ^ 2 + q + 2) * b ^ 2 -
    (q - 2) * ((q - 4) * a ^ 4 - 2 * (4 * q - 7) * a ^ 2 + 3 * (q - 2)) * b -
    (q - 1) ^ 2 * a ^ 6 + (-q ^ 3 + 5 * q ^ 2 - 10 * q + 7) * a ^ 4 +
    2 * (q - 2) ^ 3 * a ^ 2 - (q - 2) ^ 3

/-- Corrected quartic factor `f(u₁, a, b, q)` from eliminating `u₂` in Case 2. -/
def caseTwoF (u₁ a b q : ℝ) : ℝ := caseTwoA₁ a b q * u₁ ^ 4 + caseTwoB₁ a b q * u₁ ^ 3 +
  caseTwoC₁ a b q * u₁ ^ 2 + caseTwoD₁ a b q * u₁ + caseTwoE₁ a b q

/-- Definitional unfolding of `caseTwoF`. -/
theorem caseTwoF_def (u₁ a b q : ℝ) : caseTwoF u₁ a b q =
    caseTwoA₁ a b q * u₁ ^ 4 + caseTwoB₁ a b q * u₁ ^ 3 +
      caseTwoC₁ a b q * u₁ ^ 2 + caseTwoD₁ a b q * u₁ + caseTwoE₁ a b q := rfl

/-- Printed quartic factor using `caseTwoD₁Printed`. -/
def caseTwoFPrinted (u₁ a b q : ℝ) : ℝ := caseTwoA₁ a b q * u₁ ^ 4 + caseTwoB₁ a b q * u₁ ^ 3 +
  caseTwoC₁ a b q * u₁ ^ 2 + caseTwoD₁Printed a b q * u₁ + caseTwoE₁ a b q

/-- Exact polynomial identity governing elimination of `u₂` between `caseTwoEq1` and
`caseTwoEq2`. -/
theorem caseTwo_elimination_identity (u₁ a b q : ℝ) :
    let num := u2SqNum u₁ a b q
    let den := u2SqDen u₁ a b q
    let L := ((a ^ 2 - 1) * (q + b - 2) * u₁ ^ 2 - a ^ 2 * b * u₁ + a ^ 2) * (q - 1) + b * den
    let R := ((a ^ 2 - 1) * (q + b - 2) * u₁ ^ 2 - a ^ 2 * b * u₁ + a ^ 2) * (q + b - 2) + den
    num * L ^ 2 - den * R ^ 2 =
      -(u₁ - 1) * (-(q - 1) * u₁ ^ 2 + (b - 1) * u₁ - 1) * caseTwoF u₁ a b q := by
  dsimp only [u2SqNum, u2SqDen, caseTwoF, caseTwoA₁, caseTwoB₁, caseTwoC₁, caseTwoD₁, caseTwoE₁]
  ring

/-- Every solution of `caseTwoEq1` and `caseTwoEq2` with `a ≠ 0` satisfies the factored
polynomial equation `(u₁ - 1) * (-(q - 1) u₁² + (b - 1) u₁ - 1) * caseTwoF u₁ a b q = 0`. -/
theorem caseTwo_elimination {u₁ u₂ a b q : ℝ} (ha : a ≠ 0)
    (h1 : caseTwoEq1 u₁ u₂ a b q) (h2 : caseTwoEq2 u₁ u₂ a b q) :
    (u₁ - 1) * (-(q - 1) * u₁ ^ 2 + (b - 1) * u₁ - 1) * caseTwoF u₁ a b q = 0 := by
  have hden := caseTwo_u2Sq_mul_den ha h1
  let num := u2SqNum u₁ a b q; let den := u2SqDen u₁ a b q
  let L := ((a ^ 2 - 1) * (q + b - 2) * u₁ ^ 2 - a ^ 2 * b * u₁ + a ^ 2) * (q - 1) + b * den
  let R := ((a ^ 2 - 1) * (q + b - 2) * u₁ ^ 2 - a ^ 2 * b * u₁ + a ^ 2) * (q + b - 2) + den
  have hid := caseTwo_elimination_identity u₁ a b q
  change num * L ^ 2 - den * R ^ 2 = _ at hid
  have hzero : num * L ^ 2 - den * R ^ 2 = 0 := by
    by_cases hden0 : den = 0
    · have hden' : u₂ ^ 2 * den = num := hden
      have hnum0 : num = 0 := by rw [← hden', hden0, mul_zero]
      rw [hden0, hnum0]; ring
    · have hmul2 := congrArg (a * ·) ((caseTwoEq2_def u₁ u₂ a b q).mp h2)
      have h2clean : u₂ * ((u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * (q - 1) + b * (a ^ 2 + 1)) =
          (u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * (q + b - 2) + (a ^ 2 + 1) := by
        field_simp [ha] at hmul2 ⊢; linear_combination hmul2
      let L0 := (u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * (q - 1) + b * (a ^ 2 + 1)
      let R0 := (u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * (q + b - 2) + (a ^ 2 + 1)
      have hden' : u₂ ^ 2 * (a ^ 2 * (q - 1) * u₁ - (q + b - 2)) = -(q - 1) * u₁ ^ 3 +
          a ^ 2 * (q + b - 2) * u₁ ^ 2 - (a ^ 2 + 1) * b * u₁ + (a ^ 2 + 1) := hden
      have hL0 : den * L0 = (a ^ 2 + 1) * L := by
        dsimp only [L0, L, den, u2SqDen]; linear_combination (a ^ 2 * (q - 1)) * hden'
      have hR0 : den * R0 = (a ^ 2 + 1) * R := by
        dsimp only [R0, R, den, u2SqDen]; linear_combination (a ^ 2 * (q + b - 2)) * hden'
      have hsq : u₂ ^ 2 * L0 ^ 2 - R0 ^ 2 = 0 := by
        have : u₂ * L0 = R0 := h2clean; linear_combination (u₂ * L0 + R0) * this
      have hscaled : (a ^ 2 + 1) ^ 2 * (num * L ^ 2 - den * R ^ 2) =
          den ^ 3 * (u₂ ^ 2 * L0 ^ 2 - R0 ^ 2) := by
        calc (a ^ 2 + 1) ^ 2 * (num * L ^ 2 - den * R ^ 2)
            = num * ((a ^ 2 + 1) * L) ^ 2 - den * ((a ^ 2 + 1) * R) ^ 2 := by ring
          _ = (u₂ ^ 2 * den) * (den * L0) ^ 2 - den * (den * R0) ^ 2 := by rw [hL0, hR0, hden]
          _ = den ^ 3 * (u₂ ^ 2 * L0 ^ 2 - R0 ^ 2) := by ring
      rw [hsq, mul_zero] at hscaled
      exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 (by positivity))
  linarith [hid, hzero]

/-- Explicit counterexample showing the printed `D₁` with `(a² - 1)²` disagrees with the true
elimination coefficient `caseTwoD₁` and with `caseTwoF` at `(u₁, a, b, q) = (1, 2, 2, 3)`. -/
theorem caseTwoD₁_printed_counterexample : caseTwoD₁Printed 2 2 3 ≠ caseTwoD₁ 2 2 3 ∧
    caseTwoFPrinted 1 2 2 3 ≠ caseTwoF 1 2 2 3 := by
  dsimp only [caseTwoD₁Printed, caseTwoD₁, caseTwoFPrinted, caseTwoF,
    caseTwoA₁, caseTwoB₁, caseTwoC₁, caseTwoE₁]; norm_num

/-- Repaired quartic polynomial `quarticP a : ℝ[X]` for `b = a, q = 3`. -/
noncomputable def quarticP (a : ℝ) : ℝ[X] :=
  C (-4 * (a + 1) ^ 4) * X ^ 4 + C (2 * (a - 1) * (a + 1) ^ 6) * X ^ 3 +
    C (-(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)) * X ^ 2 +
    C (a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3) * X + C (-((a + 1) ^ 5 + a ^ 4 + a ^ 2))

/-- Definitional unfolding of `quarticP`. -/
theorem quarticP_def (a : ℝ) : quarticP a =
    C (-4 * (a + 1) ^ 4) * X ^ 4 + C (2 * (a - 1) * (a + 1) ^ 6) * X ^ 3 +
      C (-(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)) * X ^ 2 +
      C (a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3) * X + C (-((a + 1) ^ 5 + a ^ 4 + a ^ 2)) :=
  rfl

/-- Evaluation of `quarticP a` at `x`. -/
@[simp] theorem eval_quarticP (a x : ℝ) : (quarticP a).eval x =
    -4 * (a + 1) ^ 4 * x ^ 4 + 2 * (a - 1) * (a + 1) ^ 6 * x ^ 3 -
      (a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1) * x ^ 2 +
      a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3 * x - ((a + 1) ^ 5 + a ^ 4 + a ^ 2) := by
  simp only [quarticP_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Printed Case 2 quartic polynomial missing `- a⁴` in the constant term. -/
noncomputable def quarticPPrinted (a : ℝ) : ℝ[X] :=
  C (-4 * (a + 1) ^ 4) * X ^ 4 + C (2 * (a - 1) * (a + 1) ^ 6) * X ^ 3 +
    C (-(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)) * X ^ 2 +
    C (a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3) * X + C (-((a + 1) ^ 5 + a ^ 2))

/-- Definitional unfolding of `quarticPPrinted`. -/
theorem quarticPPrinted_def (a : ℝ) : quarticPPrinted a =
    C (-4 * (a + 1) ^ 4) * X ^ 4 + C (2 * (a - 1) * (a + 1) ^ 6) * X ^ 3 +
      C (-(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)) * X ^ 2 +
      C (a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3) * X + C (-((a + 1) ^ 5 + a ^ 2)) := rfl

/-- Exact specialization of `caseTwoF` at `b = a, q = 3`:
`caseTwoF x a a 3 = (a - 1)² * (quarticP a).eval x`. -/
theorem caseTwoF_eq_mul_quarticP (x a : ℝ) :
    caseTwoF x a a 3 = (a - 1) ^ 2 * (quarticP a).eval x := by
  dsimp only [caseTwoF, caseTwoA₁, caseTwoB₁, caseTwoC₁, caseTwoD₁, caseTwoE₁]
  rw [eval_quarticP]; ring
private lemma quarticP_natDegree_eq_four {a : ℝ} (ha : a ≠ -1) : (quarticP a).natDegree = 4 := by
  have ha1 : a + 1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  rw [quarticP_def]; compute_degree!

private lemma quarticP_ne_zero_of_ne {a : ℝ} (ha : a ≠ -1) : quarticP a ≠ 0 := fun h0 => by
  have hdeg := quarticP_natDegree_eq_four ha; simp [h0] at hdeg

end CaseTwoElimination
section DiscriminantAndAux

/-- Auxiliary degree-9 polynomial `g₁(a)` appearing in `-32 * P₂(0)`. -/
noncomputable def quarticG1 : ℝ[X] := C 3 * X ^ 9 + C 16 * X ^ 8 + C 30 * X ^ 7 +
  C 16 * X ^ 6 - C 52 * X ^ 5 - C 224 * X ^ 4 - C 334 * X ^ 3 - C 352 * X ^ 2 - C 159 * X - C 32

/-- Auxiliary degree-8 polynomial `g₂(a)` appearing in `-16 * P₂(+∞) / (a + 1)²`. -/
noncomputable def quarticG2 : ℝ[X] := C 3 * X ^ 8 + C 12 * X ^ 7 + C 12 * X ^ 6 -
  C 28 * X ^ 5 - C 70 * X ^ 4 - C 60 * X ^ 3 - C 36 * X ^ 2 - C 52 * X - C 5

/-- Second Sturm polynomial `P₂(x)` of `quarticP a`. -/
noncomputable def quarticP2 (a : ℝ) : ℝ[X] :=
  let A := -4 * (a + 1) ^ 4; let B := 2 * (a - 1) * (a + 1) ^ 6
  let C0 := -(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)
  let D := a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3; let E := -((a + 1) ^ 5 + a ^ 4 + a ^ 2)
  C (3 * B ^ 2 / (16 * A) - C0 / 2) * X ^ 2 + C (B * C0 / (8 * A) - 3 * D / 4) * X +
    C (B * D / (16 * A) - E)

/-- Exact identity `P₂(0) = -g₁(a) / 32` for `a ≠ -1`. -/
theorem eval_quarticP2_zero {a : ℝ} (ha : a ≠ -1) :
    (quarticP2 a).eval 0 = -(quarticG1.eval a) / 32 := by
  have ha1 : a + 1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  dsimp only [quarticP2, quarticG1]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  field_simp [ha1]; ring

/-- Exact identity for the quadratic coefficient of `P₂` in terms of `g₂(a)`. -/
theorem quarticP2_coeff_two {a : ℝ} (ha : a ≠ -1) :
    (quarticP2 a).coeff 2 = -(a + 1) ^ 2 * (quarticG2.eval a) / 16 := by
  have ha1 : a + 1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  dsimp only [quarticP2, quarticG2]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, eval_add, eval_sub, eval_mul,
    eval_C, eval_pow, eval_X]
  norm_num; field_simp [ha1]; ring

/-- At `a = 2, x = 0`, the printed quartic constant term disagrees with `caseTwoF`,
`quarticP`, and the Sturm constant-term identity `-g₁(2) / 32`. -/
theorem quarticP_printed_counterexample :
    caseTwoF 0 2 2 3 ≠ (2 - 1 : ℝ) ^ 2 * (quarticPPrinted 2).eval 0 ∧
      (quarticPPrinted 2).eval 0 ≠ (quarticP 2).eval 0 ∧
      (2 * (2 - 1) * (2 + 1) ^ 6 * (2 * (3 * 2 ^ 2 + 4 * 2 - 1) * (2 + 1) ^ 3) /
          (16 * (-4 * (2 + 1) ^ 4)) - (quarticPPrinted 2).eval 0 ≠ -(quarticG1.eval 2) / 32) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [caseTwoF, caseTwoA₁, caseTwoB₁, caseTwoC₁, caseTwoD₁, caseTwoE₁]
    rw [quarticPPrinted_def]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  · rw [quarticPPrinted_def, eval_quarticP]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  · rw [quarticPPrinted_def]; dsimp only [quarticG1]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num

private lemma quarticG1_eval_one : quarticG1.eval 1 = -1088 := by simp [quarticG1]; norm_num
private lemma quarticG1_eval_two : quarticG1.eval 2 = 818 := by simp [quarticG1]; norm_num
private lemma quarticG2_eval_one : quarticG2.eval 1 = -224 := by simp [quarticG2]; norm_num
private lemma quarticG2_eval_two : quarticG2.eval 2 = 323 := by simp [quarticG2]; norm_num

private lemma quarticG1_pos_of_two_le {a : ℝ} (ha : 2 ≤ a) : 0 < quarticG1.eval a := by
  set t : ℝ := a - 2; have ht : 0 ≤ t := sub_nonneg.mpr ha
  have hid : quarticG1.eval a = 818 + 22905 * t + 54604 * t ^ 2 + 59954 * t ^ 3 +
      38632 * t ^ 4 + 15876 * t ^ 5 + 4244 * t ^ 6 + 718 * t ^ 7 + 70 * t ^ 8 + 3 * t ^ 9 := by
    dsimp only [quarticG1]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [show a = t + 2 by ring]; ring
  rw [hid]; positivity

private lemma quarticG2_pos_of_two_le {a : ℝ} (ha : 2 ≤ a) : 0 < quarticG2.eval a := by
  set t : ℝ := a - 2; have ht : 0 ≤ t := sub_nonneg.mpr ha
  have hid : quarticG2.eval a = 323 + 5356 * t + 12004 * t ^ 2 + 12276 * t ^ 3 +
      7090 * t ^ 4 + 2468 * t ^ 5 + 516 * t ^ 6 + 60 * t ^ 7 + 3 * t ^ 8 := by
    dsimp only [quarticG2]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [show a = t + 2 by ring]; ring
  rw [hid]; positivity

/-- Squared polynomial factor `R(a) = 2a⁵ + a⁴ + 4a³ + 6a² + 4a + 1` in `discr (quarticP a)`. -/
noncomputable def discFactorR : ℝ[X] :=
  C 2 * X ^ 5 + X ^ 4 + C 4 * X ^ 3 + C 6 * X ^ 2 + C 4 * X + C 1

/-- Positivity of the squared discriminant factor `discFactorR` for `a > 0`. -/
theorem discFactorR_pos_of_pos {a : ℝ} (ha : 0 < a) : 0 < discFactorR.eval a := by
  dsimp only [discFactorR]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; positivity

/-- Degree-18 polynomial `Q(a)` whose positive roots are the critical parameters `A^c_1, A^c_2`. -/
noncomputable def discPolyQ : ℝ[X] :=
  X ^ 18 - C 32 * X ^ 16 - C 72 * X ^ 15 + C 300 * X ^ 14 + C 1480 * X ^ 13 +
    C 992 * X ^ 12 - C 6888 * X ^ 11 - C 20650 * X ^ 10 - C 22872 * X ^ 9 +
    C 6016 * X ^ 8 + C 68776 * X ^ 7 + C 145612 * X ^ 6 + C 196952 * X ^ 5 +
    C 190688 * X ^ 4 + C 138888 * X ^ 3 + C 76465 * X ^ 2 + C 25144 * X + C 4064

/-- Definitional unfolding of `discPolyQ`. -/
theorem discPolyQ_def : discPolyQ =
    X ^ 18 - C 32 * X ^ 16 - C 72 * X ^ 15 + C 300 * X ^ 14 + C 1480 * X ^ 13 +
      C 992 * X ^ 12 - C 6888 * X ^ 11 - C 20650 * X ^ 10 - C 22872 * X ^ 9 +
      C 6016 * X ^ 8 + C 68776 * X ^ 7 + C 145612 * X ^ 6 + C 196952 * X ^ 5 +
      C 190688 * X ^ 4 + C 138888 * X ^ 3 + C 76465 * X ^ 2 + C 25144 * X + C 4064 := rfl

private lemma discr_quartic4 (a b c d e : ℝ) (ha : a ≠ 0) :
    (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e : ℝ[X]).discr =
      256 * a ^ 3 * e ^ 3 - 192 * a ^ 2 * b * d * e ^ 2 - 128 * a ^ 2 * c ^ 2 * e ^ 2 +
        144 * a ^ 2 * c * d ^ 2 * e - 27 * a ^ 2 * d ^ 4 + 144 * a * b ^ 2 * c * e ^ 2 -
        6 * a * b ^ 2 * d ^ 2 * e - 80 * a * b * c ^ 2 * d * e + 18 * a * b * c * d ^ 3 +
        16 * a * c ^ 4 * e - 4 * a * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 +
        18 * b ^ 3 * c * d * e - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e +
        b ^ 2 * c ^ 2 * d ^ 2 := by
  let f : ℝ[X] := C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e
  let m : ℝ[X] := X ^ 4 + C (b / a) * X ^ 3 + C (c / a) * X ^ 2 + C (d / a) * X + C (e / a)
  have hm_mon : m.Monic := by
    dsimp only [m]
    have hdeg : (C (b / a) * X ^ 3 + C (c / a) * X ^ 2 + C (d / a) * X +
        C (e / a) : ℝ[X]).degree < 4 := by compute_degree!
    simpa only [add_assoc] using monic_X_pow_add hdeg
  have hm_deg : m.natDegree = 4 := by dsimp only [m]; compute_degree!
  have hf_eq : f = C a * m := by
    dsimp only [f, m]; simp only [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha]
  change f.discr = _
  rw [hf_eq, TauCeti.discr_C_mul a ha, hm_deg, hm_mon.discr_of_natDegree_eq_four hm_deg]
  have hc : m.coeff 0 = e / a ∧ m.coeff 1 = d / a ∧ m.coeff 2 = c / a ∧ m.coeff 3 = b / a := by
    dsimp only [m]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rcases hc with ⟨hc0, hc1, hc2, hc3⟩; rw [hc0, hc1, hc2, hc3]; field_simp [ha]

end DiscriminantAndAux
section IntPolyEngine

private def zP (xs : List ℤ) : ℤ := xs.foldl (fun a b => a * 1000000000000000000 + b) 0
private def intPolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: intPolyAdd p q
private def intPolySub : List ℤ → List ℤ → List ℤ
  | p, [] => p | [], q => q.map (- ·) | a :: p, b :: q => (a - b) :: intPolySub p q
private def intPolyScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)
private def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p, q => intPolyAdd (q.map (a * ·)) (0 :: intPolyMul p q)
private def intPolyPow : List ℤ → ℕ → List ℤ
  | _, 0 => [1] | p, n + 1 => intPolyMul p (intPolyPow p n)
private def intPolyTrim : List ℤ → List ℤ
  | [] => [] | a :: l => match intPolyTrim l with | [] => if a == 0 then [] else [a] | t => a :: t
private def intPolyDeriv : List ℤ → List ℤ
  | [] => [] | _ :: t => intPolyAdd t (0 :: intPolyDeriv t)
private def intPolyShift (p : List ℤ) (c : ℤ) : List ℤ :=
  p.foldr (fun a acc => intPolyAdd [a] (intPolyMul [c, 1] acc)) []
private def homogEval : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0 | c :: t, n, d => c * d ^ t.length + n * homogEval t n d
private def homogAbsEval : List ℤ → ℤ → ℤ
  | [], _ => 0 | c :: t, d => (c.natAbs : ℤ) * d ^ t.length + homogAbsEval t d
private def intSign (x : ℤ) : SignType := if x == 0 then 0 else if 0 < x then 1 else -1
private def checkChain : List (List ℤ) → List (ℤ × ℤ × List ℤ) → Bool
  | [p, q], [] => p.getLastD 0 != 0 && q.length == 1 && q.headD 0 != 0
  | p :: q :: r :: cs, (α, β, U) :: ss => p.getLastD 0 != 0 && decide (0 < α) && decide (0 < β) &&
      (intPolyTrim (intPolyScale α p) ==
        intPolyTrim (intPolySub (intPolyMul U q) (intPolyScale β r))) &&
      checkChain (q :: r :: cs) ss
  | _, _ => false

private noncomputable def intPolyReal (l : List ℤ) : ℝ[X] :=
  l.foldr (fun a p => C (a : ℝ) + X * p) 0

private lemma intPolyReal_nil : intPolyReal [] = 0 := rfl
private lemma intPolyReal_cons (a : ℤ) (l : List ℤ) :
    intPolyReal (a :: l) = C (a : ℝ) + X * intPolyReal l := rfl

private lemma intPolyReal_add (p q : List ℤ) :
    intPolyReal (intPolyAdd p q) = intPolyReal p + intPolyReal q := by
  induction p generalizing q with
  | nil => simp [intPolyAdd, intPolyReal_nil]
  | cons a p ih => cases q with
    | nil => simp [intPolyAdd, intPolyReal_nil]
    | cons b q => simp only [intPolyAdd, intPolyReal_cons, Int.cast_add, map_add, ih]; ring
private lemma intPolyReal_scale (c : ℤ) (p : List ℤ) :
    intPolyReal (intPolyScale c p) = C (c : ℝ) * intPolyReal p := by
  induction p with
  | nil => simp [intPolyScale, intPolyReal_nil]
  | cons a p ih =>
    simp only [intPolyScale, List.map_cons, intPolyReal_cons, Int.cast_mul, map_mul]
    rw [show intPolyReal (List.map (c * ·) p) = intPolyReal (intPolyScale c p) from rfl, ih]; ring
private lemma intPolyReal_neg (p : List ℤ) : intPolyReal (p.map (- ·)) = -intPolyReal p := by
  induction p with
  | nil => simp [intPolyReal_nil]
  | cons a p ih => simp only [List.map_cons, intPolyReal_cons, Int.cast_neg, map_neg, ih]; ring
private lemma intPolyReal_sub (p q : List ℤ) :
    intPolyReal (intPolySub p q) = intPolyReal p - intPolyReal q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => simp [intPolySub, intPolyReal_nil]
    | cons b q =>
      change intPolyReal ((b :: q).map (- ·)) = _; rw [intPolyReal_neg, intPolyReal_nil, zero_sub]
  | cons a p ih => cases q with
    | nil => simp [intPolySub, intPolyReal_nil]
    | cons b q => simp only [intPolySub, intPolyReal_cons, Int.cast_sub, map_sub, ih]; ring
private lemma intPolyReal_mul (p q : List ℤ) :
    intPolyReal (intPolyMul p q) = intPolyReal p * intPolyReal q := by
  induction p with
  | nil => simp [intPolyMul, intPolyReal_nil]
  | cons a p ih =>
    have hs : intPolyReal (q.map (a * ·)) = C (a : ℝ) * intPolyReal q := intPolyReal_scale a q
    simp only [intPolyMul, intPolyReal_add, hs, intPolyReal_cons, Int.cast_zero, map_zero,
      zero_add, ih]; ring
private lemma intPolyReal_pow (p : List ℤ) (n : ℕ) :
    intPolyReal (intPolyPow p n) = intPolyReal p ^ n := by
  induction n with
  | zero => simp [intPolyPow, intPolyReal_cons, intPolyReal_nil]
  | succ n ih => rw [intPolyPow, intPolyReal_mul, ih, pow_succ']
private lemma intPolyReal_trim (p : List ℤ) : intPolyReal (intPolyTrim p) = intPolyReal p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    dsimp only [intPolyTrim]; cases h : intPolyTrim l with
    | nil =>
      have hl : intPolyReal l = 0 := by rw [← ih, h, intPolyReal_nil]
      split_ifs with ha
      · rw [beq_iff_eq.mp ha]; simp [hl, intPolyReal_cons, intPolyReal_nil]
      · simp [hl, intPolyReal_cons, intPolyReal_nil]
    | cons b t =>
      rw [intPolyReal_cons, show intPolyReal (b :: t) = intPolyReal l by rw [← h, ih],
        intPolyReal_cons]
private lemma intPolyReal_deriv (l : List ℤ) :
    intPolyReal (intPolyDeriv l) = (intPolyReal l).derivative := by
  induction l with
  | nil => simp [intPolyDeriv, intPolyReal_nil]
  | cons a t ih =>
    simp only [intPolyDeriv, intPolyReal_add, intPolyReal_cons, ih]
    rw [Int.cast_zero, map_zero, zero_add, derivative_add, derivative_C, zero_add,
      derivative_mul, derivative_X, one_mul]
private lemma intPolyReal_shift (p : List ℤ) (c : ℤ) :
    intPolyReal (intPolyShift p c) = (intPolyReal p).comp (C (c : ℝ) + X) := by
  induction p with
  | nil => simp [intPolyShift, intPolyReal_nil]
  | cons a t ih =>
    have h0 : intPolyReal [c, 1] = C (c : ℝ) + X := by simp [intPolyReal_cons, intPolyReal_nil]
    have h1 : intPolyReal [a] = C (a : ℝ) := by simp [intPolyReal_cons, intPolyReal_nil]
    simp only [intPolyShift, List.foldr_cons] at ih ⊢
    rw [intPolyReal_add, intPolyReal_mul, ih, h0, h1, intPolyReal_cons]
    simp only [add_comp, mul_comp, C_comp, X_comp]
private lemma intPolyReal_ne_zero_of_getLastD_ne_zero : ∀ {l : List ℤ}, l.getLastD 0 ≠ 0 →
    intPolyReal l ≠ 0 ∧ (intPolyReal l).leadingCoeff = (l.getLastD 0 : ℝ)
  | [], h => absurd rfl h
  | [a], h => by
    rw [intPolyReal_cons, intPolyReal_nil, mul_zero, add_zero]
    exact ⟨C_ne_zero.mpr (Int.cast_ne_zero.mpr h), leadingCoeff_C _⟩
  | a :: b :: t, h => by
    have hbt : (b :: t).getLastD 0 ≠ 0 := by simpa [List.getLastD] using h
    obtain ⟨hne, hlc⟩ := intPolyReal_ne_zero_of_getLastD_ne_zero hbt
    have hdeg_lt : (C (a : ℝ)).degree < (X * intPolyReal (b :: t)).degree := by
      rw [degree_mul, degree_X, degree_eq_natDegree hne]
      refine lt_of_le_of_lt degree_C_le ?_; norm_cast; omega
    have hsum : C (a : ℝ) + X * intPolyReal (b :: t) ≠ 0 := fun h0 => by
      have hd := congrArg degree h0
      rw [degree_add_eq_right_of_degree_lt hdeg_lt, degree_zero] at hd
      exact absurd hd (ne_of_gt (lt_of_le_of_lt bot_le hdeg_lt))
    rw [intPolyReal_cons]; refine ⟨hsum, ?_⟩
    rw [leadingCoeff_add_of_degree_lt hdeg_lt, leadingCoeff_mul, leadingCoeff_X, one_mul, hlc]; rfl

private lemma homogEval_eq (l : List ℤ) (n d : ℤ) (hd : d ≠ 0) :
    (intPolyReal l).eval ((n : ℝ) / d) * (d : ℝ) ^ (l.length - 1) = (homogEval l n d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  induction l with
  | nil => simp [homogEval, intPolyReal_nil]
  | cons a t ih => cases t with
    | nil => simp [homogEval, intPolyReal_cons, intPolyReal_nil]
    | cons b u =>
      simp only [List.length_cons, Nat.add_one_sub_one] at ih ⊢
      rw [intPolyReal_cons, eval_add, eval_C, eval_mul, eval_X, homogEval]; push_cast
      have hpow : (d : ℝ) ^ (u.length + 1) = (d : ℝ) * (d : ℝ) ^ u.length := by ring
      rw [List.length_cons, hpow]; field_simp [hdR]; linear_combination (n : ℝ) * ih

private lemma abs_eval_le_homogAbsEval : ∀ (l : List ℤ) {t : ℝ} {d : ℤ},
    0 < d → |t| ≤ 1 / (d : ℝ) →
    |(intPolyReal l).eval t| * (d : ℝ) ^ (l.length - 1) ≤ (homogAbsEval l d : ℝ)
  | [], _, _, _, _ => by simp [intPolyReal_nil, homogAbsEval]
  | [a], _, _, _, _ => by
    simp only [List.length_cons, List.length_nil, Nat.sub_self, pow_zero, mul_one,
      intPolyReal_cons, intPolyReal_nil, mul_zero, add_zero, eval_C, homogAbsEval, zero_add]
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
  | a :: b :: u, t, d, hd, ht => by
    have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
    have hpow_pos : 0 ≤ (d : ℝ) ^ (u.length + 1) := by positivity
    have ih := abs_eval_le_homogAbsEval (b :: u) hd ht
    simp only [List.length_cons, Nat.add_one_sub_one] at ih ⊢
    rw [intPolyReal_cons, eval_add, eval_C, eval_mul, eval_X, homogAbsEval]
    have htri : |(a : ℝ) + t * (intPolyReal (b :: u)).eval t| ≤
        |(a : ℝ)| + (1 / (d : ℝ)) * |(intPolyReal (b :: u)).eval t| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]; gcongr
    have hmul := mul_le_mul_of_nonneg_right htri hpow_pos
    have hpow : (d : ℝ) ^ (u.length + 1) = (d : ℝ) * (d : ℝ) ^ u.length := by ring
    have hdiv : (1 / (d : ℝ)) * |(intPolyReal (b :: u)).eval t| * (d : ℝ) ^ (u.length + 1) =
        |(intPolyReal (b :: u)).eval t| * (d : ℝ) ^ u.length := by rw [hpow]; field_simp [hdR.ne']
    have ha_abs : |(a : ℝ)| = ((a.natAbs : ℤ) : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]
    rw [add_mul, hdiv, ha_abs] at hmul
    rw [Int.cast_add, Int.cast_mul, Int.cast_pow, List.length_cons]; exact hmul.trans (by gcongr)
private lemma abs_eval_sub_le_of_intPolyShift {p q : List ℤ} {c d : ℤ} (hd : 0 < d)
    (hq : intPolyShift p c = q) {a : ℝ} (ha : |a - (c : ℝ)| ≤ 1 / (d : ℝ)) :
    |(intPolyReal p).eval a - (q.headD 0 : ℝ)| * (d : ℝ) ^ q.tail.length ≤
      (homogAbsEval q.tail d : ℝ) := by
  have hshift := congrArg (eval (a - (c : ℝ))) (intPolyReal_shift p c)
  rw [hq, eval_comp, eval_add, eval_C, eval_X, add_sub_cancel] at hshift; rw [← hshift]
  cases q with
  | nil => simp [intPolyReal_nil, homogAbsEval]
  | cons a0 t =>
    simp only [List.headD_cons, List.tail_cons, intPolyReal_cons, eval_add, eval_C, eval_mul,
      eval_X, add_sub_cancel_left, abs_mul]
    have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
    have hle := abs_eval_le_homogAbsEval t hd ha
    cases t with
    | nil => simp [intPolyReal_nil, homogAbsEval]
    | cons b u =>
      have hpow : (d : ℝ) ^ (b :: u).length = (d : ℝ) * (d : ℝ) ^ ((b :: u).length - 1) := by
        simp [pow_succ']
      calc |a - (c : ℝ)| * |(intPolyReal (b :: u)).eval (a - (c : ℝ))| * (d : ℝ) ^ (b :: u).length
          ≤ (1 / (d : ℝ)) * |(intPolyReal (b :: u)).eval (a - (c : ℝ))| *
              (d : ℝ) ^ (b :: u).length := by gcongr
        _ = |(intPolyReal (b :: u)).eval (a - (c : ℝ))| * (d : ℝ) ^ ((b :: u).length - 1) := by
            rw [hpow]; field_simp [hdR.ne']
        _ ≤ (homogAbsEval (b :: u) d : ℝ) := hle

private lemma intSign_eq_sign (x : ℤ) : intSign x = SignType.sign (x : ℝ) := by
  dsimp only [intSign]; rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : ¬ x = 0 := hx.ne; have : ¬ 0 < x := not_lt.mpr hx.le
    simp [*, sign_neg (Int.cast_lt_zero.mpr hx)]
  · simp
  · have : ¬ x = 0 := hx.ne'; simp [*, sign_pos (Int.cast_pos.mpr hx)]
private lemma isSignedRemainderSeq_of_checkChain :
    ∀ (ls : List (List ℤ)) (ss : List (ℤ × ℤ × List ℤ)),
    checkChain ls ss = true → IsSignedRemainderSeq (ls.map intPolyReal)
  | [], _, h => by simp [checkChain] at h
  | [_], _, h => by simp [checkChain] at h
  | [p, q], [], h => by
    simp only [checkChain, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hp, hqlen⟩, hq0⟩
    have hpR := (intPolyReal_ne_zero_of_getLastD_ne_zero hp).1
    cases q with
    | nil => simp at hqlen
    | cons c t => cases t with
      | nil =>
        have hunit : IsUnit (intPolyReal [c]) := by
          rw [intPolyReal_cons, intPolyReal_nil, mul_zero, add_zero]
          exact isUnit_C.mpr (Int.cast_ne_zero.mpr (by simpa using hq0)).isUnit
        exact IsSignedRemainderSeq.pair hpR hunit.dvd
      | cons _ _ => simp at hqlen
  | [_, _], _ :: _, h => by simp [checkChain] at h
  | _ :: _ :: _ :: _, [], h => by simp [checkChain] at h
  | p :: q :: r :: cs, (α, β, U) :: ss, h => by
    simp only [checkChain, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hp, hα⟩, hβ⟩, hrel⟩, htail⟩
    have hpoly : C (α : ℝ) * intPolyReal p =
        intPolyReal U * intPolyReal q - C (β : ℝ) * intPolyReal r := by
      have hid := congrArg intPolyReal hrel
      rwa [intPolyReal_trim, intPolyReal_trim, intPolyReal_scale, intPolyReal_sub,
        intPolyReal_mul, intPolyReal_scale] at hid
    exact IsSignedRemainderSeq.cons (intPolyReal_ne_zero_of_getLastD_ne_zero hp).1
      (IsRemainder.of_identity (α : ℝ) (β : ℝ) (intPolyReal U)
        (Int.cast_pos.mpr hα) (Int.cast_pos.mpr hβ) hpoly)
      (isSignedRemainderSeq_of_checkChain (q :: r :: cs) ss htail)

private lemma card_roots_toFinset_Ioi_of_cert (l0 l1 : List ℤ) (rest : List (List ℤ))
    (ss : List (ℤ × ℤ × List ℤ)) (n d : ℤ) (hd : 0 < d)
    (hchain : checkChain (l0 :: l1 :: rest) ss = true)
    (hderiv : intPolyTrim (intPolyDeriv l0) = intPolyTrim l1)
    (hlz : (l0 :: l1 :: rest).all (fun l => l.getLastD 0 != 0) = true)
    (hnd : (l0 :: l1 :: rest).all (fun l => homogEval l n d != 0) = true) (v0 vTop : ℕ)
    (hv0 : List.signVariations ((l0 :: l1 :: rest).map fun l => intSign (homogEval l n d)) = v0)
    (hvTop : List.signVariations ((l0 :: l1 :: rest).map fun l => intSign (l.getLastD 0)) = vTop) :
    ((intPolyReal l0).roots.toFinset.filter (((n : ℝ) / d) < ·)).card = v0 - vTop := by
  let ls := l0 :: l1 :: rest; have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hseq := isSignedRemainderSeq_of_checkChain ls ss hchain
  have hder : (intPolyReal l0).derivative = intPolyReal l1 := by
    have := congrArg intPolyReal hderiv
    rwa [intPolyReal_trim, intPolyReal_trim, intPolyReal_deriv] at this
  have hseed : IsTarskiSeed (intPolyReal l0) 1 (((l1 :: rest).map intPolyReal).head?.getD 0) := by
    simpa [hder] using IsTarskiSeed.mul_derivative (intPolyReal l0) 1
  have hsum := sum_sign_Ioi (p := intPolyReal l0) (f := 1)
    (cs := (l1 :: rest).map intPolyReal) hseq hseed ((n : ℝ) / d)
  simp only [eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have heval : ∀ p ∈ ls.map intPolyReal, p.eval ((n : ℝ) / d) ≠ 0 := by
    rintro p hp; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have hne_l : homogEval l n d ≠ 0 := by simpa [bne_iff_ne] using List.all_eq_true.mp hnd l hl
    intro h0; have h := homogEval_eq l n d hd.ne'; rw [h0, zero_mul, ← Int.cast_zero] at h
    exact hne_l (Int.cast_injective h.symm)
  have hvr : signVariationsRight (ls.map intPolyReal) ((n : ℝ) / d) = v0 := by
    rw [signVariationsRight_eq_signVariationsAt heval, signVariationsAt_def,
      ← List.signVariations_map_sign, ← hv0]
    congr 1; simp only [List.map_map, Function.comp_def]; refine List.map_congr_left fun l _ => ?_
    have hs := congrArg SignType.sign (homogEval_eq l n d hd.ne')
    rw [sign_mul, sign_pos (pow_pos hdR (l.length - 1)), mul_one] at hs; rw [hs, intSign_eq_sign]
  have hvt : signVariationsAtTop (ls.map intPolyReal) = vTop := by
    rw [signVariationsAtTop_def, ← List.signVariations_map_sign, ← hvTop]
    congr 1; simp only [List.map_map, Function.comp_def]; refine List.map_congr_left fun l hl => ?_
    have hne_l : l.getLastD 0 ≠ 0 := by simpa [bne_iff_ne] using List.all_eq_true.mp hlz l hl
    rw [(intPolyReal_ne_zero_of_getLastD_ne_zero hne_l).2, intSign_eq_sign]
  change (_ : ℤ) - _ = _ at hsum
  have hmap : intPolyReal l0 :: List.map intPolyReal (l1 :: rest) = List.map intPolyReal ls := rfl
  rw [hmap, hvr, hvt] at hsum; omega

end IntPolyEngine
section DiscriminantFactorization

private def listPolyA : List ℤ := intPolyScale (-4) (intPolyPow [1, 1] 4)
private def listPolyB : List ℤ := intPolyScale 2 (intPolyMul [-1, 1] (intPolyPow [1, 1] 6))
private def listPolyC : List ℤ :=
  intPolyScale (-1) (intPolyMul (intPolyPow [1, 1] 2) [1, 8, 6, 6, 5, 2])
private def listPolyD : List ℤ := intPolyMul [0, 1] (intPolyMul [-1, 4, 3] (intPolyPow [1, 1] 3))
private def listPolyE : List ℤ :=
  intPolyScale (-1) (intPolyAdd (intPolyPow [1, 1] 5) [0, 0, 1, 0, 1])

private def discr4List (A B C D E : List ℤ) : List ℤ :=
  let m3 := fun x y z => intPolyMul x (intPolyMul y z)
  let m6 := fun a b c d e f => intPolyMul (m3 a b c) (m3 d e f)
  [(256, m6 A A A E E E), (-192, m6 A A B D E E), (-128, m6 A A C C E E),
    (144, m6 A A C D D E), (-27, m6 A A D D D D), (144, m6 A B B C E E),
    (-6, m6 A B B D D E), (-80, m6 A B C C D E), (18, m6 A B C D D D),
    (16, m6 A C C C C E), (-4, m6 A C C C D D), (-27, m6 B B B B E E),
    (18, m6 B B B C D E), (-4, m6 B B B D D D), (-4, m6 B B C C C E),
    (1, m6 B B C C D D)].foldl (fun acc t => intPolyAdd acc (intPolyScale t.1 t.2)) []
private def q0List : List ℤ := [4064, 25144, 76465, 138888, 190688, 196952, 145612, 68776, 6016,
  -22872, -20650, -6888, 992, 1480, 300, -72, -32, 0, 1]
private def rList : List ℤ := [1, 4, 6, 4, 1, 2]
private def targetDiscrList : List ℤ :=
  intPolyScale 4 (intPolyMul (intPolyPow [1, 1] 12) (intPolyMul (intPolyPow rList 2) q0List))

private lemma discr4List_eq_targetDiscrList :
    intPolyTrim (discr4List listPolyA listPolyB listPolyC listPolyD listPolyE) =
      intPolyTrim targetDiscrList := by decide
private lemma eval_listPoly_all (a : ℝ) :
    (intPolyReal listPolyA).eval a = -4 * (a + 1) ^ 4 ∧
    (intPolyReal listPolyB).eval a = 2 * (a - 1) * (a + 1) ^ 6 ∧
    (intPolyReal listPolyC).eval a =
      -(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1) ∧
    (intPolyReal listPolyD).eval a = a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3 ∧
    (intPolyReal listPolyE).eval a = -((a + 1) ^ 5 + a ^ 4 + a ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [listPolyA, listPolyB, listPolyC, listPolyD, listPolyE, intPolyReal_scale,
        intPolyReal_add, intPolyReal_mul, intPolyReal_pow, intPolyReal_cons, intPolyReal_nil]
      simp; ring
private lemma eval_rList (a : ℝ) : (intPolyReal rList).eval a = discFactorR.eval a := by
  simp only [rList, discFactorR, intPolyReal_cons, intPolyReal_nil, eval_add, eval_mul,
    eval_C, eval_X, eval_pow, eval_zero]; ring
private lemma intPolyReal_q0List : intPolyReal q0List = discPolyQ := by
  simp only [q0List, discPolyQ_def, intPolyReal_cons, intPolyReal_nil]
  push_cast; simp only [map_neg, map_ofNat, map_zero, map_one]; ring
private lemma eval_discr4List (A B C0 D E : List ℤ) (a : ℝ) :
    (intPolyReal (discr4List A B C0 D E)).eval a =
      let av := (intPolyReal A).eval a; let bv := (intPolyReal B).eval a
      let cv := (intPolyReal C0).eval a; let dv := (intPolyReal D).eval a
      let ev := (intPolyReal E).eval a
      256 * av ^ 3 * ev ^ 3 - 192 * av ^ 2 * bv * dv * ev ^ 2 -
        128 * av ^ 2 * cv ^ 2 * ev ^ 2 + 144 * av ^ 2 * cv * dv ^ 2 * ev -
        27 * av ^ 2 * dv ^ 4 + 144 * av * bv ^ 2 * cv * ev ^ 2 -
        6 * av * bv ^ 2 * dv ^ 2 * ev - 80 * av * bv * cv ^ 2 * dv * ev +
        18 * av * bv * cv * dv ^ 3 + 16 * av * cv ^ 4 * ev - 4 * av * cv ^ 3 * dv ^ 2 -
        27 * bv ^ 4 * ev ^ 2 + 18 * bv ^ 3 * cv * dv * ev - 4 * bv ^ 3 * dv ^ 3 -
        4 * bv ^ 2 * cv ^ 3 * ev + bv ^ 2 * cv ^ 2 * dv ^ 2 := by
  dsimp only [discr4List]
  simp only [List.foldl_cons, List.foldl_nil, intPolyReal_nil, intPolyReal_add,
    intPolyReal_scale, intPolyReal_mul, eval_add, eval_mul, eval_C, eval_zero]; ring

/-- Exact factorization of the discriminant of `quarticP a` for `a ≠ -1`:
`discr (quarticP a) = 4 (a + 1)¹² R(a)² Q(a)`. -/
theorem discr_quarticP {a : ℝ} (ha : a ≠ -1) :
    (quarticP a).discr = 4 * (a + 1) ^ 12 * (discFactorR.eval a) ^ 2 * discPolyQ.eval a := by
  have ha1 : a + 1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  have hlc : -4 * (a + 1) ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ha1)
  rw [quarticP_def, discr_quartic4 _ _ _ _ _ hlc]
  have hid := congrArg (fun p => (intPolyReal p).eval a) discr4List_eq_targetDiscrList
  rcases eval_listPoly_all a with ⟨hA, hB, hC, hD, hE⟩
  rw [intPolyReal_trim, intPolyReal_trim, eval_discr4List, hA, hB, hC, hD, hE] at hid
  dsimp only [targetDiscrList] at hid
  rw [intPolyReal_scale, intPolyReal_mul, intPolyReal_pow, intPolyReal_mul, intPolyReal_pow,
    intPolyReal_q0List, eval_mul, eval_C, eval_mul, eval_pow, eval_mul, eval_pow, eval_rList] at hid
  simp only [intPolyReal_cons, intPolyReal_nil, eval_add, eval_C, eval_mul, eval_X,
    mul_zero, add_zero, Int.cast_one, Int.cast_ofNat] at hid
  linear_combination hid

end DiscriminantFactorization
section SturmCriticalPoints

private def qPoly0 : List ℤ := [4064, 25144, 76465, 138888, 190688, 196952, 145612, 68776, 6016,
  -22872, -20650, -6888, 992, 1480, 300, -72, -32, 0, 1]
private def qPoly1 : List ℤ := [25144, 152930, 416664, 762752, 984760, 873672, 481432, 48128,
  -205848, -206500, -75768, 11904, 19240, 4200, -1080, -512, 0, 18]
private def qPolysTail : List (List ℤ) := [[-9144, -53431, -152930, -260415, -333704, -320047,
  -218418, -94567, -7520, 25731, 20650, 6027, -744, -925, -150, 27, 8], [1417384, 7431605, 19981710,
  27861821, 30827872, 25787229, 14626366, 5713589, 1605672, -186073, -740742, -358689, -944, 36807,
  4410, -977], [-34143345, -181554760, -496597900, -705527516, -781273267, -662096900, -388417434,
  -163345016, -59237623, -11127536, 11899624, 9615060, 1550299, -598596, -180738], [153918756,
  365951495, 253873700, -3993920978, -9076870840, -11417338607, -10119215544, -5151729452, 98579828,
  1919797369, 1010698516, 92781630, -72227168, -17705553], [11379276319401, 62275914268876,
  172168013543770, 255449678728508, 280394004021319, 227629299283928, 121311418935708,
  34687780883480, 2030252724679, -1003631823652, -75917601334, -8525619924, -12917042167],
  [1179347684238475, 6810743171996705, 19782551331206591, 31873522408558549, 37110536903985954,
  32436334309112934, 19752942529736026, 7407295150100766, 1263270817334739, -85176842371655,
  -60812988249177, -5251466954995], [-3558348281462199225, -20025508047555766740,
  -56757574266862172713, -87843049744028898552, -99071906075229531702, -83270857619342459392,
  -47279830725445508598, -15294202776736399208, -1466281999288958897, 528813233245964660,
  123953117140469311], [-5343722495825240602547, -31668610678161510516652, -93794654080293258281927,
  -156638082248948640901155, -187320199804052637529983, -169651936346610243250045,
  -109654939637346360273249, -46314000377410084413005, -11209070485641607533670,
  -1153505780131879708343], [37079283768265699773568095, 177466749235566967928070391,
  451937636980357211065323843, 534179378665408217056380589, 534978824546162700740137983,
  348396719019112785275630977, 110656126825367919153692237, -4489216094642757224147461,
  -10638799274907242680768542], [3633434095013952231198174024027, 18250394444240818792151762518405,
  48360776788858912549271313806445, 63288674494195892430156350596159,
  66725672079932724957981933603093, 49234082459603558229126750133363,
  22027707911556840986553694345523, 4575367144618406817479336505545],
  [1418325985096671181264622151373457, 22400853186767715080527154731035450,
  -20479045976895653869335779467654655, -10761605420401349575167288690150056,
  -29564216054774608424652552187341697, -32314691819321512055866270255026562,
  -7288672975412278422824381483232177], [-2520300247559958332857597756249712543,
  -15541281923974919883822536673303774402, -36496610403811252233200074018287512986,
  -30364115165177958943030319652861577900, -33562681612707099028258047166126974407,
  -14560006675529362120854797791148038574], [-16375575490901329963906212555130239011391,
  -160503081558300076391926001663122579966628, -104499691262808944313169991337990000027170,
  -159063830328833243553642295926249505875368, -85381398423124920123676570281869286693799],
  [11052182163616641768494000356683007379077073, 5562051794608943765221329283965111973271032,
  10720306118966490920547200736683591883291397, 4733582105111197925759782461056786364745408],
  [296502811273043595012526206115653583713615331, 4477262657294954560369225067100277537556264,
  251610198383130873460882805209195621094224959], [1046516374202709015530776658877802443249299563,
  145058518646968839019669662756561580961709749], [-1]]
private def qSteps : List (ℤ × ℤ × List ℤ) := [(324, 144, [0, 18]), (4096, 128, [-31104, 9216]),
  (911125611841, 2199234816, [-58855303611, -7460598664]), (1067082232492272926736,
  187085152459276056, [-45140896328447897568, 5768235463184004744]), (98273852790823732821408284481,
  284456220231030215174361, [-769835545805930000431154364, 1003177907276203111118624226]),
  (27838915273411974830067410477894691580321, 1255325606281832218871214766279900824,
  [130478444873475751231337304363708889676, 38159153114414789475884237839936734039]),
  (zP [760540854084223, 195236263362398736, 577867570272500625],
  9202745763916130097130994805943761880292894450, [-zP [20428386272283, 741207075065337564,
  22554569043704475], 1870703627409849844602770927813006965494606104125]), (zP [236064026787133,
  622395356705795419, 519132752262871615, 615843880514307841], zP [3389738, 270026145111835020,
  283928275688385949, 714164183198544200], [-zP [73148472854, 927871623478911573,
  584505112825661562, 804533467817338187], -zP [10001220336, 644073155474960822, 704944055915149122,
  455327856403968845]]), (zP [1770431386859, 625348278756578598, 834703548276875978,
  437267946305242250, 331305775484311201], zP [20443, 462581774466302382, 97359434777194172,
  23035689120653364, 369223832550158929], [zP [1037064057, 299502662397619678, 118472545039013927,
  772949115112593300, 828307003505850510], -zP [190246544, 806637225184901709, 469059942563247310,
  610996717331121549, 373900682768690777]]), (zP [12810629177, 66144598936292984,
  951171726211343038, 760109077206187734, 539987758908105733, 118007474983623696], zP [150,
  599933534173896606, 696793245065651580, 401240874543718462, 488036054917498868,
  224729506438960836], [zP [12911211, 793698863560353251, 259966464736316142, 399950544962936544,
  424058213766186861, 167133740726985988], zP [1388985, 206039686449570221, 891842593191703710,
  421327937102029581, 21969832727085505, 473242830210602184]]), (zP [438231707383427,
  840711396969233192, 664766380317853654, 978953201562382050, 81574878770417531, 867776605120310974,
  967301758796350625], zP [9477, 572598020363300849, 957381696149478293, 847737434503133091,
  605128966210026251, 89049619203639763, 374567559943408400], [zP [4475864897, 103813822945549138,
  249127146258850386, 782527002338447549, 360077785309376348, 658259507723914611,
  245742562801242525], -zP [1018991268, 544639422924568619, 637933104213991362, 79215000014473271,
  650761080414836002, 632008405230974222, 810555404310464750]]), (zP [2822239460,
  201828309837972695, 667946875385308243, 679598056053236023, 326761620804255636,
  821459377429760253, 69326232320226619, 179969173689730241], zP [4448, 451087359070363974,
  258600234612230542, 782440659525425616, 814444161312561009, 989380448799529993,
  996039063742688487, 978998077430984900], [-zP [674747, 66467309470448547, 17575895507350629,
  614942441128966613, 379503604685861630, 80665539627921129, 961497560784469164,
  594354075339874449], -zP [1771623, 139632304738773513, 142720851104678414, 318441897555561270,
  430424115437489617, 528624392112325652, 864668614369291556, 689577937714096985]]), (zP [44941,
  368860488442521098, 527370345151289353, 733092486141334762, 370886710355183223,
  336352085088425579, 57296835609686833, 568929901147961537, 982353151348482576],
  zP [11262118121985586, 680738919088199829, 691223735807283777, 243708308259363033,
  969504967455453440, 206178520212153672, 700057707278467850, 421323319243377604], [zP [47,
  884038558587138235, 428904294485779016, 723547696081552973, 505142359951445297, 61134036398133698,
  697217318276661665, 775578112418540979, 904584724395466324], zP [22, 497444403099335673,
  464248918218355137, 994065298216606592, 854217612235863060, 895385301916217695,
  230570776497983414, 11767117167037045, 148467798164798648]]), (zP [53, 143855007999202819,
  644724146863556867, 948002084529122516, 860713812773250262, 929501612398929022,
  761162039073498703, 261010575188619000, 57636870668493247, 789154143515864801], zP [6181724795663,
  822681785452789713, 200750133988142515, 390683249496946097, 873466245033643092,
  713907907308500078, 80685388302353852, 317543819155454826, 972908040056383504],
  [zP [4006999475675640, 93361416854917583, 543134285018803302, 692188083289951241,
  685516589777335263, 7862405728795253, 897919012544440751, 46575757311604070, 200504547427913361],
  zP [9062569809939558, 360244018743951643, 176207294428578493, 553547980128658644,
  660290274404598342, 597224409044983160, 559142861731552935, 459124478655895930,
  526753821966205026]]), (zP [502064665, 886960890278010548, 949228053505076954, 763037807597287032,
  303324199589636456, 604154996727043793, 457908870251899921, 278547894705691022,
  108473757331434591, 868292285172023296], zP [163345, 192180658360002341, 2988724803653147,
  393446962402262456, 708079709812959012, 574141214296800549, 660205149419345430,
  796307249447752328, 684988516104219125, 301450652627800064], [zP [3638259, 870917330018559897,
  111146412608946129, 162793654152138814, 71041072418386614, 399130542953416959, 985726112253570015,
  248618102405860595, 847143746126274320, 333515340029669376], -zP [9055928, 960433802788633294,
  244716052705398319, 54630130418512088, 868176546136168454, 670798723597981687, 417825146257814996,
  605888857270918176, 730534742824543323, 664616012612108288]]), (zP [4007863857554240,
  64583972322198615, 519125163642449570, 137531800831673223, 908136749468534945, 766247648057804925,
  852018882364632135, 315279973841313150, 132095095409713385, 39701163427925761], zP [5674091051174,
  128985791498246357, 772908595553367708, 467405273306376872, 232456377486975421,
  905688551115054073, 817708946273345965, 578351106390780644, 248673622940050200,
  558773819158183936], [zP [169420554290044, 660693911700638825, 676805516636148702,
  367846663016157066, 531163869066084425, 881693932614185866, 643984266334338791,
  610902624278243868, 198833184442836353, 941515864142370491], zP [75400571033104,
  148445182799799492, 366168982059601796, 191678787452442020, 700319939788879142,
  247297478837696387, 941560438815726374, 886237539608198164, 455551078948714177,
  599867334340135232]]), (zP [442764662748803, 481917011768936669, 323920070761273547,
  690689787486883888, 656397981812098428, 700868506095755595, 899304654500626065,
  880519417688723823, 86626722497129896, 785165182092286001], zP [5915360, 559444572792387634,
  769187944811907105, 577073726880240824, 224511849239389714, 196816777236768863, 61188675735576111,
  460846603112105683, 96349739327664590, 451326338317294263, 545783909723058475, 588253343552317889,
  387894076851856234], [-zP [5526984321304868, 534455881698268048, 438371227057039437,
  879079447149635157, 753601202492082935, 815737596401465568, 453831399012316457,
  809459080075483483, 887289234480209654, 512650483319958181], zP [767994225160897,
  811589624785276518, 996935789509308413, 92117945243328674, 676736415142681558, 860054783837688694,
  220397714876972957, 844746543898813934, 359320892641942548, 996864340542538291]])]
private def qPolys : List (List ℤ) := qPoly0 :: qPoly1 :: qPolysTail
private lemma intPolyReal_qPoly0 : intPolyReal qPoly0 = discPolyQ := intPolyReal_q0List
private lemma qPolys_check : checkChain qPolys qSteps = true := by decide
private lemma qPolys_deriv : intPolyTrim (intPolyDeriv qPoly0) = intPolyTrim qPoly1 := by decide
private lemma qPolys_lz : qPolys.all (fun l => l.getLastD 0 != 0) = true := by decide
private lemma qPolys_top :
    List.signVariations (qPolys.map fun l => intSign (l.getLastD 0)) = 7 := by decide
private lemma qPolys_roots_gt (n d : ℤ) (hd : 0 < d)
    (hnz : qPolys.all (fun l => homogEval l n d != 0) = true) (v : ℕ)
    (hv : List.signVariations (qPolys.map fun l => intSign (homogEval l n d)) = v) :
    (discPolyQ.roots.toFinset.filter (((n : ℝ) / d) < ·)).card = v - 7 := by
  have h := card_roots_toFinset_Ioi_of_cert qPoly0 qPoly1 qPolysTail qSteps n d hd
    qPolys_check qPolys_deriv qPolys_lz hnz v 7 hv qPolys_top
  simpa [intPolyReal_qPoly0] using h

private lemma discPolyQ_card_roots_Ioi_zero :
    (discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·)).card = 2 := by
  simpa using qPolys_roots_gt 0 1 (by norm_num) (by decide) 9 (by decide)
private lemma discPolyQ_card_roots_Ioi_2010 :
    (discPolyQ.roots.toFinset.filter ((2010 / 1000 : ℝ) < ·)).card = 2 := by
  have h := qPolys_roots_gt 201 100 (by norm_num) (by decide) 9 (by decide)
  simpa only [Int.cast_ofNat, show (201 : ℝ) / 100 = 2010 / 1000 by norm_num] using h
private lemma discPolyQ_card_roots_Ioi_2011 :
    (discPolyQ.roots.toFinset.filter ((2011 / 1000 : ℝ) < ·)).card = 1 := by
  simpa only [Int.cast_ofNat] using
    qPolys_roots_gt 2011 1000 (by norm_num) (by decide) 8 (by decide)
private lemma discPolyQ_card_roots_Ioi_4921 :
    (discPolyQ.roots.toFinset.filter ((4921 / 1000 : ℝ) < ·)).card = 1 := by
  simpa only [Int.cast_ofNat] using
    qPolys_roots_gt 4921 1000 (by norm_num) (by decide) 8 (by decide)
private lemma discPolyQ_card_roots_Ioi_4922 :
    (discPolyQ.roots.toFinset.filter ((4922 / 1000 : ℝ) < ·)).card = 0 := by
  simpa only [Int.cast_ofNat] using
    qPolys_roots_gt 4922 1000 (by norm_num) (by decide) 7 (by decide)
private lemma discPolyQ_ne_zero : discPolyQ ≠ 0 := by
  rw [← intPolyReal_qPoly0]
  exact (intPolyReal_ne_zero_of_getLastD_ne_zero (by decide : qPoly0.getLastD 0 ≠ 0)).1

/-- The set of positive roots of `discPolyQ` is nonempty. -/
theorem discPolyQ_posRoots_nonempty :
    (discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·)).Nonempty :=
  Finset.card_pos.mp (by rw [discPolyQ_card_roots_Ioi_zero]; norm_num)

/-- Smaller positive critical threshold `A^c_1 ≈ 2.010` (root of `discPolyQ`). -/
noncomputable def critA1 : ℝ :=
  (discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·)).min' discPolyQ_posRoots_nonempty

/-- Larger positive critical threshold `A^c_2 ≈ 4.921` (root of `discPolyQ`). -/
noncomputable def critA2 : ℝ :=
  (discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·)).max' discPolyQ_posRoots_nonempty

/-- Positivity of `critA1`. -/
theorem critA1_pos : 0 < critA1 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ discPolyQ_posRoots_nonempty)).2

/-- Positivity of `critA2`. -/
theorem critA2_pos : 0 < critA2 :=
  (Finset.mem_filter.mp (Finset.max'_mem _ discPolyQ_posRoots_nonempty)).2

/-- `critA1` is a root of `discPolyQ`. -/
theorem discPolyQ_eval_critA1 : discPolyQ.eval critA1 = 0 :=
  (mem_roots discPolyQ_ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1)

/-- `critA2` is a root of `discPolyQ`. -/
theorem discPolyQ_eval_critA2 : discPolyQ.eval critA2 = 0 :=
  (mem_roots discPolyQ_ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

/-- Strict ordering `critA1 < critA2`. -/
theorem critA1_lt_critA2 : critA1 < critA2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (by rw [discPolyQ_card_roots_Ioi_zero]; norm_num)
  have h1x : critA1 ≤ x := Finset.min'_le _ x hx; have h1y : critA1 ≤ y := Finset.min'_le _ y hy
  have hx2 : x ≤ critA2 := Finset.le_max' _ x hx; have hy2 : y ≤ critA2 := Finset.le_max' _ y hy
  rcases h1x.lt_or_eq with h | h
  · exact h.trans_le hx2
  · exact (lt_of_le_of_ne h1y (by rw [h]; exact hxy)).trans_le hy2

/-- The positive roots of `discPolyQ` are precisely `{critA1, critA2}`. -/
theorem discPolyQ_posRoots_eq :
    discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·) = {critA1, critA2} := by
  have hsub : {critA1, critA2} ⊆ discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem _ discPolyQ_posRoots_nonempty
    · exact Finset.max'_mem _ discPolyQ_posRoots_nonempty
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [discPolyQ_card_roots_Ioi_zero, Finset.card_pair critA1_lt_critA2.ne])).symm

/-- For `a > 0`, `discPolyQ.eval a = 0` iff `a = critA1` or `a = critA2`. -/
theorem discPolyQ_eval_eq_zero_iff_of_pos {a : ℝ} (ha : 0 < a) :
    discPolyQ.eval a = 0 ↔ a = critA1 ∨ a = critA2 := by
  have hmem : a ∈ discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·) ↔ discPolyQ.eval a = 0 := by
    simp [mem_roots discPolyQ_ne_zero, ha]
  rw [← hmem, discPolyQ_posRoots_eq]; simp

private lemma discPolyQ_eval_ne_at_rat (n d : ℤ) (hd : 0 < d) (h : homogEval qPoly0 n d ≠ 0) :
    discPolyQ.eval ((n : ℝ) / d) ≠ 0 := by
  intro h0; have heq := homogEval_eq qPoly0 n d hd.ne'
  rw [intPolyReal_qPoly0, h0, zero_mul, ← Int.cast_zero] at heq
  exact h (Int.cast_injective heq.symm)

/-- Isolation `critA1 ∈ (2.010, 2.011)`. -/
theorem critA1_mem_Ioo : critA1 ∈ Set.Ioo (2010 / 1000 : ℝ) (2011 / 1000) := by
  have hsub2010 : discPolyQ.roots.toFinset.filter ((2010 / 1000 : ℝ) < ·) ⊆
      discPolyQ.roots.toFinset.filter ((0 : ℝ) < ·) := fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, lt_trans (by norm_num) (Finset.mem_filter.mp hx).2⟩
  have heq2010 : discPolyQ.roots.toFinset.filter ((2010 / 1000 : ℝ) < ·) = {critA1, critA2} := by
    rw [← discPolyQ_posRoots_eq]
    exact Finset.eq_of_subset_of_card_le hsub2010
      (by rw [discPolyQ_card_roots_Ioi_zero, discPolyQ_card_roots_Ioi_2010])
  have hc1_mem : critA1 ∈ discPolyQ.roots.toFinset.filter ((2010 / 1000 : ℝ) < ·) := by
    rw [heq2010]; simp
  have hc2_gt2011 : (2011 / 1000 : ℝ) < critA2 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [discPolyQ_card_roots_Ioi_4921]; norm_num)
    have hx_mem : x ∈ ({critA1, critA2} : Finset ℝ) := by
      rw [← discPolyQ_posRoots_eq]
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (by norm_num) (Finset.mem_filter.mp hx).2⟩
    have hle : x ≤ critA2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with rfl | rfl <;> [exact critA1_lt_critA2.le; exact le_rfl]
    linarith [(Finset.mem_filter.mp hx).2]
  have hc1_le : critA1 ≤ 2011 / 1000 := by
    by_contra! hgt
    have hsub : {critA1, critA2} ⊆ discPolyQ.roots.toFinset.filter ((2011 / 1000 : ℝ) < ·) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).1, hgt⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.max'_mem _ _)).1, hc2_gt2011⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair critA1_lt_critA2.ne, discPolyQ_card_roots_Ioi_2011] at hcard; omega
  have hne : critA1 ≠ 2011 / 1000 := fun h =>
    discPolyQ_eval_ne_at_rat 2011 1000 (by norm_num) (by decide)
    (by simpa only [Int.cast_ofNat, ← h] using discPolyQ_eval_critA1)
  exact ⟨(Finset.mem_filter.mp hc1_mem).2, lt_of_le_of_ne hc1_le hne⟩

/-- Isolation `critA2 ∈ (4.921, 4.922)`. -/
theorem critA2_mem_Ioo : critA2 ∈ Set.Ioo (4921 / 1000 : ℝ) (4922 / 1000) := by
  have hc1_lt : critA1 < 2011 / 1000 := critA1_mem_Ioo.2
  have hc2_in : critA2 ∈ discPolyQ.roots.toFinset.filter ((4921 / 1000 : ℝ) < ·) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [discPolyQ_card_roots_Ioi_4921]; norm_num)
    have hx_mem : x ∈ ({critA1, critA2} : Finset ℝ) := by
      rw [← discPolyQ_posRoots_eq]
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (by norm_num) (Finset.mem_filter.mp hx).2⟩
    have hx_gt := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl <;> [exfalso; exact hx]; linarith
  have hc2_le : critA2 ≤ 4922 / 1000 := by
    by_contra! hgt
    have hmem : critA2 ∈ discPolyQ.roots.toFinset.filter ((4922 / 1000 : ℝ) < ·) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc2_in).1, hgt⟩
    rw [Finset.card_eq_zero.mp discPolyQ_card_roots_Ioi_4922] at hmem; simp at hmem
  have hne : critA2 ≠ 4922 / 1000 := fun h =>
    discPolyQ_eval_ne_at_rat 4922 1000 (by norm_num) (by decide)
    (by simpa only [Int.cast_ofNat, ← h] using discPolyQ_eval_critA2)
  exact ⟨(Finset.mem_filter.mp hc2_in).2, lt_of_le_of_ne hc2_le hne⟩

end SturmCriticalPoints
section LocalConstancyAndRegimes

/-- On any preconnected subset `s ⊆ (0, ∞)` avoiding `critA1` and `critA2`, the number of
distinct positive roots of `quarticP a` is constant. -/
theorem quarticP_posRootCount_eq_on {s : Set ℝ} (hs : IsPreconnected s) (hs_pos : s ⊆ Set.Ioi 0)
    (hno : ∀ a ∈ s, discPolyQ.eval a ≠ 0) : ∀ a ∈ s, ∀ b ∈ s,
    ((quarticP a).roots.toFinset.filter (0 < ·)).card =
      ((quarticP b).roots.toFinset.filter (0 < ·)).card := by
  intro a ha b hb; let f : ℝ → ℕ := fun x => ((quarticP x).roots.toFinset.filter (0 < ·)).card
  change f a = f b; refine hs.constant (f := f) ?_ ha hb
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro ⟨x₀, hx₀⟩
  rw [ContinuousAt, nhds_discrete ℕ, Filter.tendsto_pure]
  have hx₀_pos : 0 < x₀ := hs_pos hx₀; have hx₀_ne : x₀ ≠ -1 := by linarith
  have hne0 : quarticP x₀ ≠ 0 := quarticP_ne_zero_of_ne hx₀_ne
  have hdiscr : (quarticP x₀).discr ≠ 0 := by
    rw [discr_quarticP hx₀_ne]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 (by linarith)))
      (pow_ne_zero 2 (discFactorR_pos_of_pos hx₀_pos).ne')) (hno x₀ hx₀)
  have hsep : (quarticP x₀).Separable := (discr_ne_zero_iff hne0).mp hdiscr
  have hcard0 : ((quarticP x₀).aroots ℂ).toFinset.card = 4 := by
    rw [aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, quarticP_natDegree_eq_four hx₀_ne]
  have hdeg_ev : ∀ᶠ x in 𝓝 x₀, (quarticP x).degree = (4 : ℕ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with x hx
    rw [degree_eq_iff_natDegree_eq_of_pos (by norm_num)]
    exact quarticP_natDegree_eq_four (by linarith [Set.mem_Ioi.mp hx])
  have hcard_ev : ∀ᶠ x in 𝓝 x₀,
      ((quarticP x).aroots ℂ).toFinset.card ≤ ((quarticP x₀).aroots ℂ).toFinset.card := by
    filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with x hx; rw [hcard0, aroots_def]
    calc ((quarticP x).map (algebraMap ℝ ℂ)).roots.toFinset.card
        ≤ ((quarticP x).map (algebraMap ℝ ℂ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((quarticP x).map (algebraMap ℝ ℂ)).natDegree := card_roots' _
      _ ≤ (quarticP x).natDegree := natDegree_map_le
      _ = 4 := quarticP_natDegree_eq_four (by linarith [Set.mem_Ioi.mp hx])
  have hF : ∀ i ≤ 4, Continuous (fun a => (quarticP a).coeff i) := fun i _ => by
    simp only [quarticP_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  have h0 : (quarticP x₀).eval 0 ≠ 0 := by
    have hpos0 : 0 < (x₀ + 1) ^ 5 + x₀ ^ 4 + x₀ ^ 2 := by positivity
    rw [eval_quarticP]; norm_num; linarith
  let A := (quarticP x₀).roots.toFinset.image (fun r : ℝ => |r|)
  let ε : ℝ := if hA : A.Nonempty then A.min' hA else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hA
    · rw [Finset.lt_min'_iff]; intro y hy; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      rw [abs_pos]; rintro rfl; exact h0 ((mem_roots hne0).mp (Multiset.mem_toFinset.mp hr))
    · exact zero_lt_one
  have hε_le : ∀ r ∈ (quarticP x₀).roots, ε ≤ |r| := fun r hr => by
    have hA : A.Nonempty := ⟨|r|, Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩⟩
    dsimp only [ε]; split_ifs
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩)
  have hev := eventually_exists_bijOn_roots_toFinset_of_card_aroots_le
    (fun i hi => (hF i hi).continuousAt) hdeg_ev hcard_ev hε_pos
  refine (continuous_subtype_val.continuousAt.eventually hev).mono ?_
  rintro ⟨y, hy⟩ ⟨e, he, hed⟩; dsimp only [Set.domRestrict_apply, f]; symm
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
    have hdist := (abs_lt.mp ((hed r hr.1).1.trans_le (hε_le r hr.1))).1
    rw [abs_of_pos hr.2] at hdist
    exact ⟨Multiset.mem_toFinset.mp (he.mapsTo (Multiset.mem_toFinset.mpr hr.1)), by linarith⟩
  · intro r₁ hr₁ r₂ hr₂ h
    exact he.injOn (Finset.mem_filter.mp hr₁).1 (Finset.mem_filter.mp hr₂).1 h
  · intro z hz; simp only [Finset.mem_filter, Multiset.mem_toFinset] at hz
    obtain ⟨r, hr, rfl⟩ := he.surjOn (Multiset.mem_toFinset.mpr hz.1)
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
    have hr' := Multiset.mem_toFinset.mp hr; have hdist := (hed r hr').1.trans_le (hε_le r hr')
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · have := (abs_lt.mp hdist).2; rw [abs_of_neg hr_neg] at this; linarith [hz.2]
    · simp only [sub_zero, abs_zero] at hdist; exact absurd hdist (not_lt.mpr (abs_nonneg _))
    · exact hr_pos

/-- At `a = 1`, `quarticP 1` is strictly negative everywhere on `ℝ`, hence has `0` positive
roots. -/
theorem quarticP_posRootCount_one : ((quarticP 1).roots.toFinset.filter (0 < ·)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx
  have hx0 : (quarticP 1).eval x = 0 :=
    (mem_roots (quarticP_ne_zero_of_ne (a := 1) (by norm_num))).mp (Multiset.mem_toFinset.mp hx)
  rw [eval_quarticP] at hx0
  have hneg : -64 * x ^ 4 - 112 * x ^ 2 + 48 * x - 34 ≤ -25 := by
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (8 * x - 3), sq_nonneg x]
  linarith
private def s3Poly0 : List ℤ := [-1114, 7296, -18112, 16384, -1024]
private def s3Poly1 : List ℤ := [7296, -36224, 49152, -4096]
private def s3Steps : List (ℤ × ℤ × List ℤ) :=
  [(4, 8, [-4, 1]), (1570009, 6784, [-3603200, 320768]),
    (4958553889, 8541971516435, [145066784, -1411720016])]
private def s6Poly0 : List ℤ := [-18139, 269598, -1156057, 1176490, -9604]
private def s6Poly1 : List ℤ := [269598, -2312114, 3529470, -38416]
private def s6Steps : List (ℤ × ℤ × List ℤ) :=
  [(32, 2, [-245, 8]), (74562033374761, 1568, [-617494099306, 6769785904]),
    (zP [212781758030, 220908247467287009], zP [111085147765582804, 670804888610435389],
      [-zP [98876, 400568829634326653], zP [195174, 83181243486329107]])]

/-- At `a = 3`, `quarticP 3` has `2` distinct positive roots. -/
theorem quarticP_posRootCount_three : ((quarticP 3).roots.toFinset.filter (0 < ·)).card = 2 := by
  have heq : intPolyReal s3Poly0 = quarticP 3 := by
    ext n; rw [s3Poly0, quarticP_def]; simp only [intPolyReal_cons, intPolyReal_nil, coeff_add,
      coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | _ | _ | n <;> norm_num
  have h := card_roots_toFinset_Ioi_of_cert s3Poly0 s3Poly1
    [[-3091, 15376, -20048], [-46771, 70417], [1]] s3Steps 0 1 (by norm_num)
    (by decide) (by decide) (by decide) (by decide) 3 1 (by decide) (by decide)
  simpa [heq] using h

/-- At `a = 6`, `quarticP 6` has `4` distinct positive roots. -/
theorem quarticP_posRootCount_six : ((quarticP 6).roots.toFinset.filter (0 < ·)).card = 4 := by
  have heq : intPolyReal s6Poly0 = quarticP 6 := by
    ext n; rw [s6Poly0, quarticP_def]; simp only [intPolyReal_cons, intPolyReal_nil, coeff_add,
      coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | _ | _ | n <;> norm_num
  have h := card_roots_toFinset_Ioi_of_cert s6Poly0 s6Poly1
    [[-32735531, 279998789, -423111619], [71570252793256, -461282731120753], [-1]] s6Steps 0 1
    (by norm_num) (by decide) (by decide) (by decide) (by decide) 4 0 (by decide) (by decide)
  simpa [heq] using h

private def l1RedList : List ℤ := [37, 562, 2240, 4220, 2920, -5600, -19468, -27612, -24342,
  -12452, 604, 6564, 4384, 576, -660, -324, -23, 18, 4]
private def l0RedList : List ℤ := [46, 475, 2746, 8881, 18006, 20939, 16152, 5489, -4236,
  -7479, -4334, -197, 1038, 465, 28, -29, -6]
private def g1List : List ℤ := [-32, -159, -352, -334, -224, -52, 16, 30, 16, 3]
private def g2List : List ℤ := [-5, -52, -36, -60, -70, -28, 12, 12, 3]
private def listP22 (A B C0 : List ℤ) : List ℤ :=
  intPolySub (intPolyScale 8 (intPolyMul A C0)) (intPolyScale 3 (intPolyMul B B))
private def listP20 (A B D E : List ℤ) : List ℤ :=
  intPolySub (intPolyScale 16 (intPolyMul A E)) (intPolyMul B D)
private def listL1 (A B C0 D E : List ℤ) : List ℤ :=
  let m4 := fun a b c d => intPolyMul (intPolyMul a b) (intPolyMul c d)
  [(2, m4 B B C0 C0), (-8, m4 A C0 C0 C0), (-6, m4 B B B D), (28, m4 A B C0 D),
    (-36, m4 A A D D), (-12, m4 A B B E), (32, m4 A A C0 E)].foldl
    (fun acc t => intPolyAdd acc (intPolyScale t.1 t.2)) []
private def listL0 (A B C0 D E : List ℤ) : List ℤ :=
  let m4 := fun a b c d => intPolyMul (intPolyMul a b) (intPolyMul c d)
  [(1, m4 B B C0 D), (-4, m4 A C0 C0 D), (3, m4 A B D D), (-9, m4 B B B E),
    (32, m4 A B C0 E), (-48, m4 A A D E)].foldl
    (fun acc t => intPolyAdd acc (intPolyScale t.1 t.2)) []
private lemma listP22_eq : intPolyTrim (listP22 listPolyA listPolyB listPolyC) =
    intPolyTrim (intPolyScale (-4) (intPolyMul (intPolyPow [1, 1] 6) g2List)) := by decide
private lemma listP20_eq : intPolyTrim (listP20 listPolyA listPolyB listPolyD listPolyE) =
    intPolyTrim (intPolyScale (-2) (intPolyMul (intPolyPow [1, 1] 4) g1List)) := by decide
private lemma listL1_eq : intPolyTrim (listL1 listPolyA listPolyB listPolyC listPolyD listPolyE) =
    intPolyTrim (intPolyScale 8 (intPolyMul (intPolyPow [1, 1] 10) l1RedList)) := by decide
private lemma listL0_eq : intPolyTrim (listL0 listPolyA listPolyB listPolyC listPolyD listPolyE) =
    intPolyTrim (intPolyScale 4 (intPolyMul (intPolyPow [1, 1] 11) l0RedList)) := by decide
private lemma eval_intPoly_sign_of_shift (p : List ℤ) (c d : ℤ) (hd : 0 < d) (v : ℤ)
    (hhead : (intPolyShift p c).headD 0 = v)
    (htail : homogAbsEval (intPolyShift p c).tail d <
      v.natAbs * (d : ℤ) ^ (intPolyShift p c).tail.length)
    (a : ℝ) (ha : |a - (c : ℝ)| ≤ 1 / (d : ℝ)) :
    |(intPolyReal p).eval a - (v : ℝ)| < ((v.natAbs : ℤ) : ℝ) := by
  have hshift := abs_eval_sub_le_of_intPolyShift (p := p) hd rfl ha; rw [hhead] at hshift
  have hlt : (homogAbsEval (intPolyShift p c).tail d : ℝ) <
      ((v.natAbs : ℤ) : ℝ) * (d : ℝ) ^ (intPolyShift p c).tail.length := by exact_mod_cast htail
  have hpos : (0 : ℝ) < (d : ℝ) ^ (intPolyShift p c).tail.length := pow_pos (Int.cast_pos.mpr hd) _
  nlinarith [hshift.trans_lt hlt]
private def qstL1 (A B C0 D E : ℝ) : ℝ :=
  2 * B ^ 2 * C0 ^ 2 - 8 * A * C0 ^ 3 - 6 * B ^ 3 * D + 28 * A * B * C0 * D -
    36 * A ^ 2 * D ^ 2 - 12 * A * B ^ 2 * E + 32 * A ^ 2 * C0 * E
private def qstL0 (A B C0 D E : ℝ) : ℝ :=
  B ^ 2 * C0 * D - 4 * A * C0 ^ 2 * D + 3 * A * B * D ^ 2 - 9 * B ^ 3 * E +
    32 * A * B * C0 * E - 48 * A ^ 2 * D * E
private lemma p2_rem_id (A B C0 D E : ℝ) :
    C (-16 * A) * (C A * X ^ 4 + C B * X ^ 3 + C C0 * X ^ 2 + C D * X + C E) =
      -(C (4 * A) * X + C B) * (C (4 * A) * X ^ 3 + C (3 * B) * X ^ 2 + C (2 * C0) * X + C D) -
        C 1 * (C (8 * A * C0 - 3 * B ^ 2) * X ^ 2 + C (12 * A * D - 2 * B * C0) * X +
          C (16 * A * E - B * D)) := by
  simp only [map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat]; ring
private lemma p3_rem_id (A B C0 D E : ℝ) :
    let p22 := 8 * A * C0 - 3 * B ^ 2; let p21 := 12 * A * D - 2 * B * C0
    C (p22 ^ 2) * (C (4 * A) * X ^ 3 + C (3 * B) * X ^ 2 + C (2 * C0) * X + C D) =
      (C (4 * A * p22) * X + C (3 * B * p22 - 4 * A * p21)) *
          (C p22 * X ^ 2 + C p21 * X + C (16 * A * E - B * D)) -
        C 1 * (C ((-16 * A) * (-qstL1 A B C0 D E)) * X +
          C ((-16 * A) * (-qstL0 A B C0 D E))) := by
  dsimp only [qstL1, qstL0]
  simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]; ring
private lemma p3_div_id (A B C0 D E : ℝ) :
    let p22 := 8 * A * C0 - 3 * B ^ 2; let p21 := 12 * A * D - 2 * B * C0
    let L1 := qstL1 A B C0 D E; let L0 := qstL0 A B C0 D E
    let discr := 256 * A ^ 3 * E ^ 3 - 192 * A ^ 2 * B * D * E ^ 2 - 128 * A ^ 2 * C0 ^ 2 * E ^ 2 +
      144 * A ^ 2 * C0 * D ^ 2 * E - 27 * A ^ 2 * D ^ 4 + 144 * A * B ^ 2 * C0 * E ^ 2 -
      6 * A * B ^ 2 * D ^ 2 * E - 80 * A * B * C0 ^ 2 * D * E + 18 * A * B * C0 * D ^ 3 +
      16 * A * C0 ^ 4 * E - 4 * A * C0 ^ 3 * D ^ 2 - 27 * B ^ 4 * E ^ 2 +
      18 * B ^ 3 * C0 * D * E - 4 * B ^ 3 * D ^ 3 - 4 * B ^ 2 * C0 ^ 3 * E + B ^ 2 * C0 ^ 2 * D ^ 2
    C (L1 ^ 2) * (C p22 * X ^ 2 + C p21 * X + C (16 * A * E - B * D)) =
      -(C (p22 * L1) * X + C (p21 * L1 - p22 * L0)) * (-C L1 * X - C L0) + C (p22 ^ 2 * discr) := by
  dsimp only [qstL1, qstL0]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]; ring
private lemma quartic_endpoint_count_of_coeffs (A B C0 D E : ℝ) (s1 s0 : SignType)
    (hA_neg : A < 0) (hE_neg : E < 0) (hD_pos : 0 < D)
    (hp22_neg : 8 * A * C0 - 3 * B ^ 2 < 0) (hp20_neg : 16 * A * E - B * D < 0)
    (hL1 : SignType.sign (-qstL1 A B C0 D E) = s1)
    (hL0 : SignType.sign (-qstL0 A B C0 D E) = s0)
    (hs1_ne : s1 ≠ 0) (hs0_ne : s0 ≠ 0)
    (hdiscr0 : 256 * A ^ 3 * E ^ 3 - 192 * A ^ 2 * B * D * E ^ 2 - 128 * A ^ 2 * C0 ^ 2 * E ^ 2 +
      144 * A ^ 2 * C0 * D ^ 2 * E - 27 * A ^ 2 * D ^ 4 + 144 * A * B ^ 2 * C0 * E ^ 2 -
      6 * A * B ^ 2 * D ^ 2 * E - 80 * A * B * C0 ^ 2 * D * E + 18 * A * B * C0 * D ^ 3 +
      16 * A * C0 ^ 4 * E - 4 * A * C0 ^ 3 * D ^ 2 - 27 * B ^ 4 * E ^ 2 +
      18 * B ^ 3 * C0 * D * E - 4 * B ^ 3 * D ^ 3 - 4 * B ^ 2 * C0 ^ 3 * E +
      B ^ 2 * C0 ^ 2 * D ^ 2 = 0) :
    ((C A * X ^ 4 + C B * X ^ 3 + C C0 * X ^ 2 + C D * X + C E : ℝ[X]).roots.toFinset.filter
      (0 < ·)).card =
        List.signVariations [-1, 1, -1, s0] - List.signVariations [-1, -1, -1, s1] := by
  let p22 := 8 * A * C0 - 3 * B ^ 2; let p21 := 12 * A * D - 2 * B * C0
  let p20 := 16 * A * E - B * D
  let L1 := qstL1 A B C0 D E; let L0 := qstL0 A B C0 D E
  let P0 : ℝ[X] := C A * X ^ 4 + C B * X ^ 3 + C C0 * X ^ 2 + C D * X + C E
  let P1 : ℝ[X] := C (4 * A) * X ^ 3 + C (3 * B) * X ^ 2 + C (2 * C0) * X + C D
  let P2 : ℝ[X] := C p22 * X ^ 2 + C p21 * X + C p20
  let P3 : ℝ[X] := C ((-16 * A) * (-L1)) * X + C ((-16 * A) * (-L0))
  have h16A_pos : 0 < -16 * A := by linarith
  have hL1_ne : -L1 ≠ 0 := fun h => hs1_ne (by rw [← hL1, h, sign_zero])
  have hL0_ne : -L0 ≠ 0 := fun h => hs0_ne (by rw [← hL0, h, sign_zero])
  have hrem0 : IsRemainder P0 P1 P2 := IsRemainder.of_identity (-16 * A) 1
    (-(C (4 * A) * X + C B)) h16A_pos zero_lt_one (p2_rem_id A B C0 D E)
  have hrem1 : IsRemainder P1 P2 P3 := IsRemainder.of_identity (p22 ^ 2) 1
    (C (4 * A * p22) * X + C (3 * B * p22 - 4 * A * p21))
    (sq_pos_of_ne_zero hp22_neg.ne) zero_lt_one (p3_rem_id A B C0 D E)
  have hdvd : P3 ∣ P2 := by
    let U3 : ℝ[X] := -(C (p22 * L1) * X + C (p21 * L1 - p22 * L0))
    have hid := p3_div_id A B C0 D E
    change C (L1 ^ 2) * P2 = U3 * (-C L1 * X - C L0) + C (p22 ^ 2 * _) at hid
    rw [hdiscr0, mul_zero, map_zero, add_zero] at hid
    have hL12 : L1 ^ 2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mp hL1_ne)
    have hP3_eq : P3 = C (-16 * A) * (-C L1 * X - C L0) := by
      dsimp only [P3]; simp only [map_mul, map_neg]; ring
    have hcancel : C ((-16 * A)⁻¹ * (L1 ^ 2)⁻¹) * C (-16 * A) = C (L1 ^ 2)⁻¹ := by
      rw [← C_mul]; congr 1; field_simp [h16A_pos.ne', hA_neg.ne]
    refine ⟨C ((-16 * A)⁻¹ * (L1 ^ 2)⁻¹) * U3, ?_⟩
    calc P2 = C (L1 ^ 2)⁻¹ * (C (L1 ^ 2) * P2) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hL12, map_one, one_mul]
      _ = (C ((-16 * A)⁻¹ * (L1 ^ 2)⁻¹) * C (-16 * A)) * (U3 * (-C L1 * X - C L0)) := by
          rw [hid, hcancel]
      _ = P3 * (C ((-16 * A)⁻¹ * (L1 ^ 2)⁻¹) * U3) := by rw [hP3_eq]; ring
  have hdeg0 : P0.natDegree = 4 := by dsimp only [P0]; compute_degree!; exact hA_neg.ne
  have hdeg1 : P1.natDegree = 3 := by dsimp only [P1]; compute_degree!; exact hA_neg.ne
  have hdeg2 : P2.natDegree = 2 := by dsimp only [P2]; compute_degree!; exact hp22_neg.ne
  have hdeg3 : P3.natDegree = 1 := by
    dsimp only [P3]; compute_degree!; simp [hA_neg.ne, neg_ne_zero.mp hL1_ne]
  have hseq : IsSignedRemainderSeq [P0, P1, P2, P3] :=
    IsSignedRemainderSeq.cons (fun h => by simp [h] at hdeg0) hrem0
      (IsSignedRemainderSeq.cons (fun h => by simp [h] at hdeg1) hrem1
        (IsSignedRemainderSeq.pair (fun h => by simp [h] at hdeg2) hdvd))
  have hder : P0.derivative = P1 := by
    dsimp only [P0, P1]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      derivative_X, mul_one]; push_cast; simp only [C_mul, C_ofNat]; ring
  have hseed : IsTarskiSeed P0 1 ([P1, P2, P3].head?.getD 0) := by
    simpa [hder] using IsTarskiSeed.mul_derivative P0 1
  have hsum := sum_sign_Ioi hseq hseed 0
  simp only [eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hp20_neg' : p20 < 0 := hp20_neg; have hp22_neg' : p22 < 0 := hp22_neg
  have hP0_0 : P0.eval 0 = E := by dsimp only [P0]; simp
  have hP1_0 : P1.eval 0 = D := by dsimp only [P1]; simp
  have hP2_0 : P2.eval 0 = p20 := by dsimp only [P2]; simp
  have hP3_0 : P3.eval 0 = (-16 * A) * (-L0) := by dsimp only [P3]; simp
  have hs30 : SignType.sign ((-16 * A) * (-L0)) = s0 := by
    rw [sign_mul, sign_pos h16A_pos, one_mul]; exact hL0
  have hs31 : SignType.sign ((-16 * A) * (-L1)) = s1 := by
    rw [sign_mul, sign_pos h16A_pos, one_mul]; exact hL1
  have hvr : signVariationsRight [P0, P1, P2, P3] 0 = List.signVariations [-1, 1, -1, s0] := by
    have hnz : ∀ q ∈ ([P0, P1, P2, P3] : List ℝ[X]), q.eval 0 ≠ 0 := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> [exact hP0_0 ▸ hE_neg.ne; exact hP1_0 ▸ hD_pos.ne';
        exact hP2_0 ▸ hp20_neg'.ne; exact hP3_0 ▸ mul_ne_zero h16A_pos.ne' hL0_ne]
    rw [signVariationsRight_eq_signVariationsAt hnz, signVariationsAt_def,
      ← List.signVariations_map_sign]
    simp only [List.map_cons, List.map_nil, hP0_0, hP1_0, hP2_0, hP3_0,
      sign_neg hE_neg, sign_pos hD_pos, sign_neg hp20_neg', hs30]
  have hlc : P0.leadingCoeff = A ∧ P1.leadingCoeff = 4 * A ∧ P2.leadingCoeff = p22 ∧
      P3.leadingCoeff = (-16 * A) * (-L1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [leadingCoeff, hdeg0]; rw [leadingCoeff, hdeg1];
      rw [leadingCoeff, hdeg2]; rw [leadingCoeff, hdeg3]] <;>
      [dsimp only [P0]; dsimp only [P1]; dsimp only [P2]; dsimp only [P3]] <;>
      · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rcases hlc with ⟨hlc0, hlc1, hlc2, hlc3⟩
  have hvt : signVariationsAtTop [P0, P1, P2, P3] = List.signVariations [-1, -1, -1, s1] := by
    rw [signVariationsAtTop_def, ← List.signVariations_map_sign]
    simp only [List.map_cons, List.map_nil, hlc0, hlc1, hlc2, hlc3,
      sign_neg hA_neg, sign_neg (by linarith : 4 * A < 0), sign_neg hp22_neg', hs31]
  rw [hvr, hvt] at hsum
  change (_ : ℤ) - _ = ↑((C A * X ^ 4 + C B * X ^ 3 + C C0 * X ^ 2 +
    C D * X + C E : ℝ[X]).roots.toFinset.filter (0 < ·)).card at hsum
  omega
private lemma quartic_endpoint_count {a : ℝ} (s1 s0 : SignType) (ha2 : 2 ≤ a)
    (hq0 : discPolyQ.eval a = 0)
    (hs_l1 : SignType.sign (-(intPolyReal l1RedList).eval a) = s1)
    (hs_l0 : SignType.sign (-(intPolyReal l0RedList).eval a) = s0)
    (hs1_ne : s1 ≠ 0) (hs0_ne : s0 ≠ 0) :
    ((quarticP a).roots.toFinset.filter (0 < ·)).card =
      List.signVariations [-1, 1, -1, s0] - List.signVariations [-1, -1, -1, s1] := by
  let A := -4 * (a + 1) ^ 4; let B := 2 * (a - 1) * (a + 1) ^ 6
  let C0 := -(a + 1) ^ 2 * (2 * a ^ 5 + 5 * a ^ 4 + 6 * a ^ 3 + 6 * a ^ 2 + 8 * a + 1)
  let D := a * (3 * a ^ 2 + 4 * a - 1) * (a + 1) ^ 3; let E := -((a + 1) ^ 5 + a ^ 4 + a ^ 2)
  have ha1_pos : 0 < a + 1 := by linarith
  have hA_neg : A < 0 := by
    have h4 : 0 < 4 * (a + 1) ^ 4 := by positivity
    dsimp only [A]; linarith
  have hE_neg : E < 0 := by
    have hE : 0 < (a + 1) ^ 5 + a ^ 4 + a ^ 2 := by positivity
    dsimp only [E]; linarith
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (by linarith) (by nlinarith : 0 < 3 * a ^ 2 + 4 * a - 1)) (by positivity)
  rcases eval_listPoly_all a with ⟨eA, eB, eC, eD, eE⟩
  have hp22_neg : 8 * A * C0 - 3 * B ^ 2 < 0 := by
    have h := congrArg (fun p => (intPolyReal p).eval a) listP22_eq
    rw [intPolyReal_trim, intPolyReal_trim] at h; dsimp only [listP22] at h
    rw [intPolyReal_sub, intPolyReal_scale, intPolyReal_mul, intPolyReal_scale, intPolyReal_mul,
      eval_sub, eval_mul, eval_C, eval_mul, eA, eC, eval_mul, eval_C, eval_mul, eB,
      intPolyReal_scale, intPolyReal_mul, intPolyReal_pow, eval_mul, eval_C, eval_mul,
      eval_pow] at h
    simp only [intPolyReal_cons, intPolyReal_nil, g2List, eval_add, eval_mul, eval_C, eval_X,
      mul_zero, add_zero, Int.cast_ofNat, Int.cast_neg] at h
    have hg2 : 8 * A * C0 - 3 * B ^ 2 = -4 * (a + 1) ^ 6 * quarticG2.eval a := by
      dsimp only [quarticG2, A, B, C0]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; linear_combination h
    rw [hg2]; exact mul_neg_of_neg_of_pos (by linarith [show 0 < (a + 1) ^ 6 by positivity])
      (quarticG2_pos_of_two_le ha2)
  have hp20_neg : 16 * A * E - B * D < 0 := by
    have h := congrArg (fun p => (intPolyReal p).eval a) listP20_eq
    rw [intPolyReal_trim, intPolyReal_trim] at h; dsimp only [listP20] at h
    rw [intPolyReal_sub, intPolyReal_scale, intPolyReal_mul, intPolyReal_mul, eval_sub,
      eval_mul, eval_C, eval_mul, eA, eE, eval_mul, eB, eD, intPolyReal_scale, intPolyReal_mul,
      intPolyReal_pow, eval_mul, eval_C, eval_mul, eval_pow] at h
    simp only [intPolyReal_cons, intPolyReal_nil, g1List, eval_add, eval_mul, eval_C, eval_X,
      mul_zero, add_zero, Int.cast_ofNat, Int.cast_neg] at h
    have hg1 : 16 * A * E - B * D = -2 * (a + 1) ^ 4 * quarticG1.eval a := by
      dsimp only [quarticG1, A, B, D, E]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; linear_combination h
    rw [hg1]; exact mul_neg_of_neg_of_pos (by linarith [show 0 < (a + 1) ^ 4 by positivity])
      (quarticG1_pos_of_two_le ha2)
  have hL1 : SignType.sign (-qstL1 A B C0 D E) = s1 := by
    have h := congrArg (fun p => (intPolyReal p).eval a) listL1_eq
    rw [intPolyReal_trim, intPolyReal_trim] at h; dsimp only [listL1] at h
    simp only [List.foldl_cons, List.foldl_nil, intPolyReal_nil, intPolyReal_add, intPolyReal_scale,
      intPolyReal_mul, eval_add, eval_mul, eval_C, eA, eB, eC, eD, eE, intPolyReal_pow,
      intPolyReal_cons, eval_pow, eval_X, eval_zero, mul_zero, add_zero,
      Int.cast_one, Int.cast_ofNat] at h
    have heq : -qstL1 A B C0 D E =
        (8 * (a + 1) ^ 10) * -(intPolyReal l1RedList).eval a := by
      dsimp only [qstL1, qstL0, A, B, C0, D, E]; linear_combination -h
    rw [heq, sign_mul, sign_pos (by positivity : 0 < 8 * (a + 1) ^ 10), one_mul, hs_l1]
  have hL0 : SignType.sign (-qstL0 A B C0 D E) = s0 := by
    have h := congrArg (fun p => (intPolyReal p).eval a) listL0_eq
    rw [intPolyReal_trim, intPolyReal_trim] at h; dsimp only [listL0] at h
    simp only [List.foldl_cons, List.foldl_nil, intPolyReal_nil, intPolyReal_add, intPolyReal_scale,
      intPolyReal_mul, eval_add, eval_mul, eval_C, eA, eB, eC, eD, eE, intPolyReal_pow,
      intPolyReal_cons, eval_pow, eval_X, eval_zero, mul_zero, add_zero,
      Int.cast_one, Int.cast_ofNat] at h
    have heq : -qstL0 A B C0 D E =
        (4 * (a + 1) ^ 11) * -(intPolyReal l0RedList).eval a := by
      dsimp only [qstL1, qstL0, A, B, C0, D, E]; linear_combination -h
    rw [heq, sign_mul, sign_pos (by positivity : 0 < 4 * (a + 1) ^ 11), one_mul, hs_l0]
  have hdiscr0 := discr_quarticP (a := a) (by linarith)
  rw [hq0, mul_zero, quarticP_def, discr_quartic4 _ _ _ _ _ hA_neg.ne] at hdiscr0
  exact quartic_endpoint_count_of_coeffs A B C0 D E s1 s0 hA_neg hE_neg hD_pos hp22_neg hp20_neg
    hL1 hL0 hs1_ne hs0_ne hdiscr0

/-- At `a = critA1`, `quarticP critA1` has exactly `1` distinct positive root. -/
theorem quarticP_posRootCount_critA1 :
    ((quarticP critA1).roots.toFinset.filter (0 < ·)).card = 1 := by
  have hI := critA1_mem_Ioo
  have hl1 : (intPolyReal l1RedList).eval critA1 < 0 := by
    have h := eval_intPoly_sign_of_shift l1RedList 2 50 (by norm_num) (-268567) (by decide)
      (by decide) critA1 (by rw [abs_le]; norm_num; constructor <;> linarith [hI.1, hI.2])
    norm_num at h; linarith [(abs_lt.mp h).2]
  have hl0 : 0 < (intPolyReal l0RedList).eval critA1 := by
    have h := eval_intPoly_sign_of_shift l0RedList 2 50 (by norm_num) 198548 (by decide)
      (by decide) critA1 (by rw [abs_le]; norm_num; constructor <;> linarith [hI.1, hI.2])
    norm_num at h; linarith [(abs_lt.mp h).1]
  have h := quartic_endpoint_count 1 (-1) (by linarith [hI.1]) discPolyQ_eval_critA1
    (sign_pos (neg_pos.mpr hl1)) (sign_neg (neg_neg_of_pos hl0)) (by decide) (by decide)
  rw [show List.signVariations ([-1, 1, -1, -1] : List SignType) = 2 by decide,
    show List.signVariations ([-1, -1, -1, 1] : List SignType) = 1 by decide] at h; exact h

/-- At `a = critA2`, `quarticP critA2` has exactly `3` distinct positive roots. -/
theorem quarticP_posRootCount_critA2 :
    ((quarticP critA2).roots.toFinset.filter (0 < ·)).card = 3 := by
  have hI := critA2_mem_Ioo
  have hl1 : 0 < (intPolyReal l1RedList).eval critA2 := by
    have h := eval_intPoly_sign_of_shift l1RedList 5 10 (by norm_num) 13629700489472
      (by decide) (by decide) critA2
      (by rw [abs_le]; norm_num; constructor <;> linarith [hI.1, hI.2])
    norm_num at h; linarith [(abs_lt.mp h).1]
  have hl0 : (intPolyReal l0RedList).eval critA2 < 0 := by
    have h := eval_intPoly_sign_of_shift l0RedList 5 10 (by norm_num) (-876040146304)
      (by decide) (by decide) critA2
      (by rw [abs_le]; norm_num; constructor <;> linarith [hI.1, hI.2])
    norm_num at h; linarith [(abs_lt.mp h).2]
  have h := quartic_endpoint_count (-1) 1 (by linarith [hI.1]) discPolyQ_eval_critA2
    (sign_neg (neg_neg_of_pos hl1)) (sign_pos (neg_pos.mpr hl0)) (by decide) (by decide)
  rw [show List.signVariations ([-1, 1, -1, 1] : List SignType) = 3 by decide,
    show List.signVariations ([-1, -1, -1, -1] : List SignType) = 0 by decide] at h; exact h

/-- Complete positive-root count of `quarticP a` for `a > 0`:
`0` on `(0, critA1)`, `1` at `critA1`, `2` on `(critA1, critA2)`, `3` at `critA2`, and
`4` on `(critA2, ∞)`. -/
theorem numPosRoots_quarticP {a : ℝ} (ha : 0 < a) :
    (a < critA1 → ((quarticP a).roots.toFinset.filter (0 < ·)).card = 0) ∧
    (a = critA1 → ((quarticP a).roots.toFinset.filter (0 < ·)).card = 1) ∧
    (a ∈ Set.Ioo critA1 critA2 → ((quarticP a).roots.toFinset.filter (0 < ·)).card = 2) ∧
    (a = critA2 → ((quarticP a).roots.toFinset.filter (0 < ·)).card = 3) ∧
    (critA2 < a → ((quarticP a).roots.toFinset.filter (0 < ·)).card = 4) := by
  refine ⟨fun h => ?_, fun h => h ▸ quarticP_posRootCount_critA1, fun h => ?_,
    fun h => h ▸ quarticP_posRootCount_critA2, fun h => ?_⟩
  · have h1 : (1 : ℝ) ∈ Set.Ioo 0 critA1 := ⟨by norm_num, by linarith [critA1_mem_Ioo.1]⟩
    have hno : ∀ x ∈ Set.Ioo 0 critA1, discPolyQ.eval x ≠ 0 := fun x ⟨hx1, hx2⟩ h0 => by
      rcases (discPolyQ_eval_eq_zero_iff_of_pos hx1).mp h0 with rfl | rfl
      · exact hx2.false
      · exact (hx2.trans critA1_lt_critA2).false
    rw [quarticP_posRootCount_eq_on isPreconnected_Ioo (fun _ hx => hx.1) hno a ⟨ha, h⟩ 1 h1]
    exact quarticP_posRootCount_one
  · have h3 : (3 : ℝ) ∈ Set.Ioo critA1 critA2 :=
      ⟨by linarith [critA1_mem_Ioo.2], by linarith [critA2_mem_Ioo.1]⟩
    have hno : ∀ x ∈ Set.Ioo critA1 critA2, discPolyQ.eval x ≠ 0 := fun x ⟨hx1, hx2⟩ h0 => by
      rcases (discPolyQ_eval_eq_zero_iff_of_pos (critA1_pos.trans hx1)).mp h0 with rfl | rfl <;>
        [exact hx1.false; exact hx2.false]
    rw [quarticP_posRootCount_eq_on isPreconnected_Ioo
      (fun _ hx => critA1_pos.trans hx.1) hno a h 3 h3]
    exact quarticP_posRootCount_three
  · have h6 : (6 : ℝ) ∈ Set.Ioi critA2 := show critA2 < 6 by linarith [critA2_mem_Ioo.2]
    have hno : ∀ x ∈ Set.Ioi critA2, discPolyQ.eval x ≠ 0 := fun x hx h0 => by
      rcases (discPolyQ_eval_eq_zero_iff_of_pos (critA2_pos.trans hx)).mp h0 with rfl | rfl
      · exact (hx.trans critA1_lt_critA2).false
      · exact hx.false
    rw [quarticP_posRootCount_eq_on isPreconnected_Ioi
      (fun _ hx => critA2_pos.trans hx) hno a h 6 h6]
    exact quarticP_posRootCount_six

/-- Counterexample showing `quarticP critA1` has `1` distinct positive root rather than `2`. -/
theorem quarticP_critA1_counterexample :
    ((quarticP critA1).roots.toFinset.filter (0 < ·)).card ≠ 2 := by
  rw [quarticP_posRootCount_critA1]; norm_num

/-- Counterexample showing `quarticP critA2` has `3` distinct positive roots rather than `4`. -/
theorem quarticP_critA2_counterexample :
    ((quarticP critA2).roots.toFinset.filter (0 < ·)).card ≠ 4 := by
  rw [quarticP_posRootCount_critA2]; norm_num

end LocalConstancyAndRegimes
end Papers.arxiv_2511_01507
