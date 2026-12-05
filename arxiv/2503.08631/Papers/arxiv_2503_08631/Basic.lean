module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity

/-!
# Foundations of Positive Integer Descartes–Steiner Curvature Triples

This module formalizes the foundational definitions, algebraic identities, parity and greatest
common divisor invariants, concrete benchmarks, and ordering trichotomy for positive integer
Descartes–Steiner ($DS$) curvature triples under standard Lean axioms, following Wolfdieter Lang,
*On Positive Integer Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`).

Given three mutually externally tangent circles with positive integer curvatures
$0 < c_1 \le c_2 \le c_3$, any fourth circle of curvature $c_4$ tangent to all three satisfies the
Descartes–Steiner four-circle quadratic equation
$$(c_1 + c_2 + c_3 + c_4)^2 - 2 (c_1^2 + c_2^2 + c_3^2 + c_4^2) = 0,$$
whose two real roots are $c_{4,\pm} = c_1 + c_2 + c_3 \pm 2 \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3}$.
Both roots $c_{4,+}$ and $c_{4,-}$ are integers if and only if the symmetric quadratic sum
$c_1 c_2 + c_1 c_3 + c_2 c_3$ is a perfect square $q^2$.

## Main declarations

* `descartesSteinerPoly`, `descartesSteinerPoly_eq_zero_iff`:
  the four-circle Descartes–Steiner quadratic polynomial over `ℝ` and its root characterization.
* `dsQuadSum`, `dsRoot`,
  `fourthCurvaturePlus`, `fourthCurvatureMinus`:
  the symmetric quadratic sum $c_1 c_2 + c_1 c_3 + c_2 c_3$, its integer square root $q$, and the
  associated fourth curvatures $c_{4,+}$ and $c_{4,-}$.
* `IsDSTriple`, `isDSTriple_iff_int_roots`,
  `IsPrimitiveDSTriple`, `isPrimitiveDSTriple_iff_int_roots`,
  `IsDSTriple.isPrimitiveDSTriple_div_gcd`:
  positive integer and primitive Descartes–Steiner triples, equivalence with integrality of both
  roots $c_{4,\pm}$, homogeneous scaling, and reduction to primitive triples.
* `not_isDSTriple_same`, `not_isPrimitiveDSTriple_same`:
  nonexistence of equal-curvature triples $[c, c, c]$.
* `IsPrimitiveDSTriple.parity_cases`:
  modulo-$4$ parity law for primitive $DS$-triples, together with concrete benchmarks on
  $[2, 3, 6]$, $[2, 2, 3]$, $[2, 3, 15]$, and $[25, 25, 48]$.
* `IsPrimitiveDSTriple.gcd_pairwise_sums_eq_one`,
  `gcd_eq_one_of_gcd_pairwise_sums_eq_one`:
  coprimality of pairwise curvature sums $(c_1 + c_2, c_1 + c_3, c_2 + c_3)$ and its converse.
* `IsPrimitiveDSTriple.eq_or_strict_cases`,
  `two_mul_sq_add_sq_lt_dsQuadSum`,
  `IsDSTriple.distinct_trichotomy`:
  partition into $[c, c, d]$, $[c, d, d]$, and strictly increasing triples $c_1 < c_2 < c_3$, and
  the three-case comparison between $q$ and $c_3$ with benchmarks $[2, 3, 6]$, $[1, 4, 9]$, and
  $[3, 6, 7]$.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 1, Equations (1)–(2) (lines 118–128): `descartesSteinerPoly`,
  `descartesSteinerPoly_eq_zero_iff`.
* Section 2, $DS$-triple discussion and Definition 1 (lines 202, 292–293):
  `dsQuadSum`, `dsRoot`,
  `fourthCurvaturePlus`, `fourthCurvatureMinus`,
  `IsDSTriple`, `isDSTriple_iff_int_roots`,
  `IsPrimitiveDSTriple`, `isPrimitiveDSTriple_iff_int_roots`.
* Section 2, Proposition 1 (lines 295–296): `not_isDSTriple_same`,
  `not_isPrimitiveDSTriple_same`.
* Section 2, Proposition 2 and Example 1 (lines 298–308):
  `IsPrimitiveDSTriple.parity_cases`,
  `isPrimitiveDSTriple_2_3_6`, `isPrimitiveDSTriple_2_2_3`,
  `isPrimitiveDSTriple_2_3_15`, `isPrimitiveDSTriple_25_25_48`.
* Section 2, Proposition 3 and converse remark (lines 310–314):
  `IsPrimitiveDSTriple.gcd_pairwise_sums_eq_one`,
  `gcd_eq_one_of_gcd_pairwise_sums_eq_one`.
* Section 4, Equation (33) and examples (lines 435–441):
  `IsPrimitiveDSTriple.eq_or_strict_cases`,
  `two_mul_sq_add_sq_lt_dsQuadSum`,
  `IsDSTriple.sqrt_two_mul_sq_add_sq_lt_dsRoot`,
  `IsDSTriple.distinct_trichotomy`,
  `distinct_case_i_2_3_6`, `distinct_case_ii_1_4_9`,
  `distinct_case_iii_3_6_7`.
-/

public section

namespace Papers.arxiv_2503_08631

/-! ### Four-circle Descartes–Steiner quadratic polynomial -/

/-- The Descartes–Steiner four-circle quadratic polynomial
$(c_1 + c_2 + c_3 + c_4)^2 - 2 (c_1^2 + c_2^2 + c_3^2 + c_4^2)$ over `ℝ`. -/
def descartesSteinerPoly (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  (c₁ + c₂ + c₃ + c₄) ^ 2 - 2 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2)

/-- Defining formula for `descartesSteinerPoly`. -/
theorem descartesSteinerPoly_def (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₃ c₄ =
      (c₁ + c₂ + c₃ + c₄) ^ 2 - 2 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) := by
  rfl

@[simp, grind =]
theorem descartesSteinerPoly_mul (t c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly (t * c₁) (t * c₂) (t * c₃) (t * c₄) =
      t ^ 2 * descartesSteinerPoly c₁ c₂ c₃ c₄ := by
  rw [descartesSteinerPoly_def, descartesSteinerPoly_def]
  ring

@[simp, grind =]
theorem descartesSteinerPoly_zero_right (c₁ c₂ c₃ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₃ 0 =
      (c₁ + c₂ + c₃) ^ 2 - 2 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) := by
  rw [descartesSteinerPoly_def]
  ring

/-- Symmetry of `descartesSteinerPoly` in the first two curvatures. -/
theorem descartesSteinerPoly_comm₁₂ (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₂ c₁ c₃ c₄ = descartesSteinerPoly c₁ c₂ c₃ c₄ := by
  rw [descartesSteinerPoly_def, descartesSteinerPoly_def]; ring

/-- Symmetry of `descartesSteinerPoly` in the middle two curvatures. -/
theorem descartesSteinerPoly_comm₂₃ (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₁ c₃ c₂ c₄ = descartesSteinerPoly c₁ c₂ c₃ c₄ := by
  rw [descartesSteinerPoly_def, descartesSteinerPoly_def]; ring

/-- Symmetry of `descartesSteinerPoly` in the last two curvatures. -/
theorem descartesSteinerPoly_comm₃₄ (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₄ c₃ = descartesSteinerPoly c₁ c₂ c₃ c₄ := by
  rw [descartesSteinerPoly_def, descartesSteinerPoly_def]; ring

/-- Completing-the-square identity expressing `descartesSteinerPoly` in terms of
$c_1 c_2 + c_1 c_3 + c_2 c_3$ and $(c_4 - (c_1 + c_2 + c_3))^2$. -/
theorem descartesSteinerPoly_eq_sub_sq (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₃ c₄ =
      4 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) - (c₄ - (c₁ + c₂ + c₃)) ^ 2 := by
  rw [descartesSteinerPoly_def]; ring

/-- Standard quadratic expansion of `descartesSteinerPoly` in the fourth curvature $c_4$. -/
theorem descartesSteinerPoly_eq_quad (c₁ c₂ c₃ c₄ : ℝ) :
    descartesSteinerPoly c₁ c₂ c₃ c₄ =
      -c₄ ^ 2 + 2 * (c₁ + c₂ + c₃) * c₄ -
        (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - 2 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) := by
  rw [descartesSteinerPoly_def]; ring

/-- Factorization of `descartesSteinerPoly` into linear factors in $c_4$ whenever
$0 \le c_1 c_2 + c_1 c_3 + c_2 c_3$. -/
theorem descartesSteinerPoly_eq_neg_mul {c₁ c₂ c₃ : ℝ} (c₄ : ℝ)
    (h : 0 ≤ c₁ * c₂ + c₁ * c₃ + c₂ * c₃) :
    descartesSteinerPoly c₁ c₂ c₃ c₄ =
      -(c₄ - (c₁ + c₂ + c₃ + 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃))) *
        (c₄ - (c₁ + c₂ + c₃ - 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃))) := by
  have hsq : Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ^ 2 = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ :=
    Real.sq_sqrt h
  rw [descartesSteinerPoly_eq_sub_sq]
  conv_lhs => rw [← hsq]
  ring

/-- Real root characterization of the Descartes–Steiner quadratic equation: when
$0 \le c_1 c_2 + c_1 c_3 + c_2 c_3$, `descartesSteinerPoly c₁ c₂ c₃ c₄ = 0` holds if and only if
$c_4 = c_1 + c_2 + c_3 \pm 2 \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3}$. -/
theorem descartesSteinerPoly_eq_zero_iff {c₁ c₂ c₃ c₄ : ℝ}
    (h : 0 ≤ c₁ * c₂ + c₁ * c₃ + c₂ * c₃) :
    descartesSteinerPoly c₁ c₂ c₃ c₄ = 0 ↔
      c₄ = c₁ + c₂ + c₃ + 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ∨
        c₄ = c₁ + c₂ + c₃ - 2 * Real.sqrt (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by
  rw [descartesSteinerPoly_eq_neg_mul c₄ h, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Integer curvature triple invariants -/

/-- Symmetric pairwise product sum $c_1 c_2 + c_1 c_3 + c_2 c_3$ of three natural curvatures. -/
@[expose]
def dsQuadSum (c₁ c₂ c₃ : ℕ) : ℕ :=
  c₁ * c₂ + c₁ * c₃ + c₂ * c₃

/-- Defining formula for `dsQuadSum`. -/
theorem dsQuadSum_def (c₁ c₂ c₃ : ℕ) :
    dsQuadSum c₁ c₂ c₃ = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := by
  rfl

@[simp, grind =]
theorem dsQuadSum_mul (g c₁ c₂ c₃ : ℕ) :
    dsQuadSum (g * c₁) (g * c₂) (g * c₃) = g ^ 2 * dsQuadSum c₁ c₂ c₃ := by
  rw [dsQuadSum_def, dsQuadSum_def]
  ring

/-- Symmetry of `dsQuadSum` in the first two arguments. -/
theorem dsQuadSum_comm₁₂ (c₁ c₂ c₃ : ℕ) :
    dsQuadSum c₂ c₁ c₃ = dsQuadSum c₁ c₂ c₃ := by
  rw [dsQuadSum_def, dsQuadSum_def]
  ring

/-- Symmetry of `dsQuadSum` in the last two arguments. -/
theorem dsQuadSum_comm₂₃ (c₁ c₂ c₃ : ℕ) :
    dsQuadSum c₁ c₃ c₂ = dsQuadSum c₁ c₂ c₃ := by
  rw [dsQuadSum_def, dsQuadSum_def]
  ring

/-- Symmetry of `dsQuadSum` in the first and third arguments. -/
theorem dsQuadSum_comm₁₃ (c₁ c₂ c₃ : ℕ) :
    dsQuadSum c₃ c₂ c₁ = dsQuadSum c₁ c₂ c₃ := by
  rw [dsQuadSum_def, dsQuadSum_def]
  ring

/-- Evaluation of `dsQuadSum` on three equal curvatures $[c, c, c]$. -/
theorem dsQuadSum_same (c : ℕ) : dsQuadSum c c c = 3 * c ^ 2 := by
  rw [dsQuadSum_def]
  ring

/-- Evaluation of `dsQuadSum` on a curvature triple of the form $[c, c, d]$. -/
theorem dsQuadSum_eq_left (c d : ℕ) : dsQuadSum c c d = c ^ 2 + 2 * c * d := by
  rw [dsQuadSum_def]
  ring

/-- Evaluation of `dsQuadSum` on a curvature triple of the form $[c, d, d]$. -/
theorem dsQuadSum_eq_right (c d : ℕ) : dsQuadSum c d d = 2 * c * d + d ^ 2 := by
  rw [dsQuadSum_def]
  ring

/-- Semiring cast formula for `dsQuadSum`. -/
@[push_cast, grind =]
theorem cast_dsQuadSum {R : Type*} [Semiring R] (c₁ c₂ c₃ : ℕ) :
    (dsQuadSum c₁ c₂ c₃ : R) = (c₁ : R) * c₂ + (c₁ : R) * c₃ + (c₂ : R) * c₃ := by
  rw [dsQuadSum_def]
  push_cast
  rfl

/-- Strict positivity of `dsQuadSum` when the first two curvatures are positive. -/
theorem dsQuadSum_pos {c₁ c₂ c₃ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < dsQuadSum c₁ c₂ c₃ := by
  rw [dsQuadSum_def]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos hc₁ hc₂) _) _

private theorem dsQuadSum_ge_three {c₁ c₂ c₃ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃) :
    3 ≤ dsQuadSum c₁ c₂ c₃ := by
  have h12 : 1 ≤ c₁ * c₂ := Nat.mul_le_mul hc₁ hc₂
  have h13 : 1 ≤ c₁ * c₃ := Nat.mul_le_mul hc₁ hc₃
  have h23 : 1 ≤ c₂ * c₃ := Nat.mul_le_mul hc₂ hc₃
  rw [dsQuadSum_def]
  omega

private theorem dsQuadSum_ne_four {c₁ c₂ c₃ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃) :
    dsQuadSum c₁ c₂ c₃ ≠ 4 := by
  rw [dsQuadSum_def]
  rcases eq_or_lt_of_le hc₁ with rfl | h₁
  · rcases eq_or_lt_of_le hc₂ with rfl | h₂
    · rcases eq_or_lt_of_le hc₃ with rfl | h₃
      · omega
      · omega
    · have h23 : 2 ≤ c₂ * c₃ := by simpa using Nat.mul_le_mul h₂ hc₃
      omega
  · have h12 : 2 ≤ c₁ * c₂ := by simpa using Nat.mul_le_mul h₁ hc₂
    have h13 : 2 ≤ c₁ * c₃ := by simpa using Nat.mul_le_mul h₁ hc₃
    have h23 : 1 ≤ c₂ * c₃ := Nat.mul_le_mul hc₂ hc₃
    omega

/-- Any triple of positive integer curvatures whose quadratic sum is a square satisfies
$9 \le \mathrm{dsQuadSum}(c_1, c_2, c_3)$. -/
theorem nine_le_dsQuadSum {c₁ c₂ c₃ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃)
    (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    9 ≤ dsQuadSum c₁ c₂ c₃ := by
  have hge3 : 3 ≤ dsQuadSum c₁ c₂ c₃ := dsQuadSum_ge_three hc₁ hc₂ hc₃
  have hne4 : dsQuadSum c₁ c₂ c₃ ≠ 4 := dsQuadSum_ne_four hc₁ hc₂ hc₃
  rcases h with ⟨q, hq⟩
  rw [hq] at hge3 hne4 ⊢
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega
  exact Nat.mul_le_mul hq3 hq3

/-- Integer square root $q = \lfloor \sqrt{c_1 c_2 + c_1 c_3 + c_2 c_3} \rfloor$ of `dsQuadSum`. -/
@[expose]
def dsRoot (c₁ c₂ c₃ : ℕ) : ℕ :=
  (dsQuadSum c₁ c₂ c₃).sqrt

/-- Defining formula for `dsRoot`. -/
theorem dsRoot_def (c₁ c₂ c₃ : ℕ) : dsRoot c₁ c₂ c₃ = (dsQuadSum c₁ c₂ c₃).sqrt := by
  rfl

/-- Exact square identity `(dsRoot c₁ c₂ c₃) ^ 2 = dsQuadSum c₁ c₂ c₃` when `dsQuadSum` is a
perfect square. -/
theorem dsRoot_sq_of_isSquare {c₁ c₂ c₃ : ℕ} (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    dsRoot c₁ c₂ c₃ ^ 2 = dsQuadSum c₁ c₂ c₃ := by
  rcases h with ⟨q, hq⟩
  rw [dsRoot_def, hq, Nat.sqrt_eq, sq]

/-- Unique characterization of `dsRoot` from an explicit square identity
`dsQuadSum c₁ c₂ c₃ = q ^ 2`. -/
theorem dsRoot_eq_of_dsQuadSum_eq_sq {c₁ c₂ c₃ q : ℕ} (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2) :
    dsRoot c₁ c₂ c₃ = q := by
  rw [dsRoot_def, hq, sq, Nat.sqrt_eq]

@[simp, grind =]
theorem dsRoot_mul (g : ℕ) {c₁ c₂ c₃ : ℕ} (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    dsRoot (g * c₁) (g * c₂) (g * c₃) = g * dsRoot c₁ c₂ c₃ := by
  apply dsRoot_eq_of_dsQuadSum_eq_sq
  rw [dsQuadSum_mul, mul_pow, dsRoot_sq_of_isSquare h]

/-- Symmetry of `dsRoot` in the first two arguments. -/
theorem dsRoot_comm₁₂ (c₁ c₂ c₃ : ℕ) : dsRoot c₂ c₁ c₃ = dsRoot c₁ c₂ c₃ := by
  rw [dsRoot_def, dsRoot_def, dsQuadSum_comm₁₂]

/-- Symmetry of `dsRoot` in the last two arguments. -/
theorem dsRoot_comm₂₃ (c₁ c₂ c₃ : ℕ) : dsRoot c₁ c₃ c₂ = dsRoot c₁ c₂ c₃ := by
  rw [dsRoot_def, dsRoot_def, dsQuadSum_comm₂₃]

/-- Symmetry of `dsRoot` in the first and third arguments. -/
theorem dsRoot_comm₁₃ (c₁ c₂ c₃ : ℕ) : dsRoot c₃ c₂ c₁ = dsRoot c₁ c₂ c₃ := by
  rw [dsRoot_def, dsRoot_def, dsQuadSum_comm₁₃]

/-- Strict positivity of `dsRoot` when the first two curvatures are positive. -/
theorem dsRoot_pos {c₁ c₂ c₃ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : 0 < dsRoot c₁ c₂ c₃ := by
  rw [dsRoot_def, Nat.sqrt_pos]
  exact dsQuadSum_pos hc₁ hc₂

/-- Lower bound $3 \le \mathrm{dsRoot}(c_1, c_2, c_3)$ for positive integer curvatures whose
quadratic sum is a square. -/
theorem three_le_dsRoot {c₁ c₂ c₃ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃)
    (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    3 ≤ dsRoot c₁ c₂ c₃ := by
  rw [dsRoot_def, Nat.le_sqrt]
  exact nine_le_dsQuadSum hc₁ hc₂ hc₃ h

/-- Inner touching circle curvature $c_{4,+} = c_1 + c_2 + c_3 + 2 q$ associated to an integer
curvature triple. -/
@[expose]
def fourthCurvaturePlus (c₁ c₂ c₃ : ℕ) : ℤ :=
  (c₁ : ℤ) + c₂ + c₃ + 2 * (dsRoot c₁ c₂ c₃ : ℤ)

/-- Defining formula for `fourthCurvaturePlus`. -/
theorem fourthCurvaturePlus_def (c₁ c₂ c₃ : ℕ) :
    fourthCurvaturePlus c₁ c₂ c₃ = (c₁ : ℤ) + c₂ + c₃ + 2 * (dsRoot c₁ c₂ c₃ : ℤ) := by
  rfl

/-- Outer (circumscribing) touching circle signed curvature $c_{4,-} = c_1 + c_2 + c_3 - 2 q$
associated to an integer curvature triple. -/
@[expose]
def fourthCurvatureMinus (c₁ c₂ c₃ : ℕ) : ℤ :=
  (c₁ : ℤ) + c₂ + c₃ - 2 * (dsRoot c₁ c₂ c₃ : ℤ)

/-- Defining formula for `fourthCurvatureMinus`. -/
theorem fourthCurvatureMinus_def (c₁ c₂ c₃ : ℕ) :
    fourthCurvatureMinus c₁ c₂ c₃ = (c₁ : ℤ) + c₂ + c₃ - 2 * (dsRoot c₁ c₂ c₃ : ℤ) := by
  rfl

@[simp, grind =]
theorem fourthCurvaturePlus_mul (g : ℕ) {c₁ c₂ c₃ : ℕ} (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    fourthCurvaturePlus (g * c₁) (g * c₂) (g * c₃) =
      (g : ℤ) * fourthCurvaturePlus c₁ c₂ c₃ := by
  rw [fourthCurvaturePlus_def, fourthCurvaturePlus_def, dsRoot_mul g h]
  push_cast
  ring

@[simp, grind =]
theorem fourthCurvatureMinus_mul (g : ℕ) {c₁ c₂ c₃ : ℕ} (h : IsSquare (dsQuadSum c₁ c₂ c₃)) :
    fourthCurvatureMinus (g * c₁) (g * c₂) (g * c₃) =
      (g : ℤ) * fourthCurvatureMinus c₁ c₂ c₃ := by
  rw [fourthCurvatureMinus_def, fourthCurvatureMinus_def, dsRoot_mul g h]
  push_cast
  ring

/-- Sum of the two fourth curvatures $c_{4,+} + c_{4,-} = 2 (c_1 + c_2 + c_3)$. -/
theorem fourthCurvaturePlus_add_fourthCurvatureMinus (c₁ c₂ c₃ : ℕ) :
    fourthCurvaturePlus c₁ c₂ c₃ + fourthCurvatureMinus c₁ c₂ c₃ =
      2 * ((c₁ : ℤ) + c₂ + c₃) := by
  rw [fourthCurvaturePlus_def, fourthCurvatureMinus_def]
  ring

/-- Difference of the two fourth curvatures $c_{4,+} - c_{4,-} = 4 q$. -/
theorem fourthCurvaturePlus_sub_fourthCurvatureMinus (c₁ c₂ c₃ : ℕ) :
    fourthCurvaturePlus c₁ c₂ c₃ - fourthCurvatureMinus c₁ c₂ c₃ =
      4 * (dsRoot c₁ c₂ c₃ : ℤ) := by
  rw [fourthCurvaturePlus_def, fourthCurvatureMinus_def]
  ring

/-- Evaluation of `fourthCurvaturePlus` when `dsQuadSum c₁ c₂ c₃ = q ^ 2`. -/
theorem fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq {c₁ c₂ c₃ q : ℕ}
    (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2) :
    fourthCurvaturePlus c₁ c₂ c₃ = (c₁ : ℤ) + c₂ + c₃ + 2 * (q : ℤ) := by
  rw [fourthCurvaturePlus_def, dsRoot_eq_of_dsQuadSum_eq_sq hq]

/-- Evaluation of `fourthCurvatureMinus` when `dsQuadSum c₁ c₂ c₃ = q ^ 2`. -/
theorem fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq {c₁ c₂ c₃ q : ℕ}
    (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2) :
    fourthCurvatureMinus c₁ c₂ c₃ = (c₁ : ℤ) + c₂ + c₃ - 2 * (q : ℤ) := by
  rw [fourthCurvatureMinus_def, dsRoot_eq_of_dsQuadSum_eq_sq hq]

/-- Vanishing criterion for the outer curvature $c_{4,-} = 0$ in terms of $c_1 + c_2 + c_3 = 2 q$.
-/
theorem fourthCurvatureMinus_eq_zero_iff (c₁ c₂ c₃ : ℕ) :
    fourthCurvatureMinus c₁ c₂ c₃ = 0 ↔ c₁ + c₂ + c₃ = 2 * dsRoot c₁ c₂ c₃ := by
  rw [fourthCurvatureMinus_def]
  omega

/-! ### Positive integer and primitive Descartes–Steiner triples -/

/-- A positive integer Descartes–Steiner ($DS$) triple is a non-decreasing triple of positive
integers $(c_1, c_2, c_3)$ for which $c_1 c_2 + c_1 c_3 + c_2 c_3$ is a perfect square. -/
def IsDSTriple (c₁ c₂ c₃ : ℕ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ IsSquare (dsQuadSum c₁ c₂ c₃)

@[simp, grind =]
theorem isDSTriple_iff (c₁ c₂ c₃ : ℕ) :
    IsDSTriple c₁ c₂ c₃ ↔ 0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ IsSquare (dsQuadSum c₁ c₂ c₃) := by
  rfl

/-- Bounded-witness characterization of `IsDSTriple` using the upper bound $q < 2 c_3 + 1$. -/
theorem isDSTriple_iff_bounded_sq (c₁ c₂ c₃ : ℕ) :
    (0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ ∃ q < 2 * c₃ + 1, dsQuadSum c₁ c₂ c₃ = q * q) ↔
      IsDSTriple c₁ c₂ c₃ := by
  rw [isDSTriple_iff]
  refine ⟨fun ⟨hc₁, h₁₂, h₂₃, q, _, hq⟩ ↦ ⟨hc₁, h₁₂, h₂₃, ⟨q, hq⟩⟩, ?_⟩
  rintro ⟨hc₁, h₁₂, h₂₃, q, hq⟩
  refine ⟨hc₁, h₁₂, h₂₃, q, ?_, hq⟩
  have h12 : c₁ * c₂ ≤ c₃ * c₃ := Nat.mul_le_mul (h₁₂.trans h₂₃) h₂₃
  have h13 : c₁ * c₃ ≤ c₃ * c₃ := Nat.mul_le_mul (h₁₂.trans h₂₃) (le_refl c₃)
  have h23 : c₂ * c₃ ≤ c₃ * c₃ := Nat.mul_le_mul h₂₃ (le_refl c₃)
  rw [dsQuadSum_def] at hq
  by_contra hge
  have hle : 2 * c₃ + 1 ≤ q := Nat.le_of_not_lt hge
  have hmul : (2 * c₃ + 1) * (2 * c₃ + 1) ≤ q * q := Nat.mul_le_mul hle hle
  have hexp : (2 * c₃ + 1) * (2 * c₃ + 1) = 4 * (c₃ * c₃) + 4 * c₃ + 1 := by ring
  omega

/-- Decidability of `IsDSTriple` via bounded square verification. -/
instance instDecidableIsDSTriple (c₁ c₂ c₃ : ℕ) : Decidable (IsDSTriple c₁ c₂ c₃) :=
  decidable_of_iff
    (0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ ∃ q < 2 * c₃ + 1, dsQuadSum c₁ c₂ c₃ = q * q)
    (isDSTriple_iff_bounded_sq c₁ c₂ c₃)

/-- First curvature positivity for a $DS$-triple. -/
theorem IsDSTriple.pos₁ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : 0 < c₁ :=
  h.1

/-- Second curvature positivity for a $DS$-triple. -/
theorem IsDSTriple.pos₂ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : 0 < c₂ :=
  lt_of_lt_of_le h.1 h.2.1

/-- Third curvature positivity for a $DS$-triple. -/
theorem IsDSTriple.pos₃ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : 0 < c₃ :=
  lt_of_lt_of_le h.pos₂ h.2.2.1

/-- Ordering $c_1 \le c_2$ for a $DS$-triple. -/
theorem IsDSTriple.le₁₂ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : c₁ ≤ c₂ :=
  h.2.1

/-- Ordering $c_2 \le c_3$ for a $DS$-triple. -/
theorem IsDSTriple.le₂₃ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : c₂ ≤ c₃ :=
  h.2.2.1

/-- Ordering $c_1 \le c_3$ for a $DS$-triple. -/
theorem IsDSTriple.le₁₃ {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) : c₁ ≤ c₃ :=
  le_trans h.le₁₂ h.le₂₃

/-- Perfect-square property of `dsQuadSum` for a $DS$-triple. -/
theorem IsDSTriple.isSquare_dsQuadSum {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    IsSquare (dsQuadSum c₁ c₂ c₃) :=
  h.2.2.2

/-- Constructor for `IsDSTriple` from an explicit square identity `dsQuadSum c₁ c₂ c₃ = q ^ 2`. -/
theorem IsDSTriple.of_dsQuadSum_eq_sq {c₁ c₂ c₃ q : ℕ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2) : IsDSTriple c₁ c₂ c₃ :=
  ⟨hc₁, h₁₂, h₂₃, ⟨q, by rw [hq, sq]⟩⟩

/-- Exact square identity `(dsRoot c₁ c₂ c₃) ^ 2 = dsQuadSum c₁ c₂ c₃` for a $DS$-triple. -/
theorem IsDSTriple.dsRoot_sq {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    dsRoot c₁ c₂ c₃ ^ 2 = dsQuadSum c₁ c₂ c₃ :=
  dsRoot_sq_of_isSquare h.isSquare_dsQuadSum

/-- Lower bound $3 \le \mathrm{dsRoot}(c_1, c_2, c_3)$ for any $DS$-triple. -/
theorem IsDSTriple.three_le_dsRoot {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    3 ≤ dsRoot c₁ c₂ c₃ :=
  Papers.arxiv_2503_08631.three_le_dsRoot h.pos₁ h.pos₂ h.pos₃ h.isSquare_dsQuadSum

/-- Strict positivity of `dsRoot` for any $DS$-triple. -/
theorem IsDSTriple.dsRoot_pos {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    0 < dsRoot c₁ c₂ c₃ :=
  Papers.arxiv_2503_08631.dsRoot_pos h.pos₁ h.pos₂

/-- Real square-root evaluation `√(dsQuadSum c₁ c₂ c₃) = dsRoot c₁ c₂ c₃` for a $DS$-triple. -/
theorem IsDSTriple.real_sqrt_dsQuadSum {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    Real.sqrt (dsQuadSum c₁ c₂ c₃) = (dsRoot c₁ c₂ c₃ : ℝ) := by
  rw [← h.dsRoot_sq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Real root formula for `fourthCurvaturePlus` on a $DS$-triple. -/
theorem IsDSTriple.fourthCurvaturePlus_cast_real {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    (fourthCurvaturePlus c₁ c₂ c₃ : ℝ) =
      (c₁ : ℝ) + c₂ + c₃ + 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) := by
  rw [fourthCurvaturePlus_def, h.real_sqrt_dsQuadSum]
  push_cast
  rfl

/-- Real root formula for `fourthCurvatureMinus` on a $DS$-triple. -/
theorem IsDSTriple.fourthCurvatureMinus_cast_real {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    (fourthCurvatureMinus c₁ c₂ c₃ : ℝ) =
      (c₁ : ℝ) + c₂ + c₃ - 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) := by
  rw [fourthCurvatureMinus_def, h.real_sqrt_dsQuadSum]
  push_cast
  rfl

/-- `fourthCurvaturePlus` satisfies the four-circle Descartes–Steiner quadratic equation. -/
theorem IsDSTriple.descartesSteinerPoly_fourthCurvaturePlus {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) :
    descartesSteinerPoly (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) (fourthCurvaturePlus c₁ c₂ c₃ : ℝ) = 0 := by
  have hnn : 0 ≤ (c₁ : ℝ) * c₂ + (c₁ : ℝ) * c₃ + (c₂ : ℝ) * c₃ := by positivity
  rw [descartesSteinerPoly_eq_zero_iff hnn]
  left
  rw [h.fourthCurvaturePlus_cast_real, cast_dsQuadSum]

/-- `fourthCurvatureMinus` satisfies the four-circle Descartes–Steiner quadratic equation. -/
theorem IsDSTriple.descartesSteinerPoly_fourthCurvatureMinus {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) :
    descartesSteinerPoly (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) (fourthCurvatureMinus c₁ c₂ c₃ : ℝ) = 0 := by
  have hnn : 0 ≤ (c₁ : ℝ) * c₂ + (c₁ : ℝ) * c₃ + (c₂ : ℝ) * c₃ := by positivity
  rw [descartesSteinerPoly_eq_zero_iff hnn]
  right
  rw [h.fourthCurvatureMinus_cast_real, cast_dsQuadSum]

/-- Complete root characterization of `descartesSteinerPoly` for a $DS$-triple in terms of the two
integer curvatures `fourthCurvaturePlus` and `fourthCurvatureMinus`. -/
theorem IsDSTriple.descartesSteinerPoly_eq_zero_iff {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃)
    (c₄ : ℝ) :
    descartesSteinerPoly (c₁ : ℝ) (c₂ : ℝ) (c₃ : ℝ) c₄ = 0 ↔
      c₄ = (fourthCurvaturePlus c₁ c₂ c₃ : ℝ) ∨ c₄ = (fourthCurvatureMinus c₁ c₂ c₃ : ℝ) := by
  have hnn : 0 ≤ (c₁ : ℝ) * c₂ + (c₁ : ℝ) * c₃ + (c₂ : ℝ) * c₃ := by positivity
  rw [Papers.arxiv_2503_08631.descartesSteinerPoly_eq_zero_iff hnn,
    h.fourthCurvaturePlus_cast_real, h.fourthCurvatureMinus_cast_real, cast_dsQuadSum]

/-- Equivalence between `IsDSTriple` and integrality of both fourth-circle curvatures $c_{4,+}$ and
$c_{4,-}$ solving the Descartes–Steiner equation. -/
theorem isDSTriple_iff_int_roots (c₁ c₂ c₃ : ℕ) :
    IsDSTriple c₁ c₂ c₃ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧
        ∃ c₄p c₄m : ℤ,
          (c₄p : ℝ) = (c₁ : ℝ) + c₂ + c₃ + 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) ∧
            (c₄m : ℝ) = (c₁ : ℝ) + c₂ + c₃ - 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) := by
  constructor
  · intro h
    exact ⟨h.pos₁, h.le₁₂, h.le₂₃, fourthCurvaturePlus c₁ c₂ c₃, fourthCurvatureMinus c₁ c₂ c₃,
      h.fourthCurvaturePlus_cast_real, h.fourthCurvatureMinus_cast_real⟩
  · rintro ⟨hc₁, h₁₂, h₂₃, c₄p, -, hc₄p, -⟩
    refine ⟨hc₁, h₁₂, h₂₃, ?_⟩
    set m : ℤ := c₄p - ((c₁ : ℤ) + c₂ + c₃)
    have hm_real : (m : ℝ) = 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) := by
      dsimp [m]
      rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, hc₄p]
      ring
    have hm_sq : m ^ 2 = 4 * (dsQuadSum c₁ c₂ c₃ : ℤ) := by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_pow, hm_real, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      calc
        (2 * Real.sqrt (dsQuadSum c₁ c₂ c₃)) ^ 2
          = 4 * Real.sqrt (dsQuadSum c₁ c₂ c₃) ^ 2 := by ring
        _ = 4 * (dsQuadSum c₁ c₂ c₃ : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hm_even : ∃ k : ℤ, m = 2 * k := by
      rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨m / 2, by omega⟩
      · exfalso
        let r : ℤ := m / 2
        have hq : m = 2 * r + 1 := by omega
        have hodd : m ^ 2 = 4 * (r ^ 2 + r) + 1 := by
          calc
            m ^ 2 = (2 * r + 1) ^ 2 := by rw [hq]
            _ = 4 * (r ^ 2 + r) + 1 := by ring
        omega
    rcases hm_even with ⟨k, hk⟩
    have hk_sq : k ^ 2 = (dsQuadSum c₁ c₂ c₃ : ℤ) := by
      have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [hk, h4] at hm_sq
      linarith
    have hnat_sq : k.natAbs ^ 2 = dsQuadSum c₁ c₂ c₃ := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq, hk_sq]
    exact ⟨k.natAbs, by rw [← hnat_sq, sq]⟩

/-- Scaling a $DS$-triple by a positive integer $g$ yields a $DS$-triple. -/
theorem IsDSTriple.mul {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) {g : ℕ} (hg : 0 < g) :
    IsDSTriple (g * c₁) (g * c₂) (g * c₃) := by
  rcases h.isSquare_dsQuadSum with ⟨q, hq⟩
  exact ⟨Nat.mul_pos hg h.pos₁, Nat.mul_le_mul_left g h.le₁₂, Nat.mul_le_mul_left g h.le₂₃,
    ⟨g * q, by rw [dsQuadSum_mul, hq]; ring⟩⟩

/-- Scaling invariance characterization of `IsDSTriple` under multiplication by $g > 0$. -/
theorem isDSTriple_mul_iff {g c₁ c₂ c₃ : ℕ} (hg : 0 < g) :
    IsDSTriple (g * c₁) (g * c₂) (g * c₃) ↔ IsDSTriple c₁ c₂ c₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul hg⟩
  have hc₁ : 0 < c₁ := (Nat.mul_pos_iff_of_pos_left hg).mp h.pos₁
  have h₁₂ : c₁ ≤ c₂ := Nat.le_of_mul_le_mul_left h.le₁₂ hg
  have h₂₃ : c₂ ≤ c₃ := Nat.le_of_mul_le_mul_left h.le₂₃ hg
  rcases h.isSquare_dsQuadSum with ⟨m, hm⟩
  rw [dsQuadSum_mul, ← sq] at hm
  have hdvd : g ∣ m := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨dsQuadSum c₁ c₂ c₃, hm.symm⟩
  rcases hdvd with ⟨q, rfl⟩
  have hq : dsQuadSum c₁ c₂ c₃ = q ^ 2 := by
    have hg2 : 0 < g ^ 2 := pow_pos hg 2
    apply Nat.eq_of_mul_eq_mul_left hg2
    exact hm.trans (by ring)
  exact IsDSTriple.of_dsQuadSum_eq_sq hc₁ h₁₂ h₂₃ hq

/-- A primitive Descartes–Steiner triple is a $DS$-triple whose three curvatures have greatest
common divisor $1$. -/
def IsPrimitiveDSTriple (c₁ c₂ c₃ : ℕ) : Prop :=
  IsDSTriple c₁ c₂ c₃ ∧ (c₁.gcd c₂).gcd c₃ = 1

@[simp, grind =]
theorem isPrimitiveDSTriple_iff (c₁ c₂ c₃ : ℕ) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ↔ IsDSTriple c₁ c₂ c₃ ∧ (c₁.gcd c₂).gcd c₃ = 1 := by
  rfl

/-- Decidability of `IsPrimitiveDSTriple`. -/
instance instDecidableIsPrimitiveDSTriple (c₁ c₂ c₃ : ℕ) :
    Decidable (IsPrimitiveDSTriple c₁ c₂ c₃) :=
  decidable_of_iff (IsDSTriple c₁ c₂ c₃ ∧ (c₁.gcd c₂).gcd c₃ = 1)
    (isPrimitiveDSTriple_iff c₁ c₂ c₃).symm

/-- Underlying `IsDSTriple` of a primitive $DS$-triple. -/
theorem IsPrimitiveDSTriple.isDSTriple {c₁ c₂ c₃ : ℕ} (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    IsDSTriple c₁ c₂ c₃ :=
  h.1

/-- Constructor for `IsPrimitiveDSTriple` from an explicit square identity
`dsQuadSum c₁ c₂ c₃ = q ^ 2` and coprimality `(c₁.gcd c₂).gcd c₃ = 1`. -/
theorem IsPrimitiveDSTriple.of_dsQuadSum_eq_sq {c₁ c₂ c₃ q : ℕ} (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2) (hgcd : (c₁.gcd c₂).gcd c₃ = 1) :
    IsPrimitiveDSTriple c₁ c₂ c₃ :=
  ⟨IsDSTriple.of_dsQuadSum_eq_sq hc₁ h₁₂ h₂₃ hq, hgcd⟩

/-- Greatest common divisor condition $\gcd(c_1, c_2, c_3) = 1$ of a primitive $DS$-triple. -/
theorem IsPrimitiveDSTriple.gcd_eq_one {c₁ c₂ c₃ : ℕ} (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    (c₁.gcd c₂).gcd c₃ = 1 :=
  h.2

/-- Exact equivalence between `IsPrimitiveDSTriple` and coprime non-decreasing positive integer
triples whose fourth curvatures $c_{4,+}$ and $c_{4,-}$ are both integers. -/
theorem isPrimitiveDSTriple_iff_int_roots (c₁ c₂ c₃ : ℕ) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ (c₁.gcd c₂).gcd c₃ = 1 ∧
        ∃ c₄p c₄m : ℤ,
          (c₄p : ℝ) = (c₁ : ℝ) + c₂ + c₃ + 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) ∧
            (c₄m : ℝ) = (c₁ : ℝ) + c₂ + c₃ - 2 * Real.sqrt (dsQuadSum c₁ c₂ c₃) := by
  rw [isPrimitiveDSTriple_iff, isDSTriple_iff_int_roots]
  tauto

/-- Positivity of the triple greatest common divisor $g = \gcd(c_1, c_2, c_3)$ for a $DS$-triple. -/
theorem IsDSTriple.gcd_pos {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    0 < (c₁.gcd c₂).gcd c₃ :=
  Nat.gcd_pos_of_pos_left c₃ (Nat.gcd_pos_of_pos_left c₂ h.pos₁)

/-- Dividing any $DS$-triple by $g = \gcd(c_1, c_2, c_3)$ produces a primitive $DS$-triple. -/
theorem IsDSTriple.isPrimitiveDSTriple_div_gcd {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    IsPrimitiveDSTriple
      (c₁ / (c₁.gcd c₂).gcd c₃)
      (c₂ / (c₁.gcd c₂).gcd c₃)
      (c₃ / (c₁.gcd c₂).gcd c₃) := by
  set g := (c₁.gcd c₂).gcd c₃
  have hg : 0 < g := h.gcd_pos
  have hg₁ : g ∣ c₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg₂ : g ∣ c₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg₃ : g ∣ c₃ := Nat.gcd_dvd_right _ _
  have hm₁ : g * (c₁ / g) = c₁ := Nat.mul_div_cancel' hg₁
  have hm₂ : g * (c₂ / g) = c₂ := Nat.mul_div_cancel' hg₂
  have hm₃ : g * (c₃ / g) = c₃ := Nat.mul_div_cancel' hg₃
  refine ⟨(isDSTriple_mul_iff hg).mp ?_, ?_⟩
  · rwa [hm₁, hm₂, hm₃]
  · set d := ((c₁ / g).gcd (c₂ / g)).gcd (c₃ / g)
    have hd₁ : g * d ∣ c₁ := by
      rw [← hm₁]
      exact Nat.mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hd₂ : g * d ∣ c₂ := by
      rw [← hm₂]
      exact Nat.mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hd₃ : g * d ∣ c₃ := by
      rw [← hm₃]
      exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    have hgd : g * d ∣ g * 1 := by
      rw [mul_one]
      exact Nat.dvd_gcd (Nat.dvd_gcd hd₁ hd₂) hd₃
    exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg).mp hgd)

/-- Every $DS$-triple factors as a positive integer multiple of a primitive $DS$-triple. -/
theorem IsDSTriple.exists_mul_isPrimitiveDSTriple {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    ∃ g p₁ p₂ p₃ : ℕ,
      0 < g ∧ IsPrimitiveDSTriple p₁ p₂ p₃ ∧ c₁ = g * p₁ ∧ c₂ = g * p₂ ∧ c₃ = g * p₃ := by
  refine ⟨(c₁.gcd c₂).gcd c₃, c₁ / (c₁.gcd c₂).gcd c₃, c₂ / (c₁.gcd c₂).gcd c₃,
    c₃ / (c₁.gcd c₂).gcd c₃, h.gcd_pos, h.isPrimitiveDSTriple_div_gcd, ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))).symm
  · exact (Nat.mul_div_cancel' (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

/-! ### Nonexistence of equal triples, parity law, benchmarks, and pairwise-sum coprimality -/

/-- No positive integer $DS$-triple has three equal curvatures $[c, c, c]$, since $3$ is not a
perfect square. -/
theorem not_isDSTriple_same (c : ℕ) : ¬ IsDSTriple c c c := by
  intro h
  have h1 : IsDSTriple 1 1 1 := (isDSTriple_mul_iff h.pos₁).mp (by simpa using h)
  have hsq : IsSquare 3 := by simpa [dsQuadSum_def] using h1.isSquare_dsQuadSum
  exact Nat.prime_three.not_isSquare hsq

/-- No primitive $DS$-triple has three equal curvatures $[c, c, c]$. -/
theorem not_isPrimitiveDSTriple_same (c : ℕ) : ¬ IsPrimitiveDSTriple c c c :=
  fun h ↦ not_isDSTriple_same c h.isDSTriple

private theorem sq_mod_four (q : ℕ) : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := by
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left
    have hq : q = 2 * (q / 2) := by omega
    rw [hq]
    ring_nf
    omega
  · right
    have hq : q = 2 * (q / 2) + 1 := by omega
    rw [hq]
    ring_nf
    omega

/-- The three curvatures of a $DS$-triple cannot all be odd, since otherwise
$c_1 c_2 + c_1 c_3 + c_2 c_3 \equiv 3 \pmod{4}$ could not be a square. -/
theorem IsDSTriple.not_all_odd {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    ¬ (Odd c₁ ∧ Odd c₂ ∧ Odd c₃) := by
  rintro ⟨⟨k₁, rfl⟩, ⟨k₂, rfl⟩, ⟨k₃, rfl⟩⟩
  rcases h.isSquare_dsQuadSum with ⟨q, hq⟩
  have hmod : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := sq_mod_four q
  have hexp : dsQuadSum (2 * k₁ + 1) (2 * k₂ + 1) (2 * k₃ + 1) =
      4 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃ + k₁ + k₂ + k₃) + 3 := by
    rw [dsQuadSum_def]
    ring
  rw [hexp, ← sq] at hq
  omega

/-- The three curvatures of a primitive $DS$-triple cannot all be even. -/
theorem IsPrimitiveDSTriple.not_all_even {c₁ c₂ c₃ : ℕ} (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    ¬ (Even c₁ ∧ Even c₂ ∧ Even c₃) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hdvd : 2 ∣ (c₁.gcd c₂).gcd c₃ :=
    Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp h₁) (even_iff_two_dvd.mp h₂))
      (even_iff_two_dvd.mp h₃)
  rw [h.gcd_eq_one] at hdvd
  omega

private theorem even_sum_mod_four_eq_zero {a b c : ℕ} (hsq : IsSquare (dsQuadSum a b c))
    (ha : Odd a) (hb : Even b) (hc : Even c) : (b + c) % 4 = 0 := by
  rcases ha with ⟨k₁, rfl⟩
  rcases hb with ⟨k₂, rfl⟩
  rcases hc with ⟨k₃, rfl⟩
  rcases hsq with ⟨q, hq⟩
  have hmod : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := sq_mod_four q
  have hexp : dsQuadSum (2 * k₁ + 1) (k₂ + k₂) (k₃ + k₃) =
      4 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃) + ((k₂ + k₂) + (k₃ + k₃)) := by
    rw [dsQuadSum_def]
    ring
  rw [hexp, ← sq] at hq
  omega

private theorem odd_sum_mod_four_eq_two {a b c : ℕ} (hsq : IsSquare (dsQuadSum a b c))
    (ha : Even a) (hb : Odd b) (hc : Odd c) : (b + c) % 4 = 2 := by
  rcases ha with ⟨k₁, rfl⟩
  rcases hb with ⟨k₂, rfl⟩
  rcases hc with ⟨k₃, rfl⟩
  rcases hsq with ⟨q, hq⟩
  have hmod : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := sq_mod_four q
  have hexp : dsQuadSum (k₁ + k₁) (2 * k₂ + 1) (2 * k₃ + 1) =
      4 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃ + k₁) + ((2 * k₂ + 1) + (2 * k₃ + 1)) - 1 := by
    have hring : dsQuadSum (k₁ + k₁) (2 * k₂ + 1) (2 * k₃ + 1) + 1 =
        4 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃ + k₁) + ((2 * k₂ + 1) + (2 * k₃ + 1)) := by
      rw [dsQuadSum_def]
      ring
    omega
  rw [hexp, ← sq] at hq
  omega

/-- Modulo-$4$ parity classification for any primitive $DS$-triple $(c_1, c_2, c_3)$:
either (i) two curvatures are even and one is odd with the two even curvatures summing to
$0 \pmod{4}$, or (ii) two curvatures are odd and one is even with the two odd curvatures summing
to $2 \pmod{4}$. -/
theorem IsPrimitiveDSTriple.parity_cases {c₁ c₂ c₃ : ℕ} (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    ((Odd c₁ ∧ Even c₂ ∧ Even c₃ ∧ (c₂ + c₃) % 4 = 0) ∨
      (Even c₁ ∧ Odd c₂ ∧ Even c₃ ∧ (c₁ + c₃) % 4 = 0) ∨
      (Even c₁ ∧ Even c₂ ∧ Odd c₃ ∧ (c₁ + c₂) % 4 = 0)) ∨
    ((Even c₁ ∧ Odd c₂ ∧ Odd c₃ ∧ (c₂ + c₃) % 4 = 2) ∨
      (Odd c₁ ∧ Even c₂ ∧ Odd c₃ ∧ (c₁ + c₃) % 4 = 2) ∨
      (Odd c₁ ∧ Odd c₂ ∧ Even c₃ ∧ (c₁ + c₂) % 4 = 2)) := by
  have hsq := h.isDSTriple.isSquare_dsQuadSum
  have hsq₁₂ : IsSquare (dsQuadSum c₂ c₁ c₃) := by rwa [dsQuadSum_comm₁₂]
  have hsq₁₃ : IsSquare (dsQuadSum c₃ c₁ c₂) := by rwa [dsQuadSum_comm₂₃, dsQuadSum_comm₁₃]
  rcases Nat.even_or_odd c₁ with h₁ | h₁ <;>
    rcases Nat.even_or_odd c₂ with h₂ | h₂ <;>
    rcases Nat.even_or_odd c₃ with h₃ | h₃
  · exact False.elim (h.not_all_even ⟨h₁, h₂, h₃⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨h₁, h₂, h₃, even_sum_mod_four_eq_zero hsq₁₃ h₃ h₁ h₂⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨h₁, h₂, h₃, even_sum_mod_four_eq_zero hsq₁₂ h₂ h₁ h₃⟩))
  · exact Or.inr (Or.inl ⟨h₁, h₂, h₃, odd_sum_mod_four_eq_two hsq h₁ h₂ h₃⟩)
  · exact Or.inl (Or.inl ⟨h₁, h₂, h₃, even_sum_mod_four_eq_zero hsq h₁ h₂ h₃⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃, odd_sum_mod_four_eq_two hsq₁₂ h₂ h₁ h₃⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, h₃, odd_sum_mod_four_eq_two hsq₁₃ h₃ h₁ h₂⟩))
  · exact False.elim (h.isDSTriple.not_all_odd ⟨h₁, h₂, h₃⟩)

private theorem benchmark_eval {c₁ c₂ c₃ q : ℕ} {cm cp : ℤ}
    (hc₁ : 0 < c₁) (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2)
    (hgcd : (c₁.gcd c₂).gcd c₃ = 1)
    (hcm : (c₁ : ℤ) + c₂ + c₃ - 2 * (q : ℤ) = cm)
    (hcp : (c₁ : ℤ) + c₂ + c₃ + 2 * (q : ℤ) = cp) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ∧ dsRoot c₁ c₂ c₃ = q ∧
      fourthCurvatureMinus c₁ c₂ c₃ = cm ∧ fourthCurvaturePlus c₁ c₂ c₃ = cp :=
  ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hc₁ h₁₂ h₂₃ hq hgcd,
    dsRoot_eq_of_dsQuadSum_eq_sq hq,
    (fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq).trans hcm,
    (fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq).trans hcp⟩

/-- Concrete primitive $DS$-triple benchmark $[2, 3, 6]$ with $q = 6$, $c_{4,-} = -1$,
$c_{4,+} = 23$, and two even entries summing to $8 \equiv 0 \pmod{4}$. -/
theorem isPrimitiveDSTriple_2_3_6 :
    IsPrimitiveDSTriple 2 3 6 ∧ dsRoot 2 3 6 = 6 ∧
      fourthCurvatureMinus 2 3 6 = -1 ∧ fourthCurvaturePlus 2 3 6 = 23 ∧
      Even 2 ∧ Odd 3 ∧ Even 6 ∧ (2 + 6) % 4 = 0 := by
  have hb := benchmark_eval (c₁ := 2) (c₂ := 3) (c₃ := 6) (q := 6) (cm := -1) (cp := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, by decide⟩

/-- Concrete primitive $DS$-triple benchmark $[2, 2, 3]$ with $q = 4$, $c_{4,-} = -1$,
$c_{4,+} = 15$, and two even entries summing to $4 \equiv 0 \pmod{4}$. -/
theorem isPrimitiveDSTriple_2_2_3 :
    IsPrimitiveDSTriple 2 2 3 ∧ dsRoot 2 2 3 = 4 ∧
      fourthCurvatureMinus 2 2 3 = -1 ∧ fourthCurvaturePlus 2 2 3 = 15 ∧
      Even 2 ∧ Even 2 ∧ Odd 3 ∧ (2 + 2) % 4 = 0 := by
  have hb := benchmark_eval (c₁ := 2) (c₂ := 2) (c₃ := 3) (q := 4) (cm := -1) (cp := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, by decide⟩

/-- Concrete primitive $DS$-triple benchmark $[2, 3, 15]$ with $q = 9$, $c_{4,-} = 2$,
$c_{4,+} = 38$, and two odd entries summing to $18 \equiv 2 \pmod{4}$. -/
theorem isPrimitiveDSTriple_2_3_15 :
    IsPrimitiveDSTriple 2 3 15 ∧ dsRoot 2 3 15 = 9 ∧
      fourthCurvatureMinus 2 3 15 = 2 ∧ fourthCurvaturePlus 2 3 15 = 38 ∧
      Even 2 ∧ Odd 3 ∧ Odd 15 ∧ (3 + 15) % 4 = 2 := by
  have hb := benchmark_eval (c₁ := 2) (c₂ := 3) (c₃ := 15) (q := 9) (cm := 2) (cp := 38)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨7, rfl⟩, by decide⟩

/-- Concrete primitive $DS$-triple benchmark $[25, 25, 48]$ with $q = 55$, $c_{4,-} = -12$,
$c_{4,+} = 208$, and two odd entries summing to $50 \equiv 2 \pmod{4}$. -/
theorem isPrimitiveDSTriple_25_25_48 :
    IsPrimitiveDSTriple 25 25 48 ∧ dsRoot 25 25 48 = 55 ∧
      fourthCurvatureMinus 25 25 48 = -12 ∧ fourthCurvaturePlus 25 25 48 = 208 ∧
      Odd 25 ∧ Odd 25 ∧ Even 48 ∧ (25 + 25) % 4 = 2 := by
  have hb := benchmark_eval (c₁ := 25) (c₂ := 25) (c₃ := 48) (q := 55) (cm := -12) (cp := 208)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ⟨12, rfl⟩, ⟨12, rfl⟩, ⟨24, rfl⟩, by decide⟩

/-- For any primitive $DS$-triple $(c_1, c_2, c_3)$, the pairwise sums $c_1 + c_2$, $c_1 + c_3$,
and $c_2 + c_3$ have greatest common divisor $1$. -/
theorem IsPrimitiveDSTriple.gcd_pairwise_sums_eq_one {c₁ c₂ c₃ : ℕ}
    (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    ((c₁ + c₂).gcd (c₁ + c₃)).gcd (c₂ + c₃) = 1 := by
  set g := ((c₁ + c₂).gcd (c₁ + c₃)).gcd (c₂ + c₃)
  have hg₁₂ : g ∣ c₁ + c₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg₁₃ : g ∣ c₁ + c₃ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg₂₃ : g ∣ c₂ + c₃ := Nat.gcd_dvd_right _ _
  have dvd_two_mul : ∀ {x y z : ℕ}, g ∣ x + y → g ∣ x + z → g ∣ y + z → g ∣ 2 * x := by
    intro x y z hxy hxz hyz
    have hsum : g ∣ 2 * x + (y + z) := by
      rw [show 2 * x + (y + z) = (x + y) + (x + z) by ring]
      exact dvd_add hxy hxz
    exact (Nat.dvd_add_left hyz).mp hsum
  have h2c₁ : g ∣ 2 * c₁ := dvd_two_mul hg₁₂ hg₁₃ hg₂₃
  have h2c₂ : g ∣ 2 * c₂ := dvd_two_mul (by rwa [add_comm]) hg₂₃ hg₁₃
  have h2c₃ : g ∣ 2 * c₃ := dvd_two_mul (by rwa [add_comm]) (by rwa [add_comm]) hg₁₂
  have hg_dvd_two : g ∣ 2 := by
    have hdvd : g ∣ ((2 * c₁).gcd (2 * c₂)).gcd (2 * c₃) :=
      Nat.dvd_gcd (Nat.dvd_gcd h2c₁ h2c₂) h2c₃
    rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at hdvd
  have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg_dvd_two
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.add_pos_left h.isDSTriple.pos₂ _)
  have hg_cases : g = 1 ∨ g = 2 := by omega
  rcases hg_cases with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hg₁₂ hg₁₃
    rcases hg₁₂ with ⟨a, ha⟩
    rcases hg₁₃ with ⟨b, hb⟩
    have hnot_even := h.not_all_even
    have hnot_odd := h.isDSTriple.not_all_odd
    rw [Nat.even_iff, Nat.even_iff, Nat.even_iff] at hnot_even
    rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff] at hnot_odd
    omega

/-- Converse greatest common divisor implication: for any natural numbers $c_1, c_2, c_3$, if
$\gcd(c_1 + c_2, c_1 + c_3, c_2 + c_3) = 1$, then $\gcd(c_1, c_2, c_3) = 1$. -/
theorem gcd_eq_one_of_gcd_pairwise_sums_eq_one {c₁ c₂ c₃ : ℕ}
    (h : ((c₁ + c₂).gcd (c₁ + c₃)).gcd (c₂ + c₃) = 1) :
    (c₁.gcd c₂).gcd c₃ = 1 := by
  set d := (c₁.gcd c₂).gcd c₃
  have hd₁ : d ∣ c₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hd₂ : d ∣ c₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd₃ : d ∣ c₃ := Nat.gcd_dvd_right _ _
  have hd : d ∣ ((c₁ + c₂).gcd (c₁ + c₃)).gcd (c₂ + c₃) :=
    Nat.dvd_gcd (Nat.dvd_gcd (dvd_add hd₁ hd₂) (dvd_add hd₁ hd₃)) (dvd_add hd₂ hd₃)
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

/-! ### Ordering decomposition and distinct-curvature trichotomy -/

/-- Every $DS$-triple falls into one of three mutually exclusive ordering types:
$[c, c, d]$ with $c < d$, $[c, d, d]$ with $c < d$, or strictly increasing $c_1 < c_2 < c_3$. -/
theorem IsDSTriple.eq_or_strict_cases {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃) :
    (c₁ = c₂ ∧ c₂ < c₃) ∨ (c₁ < c₂ ∧ c₂ = c₃) ∨ (c₁ < c₂ ∧ c₂ < c₃) := by
  rcases lt_or_eq_of_le h.le₁₂ with h₁₂ | rfl
  · rcases lt_or_eq_of_le h.le₂₃ with h₂₃ | rfl
    · exact Or.inr (Or.inr ⟨h₁₂, h₂₃⟩)
    · exact Or.inr (Or.inl ⟨h₁₂, rfl⟩)
  · rcases lt_or_eq_of_le h.le₂₃ with h₂₃ | rfl
    · exact Or.inl ⟨rfl, h₂₃⟩
    · exact False.elim (not_isDSTriple_same c₁ h)

/-- Every primitive $DS$-triple has curvature pattern $[c, c, d]$ ($c < d$), $[c, d, d]$ ($c < d$),
or strictly increasing $c_1 < c_2 < c_3$. -/
theorem IsPrimitiveDSTriple.eq_or_strict_cases {c₁ c₂ c₃ : ℕ}
    (h : IsPrimitiveDSTriple c₁ c₂ c₃) :
    (c₁ = c₂ ∧ c₂ < c₃) ∨ (c₁ < c₂ ∧ c₂ = c₃) ∨ (c₁ < c₂ ∧ c₂ < c₃) :=
  h.isDSTriple.eq_or_strict_cases

/-- Elementary strict lower bound $2 c_1^2 + c_2^2 < c_1 c_2 + c_1 c_3 + c_2 c_3$ for strictly
increasing positive integers $0 < c_1 < c_2 < c_3$. -/
theorem two_mul_sq_add_sq_lt_dsQuadSum {c₁ c₂ c₃ : ℕ} (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂)
    (h₂₃ : c₂ < c₃) :
    2 * c₁ ^ 2 + c₂ ^ 2 < dsQuadSum c₁ c₂ c₃ := by
  have h1 : c₁ ^ 2 < c₁ * c₂ := by
    simpa [sq] using Nat.mul_lt_mul_of_pos_left h₁₂ hc₁
  have h2 : c₁ ^ 2 < c₁ * c₃ := by
    simpa [sq] using Nat.mul_lt_mul_of_pos_left (h₁₂.trans h₂₃) hc₁
  have h3 : c₂ ^ 2 < c₂ * c₃ := by
    simpa [sq] using Nat.mul_lt_mul_of_pos_left h₂₃ (hc₁.trans h₁₂)
  rw [dsQuadSum_def]
  omega

/-- Strict lower bound $\sqrt{2 c_1^2 + c_2^2} < q$ for any $DS$-triple with strictly increasing
curvatures $c_1 < c_2 < c_3$. -/
theorem IsDSTriple.sqrt_two_mul_sq_add_sq_lt_dsRoot {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃)
    (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃) :
    Real.sqrt (2 * (c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2) < (dsRoot c₁ c₂ c₃ : ℝ) := by
  rw [← h.real_sqrt_dsQuadSum]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hlt : (2 * c₁ ^ 2 + c₂ ^ 2 : ℕ) < dsQuadSum c₁ c₂ c₃ :=
    two_mul_sq_add_sq_lt_dsQuadSum h.pos₁ h₁₂ h₂₃
  exact_mod_cast hlt

/-- Three-case comparison between $q = \mathrm{dsRoot}(c_1, c_2, c_3)$ and $c_3$ for a $DS$-triple
with distinct curvatures $c_1 < c_2 < c_3$: either $q = c_3$, $\sqrt{2 c_1^2 + c_2^2} < q < c_3$,
or $c_3 < q$. -/
theorem IsDSTriple.distinct_trichotomy {c₁ c₂ c₃ : ℕ} (h : IsDSTriple c₁ c₂ c₃)
    (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃) :
    dsRoot c₁ c₂ c₃ = c₃ ∨
      (Real.sqrt (2 * (c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2) < (dsRoot c₁ c₂ c₃ : ℝ) ∧
        dsRoot c₁ c₂ c₃ < c₃) ∨
      c₃ < dsRoot c₁ c₂ c₃ := by
  rcases lt_trichotomy (dsRoot c₁ c₂ c₃) c₃ with hlt | heq | hgt
  · exact Or.inr (Or.inl ⟨h.sqrt_two_mul_sq_add_sq_lt_dsRoot h₁₂ h₂₃, hlt⟩)
  · exact Or.inl heq
  · exact Or.inr (Or.inr hgt)

/-- Distinct-curvature benchmark $[2, 3, 6]$ illustrating the equality regime $q = c_3 = 6$. -/
theorem distinct_case_i_2_3_6 :
    IsPrimitiveDSTriple 2 3 6 ∧ 2 < 3 ∧ 3 < 6 ∧ dsRoot 2 3 6 = 6 :=
  ⟨by decide, by decide, by decide, isPrimitiveDSTriple_2_3_6.2.1⟩

/-- Distinct-curvature benchmark $[1, 4, 9]$ illustrating the intermediate regime
$\sqrt{2 c_1^2 + c_2^2} < q < c_3$ with $q = 7 < 9$ and $c_{4,-} = 0$. -/
theorem distinct_case_ii_1_4_9 :
    IsPrimitiveDSTriple 1 4 9 ∧ 1 < 4 ∧ 4 < 9 ∧ dsRoot 1 4 9 = 7 ∧
      fourthCurvatureMinus 1 4 9 = 0 ∧ fourthCurvaturePlus 1 4 9 = 28 ∧
      Real.sqrt (2 * (1 : ℝ) ^ 2 + (4 : ℝ) ^ 2) < (dsRoot 1 4 9 : ℝ) ∧
      dsRoot 1 4 9 < 9 := by
  have hb := benchmark_eval (c₁ := 1) (c₂ := 4) (c₃ := 9) (q := 7) (cm := 0) (cp := 28)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt : Real.sqrt (2 * (1 : ℝ) ^ 2 + (4 : ℝ) ^ 2) < (dsRoot 1 4 9 : ℝ) := by
    simpa using hb.1.isDSTriple.sqrt_two_mul_sq_add_sq_lt_dsRoot (by decide) (by decide)
  refine ⟨hb.1, by decide, by decide, hb.2.1, hb.2.2.1, hb.2.2.2, hlt, ?_⟩
  rw [hb.2.1]
  decide

/-- Distinct-curvature benchmark $[3, 6, 7]$ illustrating the upper regime $c_3 < q$ with
$7 < 9 = q$, $c_{4,-} = -2$, and $c_{4,+} = 34$. -/
theorem distinct_case_iii_3_6_7 :
    IsPrimitiveDSTriple 3 6 7 ∧ 3 < 6 ∧ 6 < 7 ∧ dsRoot 3 6 7 = 9 ∧
      fourthCurvatureMinus 3 6 7 = -2 ∧ fourthCurvaturePlus 3 6 7 = 34 ∧
      7 < dsRoot 3 6 7 := by
  have hb := benchmark_eval (c₁ := 3) (c₂ := 6) (c₃ := 7) (q := 9) (cm := -2) (cp := 34)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hb.1, by decide, by decide, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
  rw [hb.2.1]
  decide

end Papers.arxiv_2503_08631

end
