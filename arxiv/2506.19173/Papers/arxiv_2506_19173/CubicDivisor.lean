module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamal Agbanwa, "A Closed-Form Symbolic
   Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$", arXiv:2506.19173 (v1),
   https://arxiv.org/abs/2506.19173v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_19173.QuadraticDivisor

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Divisor-Radical Parameterization and Combinatorial Identities

Formalizes the cubic divisor-radical parameterization, Theorem 3.1 (divisor-radical part),
completeness for differences of two cubes, coupled quadratic reduction, Hardy–Ramanujan taxicab
examples, divisor positivity and nonnegativity bounds, Conjecture 2 (`n = 3`) sharpness
counterexamples, and Figure 2 Pascal's triangle binomial difference identities from Jamal Agbanwa,
*A Closed-Form Symbolic Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$* (`arXiv:2506.19173v1`).

## Main declarations

- **Divisor-radical parameterization**:
  `Papers.arxiv_2506_19173.cubicDisc`, `Papers.arxiv_2506_19173.cubicDisc_def`,
  `Papers.arxiv_2506_19173.cubicParamC`, `Papers.arxiv_2506_19173.cubicParamC_def`,
  `Papers.arxiv_2506_19173.cubicParamA`, `Papers.arxiv_2506_19173.cubicParamA_def`,
  `Papers.arxiv_2506_19173.cubicParamCPlus`, `Papers.arxiv_2506_19173.cubicParamCPlus_def`,
  `Papers.arxiv_2506_19173.cubicParamCMinus`, `Papers.arxiv_2506_19173.cubicParamCMinus_def`,
  `Papers.arxiv_2506_19173.cubicParamAPlus`, `Papers.arxiv_2506_19173.cubicParamAPlus_def`,
  `Papers.arxiv_2506_19173.cubicParamAMinus`, `Papers.arxiv_2506_19173.cubicParamAMinus_def`.
- **Pascal's triangle & quadratic reductions**:
  `Papers.arxiv_2506_19173.binomial_diff_pow`,
  `Papers.arxiv_2506_19173.cubic_pascal_identity`,
  `Papers.arxiv_2506_19173.cubic_division_reduction`,
  `Papers.arxiv_2506_19173.pascal_triangle_rows_0_to_3`,
  `Papers.arxiv_2506_19173.pascal_row2_diff_identity`,
  `Papers.arxiv_2506_19173.pascal_row3_diff_identity`,
  `Papers.arxiv_2506_19173.cubicParamC_quadratic`,
  `Papers.arxiv_2506_19173.cubicParamA_cube`,
  `Papers.arxiv_2506_19173.cubicParam_disc_root_identity`,
  `Papers.arxiv_2506_19173.cubicParamA_unique_of_cube_eq`,
  `Papers.arxiv_2506_19173.cubicParam_sum_cubes`,
  `Papers.arxiv_2506_19173.cubicParamPlus_sum_cubes`,
  `Papers.arxiv_2506_19173.cubicParamMinus_sum_cubes`,
  `Papers.arxiv_2506_19173.theorem_3_1_divisor_real`,
  `Papers.arxiv_2506_19173.cubicParam_complete`,
  `Papers.arxiv_2506_19173.cubicParamPlus_complete`,
  `Papers.arxiv_2506_19173.coupled_quadratic_iff_equal_cubes`,
  `Papers.arxiv_2506_19173.coupled_quadratic_3_9_iff`.
- **Taxicab instances & source arithmetic notes**:
  `Papers.arxiv_2506_19173.hardy_ramanujan_plus_example`,
  `Papers.arxiv_2506_19173.hardy_ramanujan_minus_example`,
  `Papers.arxiv_2506_19173.erratum_hardy_ramanujan_minus_sum`,
  `Papers.arxiv_2506_19173.erratum_discriminant_999`.
- **Divisor bounds, sign analysis & sharpness counterexamples**:
  `Papers.arxiv_2506_19173.cubicDisc_nonneg_iff`,
  `Papers.arxiv_2506_19173.cubicParamCPlus_pos_iff_cube_lt`,
  `Papers.arxiv_2506_19173.cubicParamCPlus_pos_iff_lt_rpow`,
  `Papers.arxiv_2506_19173.cubicParamCPlus_nonneg_iff_le_rpow`,
  `Papers.arxiv_2506_19173.cubicDisc_pos_of_le_rpow`,
  `Papers.arxiv_2506_19173.cubicParamCMinus_neg`,
  `Papers.arxiv_2506_19173.cubicParamC_pos_iff`,
  `Papers.arxiv_2506_19173.cubicParamA_pos_of_cubicParamC_pos`,
  `Papers.arxiv_2506_19173.cubic_int_pos_imp_lt_rpow`,
  `Papers.arxiv_2506_19173.cubicParamIntCPlus_pos_iff_lt_rpow`,
  `Papers.arxiv_2506_19173.cubic_four_pos_iff_lt_rpow`,
  `Papers.arxiv_2506_19173.not_rat_cubicParamCPlus_999_1`,
  `Papers.arxiv_2506_19173.cubic_neg_C_counterexample_1729`,
  `Papers.arxiv_2506_19173.cubicDisc_eq_sq_of_int_diff`.

## Source correspondence

- `main.tex` (`arXiv:2506.19173v1`):
  Section 2.2 ($n = 3$ divisor-radical parameterization, Hardy–Ramanujan examples, completeness for
  two-way differences of cubes, and coupled quadratic equation), Theorem 3.1 (divisor-radical
  part), Conjecture 2 ($n = 3$ cube-root divisor bound), Heuristic on Divisor Bounds for Integer
  Solutions, Combinatorial insights, and Figure 2 (Pascal's triangle diagram for $n = 2, 3$).

## Formalization Notes

- For $\Delta_3 = 999$ and $(r_{3,1}, r_{3,2}) = (3, 9)$, the negative-branch evaluation yields
  $(-9)^3 + (-10)^3 = (-12)^3 + (-1)^3 = -1729$ rather than $1729$
  (`erratum_hardy_ramanujan_minus_sum`).
- For $\Delta_3 = 999$, the discriminants $t_{3,1}^2$ at $r_{3,1} = 3$ and $t_{3,2}^2$ at
  $r_{3,2} = 9$ equal $35721 = 189^2$ and $88209 = 297^2$ respectively, rather than $189$ and
  $297$ (`erratum_discriminant_999`).
-/

public section

namespace Papers.arxiv_2506_19173

/-! ### Divisor-radical parameterization definitions -/

/-- Discriminant $12 \Delta r - 3 r^4$ of the cubic-divisor quadratic reduction. -/
@[expose] def cubicDisc (Δ r : ℝ) : ℝ := 12 * Δ * r - 3 * r ^ 4

/-- Unfolding lemma for `cubicDisc`. -/
theorem cubicDisc_def (Δ r : ℝ) : cubicDisc Δ r = 12 * Δ * r - 3 * r ^ 4 := rfl

/-- Signed radical root $(-3 r^2 + s \sqrt{12 \Delta r - 3 r^4}) / (6 r)$ for $C$ or $B$. -/
@[expose] noncomputable def cubicParamC (s Δ r : ℝ) : ℝ :=
  (-3 * r ^ 2 + s * Real.sqrt (cubicDisc Δ r)) / (6 * r)

/-- Unfolding lemma for `cubicParamC`. -/
theorem cubicParamC_def (s Δ r : ℝ) :
    cubicParamC s Δ r = (-3 * r ^ 2 + s * Real.sqrt (cubicDisc Δ r)) / (6 * r) := rfl

/-- Companion cubic parameter $A = C + r$ (or $D = B + r$). -/
@[expose] noncomputable def cubicParamA (s Δ r : ℝ) : ℝ := cubicParamC s Δ r + r

/-- Unfolding lemma for `cubicParamA`. -/
theorem cubicParamA_def (s Δ r : ℝ) : cubicParamA s Δ r = cubicParamC s Δ r + r := rfl

/-- Positive-branch radical parameter $C_1$ for a cubic divisor. -/
@[expose] noncomputable def cubicParamCPlus (Δ r : ℝ) : ℝ := cubicParamC 1 Δ r

/-- Unfolding lemma for `cubicParamCPlus`. -/
theorem cubicParamCPlus_def (Δ r : ℝ) : cubicParamCPlus Δ r = cubicParamC 1 Δ r := rfl

/-- Negative-branch radical parameter $C_2$ for a cubic divisor. -/
@[expose] noncomputable def cubicParamCMinus (Δ r : ℝ) : ℝ := cubicParamC (-1) Δ r

/-- Unfolding lemma for `cubicParamCMinus`. -/
theorem cubicParamCMinus_def (Δ r : ℝ) : cubicParamCMinus Δ r = cubicParamC (-1) Δ r := rfl

/-- Positive-branch companion parameter $A_1 = C_1 + r$ for a cubic divisor. -/
@[expose] noncomputable def cubicParamAPlus (Δ r : ℝ) : ℝ := cubicParamA 1 Δ r

/-- Unfolding lemma for `cubicParamAPlus`. -/
theorem cubicParamAPlus_def (Δ r : ℝ) : cubicParamAPlus Δ r = cubicParamA 1 Δ r := rfl

/-- Negative-branch companion parameter $A_2 = C_2 + r$ for a cubic divisor. -/
@[expose] noncomputable def cubicParamAMinus (Δ r : ℝ) : ℝ := cubicParamA (-1) Δ r

/-- Unfolding lemma for `cubicParamAMinus`. -/
theorem cubicParamAMinus_def (Δ r : ℝ) : cubicParamAMinus Δ r = cubicParamA (-1) Δ r := rfl

/-! ### Pascal's triangle binomial difference and cubic identities -/

/-- Pascal's triangle binomial difference identity $(C + r)^n - C^n$ over a commutative ring. -/
theorem binomial_diff_pow {R : Type*} [CommRing R] (C r : R) (n : ℕ) :
    (C + r) ^ n - C ^ n =
      ∑ k ∈ Finset.range n, (n.choose k : R) * C ^ k * r ^ (n - k) := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Equivalence between the reduced cubic-divisor quadratic relation and the shifted cube
identity $(C + r)^3 = \Delta + C^3$ over $\mathbb{Z}$. -/
theorem cubic_pascal_identity (C r Δ : ℤ) :
    (3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 = Δ ↔
      C ^ 3 + 3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 = Δ + C ^ 3) ∧
    (3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 = Δ ↔ (C + r) ^ 3 = Δ + C ^ 3) := by
  have hcube : (C + r) ^ 3 = C ^ 3 + 3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 := by ring
  rw [hcube]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Clearing the denominator in $C = (\Delta - r^3) / (3 r (r + C))$ yields the quadratic
relation $3 r C^2 + 3 r^2 C + r^3 = \Delta$. -/
theorem cubic_division_reduction {C r Δ : ℝ} (hr : r ≠ 0) (hrc : r + C ≠ 0) :
    C = (Δ - r ^ 3) / (3 * r * (r + C)) ↔ 3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 = Δ := by
  have hden : 3 * r * (r + C) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) hrc
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linear_combination h

/-- Rows $0$ through $3$ of Pascal's triangle as lists of binomial coefficients. -/
theorem pascal_triangle_rows_0_to_3 :
    (List.range 1).map (Nat.choose 0) = [1] ∧
    (List.range 2).map (Nat.choose 1) = [1, 1] ∧
    (List.range 3).map (Nat.choose 2) = [1, 2, 1] ∧
    (List.range 4).map (Nat.choose 3) = [1, 3, 3, 1] := by
  decide

/-- Row-$2$ binomial difference identity $(C + r)^2 = C^2 + \Delta \iff 2 r C + r^2 = \Delta$
from Pascal's triangle over a commutative ring. -/
theorem pascal_row2_diff_identity {R : Type*} [CommRing R] (C r Δ : R) :
    (C + r) ^ 2 = C ^ 2 + Δ ↔ 2 * r * C + r ^ 2 = Δ := by
  have h : (C + r) ^ 2 = C ^ 2 + (2 * r * C + r ^ 2) := by ring
  rw [h]
  constructor <;> intro hEq <;> linear_combination hEq

/-- Row-$3$ binomial difference identity
$(C + r)^3 = C^3 + \Delta \iff 3 r C^2 + 3 r^2 C + r^3 = \Delta$ from Pascal's triangle over a
commutative ring. -/
theorem pascal_row3_diff_identity {R : Type*} [CommRing R] (C r Δ : R) :
    (C + r) ^ 3 = C ^ 3 + Δ ↔ 3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3 = Δ := by
  have h : (C + r) ^ 3 = C ^ 3 + (3 * r * C ^ 2 + 3 * r ^ 2 * C + r ^ 3) := by ring
  rw [h]
  constructor <;> intro hEq <;> linear_combination hEq

/-! ### Quadratic roots and equal-sum-of-cubes parameterization -/

/-- For $s \in \{1, -1\}$ and nonnegative discriminant, `cubicParamC s Δ r` solves the
quadratic equation $3 r C^2 + 3 r^2 C + r^3 = \Delta$. -/
theorem cubicParamC_quadratic {s Δ r : ℝ} (hr : r ≠ 0) (hs : s = 1 ∨ s = -1)
    (hdisc : 0 ≤ cubicDisc Δ r) :
    3 * r * (cubicParamC s Δ r) ^ 2 + 3 * r ^ 2 * cubicParamC s Δ r + r ^ 3 = Δ := by
  rw [cubicParamC_def]
  set d := Real.sqrt (cubicDisc Δ r)
  have hsq : d ^ 2 = 12 * Δ * r - 3 * r ^ 4 := by
    rw [← cubicDisc_def]
    exact Real.sq_sqrt hdisc
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  calc
    3 * r * ((-3 * r ^ 2 + s * d) / (6 * r)) ^ 2 +
        3 * r ^ 2 * ((-3 * r ^ 2 + s * d) / (6 * r)) + r ^ 3
      = (s ^ 2 * d ^ 2 + 3 * r ^ 4) / (12 * r) := by field_simp; ring
    _ = (1 * (12 * Δ * r - 3 * r ^ 4) + 3 * r ^ 4) / (12 * r) := by rw [hs_sq, hsq]
    _ = Δ := by field_simp; ring

/-- For $s \in \{1, -1\}$ and nonnegative discriminant, `cubicParamA s Δ r` satisfies
$A^3 = C^3 + \Delta$. -/
theorem cubicParamA_cube {s Δ r : ℝ} (hr : r ≠ 0) (hs : s = 1 ∨ s = -1)
    (hdisc : 0 ≤ cubicDisc Δ r) :
    (cubicParamA s Δ r) ^ 3 = (cubicParamC s Δ r) ^ 3 + Δ := by
  rw [cubicParamA_def]
  have hq := cubicParamC_quadratic hr hs hdisc
  linear_combination hq

/-- Algebraic radical root identity over any characteristic-zero field: if
$w^2 = 12 \Delta r - 3 r^4$ and $r \neq 0$, then $C = (-3 r^2 + w) / (6 r)$ satisfies
$(C + r)^3 = C^3 + \Delta$. -/
theorem cubicParam_disc_root_identity {F : Type*} [Field F] [CharZero F] (Δ r w : F)
    (hr : r ≠ 0) (hw : w ^ 2 = 12 * Δ * r - 3 * r ^ 4) :
    let C := (-3 * r ^ 2 + w) / (6 * r)
    (C + r) ^ 3 = C ^ 3 + Δ := by
  intro C
  dsimp [C]
  calc
    ((-3 * r ^ 2 + w) / (6 * r) + r) ^ 3
      = ((-3 * r ^ 2 + w) / (6 * r)) ^ 3 +
          (w ^ 2 + 3 * r ^ 4) / (12 * r) := by field_simp; ring
    _ = ((-3 * r ^ 2 + w) / (6 * r)) ^ 3 +
          ((12 * Δ * r - 3 * r ^ 4) + 3 * r ^ 4) / (12 * r) := by rw [hw]
    _ = ((-3 * r ^ 2 + w) / (6 * r)) ^ 3 + Δ := by field_simp; ring

/-- Over $\mathbb{R}$, the cube identity $A^3 = C^3 + \Delta$ uniquely determines
$A = \mathrm{cubicParamA}\,s\,\Delta\,r$. -/
theorem cubicParamA_unique_of_cube_eq {s Δ r A : ℝ} (hr : r ≠ 0) (hs : s = 1 ∨ s = -1)
    (hdisc : 0 ≤ cubicDisc Δ r) (hA : A ^ 3 = (cubicParamC s Δ r) ^ 3 + Δ) :
    A = cubicParamA s Δ r := by
  set A₀ := cubicParamA s Δ r
  have hA₀ : A₀ ^ 3 = (cubicParamC s Δ r) ^ 3 + Δ := cubicParamA_cube hr hs hdisc
  have hdiff : (A - A₀) * ((2 * A + A₀) ^ 2 + 3 * A₀ ^ 2) = 0 := by
    calc
      (A - A₀) * ((2 * A + A₀) ^ 2 + 3 * A₀ ^ 2) = 4 * (A ^ 3 - A₀ ^ 3) := by ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · have hsq1 : 0 ≤ (2 * A + A₀) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ A₀ ^ 2 := sq_nonneg _
    have hA₀_zero : A₀ = 0 := by nlinarith
    have hlin : 2 * A + A₀ = 0 := by nlinarith
    linarith

/-- General signed equal-sum-of-cubes identity $A_1^3 + B^3 = C_1^3 + D^3$ generated by
two nonzero divisor parameters $r_1, r_2$ with nonnegative discriminants. -/
theorem cubicParam_sum_cubes {s₁ s₂ Δ r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hd₁ : 0 ≤ cubicDisc Δ r₁) (hd₂ : 0 ≤ cubicDisc Δ r₂) :
    (cubicParamA s₁ Δ r₁) ^ 3 + (cubicParamC s₂ Δ r₂) ^ 3 =
      (cubicParamC s₁ Δ r₁) ^ 3 + (cubicParamA s₂ Δ r₂) ^ 3 := by
  have h₁ := cubicParamA_cube hr₁ hs₁ hd₁
  have h₂ := cubicParamA_cube hr₂ hs₂ hd₂
  linarith

/-- Positive-branch equal-sum-of-cubes identity generated by divisor parameters $r_1, r_2$. -/
theorem cubicParamPlus_sum_cubes {Δ r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hd₁ : 0 ≤ cubicDisc Δ r₁) (hd₂ : 0 ≤ cubicDisc Δ r₂) :
    (cubicParamAPlus Δ r₁) ^ 3 + (cubicParamCPlus Δ r₂) ^ 3 =
      (cubicParamCPlus Δ r₁) ^ 3 + (cubicParamAPlus Δ r₂) ^ 3 := by
  rw [cubicParamAPlus_def, cubicParamCPlus_def, cubicParamCPlus_def, cubicParamAPlus_def]
  exact cubicParam_sum_cubes hr₁ hr₂ (Or.inl rfl) (Or.inl rfl) hd₁ hd₂

/-- Negative-branch equal-sum-of-cubes identity generated by divisor parameters $r_1, r_2$. -/
theorem cubicParamMinus_sum_cubes {Δ r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hd₁ : 0 ≤ cubicDisc Δ r₁) (hd₂ : 0 ≤ cubicDisc Δ r₂) :
    (cubicParamAMinus Δ r₁) ^ 3 + (cubicParamCMinus Δ r₂) ^ 3 =
      (cubicParamCMinus Δ r₁) ^ 3 + (cubicParamAMinus Δ r₂) ^ 3 := by
  rw [cubicParamAMinus_def, cubicParamCMinus_def, cubicParamCMinus_def, cubicParamAMinus_def]
  exact cubicParam_sum_cubes hr₁ hr₂ (Or.inr rfl) (Or.inr rfl) hd₁ hd₂

/-- First half of Theorem 3.1 (divisor-radical parameterization for $n = 3$): for positive
integer divisors $r_1, r_2$ of $\Delta > 0$ satisfying $r_i^3 \le 4 \Delta$ and branch signs
$s_1, s_2 \in \{1, -1\}$, the radical parameters satisfy $A_i^3 = C_i^3 + \Delta$ and
$A_1^3 + B^3 = C_1^3 + D^3$. -/
theorem theorem_3_1_divisor_real {Δ r₁ r₂ : ℤ} {s₁ s₂ : ℝ} (hΔ : 0 < Δ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hd₁ : r₁ ∣ Δ) (hd₂ : r₂ ∣ Δ)
    (hb₁ : r₁ ^ 3 ≤ 4 * Δ) (hb₂ : r₂ ^ 3 ≤ 4 * Δ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (cubicParamA s₁ Δ r₁) ^ 3 = (cubicParamC s₁ Δ r₁) ^ 3 + Δ ∧
    (cubicParamA s₂ Δ r₂) ^ 3 = (cubicParamC s₂ Δ r₂) ^ 3 + Δ ∧
    IsEqualPowerSumReal 3 (cubicParamA s₁ Δ r₁) (cubicParamC s₂ Δ r₂)
      (cubicParamC s₁ Δ r₁) (cubicParamA s₂ Δ r₂) := by
  obtain ⟨q₁, hq₁⟩ := hd₁
  obtain ⟨q₂, hq₂⟩ := hd₂
  have hq₁_pos : 0 < q₁ := by nlinarith
  have hq₂_pos : 0 < q₂ := by nlinarith
  have hr₁R : (0 : ℝ) < (r₁ : ℝ) := Int.cast_pos.mpr hr₁
  have hr₂R : (0 : ℝ) < (r₂ : ℝ) := Int.cast_pos.mpr hr₂
  have hdisc₁ : 0 ≤ cubicDisc Δ r₁ := by
    rw [cubicDisc_def]
    have hq₁R : (Δ : ℝ) = (r₁ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₁
    have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := Int.cast_pos.mpr hq₁_pos
    have hb₁R : (r₁ : ℝ) ^ 3 ≤ 4 * (Δ : ℝ) := by exact_mod_cast hb₁
    rw [hq₁R] at hb₁R ⊢
    nlinarith [sq_nonneg (r₁ : ℝ)]
  have hdisc₂ : 0 ≤ cubicDisc Δ r₂ := by
    rw [cubicDisc_def]
    have hq₂R : (Δ : ℝ) = (r₂ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂
    have hq₂R_pos : (0 : ℝ) < (q₂ : ℝ) := Int.cast_pos.mpr hq₂_pos
    have hb₂R : (r₂ : ℝ) ^ 3 ≤ 4 * (Δ : ℝ) := by exact_mod_cast hb₂
    rw [hq₂R] at hb₂R ⊢
    nlinarith [sq_nonneg (r₂ : ℝ)]
  refine ⟨cubicParamA_cube hr₁R.ne' hs₁ hdisc₁, cubicParamA_cube hr₂R.ne' hs₂ hdisc₂, ?_⟩
  rw [isEqualPowerSumReal_iff]
  exact cubicParam_sum_cubes hr₁R.ne' hr₂R.ne' hs₁ hs₂ hdisc₁ hdisc₂

/-- Equivalence between equating the two quadratic forms in $r_1, r_2$ and the equal sum of
cubes $(C + r_1)^3 + B^3 = C^3 + (B + r_2)^3$. -/
theorem coupled_quadratic_iff_equal_cubes (r₁ r₂ C B : ℝ) :
    3 * r₁ * C ^ 2 + 3 * r₁ ^ 2 * C + r₁ ^ 3 =
        3 * r₂ * B ^ 2 + 3 * r₂ ^ 2 * B + r₂ ^ 3 ↔
      (C + r₁) ^ 3 + B ^ 3 = C ^ 3 + (B + r₂) ^ 3 := by
  constructor <;> intro h <;> linear_combination h

/-- Coupled Diophantine quadratic equation for $(r_1, r_2) = (3, 9)$ and its equivalence to
$(C + 3)^3 + B^3 = C^3 + (B + 9)^3$. -/
theorem coupled_quadratic_3_9_iff (C B : ℝ) :
    9 * C ^ 2 + 27 * C + 27 = 27 * B ^ 2 + 243 * B + 729 ↔
      (C + 3) ^ 3 + B ^ 3 = C ^ 3 + (B + 9) ^ 3 := by
  constructor <;> intro h <;> linear_combination h

/-! ### Completeness of the cubic divisor-radical parameterization -/

/-- Whenever $(C + r)^3 - C^3 = \Delta$ in $\mathbb{Z}$, the discriminant
$12 \Delta r - 3 r^4$ is the integer square $(6 r C + 3 r^2)^2$. -/
theorem cubicDisc_eq_sq_of_int_diff {C r Δ : ℤ} (h : (C + r) ^ 3 - C ^ 3 = Δ) :
    12 * Δ * r - 3 * r ^ 4 = (6 * r * C + 3 * r ^ 2) ^ 2 := by
  rw [← h]
  ring

/-- Helper lemma: for any integers `X, Y, Δ` with `0 < Y - X` and `Y ^ 3 - X ^ 3 = Δ`,
setting `r = Y - X` gives `r ∣ Δ`, `0 ≤ cubicDisc Δ r`, and a sign `s ∈ {1, -1}` (with `s = 1`
whenever `0 ≤ X`) recovering `X = cubicParamC s Δ r` and `Y = cubicParamA s Δ r`. -/
private lemma cubicParam_realize_int_diff {X Y Δ : ℤ} (hr : 0 < Y - X)
    (hdiff : Y ^ 3 - X ^ 3 = Δ) :
    let r := Y - X
    r ∣ Δ ∧ 0 ≤ cubicDisc Δ r ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ cubicParamA s Δ r = Y ∧ cubicParamC s Δ r = X) ∧
      (0 ≤ X → cubicParamAPlus Δ r = Y ∧ cubicParamCPlus Δ r = X) := by
  intro r
  have hdvd : r ∣ Δ := ⟨Y ^ 2 + Y * X + X ^ 2, by
    have hfac : Y ^ 3 - X ^ 3 = r * (Y ^ 2 + Y * X + X ^ 2) := by dsimp [r]; ring
    linarith⟩
  have hshift : (X + r) ^ 3 - X ^ 3 = Δ := by
    have hXr : X + r = Y := by dsimp [r]; ring
    rw [hXr, hdiff]
  set u : ℝ := 6 * (r : ℝ) * (X : ℝ) + 3 * (r : ℝ) ^ 2
  have hdisc_eq : cubicDisc Δ r = u ^ 2 := by
    rw [cubicDisc_def]
    dsimp [u]
    exact_mod_cast cubicDisc_eq_sq_of_int_diff hshift
  have hdisc_nonneg : 0 ≤ cubicDisc Δ r := by rw [hdisc_eq]; exact sq_nonneg u
  have hrR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr
  have h6r : (6 : ℝ) * (r : ℝ) ≠ 0 := by positivity
  have hXrR : (X : ℝ) + (r : ℝ) = (Y : ℝ) := by dsimp [r]; push_cast; ring
  have hplus_of_nonneg : 0 ≤ u → cubicParamA 1 Δ r = Y ∧ cubicParamC 1 Δ r = X := by
    intro hu
    have hsqrt : Real.sqrt (cubicDisc Δ r) = u := by rw [hdisc_eq, Real.sqrt_sq hu]
    have hC : cubicParamC 1 Δ r = X := by
      rw [cubicParamC_def, hsqrt]; dsimp [u]; field_simp; ring
    exact ⟨by rw [cubicParamA_def, hC, hXrR], hC⟩
  have hex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      cubicParamA s Δ r = Y ∧ cubicParamC s Δ r = X := by
    rcases le_or_gt 0 u with hu | hu
    · obtain ⟨hA, hC⟩ := hplus_of_nonneg hu
      exact ⟨1, Or.inl rfl, hA, hC⟩
    · have hsqrt : Real.sqrt (cubicDisc Δ r) = -u := by
        rw [hdisc_eq, Real.sqrt_sq_eq_abs, abs_of_neg hu]
      have hC : cubicParamC (-1) Δ r = X := by
        rw [cubicParamC_def, hsqrt]; dsimp [u]; field_simp; ring
      exact ⟨-1, Or.inr rfl, by rw [cubicParamA_def, hC, hXrR], hC⟩
  refine ⟨hdvd, hdisc_nonneg, hex, fun hX => ?_⟩
  have hu_nonneg : 0 ≤ u := by
    have hXR : (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    dsimp [u]; positivity
  obtain ⟨hA, hC⟩ := hplus_of_nonneg hu_nonneg
  rw [cubicParamAPlus_def, cubicParamCPlus_def]
  exact ⟨hA, hC⟩

/-- Completeness of the cubic divisor-radical parameterization: every integer solution to
$A^3 + B^3 = C^3 + D^3$ with $A - C > 0$ and $D - B > 0$ is realized by
$\Delta = A^3 - C^3$, $r_1 = A - C$, and $r_2 = D - B$ for suitable branch signs
$s_1, s_2 \in \{1, -1\}$. -/
theorem cubicParam_complete {A B C D : ℤ} (h : IsEqualPowerSum 3 A B C D)
    (hr₁ : 0 < A - C) (hr₂ : 0 < D - B) :
    let Δ := A ^ 3 - C ^ 3
    let r₁ := A - C
    let r₂ := D - B
    r₁ ∣ Δ ∧ r₂ ∣ Δ ∧ 0 ≤ cubicDisc Δ r₁ ∧ 0 ≤ cubicDisc Δ r₂ ∧
      (∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ cubicParamA s₁ Δ r₁ = A ∧ cubicParamC s₁ Δ r₁ = C) ∧
      (∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧ cubicParamC s₂ Δ r₂ = B ∧ cubicParamA s₂ Δ r₂ = D) := by
  intro Δ r₁ r₂
  rw [isEqualPowerSum_iff] at h
  have hdiff₂ : D ^ 3 - B ^ 3 = Δ := by dsimp [Δ]; linarith
  obtain ⟨hd₁, hdisc₁, hex₁, -⟩ := cubicParam_realize_int_diff hr₁ (rfl : Δ = Δ)
  obtain ⟨hd₂, hdisc₂, ⟨s₂, hs₂, hD, hB⟩, -⟩ := cubicParam_realize_int_diff hr₂ hdiff₂
  exact ⟨hd₁, hd₂, hdisc₁, hdisc₂, hex₁, ⟨s₂, hs₂, hB, hD⟩⟩

/-- Positive-branch completeness of the cubic divisor-radical parameterization: when
$A^3 + B^3 = C^3 + D^3$ with $A - C > 0$, $D - B > 0$, $C \ge 0$, and $B \ge 0$, the positive
radical branch $s_1 = s_2 = 1$ directly recovers $A, B, C, D$. -/
theorem cubicParamPlus_complete {A B C D : ℤ} (h : IsEqualPowerSum 3 A B C D)
    (hr₁ : 0 < A - C) (hr₂ : 0 < D - B) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    let Δ := A ^ 3 - C ^ 3
    let r₁ := A - C
    let r₂ := D - B
    r₁ ∣ Δ ∧ r₂ ∣ Δ ∧ 0 ≤ cubicDisc Δ r₁ ∧ 0 ≤ cubicDisc Δ r₂ ∧
      cubicParamAPlus Δ r₁ = A ∧ cubicParamCPlus Δ r₂ = B ∧
      cubicParamCPlus Δ r₁ = C ∧ cubicParamAPlus Δ r₂ = D := by
  intro Δ r₁ r₂
  rw [isEqualPowerSum_iff] at h
  have hdiff₂ : D ^ 3 - B ^ 3 = Δ := by dsimp [Δ]; linarith
  obtain ⟨hd₁, hdisc₁, -, hplus₁⟩ := cubicParam_realize_int_diff hr₁ (rfl : Δ = Δ)
  obtain ⟨hd₂, hdisc₂, -, hplus₂⟩ := cubicParam_realize_int_diff hr₂ hdiff₂
  obtain ⟨hA, hCeq⟩ := hplus₁ hC
  obtain ⟨hD, hBeq⟩ := hplus₂ hB
  exact ⟨hd₁, hd₂, hdisc₁, hdisc₂, hA, hBeq, hCeq, hD⟩

/-! ### Hardy–Ramanujan taxicab instances and arithmetic clarifications -/

private lemma cubicDisc_999_3 : cubicDisc 999 3 = 35721 := by
  rw [cubicDisc_def]; norm_num

private lemma sqrt_cubicDisc_999_3 : Real.sqrt (cubicDisc 999 3) = 189 := by
  have hsq : (35721 : ℝ) = 189 ^ 2 := by norm_num
  rw [cubicDisc_999_3, hsq, Real.sqrt_sq (by norm_num)]

private lemma cubicDisc_999_9 : cubicDisc 999 9 = 88209 := by
  rw [cubicDisc_def]; norm_num

private lemma sqrt_cubicDisc_999_9 : Real.sqrt (cubicDisc 999 9) = 297 := by
  have hsq : (88209 : ℝ) = 297 ^ 2 := by norm_num
  rw [cubicDisc_999_9, hsq, Real.sqrt_sq (by norm_num)]

/-- Positive-branch evaluation at $\Delta = 999$ and $(r_1, r_2) = (3, 9)$, recovering the
Hardy–Ramanujan taxicab identity $12^3 + 1^3 = 9^3 + 10^3 = 1729$. -/
theorem hardy_ramanujan_plus_example :
    cubicParamCPlus 999 3 = 9 ∧ cubicParamAPlus 999 3 = 12 ∧
      cubicParamCPlus 999 9 = 1 ∧ cubicParamAPlus 999 9 = 10 ∧
      (12 : ℝ) ^ 3 + 1 ^ 3 = 1729 ∧ (9 : ℝ) ^ 3 + 10 ^ 3 = 1729 := by
  rw [cubicParamAPlus_def, cubicParamAPlus_def, cubicParamA_def, cubicParamA_def,
    cubicParamCPlus_def, cubicParamCPlus_def, cubicParamC_def, cubicParamC_def,
    sqrt_cubicDisc_999_3, sqrt_cubicDisc_999_9]
  norm_num

/-- Negative-branch evaluation at $\Delta = 999$ and $(r_1, r_2) = (3, 9)$, yielding
$(-9)^3 + (-10)^3 = (-12)^3 + (-1)^3 = -1729$. -/
theorem hardy_ramanujan_minus_example :
    cubicParamCMinus 999 3 = -12 ∧ cubicParamAMinus 999 3 = -9 ∧
      cubicParamCMinus 999 9 = -10 ∧ cubicParamAMinus 999 9 = -1 ∧
      (-9 : ℝ) ^ 3 + (-10) ^ 3 = -1729 ∧ (-12 : ℝ) ^ 3 + (-1) ^ 3 = -1729 := by
  rw [cubicParamAMinus_def, cubicParamAMinus_def, cubicParamA_def, cubicParamA_def,
    cubicParamCMinus_def, cubicParamCMinus_def, cubicParamC_def, cubicParamC_def,
    sqrt_cubicDisc_999_3, sqrt_cubicDisc_999_9]
  norm_num

/-- Sign verification for the negative-branch Hardy–Ramanujan identity:
$(-9)^3 + (-10)^3 = (-12)^3 + (-1)^3 = -1729 \neq 1729$. -/
theorem erratum_hardy_ramanujan_minus_sum :
    (-9 : ℤ) ^ 3 + (-10) ^ 3 ≠ 1729 ∧
      (-9 : ℤ) ^ 3 + (-10) ^ 3 = (-12) ^ 3 + (-1) ^ 3 := by
  norm_num

/-- Discriminant values at $\Delta = 999$: $35721 = 189^2$ at $r = 3$, $88209 = 297^2$ at
$r = 9$, and $11985$ at $r = 1$ (which is not an integer square). -/
theorem erratum_discriminant_999 :
    cubicDisc 999 3 = 35721 ∧ (35721 : ℝ) ≠ 189 ∧
      cubicDisc 999 9 = 88209 ∧ (88209 : ℝ) ≠ 297 ∧ ¬ IsSquare (11985 : ℤ) := by
  refine ⟨cubicDisc_999_3, by norm_num, cubicDisc_999_9, by norm_num, ?_⟩
  rintro ⟨k, hk⟩
  rcases le_or_gt k 109 with hk1 | hk1
  · rcases le_or_gt (-109) k with hk2 | hk2
    · nlinarith
    · have hk3 : k ≤ -110 := by omega
      nlinarith
  · have hk3 : 110 ≤ k := by omega
    nlinarith

/-! ### Divisor bounds, positivity analysis, and sharpness counterexamples -/

/-- For $r > 0$, the cubic-divisor discriminant $12 \Delta r - 3 r^4$ is nonnegative if and
only if $r^3 \le 4 \Delta$. -/
theorem cubicDisc_nonneg_iff {Δ r : ℝ} (hr : 0 < r) :
    0 ≤ cubicDisc Δ r ↔ r ^ 3 ≤ 4 * Δ := by
  rw [cubicDisc_def]
  have hfac : 12 * Δ * r - 3 * r ^ 4 = (3 * r) * (4 * Δ - r ^ 3) := by ring
  rw [hfac, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

private lemma rpow_three_one_third {r : ℝ} (hr : 0 < r) :
    (r ^ ((3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) = r := by
  rw [one_div]; exact Real.rpow_rpow_inv (le_of_lt hr) (by norm_num)

private lemma rpow_one_third_lt_iff {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    r < Δ ^ ((1 : ℝ) / 3) ↔ r ^ 3 < Δ := by
  have hiff := Real.rpow_lt_rpow_iff (x := r ^ ((3 : ℕ) : ℝ)) (y := Δ)
    (z := (1 : ℝ) / 3) (by positivity) (le_of_lt hΔ) (by norm_num)
  rwa [rpow_three_one_third hr, Real.rpow_natCast] at hiff

private lemma rpow_one_third_le_iff {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    r ≤ Δ ^ ((1 : ℝ) / 3) ↔ r ^ 3 ≤ Δ := by
  have hiff := Real.rpow_le_rpow_iff (x := r ^ ((3 : ℕ) : ℝ)) (y := Δ)
    (z := (1 : ℝ) / 3) (by positivity) (le_of_lt hΔ) (by norm_num)
  rwa [rpow_three_one_third hr, Real.rpow_natCast] at hiff

/-- For $\Delta > 0$ and $r > 0$, `cubicParamCPlus Δ r` is strictly positive if and only if
$r < \Delta^{1/3}$. -/
theorem cubicParamCPlus_pos_iff_lt_rpow {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    0 < cubicParamCPlus Δ r ↔ r < Δ ^ ((1 : ℝ) / 3) := by
  rw [cubicParamCPlus_def, cubicParamC_def, one_mul,
    div_pos_iff_of_pos_right (by positivity)]
  have hlt_iff :
      0 < -3 * r ^ 2 + Real.sqrt (cubicDisc Δ r) ↔ 3 * r ^ 2 < Real.sqrt (cubicDisc Δ r) := by
    constructor <;> intro h <;> linarith
  rw [hlt_iff, rpow_one_third_lt_iff hΔ hr]
  constructor
  · intro hlt
    have hdisc : 0 < cubicDisc Δ r := by
      by_contra! hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hlt
      linarith [sq_nonneg r]
    have hsq : (3 * r ^ 2) ^ 2 < Real.sqrt (cubicDisc Δ r) ^ 2 := by nlinarith [sq_nonneg r]
    rw [Real.sq_sqrt (le_of_lt hdisc), cubicDisc_def] at hsq
    have hmul : 12 * r * r ^ 3 < 12 * r * Δ := by linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  · intro hlt
    have hmul : 12 * r * r ^ 3 < 12 * r * Δ := mul_lt_mul_of_pos_left hlt (by positivity)
    have hdisc : (3 * r ^ 2) ^ 2 < cubicDisc Δ r := by rw [cubicDisc_def]; linarith
    exact Real.lt_sqrt_of_sq_lt hdisc

/-- For $\Delta > 0$ and $r > 0$, `cubicParamCPlus Δ r` is nonnegative if and only if
$r \le \Delta^{1/3}$ (Heuristic on Divisor Bounds for $n = 3$). -/
theorem cubicParamCPlus_nonneg_iff_le_rpow {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    0 ≤ cubicParamCPlus Δ r ↔ r ≤ Δ ^ ((1 : ℝ) / 3) := by
  rw [cubicParamCPlus_def, cubicParamC_def, one_mul]
  have hdiv : 0 ≤ (-3 * r ^ 2 + Real.sqrt (cubicDisc Δ r)) / (6 * r) ↔
      3 * r ^ 2 ≤ Real.sqrt (cubicDisc Δ r) := by
    refine ⟨fun h => ?_, fun h => div_nonneg (by linarith) (by positivity)⟩
    have hmul := mul_nonneg h (by positivity : (0 : ℝ) ≤ 6 * r)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  rw [hdiv, rpow_one_third_le_iff hΔ hr]
  constructor
  · intro hle
    have hr2 : 0 < 3 * r ^ 2 := by positivity
    have hdisc : 0 < cubicDisc Δ r := by
      by_contra! hnonpos
      rw [Real.sqrt_eq_zero_of_nonpos hnonpos] at hle
      linarith
    have hsq : (3 * r ^ 2) ^ 2 ≤ Real.sqrt (cubicDisc Δ r) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_of_lt hdisc), cubicDisc_def] at hsq
    exact le_of_mul_le_mul_left (by linarith : 12 * r * r ^ 3 ≤ 12 * r * Δ) (by positivity)
  · intro hle
    have hmul : 12 * r * r ^ 3 ≤ 12 * r * Δ := mul_le_mul_of_nonneg_left hle (by positivity)
    have hdisc : (3 * r ^ 2) ^ 2 ≤ cubicDisc Δ r := by rw [cubicDisc_def]; linarith
    calc
      3 * r ^ 2 = Real.sqrt ((3 * r ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (cubicDisc Δ r) := Real.sqrt_le_sqrt hdisc

/-- For $\Delta > 0$ and $0 < r \le \Delta^{1/3}$, the cubic discriminant $12 \Delta r - 3 r^4$
is strictly positive. -/
theorem cubicDisc_pos_of_le_rpow {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hle : r ≤ Δ ^ ((1 : ℝ) / 3)) :
    0 < cubicDisc Δ r := by
  have hcube : r ^ 3 ≤ Δ := (rpow_one_third_le_iff hΔ hr).mp hle
  rw [cubicDisc_def]
  have hfac : 12 * Δ * r - 3 * r ^ 4 = (3 * r) * (4 * Δ - r ^ 3) := by ring
  rw [hfac]
  exact mul_pos (by positivity) (by linarith)

/-- For $\Delta > 0$ and $r > 0$, the positive-branch parameter `cubicParamCPlus Δ r` is
strictly positive if and only if $r^3 < \Delta$. -/
theorem cubicParamCPlus_pos_iff_cube_lt {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    0 < cubicParamCPlus Δ r ↔ r ^ 3 < Δ := by
  rw [cubicParamCPlus_pos_iff_lt_rpow hΔ hr, rpow_one_third_lt_iff hΔ hr]

/-- For $r > 0$, the negative-branch parameter `cubicParamCMinus Δ r` is always strictly
negative. -/
theorem cubicParamCMinus_neg {Δ r : ℝ} (hr : 0 < r) :
    cubicParamCMinus Δ r < 0 := by
  rw [cubicParamCMinus_def, cubicParamC_def]
  have hsqrt : 0 ≤ Real.sqrt (cubicDisc Δ r) := Real.sqrt_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hnum : -3 * r ^ 2 + -1 * Real.sqrt (cubicDisc Δ r) < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- For $\Delta > 0$, $r > 0$, and $s \in \{1, -1\}$, `cubicParamC s Δ r` is strictly
positive if and only if $s = 1$ and $r^3 < \Delta$. -/
theorem cubicParamC_pos_iff {s Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    0 < cubicParamC s Δ r ↔ s = 1 ∧ r ^ 3 < Δ := by
  rcases hs with rfl | rfl
  · rw [← cubicParamCPlus_def, cubicParamCPlus_pos_iff_cube_lt hΔ hr]; simp
  · rw [← cubicParamCMinus_def]
    have hneg := cubicParamCMinus_neg (Δ := Δ) hr
    exact ⟨fun hpos => by linarith, fun ⟨h1, _⟩ => by norm_num at h1⟩

/-- For $r > 0$, positivity of `cubicParamC s Δ r` implies positivity of `cubicParamA s Δ r`. -/
theorem cubicParamA_pos_of_cubicParamC_pos {s Δ r : ℝ} (hr : 0 < r)
    (hC : 0 < cubicParamC s Δ r) :
    0 < cubicParamA s Δ r := by
  rw [cubicParamA_def]; linarith

/-- Whenever $(C + r)^3 - C^3 = \Delta$ in $\mathbb{Z}$ with $\Delta, r, C > 0$, the divisor
satisfies $r < \Delta^{1/3}$. -/
theorem cubic_int_pos_imp_lt_rpow {Δ r C : ℤ} (hΔ : 0 < Δ) (hr : 0 < r) (hC : 0 < C)
    (h : (C + r) ^ 3 - C ^ 3 = Δ) :
    (r : ℝ) < (Δ : ℝ) ^ ((1 : ℝ) / 3) := by
  have hrem : 0 < 3 * r * C * (C + r) := by positivity
  have hcubeZ : r ^ 3 < Δ := by
    have hexp : (C + r) ^ 3 - C ^ 3 = r ^ 3 + 3 * r * C * (C + r) := by ring
    linarith
  have hcubeR : (r : ℝ) ^ 3 < (Δ : ℝ) := by exact_mod_cast hcubeZ
  exact (rpow_one_third_lt_iff (Int.cast_pos.mpr hΔ) (Int.cast_pos.mpr hr)).mpr hcubeR

/-- For $\Delta > 0$ and $r > 0$, if $C \in \mathbb{Z}$ realizes `cubicParamCPlus Δ r`, then
both $C$ and $A = C + r$ are strictly positive if and only if $r < \Delta^{1/3}$. -/
theorem cubicParamIntCPlus_pos_iff_lt_rpow {Δ r C : ℤ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hC : (C : ℝ) = cubicParamCPlus Δ r) :
    (0 < C ∧ 0 < C + r) ↔ (r : ℝ) < (Δ : ℝ) ^ ((1 : ℝ) / 3) := by
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Int.cast_pos.mpr hΔ
  have hrR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr
  constructor
  · rintro ⟨hCpos, -⟩
    have hCR : 0 < cubicParamCPlus Δ r := by rw [← hC]; exact Int.cast_pos.mpr hCpos
    exact (cubicParamCPlus_pos_iff_lt_rpow hΔR hrR).mp hCR
  · intro hlt
    have hCR : 0 < cubicParamCPlus Δ r := (cubicParamCPlus_pos_iff_lt_rpow hΔR hrR).mpr hlt
    rw [← hC] at hCR
    have hCpos : 0 < C := Int.cast_pos.mp hCR
    exact ⟨hCpos, by omega⟩

/-- Four-term positivity criterion for $n = 3$ (Conjecture 2): for $\Delta > 0$, $r_1, r_2 > 0$,
and $s_1, s_2 \in \{1, -1\}$, all four parameters $A_1, B, C_1, D$ are strictly positive if and
only if $s_1 = s_2 = 1$ and both $r_1, r_2 < \Delta^{1/3}$. -/
theorem cubic_four_pos_iff_lt_rpow {Δ r₁ r₂ : ℝ} (hΔ : 0 < Δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (0 < cubicParamA s₁ Δ r₁ ∧ 0 < cubicParamC s₂ Δ r₂ ∧
      0 < cubicParamC s₁ Δ r₁ ∧ 0 < cubicParamA s₂ Δ r₂) ↔
      s₁ = 1 ∧ s₂ = 1 ∧ r₁ < Δ ^ ((1 : ℝ) / 3) ∧ r₂ < Δ ^ ((1 : ℝ) / 3) := by
  constructor
  · rintro ⟨-, hC₂, hC₁, -⟩
    obtain ⟨hs₁', hcube₁⟩ := (cubicParamC_pos_iff hΔ hr₁ hs₁).mp hC₁
    obtain ⟨hs₂', hcube₂⟩ := (cubicParamC_pos_iff hΔ hr₂ hs₂).mp hC₂
    exact ⟨hs₁', hs₂', (rpow_one_third_lt_iff hΔ hr₁).mpr hcube₁,
      (rpow_one_third_lt_iff hΔ hr₂).mpr hcube₂⟩
  · rintro ⟨rfl, rfl, hlt₁, hlt₂⟩
    have hC₁ : 0 < cubicParamC 1 Δ r₁ :=
      (cubicParamC_pos_iff hΔ hr₁ (Or.inl rfl)).mpr ⟨rfl, (rpow_one_third_lt_iff hΔ hr₁).mp hlt₁⟩
    have hC₂ : 0 < cubicParamC 1 Δ r₂ :=
      (cubicParamC_pos_iff hΔ hr₂ (Or.inl rfl)).mpr ⟨rfl, (rpow_one_third_lt_iff hΔ hr₂).mp hlt₂⟩
    exact ⟨cubicParamA_pos_of_cubicParamC_pos hr₁ hC₁, hC₂, hC₁,
      cubicParamA_pos_of_cubicParamC_pos hr₂ hC₂⟩

/-- Irrationality witness at $\Delta = 999$, $r = 1$: even though $0 < 1$, $1 \mid 999$, and
$1 < 999^{1/3}$, `cubicParamCPlus 999 1` is not rational. -/
theorem not_rat_cubicParamCPlus_999_1 :
    ¬ ∃ q : ℚ, (q : ℝ) = cubicParamCPlus 999 1 := by
  rintro ⟨q, hq⟩
  have hdisc : cubicDisc 999 1 = 11985 := by rw [cubicDisc_def]; norm_num
  rw [cubicParamCPlus_def, cubicParamC_def, hdisc] at hq
  have hsqrtR : Real.sqrt 11985 = ((6 * q + 3 : ℚ) : ℝ) := by push_cast; linarith
  have hsqR : ((6 * q + 3 : ℚ) : ℝ) ^ 2 = 11985 := by
    rw [← hsqrtR, Real.sq_sqrt (by norm_num)]
  have hsqQ : (6 * q + 3) ^ 2 = (11985 : ℚ) := by exact_mod_cast hsqR
  set p : ℚ := 6 * q + 3
  have hp_div : (p.num : ℚ) / (p.den : ℚ) = p := Rat.num_div_den p
  have hp_den_ne : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hnum_sqQ : (p.num : ℚ) ^ 2 = 11985 * (p.den : ℚ) ^ 2 := by
    calc
      (p.num : ℚ) ^ 2 = ((p.num : ℚ) / (p.den : ℚ)) ^ 2 * (p.den : ℚ) ^ 2 := by field_simp
      _ = p ^ 2 * (p.den : ℚ) ^ 2 := by rw [hp_div]
      _ = 11985 * (p.den : ℚ) ^ 2 := by rw [hsqQ]
  have hnum_sqZ : (p.num : ℤ) ^ 2 = 11985 * (p.den : ℤ) ^ 2 := by exact_mod_cast hnum_sqQ
  have hnum_sqN : p.num.natAbs ^ 2 = 11985 * p.den ^ 2 := by
    zify; rw [sq_abs]; exact hnum_sqZ
  have hcop : Nat.Coprime (p.den ^ 2) (p.num.natAbs ^ 2) := (p.reduced.symm).pow 2 2
  have hdvd : p.den ^ 2 ∣ p.num.natAbs ^ 2 := ⟨11985, by linarith⟩
  have hden_sq_one : p.den ^ 2 = 1 := hcop.eq_one_of_dvd hdvd
  have hden_one : p.den = 1 := by nlinarith
  have hsq_11985 : IsSquare (11985 : ℤ) := by
    refine ⟨p.num, ?_⟩
    rw [hden_one, sq] at hnum_sqZ
    norm_num at hnum_sqZ
    linarith
  exact erratum_discriminant_999.2.2.2.2 hsq_11985

private lemma rpow_one_third_lt_of_lt_cube {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (h : Δ < r ^ 3) : Δ ^ ((1 : ℝ) / 3) < r := by
  have hiff := Real.rpow_lt_rpow_iff (x := Δ) (y := r ^ ((3 : ℕ) : ℝ))
    (z := (1 : ℝ) / 3) (le_of_lt hΔ) (by positivity) (by norm_num)
  rw [rpow_three_one_third hr, Real.rpow_natCast] at hiff
  exact hiff.mpr h

/-- Counterexample showing that divisors exceeding $\Delta^{1/3}$ can still yield integer
solutions when negative signs are allowed: for $\Delta = 1729$, the divisors $r_1 = 13$ and
$r_2 = 19$ both exceed $1729^{1/3}$ yet give integer parameters
$(A_1, B, C_1, D) = (12, -9, -1, 10)$ satisfying $12^3 + (-9)^3 = (-1)^3 + 10^3 = 999$. -/
theorem cubic_neg_C_counterexample_1729 :
    (13 : ℤ) ∣ 1729 ∧ (19 : ℤ) ∣ 1729 ∧
    (1729 : ℝ) ^ ((1 : ℝ) / 3) < 13 ∧ (1729 : ℝ) ^ ((1 : ℝ) / 3) < 19 ∧
    cubicParamCPlus 1729 13 = -1 ∧ cubicParamAPlus 1729 13 = 12 ∧
    cubicParamCPlus 1729 19 = -9 ∧ cubicParamAPlus 1729 19 = 10 ∧
    (12 : ℝ) ^ 3 + (-9) ^ 3 = (-1) ^ 3 + 10 ^ 3 ∧
    IsEqualPowerSum 3 12 (-9) (-1) 10 := by
  have hsqrt13 : Real.sqrt (cubicDisc 1729 13) = 429 := by
    rw [show cubicDisc 1729 13 =
      429 ^ 2 by rw [cubicDisc_def]; norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt19 : Real.sqrt (cubicDisc 1729 19) = 57 := by
    rw [show cubicDisc 1729 19 = 57 ^ 2 by rw [cubicDisc_def]; norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨133, by norm_num⟩, ⟨91, by norm_num⟩,
    rpow_one_third_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num),
    rpow_one_third_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, by norm_num, by rw [isEqualPowerSum_iff]; norm_num⟩
  · rw [cubicParamCPlus_def, cubicParamC_def, hsqrt13]; norm_num
  · rw [cubicParamAPlus_def, cubicParamA_def, cubicParamC_def, hsqrt13]; norm_num
  · rw [cubicParamCPlus_def, cubicParamC_def, hsqrt19]; norm_num
  · rw [cubicParamAPlus_def, cubicParamA_def, cubicParamC_def, hsqrt19]; norm_num

end Papers.arxiv_2506_19173
