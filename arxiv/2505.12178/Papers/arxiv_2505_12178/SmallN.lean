module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Khaitan, Ishan Mata, Bhargav
   Narayanan, "Elementary symmetric polynomials under the fixed point measure",
   arXiv:2505.12178, https://arxiv.org/abs/2505.12178. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12178.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-$n$ Cases ($n = 2$ and $n = 3$) for the Fixed-Point Inequality

Explicit formulas and proofs of the fixed-point inequality $f_n(\mathbf{x}) \ge 0$ for $n = 2$
and $n = 3$ in *Elementary symmetric polynomials under the fixed point measure*
(`arXiv:2505.12178`):

- For $n = 2$, $L_2(\mathbf{x}) = (1 + x_0 x_1) / 2$, $R_2(\mathbf{x}) = \sqrt{x_0 x_1}$, and
  $f_2(\mathbf{x}) = (1 - \sqrt{x_0 x_1})^2 / 2 \ge 0$, with equality if and only if
  $x_0 x_1 = 1$. In particular, equality holds off $\mathbf{1}$ (e.g., at $(2, 1/2)$), showing
  that $n \ge 3$ is sharp for unique equality at $\mathbf{1}$.
- For $n = 3$, $L_3(\mathbf{x}) = (2 + x_0 + x_1 + x_2 + x_0 x_1 x_2) / 6$ and
  $R_3(\mathbf{x}) = (\sqrt{x_0 x_1} + \sqrt{x_1 x_2} + \sqrt{x_0 x_2}) / 3$. Setting
  $x_i = a_i^3$ and combining $2 + (a_0 a_1 a_2)^3 \ge 3 a_0 a_1 a_2$ with degree-$3$ Schur's
  inequality and AM--GM shows $f_3(\mathbf{x}) \ge 0$ with equality if and only if
  $\mathbf{x} = \mathbf{1}$.

## Main declarations

- `Papers.arxiv_2505_12178.fixedPointExpectation_two`,
  `Papers.arxiv_2505_12178.sqrtPairExpectation_two`,
  `Papers.arxiv_2505_12178.diffFn_two`: explicit $n = 2$ formulas.
- `Papers.arxiv_2505_12178.diffFn_two_nonneg`,
  `Papers.arxiv_2505_12178.diffFn_two_eq_zero_iff`,
  `Papers.arxiv_2505_12178.exists_diffFn_two_eq_zero_ne_ones`: $n = 2$ inequality, equality
  characterization, and non-uniqueness witness.
- `Papers.arxiv_2505_12178.fixedPointExpectation_three`,
  `Papers.arxiv_2505_12178.sqrtPairExpectation_three`,
  `Papers.arxiv_2505_12178.diffFn_three_eq`: explicit $n = 3$ formulas.
- `Papers.arxiv_2505_12178.schur_deg_three`,
  `Papers.arxiv_2505_12178.two_add_cube_ge_three_mul`,
  `Papers.arxiv_2505_12178.two_add_cube_eq_three_mul_iff`: degree-$3$ Schur inequality and
  three-variable AM--GM specialization $2 + t^3 \ge 3t$.
- `Papers.arxiv_2505_12178.diffFn_three_nonneg`,
  `Papers.arxiv_2505_12178.diffFn_three_eq_zero_iff`: $n = 3$ inequality and uniqueness of
  equality at $\mathbf{1}$.

## Source correspondence

- `fixed_point_measures.tex`:
  - Section 1: explicit forms for $n = 2$ and $n = 3$, Schur's
    inequality, and sharpness of $n \ge 3$.
  - Section 2 (`\label{sec:proof}`, concluding paragraphs): elementary proofs of the $n = 2$ and
    $n = 3$ inequalities and equality characterization for $n = 3$.

## Formalization Notes

None in the content formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_12178

/-! ### The $n = 2$ case -/

/-- Explicit formula for $L_2(\mathbf{x})$: $L_2(x_0, x_1) = (1 + x_0 x_1) / 2$. -/
theorem fixedPointExpectation_two (x : Fin 2 → ℝ) :
    fixedPointExpectation 2 x = (1 + x 0 * x 1) / 2 := by
  rw [fixedPointExpectation_eq_sum_derangement_elemSymm, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hd0 : numDerangements 0 = 1 := numDerangements_zero
  have hd1 : numDerangements 1 = 0 := numDerangements_one
  have hd2 : numDerangements 2 = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  rw [show (2 - 2 : ℕ) = 0 by decide, show (2 - 1 : ℕ) = 1 by decide,
    show (2 - 0 : ℕ) = 2 by decide, hd0, hd1, hd2, hf2, elemSymm_zero, elemSymm_self,
    Fin.prod_univ_two]
  norm_num

/-- Explicit formula for $R_2(\mathbf{x})$: for $x_0, x_1 \ge 0$,
$R_2(x_0, x_1) = \sqrt{x_0 x_1}$. -/
theorem sqrtPairExpectation_two {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation 2 x = Real.sqrt (x 0 * x 1) := by
  rw [sqrtPairExpectation_def, normElemSymm_self, Fin.prod_univ_two, ← Real.sqrt_mul (hx 0)]

/-- Explicit formula for $f_2(\mathbf{x})$: for $x_0, x_1 \ge 0$,
$f_2(x_0, x_1) = (1 - \sqrt{x_0 x_1})^2 / 2$. -/
theorem diffFn_two {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    diffFn 2 x = (1 - Real.sqrt (x 0 * x 1)) ^ 2 / 2 := by
  rw [diffFn_def, fixedPointExpectation_two, sqrtPairExpectation_two hx]
  have hsq : Real.sqrt (x 0 * x 1) ^ 2 = x 0 * x 1 := Real.sq_sqrt (mul_nonneg (hx 0) (hx 1))
  calc
    (1 + x 0 * x 1) / 2 - Real.sqrt (x 0 * x 1)
        = (1 + Real.sqrt (x 0 * x 1) ^ 2) / 2 - Real.sqrt (x 0 * x 1) := by rw [hsq]
    _ = (1 - Real.sqrt (x 0 * x 1)) ^ 2 / 2 := by ring

/-- For $x_0, x_1 \ge 0$, $f_2(x_0, x_1) \ge 0$. -/
theorem diffFn_two_nonneg {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ diffFn 2 x := by
  rw [diffFn_two hx]
  positivity

/-- For $x_0, x_1 \ge 0$, $f_2(x_0, x_1) = 0$ if and only if $x_0 x_1 = 1$. -/
theorem diffFn_two_eq_zero_iff {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    diffFn 2 x = 0 ↔ x 0 * x 1 = 1 := by
  rw [diffFn_two hx]
  constructor
  · intro h
    have hsq : (1 - Real.sqrt (x 0 * x 1)) ^ 2 = 0 := by linarith
    have hsqrt : Real.sqrt (x 0 * x 1) = 1 := by linarith [sq_eq_zero_iff.mp hsq]
    have hprod := congrArg (· ^ 2) hsqrt
    simpa [Real.sq_sqrt (mul_nonneg (hx 0) (hx 1))] using hprod
  · intro h
    simp [h]

/-- Equality $f_2(\mathbf{x}) = 0$ holds at non-constant points such as $(2, 1/2)$, showing that
$n \ge 3$ is required for unique equality at $\mathbf{1}$. -/
theorem exists_diffFn_two_eq_zero_ne_ones :
    ∃ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ diffFn 2 x = 0 ∧ x ≠ (fun _ ↦ 1) := by
  refine ⟨fun i ↦ if i = 0 then 2 else 1 / 2, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · have hx : ∀ i : Fin 2, 0 ≤ (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1 / 2) i :=
      fun i ↦ by fin_cases i <;> norm_num
    rw [diffFn_two_eq_zero_iff hx]
    norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

/-! ### The $n = 3$ case and Schur's inequality -/

/-- Explicit formula for $L_3(\mathbf{x})$:
$L_3(x_0, x_1, x_2) = (2 + x_0 + x_1 + x_2 + x_0 x_1 x_2) / 6$. -/
theorem fixedPointExpectation_three (x : Fin 3 → ℝ) :
    fixedPointExpectation 3 x = (2 + x 0 + x 1 + x 2 + x 0 * x 1 * x 2) / 6 := by
  rw [fixedPointExpectation_eq_sum_derangement_elemSymm, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hd0 : numDerangements 0 = 1 := numDerangements_zero
  have hd1 : numDerangements 1 = 0 := numDerangements_one
  have hd2 : numDerangements 2 = 1 := rfl
  have hd3 : numDerangements 3 = 2 := rfl
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  rw [show (3 - 3 : ℕ) = 0 by decide, show (3 - 2 : ℕ) = 1 by decide,
    show (3 - 1 : ℕ) = 2 by decide, show (3 - 0 : ℕ) = 3 by decide,
    hd0, hd1, hd2, hd3, hf3, elemSymm_zero, elemSymm_one, elemSymm_self,
    Fin.sum_univ_three, Fin.prod_univ_three]
  norm_num
  ring

/-- Explicit formula for $R_3(\mathbf{x})$: for $x_0, x_1, x_2 \ge 0$,
$R_3(x_0, x_1, x_2) = (\sqrt{x_0 x_1} + \sqrt{x_1 x_2} + \sqrt{x_0 x_2}) / 3$. -/
theorem sqrtPairExpectation_three {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation 3 x =
      (Real.sqrt (x 0 * x 1) + Real.sqrt (x 1 * x 2) + Real.sqrt (x 0 * x 2)) / 3 := by
  rw [sqrtPairExpectation_eq_sum_lt hx, Fin.sum_univ_three]
  have hi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [hi0, hi1, hi2, hc32, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  norm_num
  ring

/-- Explicit formula for $f_3(\mathbf{x})$ for nonnegative coordinates $x_0, x_1, x_2 \ge 0$. -/
theorem diffFn_three_eq {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    diffFn 3 x =
      (2 + x 0 + x 1 + x 2 + x 0 * x 1 * x 2 -
        2 * (Real.sqrt (x 0 * x 1) + Real.sqrt (x 1 * x 2) + Real.sqrt (x 0 * x 2))) / 6 := by
  rw [diffFn_def, fixedPointExpectation_three, sqrtPairExpectation_three hx]
  ring

private lemma schur_deg_three_ordered {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    a * b * (a + b) + b * c * (b + c) + a * c * (a + c) ≤
      a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  have hid :
      a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
          (a * b * (a + b) + b * c * (b + c) + a * c * (a + c)) =
        (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
    ring
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) :=
    mul_nonneg (sq_nonneg (a - b)) (by linarith)
  have h2 : 0 ≤ c * (a - c) * (b - c) :=
    mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
  linarith

/-- Degree-$3$ Schur inequality: for $a, b, c \ge 0$,
$ab(a + b) + bc(b + c) + ac(a + c) \le a^3 + b^3 + c^3 + 3abc$. -/
theorem schur_deg_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * (a + b) + b * c * (b + c) + a * c * (a + c) ≤
      a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · linarith [schur_deg_three_ordered ha hab hbc]
  · rcases le_total a c with hac | hca
    · linarith [schur_deg_three_ordered ha hac hcb]
    · linarith [schur_deg_three_ordered hc hca hab]
  · rcases le_total a c with hac | hca
    · linarith [schur_deg_three_ordered hb hba hac]
    · linarith [schur_deg_three_ordered hb hbc hca]
  · linarith [schur_deg_three_ordered hc hcb hba]

/-- Three-variable AM--GM specialization $1 + 1 + t^3 \ge 3t$ for $t \ge 0$. -/
theorem two_add_cube_ge_three_mul {t : ℝ} (ht : 0 ≤ t) : 3 * t ≤ 2 + t ^ 3 := by
  have hid : 2 + t ^ 3 - 3 * t = (t - 1) ^ 2 * (t + 2) := by ring
  have hnn : 0 ≤ (t - 1) ^ 2 * (t + 2) := mul_nonneg (sq_nonneg (t - 1)) (by linarith)
  linarith

/-- Equality characterization for $2 + t^3 \ge 3t$ when $t \ge 0$:
$2 + t^3 = 3t$ if and only if $t = 1$. -/
theorem two_add_cube_eq_three_mul_iff {t : ℝ} (ht : 0 ≤ t) : 2 + t ^ 3 = 3 * t ↔ t = 1 := by
  constructor
  · intro heq
    have hid : (t - 1) ^ 2 * (t + 2) = 0 := by
      have h : 2 + t ^ 3 - 3 * t = (t - 1) ^ 2 * (t + 2) := by ring
      linarith
    rcases mul_eq_zero.mp hid with hsq | hadd
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · linarith
  · rintro rfl
    norm_num

private lemma two_mul_sqrt_cube_mul_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a ^ 3 * b ^ 3) = a * b * (a + b) - a * b * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have hsqrt : Real.sqrt (a ^ 3 * b ^ 3) = a * b * (Real.sqrt a * Real.sqrt b) := by
    rw [show a ^ 3 * b ^ 3 = (a * b) ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha hb), Real.sqrt_mul ha b]
  rw [hsqrt]
  calc
    2 * (a * b * (Real.sqrt a * Real.sqrt b))
        = a * b * (Real.sqrt a ^ 2 + Real.sqrt b ^ 2) -
            a * b * (Real.sqrt a - Real.sqrt b) ^ 2 := by ring
    _ = a * b * (a + b) - a * b * (Real.sqrt a - Real.sqrt b) ^ 2 := by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma six_mul_diffFn_three_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {x : Fin 3 → ℝ} (hx0 : a ^ 3 = x 0) (hx1 : b ^ 3 = x 1) (hx2 : c ^ 3 = x 2) :
    6 * diffFn 3 x =
      (2 + (a * b * c) ^ 3 - 3 * (a * b * c)) +
        (a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
          (a * b * (a + b) + b * c * (b + c) + a * c * (a + c))) +
        (a * b * (Real.sqrt a - Real.sqrt b) ^ 2 + b * c * (Real.sqrt b - Real.sqrt c) ^ 2 +
          a * c * (Real.sqrt a - Real.sqrt c) ^ 2) := by
  have hx : ∀ i : Fin 3, 0 ≤ x i := fun i ↦ by
    fin_cases i
    · simpa [← hx0] using pow_nonneg ha 3
    · simpa [← hx1] using pow_nonneg hb 3
    · simpa [← hx2] using pow_nonneg hc 3
  rw [diffFn_three_eq hx, ← hx0, ← hx1, ← hx2]
  have h1 := two_mul_sqrt_cube_mul_cube ha hb
  have h2 := two_mul_sqrt_cube_mul_cube hb hc
  have h3 := two_mul_sqrt_cube_mul_cube ha hc
  calc
    6 * ((2 + a ^ 3 + b ^ 3 + c ^ 3 + a ^ 3 * b ^ 3 * c ^ 3 -
          2 * (Real.sqrt (a ^ 3 * b ^ 3) + Real.sqrt (b ^ 3 * c ^ 3) +
            Real.sqrt (a ^ 3 * c ^ 3))) / 6)
        = 2 + a ^ 3 + b ^ 3 + c ^ 3 + a ^ 3 * b ^ 3 * c ^ 3 -
            (2 * Real.sqrt (a ^ 3 * b ^ 3) + 2 * Real.sqrt (b ^ 3 * c ^ 3) +
              2 * Real.sqrt (a ^ 3 * c ^ 3)) := by ring
    _ = (2 + (a * b * c) ^ 3 - 3 * (a * b * c)) +
          (a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
            (a * b * (a + b) + b * c * (b + c) + a * c * (a + c))) +
          (a * b * (Real.sqrt a - Real.sqrt b) ^ 2 + b * c * (Real.sqrt b - Real.sqrt c) ^ 2 +
            a * c * (Real.sqrt a - Real.sqrt c) ^ 2) := by rw [h1, h2, h3]; ring

private lemma exists_cube_roots_three {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ^ 3 = x 0 ∧ b ^ 3 = x 1 ∧ c ^ 3 = x 2 :=
  ⟨x 0 ^ (3⁻¹ : ℝ), x 1 ^ (3⁻¹ : ℝ), x 2 ^ (3⁻¹ : ℝ),
    Real.rpow_nonneg (hx 0) _, Real.rpow_nonneg (hx 1) _, Real.rpow_nonneg (hx 2) _,
    Real.rpow_inv_natCast_pow (hx 0) (by decide),
    Real.rpow_inv_natCast_pow (hx 1) (by decide),
    Real.rpow_inv_natCast_pow (hx 2) (by decide)⟩

/-- For $x_0, x_1, x_2 \ge 0$, $f_3(x_0, x_1, x_2) \ge 0$. -/
theorem diffFn_three_nonneg {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ diffFn 3 x := by
  obtain ⟨a, b, c, ha, hb, hc, hx0, hx1, hx2⟩ := exists_cube_roots_three hx
  have hdecomp := six_mul_diffFn_three_eq ha hb hc hx0 hx1 hx2
  have ht1 : 0 ≤ 2 + (a * b * c) ^ 3 - 3 * (a * b * c) :=
    sub_nonneg.mpr (two_add_cube_ge_three_mul (by positivity))
  have ht2 :
      0 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
        (a * b * (a + b) + b * c * (b + c) + a * c * (a + c)) :=
    sub_nonneg.mpr (schur_deg_three ha hb hc)
  have ht3 :
      0 ≤ a * b * (Real.sqrt a - Real.sqrt b) ^ 2 + b * c * (Real.sqrt b - Real.sqrt c) ^ 2 +
        a * c * (Real.sqrt a - Real.sqrt c) ^ 2 := by
    positivity
  linarith

/-- For $x_0, x_1, x_2 \ge 0$, $f_3(x_0, x_1, x_2) = 0$ if and only if
$\mathbf{x} = (1, 1, 1)$. -/
theorem diffFn_three_eq_zero_iff {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    diffFn 3 x = 0 ↔ x = (fun _ ↦ 1) := by
  constructor
  · intro hzero
    obtain ⟨a, b, c, ha, hb, hc, hx0, hx1, hx2⟩ := exists_cube_roots_three hx
    have hdecomp := six_mul_diffFn_three_eq ha hb hc hx0 hx1 hx2
    have ht1 : 0 ≤ 2 + (a * b * c) ^ 3 - 3 * (a * b * c) :=
      sub_nonneg.mpr (two_add_cube_ge_three_mul (by positivity))
    have ht2 :
        0 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
          (a * b * (a + b) + b * c * (b + c) + a * c * (a + c)) :=
      sub_nonneg.mpr (schur_deg_three ha hb hc)
    have hq1 : 0 ≤ a * b * (Real.sqrt a - Real.sqrt b) ^ 2 := by positivity
    have hq2 : 0 ≤ b * c * (Real.sqrt b - Real.sqrt c) ^ 2 := by positivity
    have hq3 : 0 ≤ a * c * (Real.sqrt a - Real.sqrt c) ^ 2 := by positivity
    have hprod_eq : 2 + (a * b * c) ^ 3 = 3 * (a * b * c) := by linarith
    have habc : a * b * c = 1 := (two_add_cube_eq_three_mul_iff (by positivity)).mp hprod_eq
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ by
      rw [← h, zero_mul, zero_mul] at habc
      exact zero_ne_one habc
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ by
      rw [← h, mul_zero, zero_mul] at habc
      exact zero_ne_one habc
    have hc_pos : 0 < c := lt_of_le_of_ne hc fun h ↦ by
      rw [← h, mul_zero] at habc
      exact zero_ne_one habc
    have hsq1 : a * b * (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by linarith
    have hsq2 : b * c * (Real.sqrt b - Real.sqrt c) ^ 2 = 0 := by linarith
    have hsub1 : Real.sqrt a - Real.sqrt b = 0 := by
      rcases mul_eq_zero.mp hsq1 with hmul | hpow
      · exact absurd hmul (mul_pos ha_pos hb_pos).ne'
      · exact sq_eq_zero_iff.mp hpow
    have hsub2 : Real.sqrt b - Real.sqrt c = 0 := by
      rcases mul_eq_zero.mp hsq2 with hmul | hpow
      · exact absurd hmul (mul_pos hb_pos hc_pos).ne'
      · exact sq_eq_zero_iff.mp hpow
    have hab : a = b := by
      rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, sub_eq_zero.mp hsub1]
    have hbc : b = c := by
      rw [← Real.sq_sqrt hb, ← Real.sq_sqrt hc, sub_eq_zero.mp hsub2]
    have ha3 : a ^ 3 = 1 := calc
      a ^ 3 = a * a * a := by ring
      _ = a * b * c := by simp only [hab, hbc]
      _ = 1 := habc
    have hx0_one : x 0 = 1 := by rw [← hx0, ha3]
    have hx1_one : x 1 = 1 := by rw [← hx1, ← hab, ha3]
    have hx2_one : x 2 = 1 := by rw [← hx2, ← hbc, ← hab, ha3]
    ext i
    fin_cases i <;> simp [hx0_one, hx1_one, hx2_one]
  · rintro rfl
    exact diffFn_ones (by decide)

end Papers.arxiv_2505_12178
