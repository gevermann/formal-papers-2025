module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import TauCeti.Probability.Distributions.Uniform.IntegerInterval

import Mathlib.MeasureTheory.Function.Floor

/-!
# Rounding Operations, Auxiliary Kernels, and Uniform Grid Measures

This module formalizes the foundational rounding operations, trigonometric auxiliary kernels, and
discrete uniform grid measures used in the Fourier-analytic study of rounded discrete random
variables (`arXiv:2504.06601v1`, Sections 1–3).

## Main declarations

- **Rounding operations**: `Papers.«arxiv-2504.06601».roundHalfUp`,
  `Papers.«arxiv-2504.06601».roundHalfUp_def`, `Papers.«arxiv-2504.06601».roundHalfUp_sub_half_le`,
  `Papers.«arxiv-2504.06601».lt_roundHalfUp_add_half`,
  `Papers.«arxiv-2504.06601».roundHalfUp_eq_iff`,
  `Papers.«arxiv-2504.06601».abs_roundHalfUp_sub_le`,
  `Papers.«arxiv-2504.06601».abs_roundHalfUp_le`,
  `Papers.«arxiv-2504.06601».abs_floor_le`, `Papers.«arxiv-2504.06601».abs_ceil_le`,
  `Papers.«arxiv-2504.06601».measurable_roundHalfUp`, `Papers.«arxiv-2504.06601».roundHalfDown`,
  `Papers.«arxiv-2504.06601».roundHalfDown_def`,
  `Papers.«arxiv-2504.06601».roundHalfDown_eq_ceil_sub_half`,
  `Papers.«arxiv-2504.06601».roundHalfDown_sub_half_lt`,
  `Papers.«arxiv-2504.06601».le_roundHalfDown_add_half`,
  `Papers.«arxiv-2504.06601».abs_roundHalfDown_sub_le`,
  `Papers.«arxiv-2504.06601».measurable_roundHalfDown`,
  `Papers.«arxiv-2504.06601».roundHalfUp_eq_roundHalfDown_of_odd`,
  `Papers.«arxiv-2504.06601».roundHalfUp_neg_of_odd`,
  `Papers.«arxiv-2504.06601».roundHalfUp_div_natCast_eq_ediv`,
  `Papers.«arxiv-2504.06601».roundHalfUp_div_natCast_mul_eq`.
- **Auxiliary kernels**: `Papers.«arxiv-2504.06601».roundingKernel`,
  `Papers.«arxiv-2504.06601».roundingKernel_def`,
  `Papers.«arxiv-2504.06601».contDiff_roundingKernel`,
  `Papers.«arxiv-2504.06601».roundingKernel_add_two_pi_mul`,
  `Papers.«arxiv-2504.06601».roundingKernel_zero`,
  `Papers.«arxiv-2504.06601».roundingKernel_two_pi_mul_int`,
  `Papers.«arxiv-2504.06601».roundingKernel_two_pi_mul_eq_zero`,
  `Papers.«arxiv-2504.06601».exp_neg_I_div_eq_one_iff`,
  `Papers.«arxiv-2504.06601».sin_div_two_mul_eq_zero_iff`,
  `Papers.«arxiv-2504.06601».exp_neg_I_div_ne_one_of_Ico`,
  `Papers.«arxiv-2504.06601».roundingKernel_eq_one_sub_div`,
  `Papers.«arxiv-2504.06601».roundingKernel_eq_one_of_exp_eq_one`,
  `Papers.«arxiv-2504.06601».roundingKernel_eq_sin_div`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_def`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_sum_even`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_sum_odd`,
  `Papers.«arxiv-2504.06601».contDiff_centeredRoundingKernel`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_mul_of_even`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_sin_div_of_even`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_mul_of_odd`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_eq_sin_div_of_odd`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_neg_of_odd`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_add_two_pi_mul`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_zero`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_two_pi_mul_int`,
  `Papers.«arxiv-2504.06601».centeredRoundingKernel_two_pi_mul_eq_zero`.
- **Uniform grid laws**: `Papers.«arxiv-2504.06601».unifGridMeasure`,
  `Papers.«arxiv-2504.06601».unifGridMeasure_def`,
  `Papers.«arxiv-2504.06601».centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».centeredUnifGridMeasure_def`,
  `Papers.«arxiv-2504.06601».isProbabilityMeasure_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».isProbabilityMeasure_centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».unifGridMeasure_apply_singleton`,
  `Papers.«arxiv-2504.06601».centeredUnifGridMeasure_apply_singleton`,
  `Papers.«arxiv-2504.06601».ae_unifGridMeasure_grid`,
  `Papers.«arxiv-2504.06601».ae_unifGridMeasure_floor_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».variance_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».ae_centeredUnifGridMeasure_grid`,
  `Papers.«arxiv-2504.06601».ae_centeredUnifGridMeasure_roundHalfUp_eq_zero`,
  `Papers.«arxiv-2504.06601».map_neg_centeredUnifGridMeasure_of_odd`,
  `Papers.«arxiv-2504.06601».integral_centeredUnifGridMeasure_of_even`,
  `Papers.«arxiv-2504.06601».integral_centeredUnifGridMeasure_of_odd`,
  `Papers.«arxiv-2504.06601».variance_centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».memLp_centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».memLp_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».charFun_map_neg_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».charFun_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».charFun_unifGridMeasure_eq_star`,
  `Papers.«arxiv-2504.06601».charFun_map_neg_centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».charFun_centeredUnifGridMeasure`,
  `Papers.«arxiv-2504.06601».charFun_centeredUnifGridMeasure_eq_star`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 1 remark: equivalence
  between rounding `(1 / q)ℤ`-valued variables to integers and rounding integer-valued variables
  to multiples of `q` (`roundHalfUp_div_natCast_eq_ediv`, `roundHalfUp_div_natCast_mul_eq`).
- Section 2 (`\label{SSnot}`), `\eqref{ceil}`, `\eqref{round}`, and `\refR{Rsym}`:
  `roundHalfUp`, `roundHalfDown`, their interval characterizations, measurability, and odd-`q`
  symmetry (`roundHalfUp_eq_roundHalfDown_of_odd`, `roundHalfUp_neg_of_odd`).
- Section 3 (`\label{Schf}`), `\eqref{c1}`, `\eqref{c2e}`, `\eqref{c2o}`, `\eqref{gfU}`, and
  Section 5 `\eqref{m10}`, `\eqref{w10}`: `roundingKernel`, `centeredRoundingKernel`,
  `unifGridMeasure`, `centeredUnifGridMeasure`, their moments, periodicity, values at multiples
  of `2π`, sine-ratio representations, and characteristic function identifications.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2504_06601

/-! ### Rounding operations -/

/-- Round `x : ℝ` to the nearest integer, choosing the larger integer on half-integer ties:
`⌊x + 1 / 2⌋`. -/
noncomputable def roundHalfUp (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Definitional unfolding lemma for `roundHalfUp`. -/
theorem roundHalfUp_def (x : ℝ) : roundHalfUp x = ⌊x + 1 / 2⌋ := (rfl)

/-- The rounded value `roundHalfUp x` is at most `x + 1 / 2`. -/
theorem roundHalfUp_sub_half_le (x : ℝ) : (roundHalfUp x : ℝ) - 1 / 2 ≤ x := by
  have h : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  rw [← roundHalfUp_def] at h
  linarith

/-- Strictly `x < roundHalfUp x + 1 / 2`. -/
theorem lt_roundHalfUp_add_half (x : ℝ) : x < (roundHalfUp x : ℝ) + 1 / 2 := by
  have h : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [← roundHalfUp_def] at h
  linarith

/-- Characterization of `roundHalfUp x = k` by membership in `[k - 1 / 2, k + 1 / 2)`. -/
theorem roundHalfUp_eq_iff {x : ℝ} {k : ℤ} :
    roundHalfUp x = k ↔ (k : ℝ) - 1 / 2 ≤ x ∧ x < (k : ℝ) + 1 / 2 := by
  rw [roundHalfUp_def, Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Characterization of `roundHalfUp x = 0` by membership in `[-1 / 2, 1 / 2)`. -/
@[simp]
theorem roundHalfUp_eq_zero_iff {x : ℝ} :
    roundHalfUp x = 0 ↔ -(1 / 2 : ℝ) ≤ x ∧ x < 1 / 2 := by
  simpa using roundHalfUp_eq_iff (x := x) (k := 0)

/-- The rounding error `|roundHalfUp x - x|` is at most `1 / 2`. -/
theorem abs_roundHalfUp_sub_le (x : ℝ) : |(roundHalfUp x : ℝ) - x| ≤ 1 / 2 := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [roundHalfUp_sub_half_le x], by linarith [lt_roundHalfUp_add_half x]⟩

/-- Triangle-inequality bound `|roundHalfUp x| ≤ |x| + 1 / 2`. -/
theorem abs_roundHalfUp_le (x : ℝ) : |(roundHalfUp x : ℝ)| ≤ |x| + 1 / 2 := by
  have h1 := abs_add_le ((roundHalfUp x : ℝ) - x) x
  have h2 := abs_roundHalfUp_sub_le x
  rw [sub_add_cancel] at h1
  linarith

/-- Triangle-inequality bound `|⌊x⌋| ≤ |x| + 1`. -/
theorem abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 := abs_add_le ((⌊x⌋ : ℝ) - x) x
  have h2 : |(⌊x⌋ : ℝ) - x| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  rw [sub_add_cancel] at h1
  linarith

/-- Triangle-inequality bound `|⌈x⌉| ≤ |x| + 1`. -/
theorem abs_ceil_le (x : ℝ) : |(⌈x⌉ : ℝ)| ≤ |x| + 1 := by
  have h1 := abs_add_le ((⌈x⌉ : ℝ) - x) x
  have h2 : |(⌈x⌉ : ℝ) - x| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [Int.ceil_lt_add_one x], by linarith [Int.le_ceil x]⟩
  rw [sub_add_cancel] at h1
  linarith

/-- `roundHalfUp : ℝ → ℤ` is measurable. -/
@[fun_prop]
theorem measurable_roundHalfUp : Measurable roundHalfUp := by
  rw [show roundHalfUp = fun x : ℝ ↦ ⌊x + 1 / 2⌋ from funext roundHalfUp_def]
  exact (measurable_id.add_const (1 / 2 : ℝ)).floor

/-- Round `x : ℝ` to the nearest integer, choosing the smaller integer on half-integer ties:
`-roundHalfUp (-x)`. -/
noncomputable def roundHalfDown (x : ℝ) : ℤ := -roundHalfUp (-x)

/-- Definitional unfolding lemma for `roundHalfDown`. -/
theorem roundHalfDown_def (x : ℝ) : roundHalfDown x = -roundHalfUp (-x) := (rfl)

/-- Expression for `roundHalfDown` as `⌈x - 1 / 2⌉`. -/
theorem roundHalfDown_eq_ceil_sub_half (x : ℝ) : roundHalfDown x = ⌈x - 1 / 2⌉ := by
  rw [roundHalfDown_def, roundHalfUp_def, show -x + 1 / 2 = -(x - 1 / 2) by ring,
    Int.floor_neg, neg_neg]

/-- Strictly `roundHalfDown x - 1 / 2 < x`. -/
theorem roundHalfDown_sub_half_lt (x : ℝ) : (roundHalfDown x : ℝ) - 1 / 2 < x := by
  have h := lt_roundHalfUp_add_half (-x)
  rw [roundHalfDown_def, Int.cast_neg]
  linarith

/-- The rounded value satisfies `x ≤ roundHalfDown x + 1 / 2`. -/
theorem le_roundHalfDown_add_half (x : ℝ) : x ≤ (roundHalfDown x : ℝ) + 1 / 2 := by
  have h := roundHalfUp_sub_half_le (-x)
  rw [roundHalfDown_def, Int.cast_neg]
  linarith

/-- The rounding error `|roundHalfDown x - x|` is at most `1 / 2`. -/
theorem abs_roundHalfDown_sub_le (x : ℝ) : |(roundHalfDown x : ℝ) - x| ≤ 1 / 2 := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [roundHalfDown_sub_half_lt x], by linarith [le_roundHalfDown_add_half x]⟩

/-- `roundHalfDown : ℝ → ℤ` is measurable. -/
@[fun_prop]
theorem measurable_roundHalfDown : Measurable roundHalfDown := by
  rw [show roundHalfDown = fun x : ℝ ↦ -roundHalfUp (-x) from funext roundHalfDown_def]
  exact (measurable_roundHalfUp.comp measurable_neg).neg

/-- When `q` is odd and `q * x ∈ ℤ`, half-integer ties cannot occur, so `roundHalfUp x` and
`roundHalfDown x` agree. -/
theorem roundHalfUp_eq_roundHalfDown_of_odd {q : ℕ} (hq : Odd q) {x : ℝ} {k : ℤ}
    (hx : (q : ℝ) * x = k) : roundHalfUp x = roundHalfDown x := by
  have hle := roundHalfUp_sub_half_le x
  have hlt := lt_roundHalfUp_add_half x
  have hne : (roundHalfUp x : ℝ) - 1 / 2 ≠ x := by
    intro heq
    have hint : (q : ℤ) * (2 * roundHalfUp x - 1) = 2 * k := by
      have hmul : (q : ℝ) * ((roundHalfUp x : ℝ) - 1 / 2) = k := by rw [heq, hx]
      have hr : ((q : ℤ) * (2 * roundHalfUp x - 1) : ℝ) = (2 * k : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr
    rcases hq with ⟨m, rfl⟩
    have hodd : ((2 * (m : ℤ) + 1) * (2 * roundHalfUp x - 1)) % 2 = 1 := by simp [Int.mul_emod]
    push_cast at hint
    rw [hint] at hodd
    omega
  have hstrict : (roundHalfUp x : ℝ) - 1 / 2 < x := lt_of_le_of_ne hle hne
  have hneg : roundHalfUp (-x) = -roundHalfUp x := by
    rw [roundHalfUp_eq_iff, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  rw [roundHalfDown_def, hneg, neg_neg]

/-- When `q` is odd and `q * x ∈ ℤ`, `roundHalfUp (-x) = -roundHalfUp x`. -/
theorem roundHalfUp_neg_of_odd {q : ℕ} (hq : Odd q) {x : ℝ} {k : ℤ}
    (hx : (q : ℝ) * x = k) : roundHalfUp (-x) = -roundHalfUp x := by
  rw [roundHalfUp_eq_roundHalfDown_of_odd hq hx, roundHalfDown_def, neg_neg]

private lemma floor_div_natCast_eq_ediv (q : ℕ) (k : ℤ) :
    ⌊(k : ℝ) / q⌋ = k / (q : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

/-- Expressing `roundHalfUp (k / q)` via Euclidean integer division by `2 * q`. -/
theorem roundHalfUp_div_natCast_eq_ediv {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    roundHalfUp ((k : ℝ) / q) = (2 * k + q) / (2 * (q : ℤ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hrewrite : (k : ℝ) / q + 1 / 2 = ((2 * k + q : ℤ) : ℝ) / ((2 * q : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [roundHalfUp_def, hrewrite, floor_div_natCast_eq_ediv]
  push_cast
  rfl

/-- Rounding an integer `k` to the nearest multiple of `q` (breaking ties upwards) via
`roundHalfUp ((k : ℝ) / q) * q`. -/
theorem roundHalfUp_div_natCast_mul_eq {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    roundHalfUp ((k : ℝ) / q) * (q : ℤ) =
      (k + (q : ℤ) / 2) - (k + (q : ℤ) / 2) % (q : ℤ) := by
  have hqpos : (0 : ℤ) < q := by omega
  have hediv : (2 * k + (q : ℤ)) / (2 * (q : ℤ)) = (k + (q : ℤ) / 2) / (q : ℤ) := by
    have hdiv : (q : ℤ) = 2 * ((q : ℤ) / 2) + (q : ℤ) % 2 := (Int.mul_ediv_add_emod q 2).symm
    have hmod : (q : ℤ) % 2 = 0 ∨ (q : ℤ) % 2 = 1 := Int.emod_two_eq_zero_or_one q
    set d := (k + (q : ℤ) / 2) / (q : ℤ)
    set r := (k + (q : ℤ) / 2) % (q : ℤ)
    have hkr : k + (q : ℤ) / 2 = (q : ℤ) * d + r := (Int.mul_ediv_add_emod _ _).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hqpos.ne'
    have hrq : r < q := Int.emod_lt_of_pos _ hqpos
    have hr2 : 2 * k + (q : ℤ) = (2 * (q : ℤ)) * d + (2 * r + (q : ℤ) % 2) := by linarith
    have hrem : 2 * r + (q : ℤ) % 2 < 2 * (q : ℤ) := by omega
    rw [hr2, Int.mul_add_ediv_left _ _ (by positivity),
      Int.ediv_eq_zero_of_lt (by omega) hrem, add_zero]
  rw [roundHalfUp_div_natCast_eq_ediv hq, hediv, mul_comm,
    eq_sub_iff_add_eq, Int.mul_ediv_add_emod]

/-! ### Auxiliary kernels -/

private lemma contDiff_exp_neg_I_mul_div (q : ℕ) (k : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ))) := by
  have hofReal : ContDiff ℝ n (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact (((contDiff_const.mul hofReal).mul contDiff_const).div_const _).cexp

private lemma exp_neg_I_mul_div_add_two_pi_mul {q : ℕ} (hq : q ≠ 0) (t : ℝ) (k m : ℤ) :
    Complex.exp (-Complex.I * ((t + 2 * Real.pi * q * m : ℝ) : ℂ) * (k : ℂ) / (q : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hexp :
      -Complex.I * ((t + 2 * Real.pi * q * m : ℝ) : ℂ) * (k : ℂ) / (q : ℂ) =
        -Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ) +
          (-(k * m) : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hqC]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The auxiliary kernel `h_q(t) = q⁻¹ ∑_{k=0}^{q-1} exp(-i t k / q)` used for `⌊X⌋`. -/
noncomputable def roundingKernel (q : ℕ) (t : ℝ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ k ∈ Finset.range q, Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ))

/-- Definitional unfolding lemma for `roundingKernel`. -/
theorem roundingKernel_def (q : ℕ) (t : ℝ) :
    roundingKernel q t =
      (q : ℂ)⁻¹ * ∑ k ∈ Finset.range q, Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) :=
  (rfl)

/-- `roundingKernel q` is infinitely differentiable (`C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_roundingKernel (q : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (roundingKernel q) := by
  unfold roundingKernel
  exact ContDiff.const_smul (c := (q : ℂ)⁻¹)
    (ContDiff.sum fun k _ ↦ by simpa using contDiff_exp_neg_I_mul_div q (k : ℤ))

/-- `roundingKernel q` is `2πq`-periodic. -/
theorem roundingKernel_add_two_pi_mul (q : ℕ) (t : ℝ) (m : ℤ) :
    roundingKernel q (t + 2 * Real.pi * q * m) = roundingKernel q t := by
  by_cases hq : q = 0
  · subst hq; simp [roundingKernel_def]
  simp only [roundingKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using exp_neg_I_mul_div_add_two_pi_mul hq t (k : ℤ) m

/-- Value of `roundingKernel q` at `0` for `1 ≤ q`. -/
@[simp]
theorem roundingKernel_zero {q : ℕ} (hq : 1 ≤ q) : roundingKernel q 0 = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [roundingKernel_def, inv_mul_cancel₀ hqC]

/-- Characterization of `Complex.exp (-i t / q) = 1` for real `t` and `1 ≤ q`. -/
theorem exp_neg_I_div_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    Complex.exp (-Complex.I * t / q) = 1 ↔ ∃ m : ℤ, t = 2 * Real.pi * q * m := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hmul : (t : ℂ) = (((-n : ℤ) * (2 * Real.pi * q) : ℝ) : ℂ) := by
      have h1 := congrArg (fun z : ℂ ↦ z * (q : ℂ) * Complex.I) hn
      calc
        (t : ℂ) = -(t : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
        _ = (-Complex.I * t / q) * q * Complex.I := by field_simp [hqC]
        _ = (n * (2 * Real.pi * Complex.I)) * q * Complex.I := h1
        _ = (n : ℂ) * (2 * Real.pi * q) * Complex.I ^ 2 := by ring
        _ = (((-n : ℤ) * (2 * Real.pi * q) : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
    exact (Complex.ofReal_inj.mp hmul).trans (by ring)
  · rintro ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    push_cast; field_simp [hqC]

/-- Characterization of `sin (t / (2 * q)) = 0` for real `t` and `1 ≤ q`. -/
theorem sin_div_two_mul_eq_zero_iff {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    Real.sin (t / (2 * q)) = 0 ↔ ∃ m : ℤ, t = 2 * Real.pi * q * m := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  rw [Real.sin_eq_zero_iff]
  refine exists_congr fun m ↦ ?_
  constructor
  · intro hm
    calc
      t = (t / (2 * q)) * (2 * q) := by field_simp [hqR]
      _ = ((m : ℝ) * Real.pi) * (2 * q) := by rw [hm]
      _ = 2 * Real.pi * q * m := by ring
  · rintro rfl
    field_simp [hqR]

private lemma not_dvd_natCast_of_pos_of_lt {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    ¬ (q : ℤ) ∣ (j : ℤ) :=
  Int.natCast_dvd_natCast.not.mpr (Nat.not_dvd_of_pos_of_lt hj0 hjq)

/-- Nonvanishing of `Complex.exp (-2π i j / q) - 1` for `1 ≤ j < q`. -/
theorem exp_neg_I_div_ne_one_of_Ico {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    Complex.exp (-Complex.I * (2 * Real.pi * j) / q) ≠ 1 := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  rw [show -Complex.I * (2 * (Real.pi : ℂ) * j) / q =
    -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / q by push_cast; ring]
  rw [ne_eq, exp_neg_I_div_eq_one_iff hq]
  rintro ⟨m, hm⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hjm : (j : ℝ) = q * m := mul_left_cancel₀ hpi.ne' (by linarith)
  exact not_dvd_natCast_of_pos_of_lt hj0 hjq ⟨m, by exact_mod_cast hjm⟩

/-- Geometric-sum formula `(1 - e^{-it}) / (q (1 - e^{-it/q}))` when `e^{-it/q} ≠ 1`. -/
theorem roundingKernel_eq_one_sub_div {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : Complex.exp (-Complex.I * t / q) ≠ 1) :
    roundingKernel q t =
      (1 - Complex.exp (-Complex.I * t)) / (q * (1 - Complex.exp (-Complex.I * t / q))) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w : ℂ := Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))
  have hterm (k : ℕ) : Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) = w ^ k := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hwq : w ^ q = Complex.exp (-Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; field_simp [hqC]
  rw [roundingKernel_def]
  simp_rw [hterm]
  rw [geom_sum_eq ht, hwq]
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr ht.symm
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp [hqC, h1w, hw1]
  ring

/-- `roundingKernel q t = 1` whenever `e^{-it/q} = 1` (for `1 ≤ q`). -/
theorem roundingKernel_eq_one_of_exp_eq_one {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : Complex.exp (-Complex.I * t / q) = 1) : roundingKernel q t = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (k : ℕ) : Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) = 1 := by
    have hpow : Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ)) ^ k := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow, ht, one_pow]
  rw [roundingKernel_def]
  simp_rw [hterm]
  simp [hqC]

/-- Values of `roundingKernel q` at integer multiples `2πj` (`1 ≤ q`): `1` if `q ∣ j`, else `0`. -/
theorem roundingKernel_two_pi_mul_int {q : ℕ} (hq : 1 ≤ q) (j : ℤ) :
    roundingKernel q (2 * Real.pi * j) = if (q : ℤ) ∣ j then 1 else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hshift : 2 * Real.pi * ((q : ℤ) * m : ℤ) = 0 + 2 * Real.pi * q * m := by
      push_cast; ring
    rw [hshift, roundingKernel_add_two_pi_mul, roundingKernel_zero hq]
  · have hne : Complex.exp (-Complex.I * (2 * Real.pi * j : ℝ) / q) ≠ 1 := by
      rw [ne_eq, exp_neg_I_div_eq_one_iff hq]
      rintro ⟨m, hm⟩
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hjm : (j : ℝ) = q * m := mul_left_cancel₀ hpi.ne' (by linarith)
      exact hdvd ⟨m, by exact_mod_cast hjm⟩
    rw [roundingKernel_eq_one_sub_div hq hne]
    have harg :
        -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) = (-j : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Vanishing of `roundingKernel q` at `2πj` for `1 ≤ j < q`. -/
theorem roundingKernel_two_pi_mul_eq_zero {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    roundingKernel q (2 * Real.pi * j) = 0 := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  rw [show (2 * Real.pi * j : ℝ) = 2 * Real.pi * ((j : ℤ) : ℝ) by norm_cast,
    roundingKernel_two_pi_mul_int hq (j : ℤ)]
  simp [not_dvd_natCast_of_pos_of_lt hj0 hjq]

private lemma one_sub_exp_neg_I_mul (θ : ℝ) :
    1 - Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    1 - Complex.exp (-Complex.I * (θ : ℂ))
        = (Complex.exp ((θ : ℂ) / 2 * Complex.I) - Complex.exp (-((θ : ℂ) / 2) * Complex.I)) *
            Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
          rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
          rw [show (θ : ℂ) / 2 * Complex.I + -Complex.I * (θ : ℂ) / 2 = 0 by ring,
            show -((θ : ℂ) / 2) * Complex.I + -Complex.I * (θ : ℂ) / 2 = -Complex.I * θ by ring,
            Complex.exp_zero]
    _ = 2 * Complex.I *
          ((Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) *
          Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
        push_cast
        linear_combination
          -(Complex.exp (-(↑θ / 2) * Complex.I) - Complex.exp (↑θ / 2 * Complex.I)) *
            Complex.exp (-Complex.I * ↑θ / 2) * hI

/-- Sine-ratio representation of `roundingKernel q` away from zeros of `sin (t / (2 * q))`. -/
theorem roundingKernel_eq_sin_div {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (hsin : Real.sin (t / (2 * q)) ≠ 0) :
    roundingKernel q t =
      (Real.sin (t / 2) / (q * Real.sin (t / (2 * q)))) *
        Complex.exp (-Complex.I * ((q - 1 : ℝ) / (2 * q)) * t) := by
  have ht : Complex.exp (-Complex.I * t / q) ≠ 1 := by
    rw [ne_eq, exp_neg_I_div_eq_one_iff hq]
    rwa [← sin_div_two_mul_eq_zero_iff hq]
  rw [roundingKernel_eq_one_sub_div hq ht]
  have hnum := one_sub_exp_neg_I_mul t
  have hden := one_sub_exp_neg_I_mul (t / q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsinC : (Real.sin (t / (2 * q)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hexp_ne : Complex.exp (-Complex.I * ((t / q : ℝ) : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hden' :
      1 - Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ)) =
        2 * Complex.I * (Real.sin (t / (2 * q)) : ℂ) *
          Complex.exp (-Complex.I * ((t / q : ℝ) : ℂ) / 2) := by
    convert hden using 2
    · push_cast; ring_nf
    · congr 2; ring_nf
  rw [hnum, hden']
  have hexp_ratio :
      Complex.exp (-Complex.I * (t : ℂ) / 2) / Complex.exp (-Complex.I * ((t / q : ℝ) : ℂ) / 2) =
        Complex.exp (-Complex.I * (((q - 1 : ℝ) / (2 * q) : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    field_simp [hqC]
    ring
  calc
    2 * Complex.I * (Real.sin (t / 2) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) / 2) /
        (q * (2 * Complex.I * (Real.sin (t / (2 * q)) : ℂ) *
          Complex.exp (-Complex.I * ((t / q : ℝ) : ℂ) / 2)))
        = ((Real.sin (t / 2) : ℂ) / (q * (Real.sin (t / (2 * q)) : ℂ))) *
            (Complex.exp (-Complex.I * (t : ℂ) / 2) /
              Complex.exp (-Complex.I * ((t / q : ℝ) : ℂ) / 2)) := by
          field_simp [hqC, hsinC, h2I, hexp_ne]
    _ = (Real.sin (t / 2) / (q * Real.sin (t / (2 * q)))) *
          Complex.exp (-Complex.I * ((q - 1 : ℝ) / (2 * q)) * t) := by
        rw [hexp_ratio]
        push_cast
        rfl

/-- The centered auxiliary kernel `\tilde{h}_q(t)` used for `roundHalfUp X`. -/
noncomputable def centeredRoundingKernel (q : ℕ) (t : ℝ) : ℂ :=
  (q : ℂ)⁻¹ *
    ∑ k ∈ Finset.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ),
      Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ))

/-- Definitional unfolding lemma for `centeredRoundingKernel`. -/
theorem centeredRoundingKernel_def (q : ℕ) (t : ℝ) :
    centeredRoundingKernel q t =
      (q : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ),
          Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) :=
  (rfl)

/-- Sum expression for `centeredRoundingKernel q` when `q` is even. -/
theorem centeredRoundingKernel_eq_sum_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) (t : ℝ) :
    centeredRoundingKernel q t =
      (q : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc (-((q : ℤ) / 2)) ((q : ℤ) / 2 - 1),
          Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) := by
  rw [centeredRoundingKernel_def]
  rcases heven with ⟨m, rfl⟩
  rw [show -(((m + m) / 2 : ℕ) : ℤ) = -(((m + m : ℕ) : ℤ) / 2) by omega,
    show ((((m + m) - 1) / 2 : ℕ) : ℤ) = ((m + m : ℕ) : ℤ) / 2 - 1 by omega]

/-- Sum expression for `centeredRoundingKernel q` when `q` is odd. -/
theorem centeredRoundingKernel_eq_sum_odd {q : ℕ} (hodd : Odd q) (t : ℝ) :
    centeredRoundingKernel q t =
      (q : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc (-(((q : ℤ) - 1) / 2)) (((q : ℤ) - 1) / 2),
          Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) / (q : ℂ)) := by
  rw [centeredRoundingKernel_def]
  rcases hodd with ⟨m, rfl⟩
  rw [show -(((2 * m + 1) / 2 : ℕ) : ℤ) = -((((2 * m + 1 : ℕ) : ℤ) - 1) / 2) by omega,
    show ((((2 * m + 1) - 1) / 2 : ℕ) : ℤ) = (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 by omega]

/-- `centeredRoundingKernel q` is infinitely differentiable (`C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_centeredRoundingKernel (q : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (centeredRoundingKernel q) := by
  unfold centeredRoundingKernel
  exact ContDiff.const_smul (c := (q : ℂ)⁻¹)
    (ContDiff.sum fun k _ ↦ contDiff_exp_neg_I_mul_div q k)

private lemma centeredRoundingKernel_eq_mul_shift {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    centeredRoundingKernel q t =
      Complex.exp (Complex.I * (t : ℂ) * ((q / 2 : ℕ) : ℂ) / (q : ℂ)) * roundingKernel q t := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [centeredRoundingKernel_def, roundingKernel_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun k _ ↦ (k + ((q / 2 : ℕ) : ℤ)).toNat)
    (fun j _ ↦ (j : ℤ) - ((q / 2 : ℕ) : ℤ))
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun _ hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by simp) ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_cast : (((k + ((q / 2 : ℕ) : ℤ)).toNat : ℕ) : ℂ) = (k : ℂ) + ((q / 2 : ℕ) : ℂ) := by
    have hZ : ((k + ((q / 2 : ℕ) : ℤ)).toNat : ℤ) = k + (q / 2 : ℕ) :=
      Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, hZ]
    simp only [Int.cast_add, Int.cast_natCast]
  rw [← Complex.exp_add]; congr 1; rw [hk_cast]; field_simp [hqC]; ring

/-- Relation `centeredRoundingKernel q t = exp (i t / 2) * roundingKernel q t` for even `q`. -/
theorem centeredRoundingKernel_eq_mul_of_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) (t : ℝ) :
    centeredRoundingKernel q t = Complex.exp (Complex.I * t / 2) * roundingKernel q t := by
  rw [centeredRoundingKernel_eq_mul_shift hq t]
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : ((m + m) / 2 : ℕ) = m := by omega
  congr 2
  rw [hhalf]
  push_cast
  field_simp [hmC]
  ring

/-- Sine-ratio representation of `centeredRoundingKernel q` for even `q`. -/
theorem centeredRoundingKernel_eq_sin_div_of_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) {t : ℝ}
    (hsin : Real.sin (t / (2 * q)) ≠ 0) :
    centeredRoundingKernel q t =
      (Real.sin (t / 2) / (q * Real.sin (t / (2 * q)))) *
        Complex.exp (Complex.I * t / (2 * q)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [centeredRoundingKernel_eq_mul_of_even hq heven t, roundingKernel_eq_sin_div hq hsin,
    mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hqC]
  ring

/-- Relation `centeredRoundingKernel q t = exp (i ((q - 1) / (2q)) t) * roundingKernel q t` for
odd `q`. -/
theorem centeredRoundingKernel_eq_mul_of_odd {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) (t : ℝ) :
    centeredRoundingKernel q t =
      Complex.exp (Complex.I * ((q - 1 : ℝ) / (2 * q)) * t) * roundingKernel q t := by
  rw [centeredRoundingKernel_eq_mul_shift hq t]
  rcases hodd with ⟨m, rfl⟩
  have hqC : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  have hhalf : ((2 * m + 1) / 2 : ℕ) = m := by omega
  congr 2
  rw [hhalf]
  push_cast
  field_simp [hqC]
  ring

/-- Sine-ratio representation of `centeredRoundingKernel q` for odd `q`. -/
theorem centeredRoundingKernel_eq_sin_div_of_odd {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) {t : ℝ}
    (hsin : Real.sin (t / (2 * q)) ≠ 0) :
    centeredRoundingKernel q t =
      ((Real.sin (t / 2) / (q * Real.sin (t / (2 * q))) : ℝ) : ℂ) := by
  rw [centeredRoundingKernel_eq_mul_of_odd hq hodd t, roundingKernel_eq_sin_div hq hsin,
    mul_left_comm, ← Complex.exp_add]
  rw [show Complex.I * ((q - 1 : ℝ) / (2 * q)) * t +
        -Complex.I * ((q - 1 : ℝ) / (2 * q)) * t = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]
  push_cast
  rfl

/-- Symmetry `centeredRoundingKernel q (-t) = centeredRoundingKernel q t` for odd `q`. -/
theorem centeredRoundingKernel_neg_of_odd {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) (t : ℝ) :
    centeredRoundingKernel q (-t) = centeredRoundingKernel q t := by
  rw [centeredRoundingKernel_eq_mul_of_odd hq hodd (-t),
    centeredRoundingKernel_eq_mul_of_odd hq hodd t, roundingKernel_def, roundingKernel_def,
    mul_left_comm, mul_left_comm _ (q : ℂ)⁻¹]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij' (fun k _ ↦ q - 1 - k) (fun k _ ↦ q - 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_cast : ((q - 1 - k : ℕ) : ℂ) = (q : ℂ) - 1 - (k : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hq, Nat.cast_one]
    rw [← Complex.exp_add, ← Complex.exp_add, hk_cast]
    congr 1
    push_cast
    field_simp [hqC]
    ring

/-- `centeredRoundingKernel q` is `2πq`-periodic. -/
theorem centeredRoundingKernel_add_two_pi_mul (q : ℕ) (t : ℝ) (m : ℤ) :
    centeredRoundingKernel q (t + 2 * Real.pi * q * m) = centeredRoundingKernel q t := by
  by_cases hq : q = 0
  · subst hq; simp [centeredRoundingKernel_def]
  simp only [centeredRoundingKernel_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ exp_neg_I_mul_div_add_two_pi_mul hq t k m

/-- Value of `centeredRoundingKernel q` at `0` for `1 ≤ q`. -/
@[simp]
theorem centeredRoundingKernel_zero {q : ℕ} (hq : 1 ≤ q) : centeredRoundingKernel q 0 = 1 := by
  rw [centeredRoundingKernel_eq_mul_shift hq 0, roundingKernel_zero hq]
  simp

/-- Values of `centeredRoundingKernel q` at integer multiples `2πj` (`1 ≤ q`): `1` if `q ∣ j`,
else `0`. -/
theorem centeredRoundingKernel_two_pi_mul_int {q : ℕ} (hq : 1 ≤ q) (j : ℤ) :
    centeredRoundingKernel q (2 * Real.pi * j) = if (q : ℤ) ∣ j then 1 else 0 := by
  rw [centeredRoundingKernel_eq_mul_shift hq, roundingKernel_two_pi_mul_int hq j]
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : Complex.I * ((2 * Real.pi * ((q : ℤ) * m : ℤ) : ℝ) : ℂ) *
        ((q / 2 : ℕ) : ℂ) / (q : ℂ) = (((q / 2 : ℕ) : ℤ) * m : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast, Complex.ofReal_natCast]
      field_simp [hqC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp

/-- Vanishing of `centeredRoundingKernel q` at `2πj` for `1 ≤ j < q`. -/
theorem centeredRoundingKernel_two_pi_mul_eq_zero {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    centeredRoundingKernel q (2 * Real.pi * j) = 0 := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  rw [show (2 * Real.pi * j : ℝ) = 2 * Real.pi * ((j : ℤ) : ℝ) by norm_cast,
    centeredRoundingKernel_two_pi_mul_int hq (j : ℤ)]
  simp [not_dvd_natCast_of_pos_of_lt hj0 hjq]

/-! ### Uniform grid laws -/

/-- The uniform measure on `{k / q : 0 ≤ k < q}` in `[0, 1)`. -/
noncomputable def unifGridMeasure (q : ℕ) : Measure ℝ :=
  (uniformOn (Set.Icc (0 : ℤ) ((q : ℤ) - 1))).map (fun k : ℤ ↦ (k : ℝ) / q)

/-- Definitional unfolding lemma for `unifGridMeasure`. -/
theorem unifGridMeasure_def (q : ℕ) :
    unifGridMeasure q =
      (uniformOn (Set.Icc (0 : ℤ) ((q : ℤ) - 1))).map (fun k : ℤ ↦ (k : ℝ) / q) :=
  (rfl)

/-- The uniform measure on `{k / q : -⌊q / 2⌋ ≤ k ≤ ⌊(q - 1) / 2⌋}` in `[-1 / 2, 1 / 2)`. -/
noncomputable def centeredUnifGridMeasure (q : ℕ) : Measure ℝ :=
  (uniformOn (Set.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ))).map
    (fun k : ℤ ↦ (k : ℝ) / q)

/-- Definitional unfolding lemma for `centeredUnifGridMeasure`. -/
theorem centeredUnifGridMeasure_def (q : ℕ) :
    centeredUnifGridMeasure q =
      (uniformOn (Set.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ))).map
        (fun k : ℤ ↦ (k : ℝ) / q) :=
  (rfl)

/-- `unifGridMeasure q` is a probability measure for `1 ≤ q`. -/
theorem isProbabilityMeasure_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (unifGridMeasure q) := by
  rw [unifGridMeasure_def]
  have hprob : IsProbabilityMeasure (uniformOn (Set.Icc (0 : ℤ) ((q : ℤ) - 1))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by omega)
  infer_instance

/-- `centeredUnifGridMeasure q` is a probability measure for `1 ≤ q`. -/
theorem isProbabilityMeasure_centeredUnifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (centeredUnifGridMeasure q) := by
  rw [centeredUnifGridMeasure_def]
  have hprob : IsProbabilityMeasure
      (uniformOn (Set.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by omega)
  infer_instance

private lemma uniformOn_Icc_map_div_apply_singleton {q : ℕ} (hq : 1 ≤ q) {a b k : ℤ}
    (hka : a ≤ k) (hkb : k ≤ b) :
    ((uniformOn (Set.Icc a b)).map (fun j : ℤ ↦ (j : ℝ) / q)) {(k : ℝ) / q} =
      (((b + 1 - a).toNat : ℝ≥0∞))⁻¹ := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun j : ℤ ↦ (j : ℝ) / q) ⁻¹' {(k : ℝ) / q} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, div_left_inj₀ hqR, Int.cast_inj]
  rw [hpre, TauCeti.Probability.uniformOn_Icc_int_apply_singleton]
  simp [Set.mem_Icc, hka, hkb]

/-- Atom mass of `unifGridMeasure q` at `(k : ℝ) / q` for `0 ≤ k < q`. -/
theorem unifGridMeasure_apply_singleton {q : ℕ} (hq : 1 ≤ q) {k : ℤ} (hk0 : 0 ≤ k)
    (hkq : k < q) : unifGridMeasure q {(k : ℝ) / q} = (q : ℝ≥0∞)⁻¹ := by
  rw [unifGridMeasure_def, uniformOn_Icc_map_div_apply_singleton hq hk0 (by omega)]
  have hN : ((q : ℤ) - 1 + 1 - 0).toNat = q := by omega
  rw [hN]

/-- Atom mass of `centeredUnifGridMeasure q` at `(k : ℝ) / q` for `-⌊q / 2⌋ ≤ k ≤ ⌊(q - 1) / 2⌋`.
-/
theorem centeredUnifGridMeasure_apply_singleton {q : ℕ} (hq : 1 ≤ q) {k : ℤ}
    (hk1 : -((q / 2 : ℕ) : ℤ) ≤ k) (hk2 : k ≤ (((q - 1) / 2 : ℕ) : ℤ)) :
    centeredUnifGridMeasure q {(k : ℝ) / q} = (q : ℝ≥0∞)⁻¹ := by
  rw [centeredUnifGridMeasure_def, uniformOn_Icc_map_div_apply_singleton hq hk1 hk2]
  have hN : ((((q - 1) / 2 : ℕ) : ℤ) + 1 - (-((q / 2 : ℕ) : ℤ))).toNat = q := by omega
  rw [hN]

private lemma ae_mem_image_uniformOn_Icc {q : ℕ} (a b : ℤ) :
    ∀ᵐ x ∂(uniformOn (Set.Icc a b)).map (fun k : ℤ ↦ (k : ℝ) / q),
      ∃ k ∈ Finset.Icc a b, x = (k : ℝ) / q := by
  have hmem := Finset.ae_mem_image_map_uniformOn_finset
    (Finset.Icc a b) (fun k : ℤ ↦ (k : ℝ) / q)
  simp only [Finset.coe_Icc] at hmem
  filter_upwards [hmem] with x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

/-- Almost surely under `unifGridMeasure q`, `x` lies in the `(1 / q)ℤ` grid. -/
theorem ae_unifGridMeasure_grid {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂unifGridMeasure q, ∃ k : ℤ, (q : ℝ) * x = k := by
  rw [unifGridMeasure_def]
  filter_upwards [ae_mem_image_uniformOn_Icc (q := q) 0 ((q : ℤ) - 1)] with x hx
  rcases hx with ⟨k, _, rfl⟩
  have hqR : (q : ℝ) ≠ 0 := by positivity
  exact ⟨k, by field_simp [hqR]⟩

/-- Almost surely under `unifGridMeasure q`, `⌊x⌋ = 0` (i.e. `x ∈ [0, 1)`). -/
theorem ae_unifGridMeasure_floor_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂unifGridMeasure q, ⌊x⌋ = 0 := by
  rw [unifGridMeasure_def]
  filter_upwards [ae_mem_image_uniformOn_Icc (q := q) 0 ((q : ℤ) - 1)] with x hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk
  have hqR : (0 : ℝ) < q := by positivity
  rw [Int.floor_eq_zero_iff, Set.mem_Ico]
  refine ⟨div_nonneg (by exact_mod_cast hk.1) hqR.le, ?_⟩
  rw [div_lt_one hqR]
  exact_mod_cast (by omega : k < (q : ℤ))

/-- Mean of `unifGridMeasure q` for `1 ≤ q`: `(q - 1) / (2 * q)`. -/
theorem integral_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, x ∂unifGridMeasure q = (q - 1 : ℝ) / (2 * q) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  rw [unifGridMeasure_def, integral_map (by fun_prop) (by fun_prop), integral_div,
    TauCeti.Probability.integral_intCast_uniformOn_Icc (by omega)]
  push_cast
  field_simp [hqR]
  ring

/-- Variance of `unifGridMeasure q` for `1 ≤ q`: `(q ^ 2 - 1) / (12 * q ^ 2)`. -/
theorem variance_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    variance id (unifGridMeasure q) = (q ^ 2 - 1 : ℝ) / (12 * q ^ 2) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  rw [unifGridMeasure_def, variance_id_map (by fun_prop)]
  rw [show (fun k : ℤ ↦ (k : ℝ) / q) = fun k : ℤ ↦ (q : ℝ)⁻¹ * (k : ℝ) by ext k; ring,
    variance_const_mul, TauCeti.Probability.variance_intCast_uniformOn_Icc (by omega)]
  push_cast
  field_simp [hqR]
  ring

/-- Almost surely under `centeredUnifGridMeasure q`, `x` lies in the `(1 / q)ℤ` grid. -/
theorem ae_centeredUnifGridMeasure_grid {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂centeredUnifGridMeasure q, ∃ k : ℤ, (q : ℝ) * x = k := by
  rw [centeredUnifGridMeasure_def]
  filter_upwards [ae_mem_image_uniformOn_Icc (q := q) (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ)]
    with x hx
  rcases hx with ⟨k, _, rfl⟩
  have hqR : (q : ℝ) ≠ 0 := by positivity
  exact ⟨k, by field_simp [hqR]⟩

/-- Almost surely under `centeredUnifGridMeasure q`, `roundHalfUp x = 0`
(i.e. `x ∈ [-1 / 2, 1 / 2)`). -/
theorem ae_centeredUnifGridMeasure_roundHalfUp_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂centeredUnifGridMeasure q, roundHalfUp x = 0 := by
  rw [centeredUnifGridMeasure_def]
  filter_upwards [ae_mem_image_uniformOn_Icc (q := q) (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ)]
    with x hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk
  have hqR : (0 : ℝ) < q := by positivity
  have hlow : -((q : ℝ)) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : -((q : ℤ)) ≤ 2 * k)
  have hhigh : 2 * (k : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 * k < (q : ℤ))
  rw [roundHalfUp_eq_zero_iff]
  exact ⟨by rw [le_div_iff₀ hqR]; linarith, by rw [div_lt_div_iff₀ hqR zero_lt_two]; linarith⟩

/-- Reflection invariance of `centeredUnifGridMeasure q` when `q` is odd. -/
theorem map_neg_centeredUnifGridMeasure_of_odd {q : ℕ} (hodd : Odd q) :
    (centeredUnifGridMeasure q).map (fun x : ℝ ↦ -x) = centeredUnifGridMeasure q := by
  have hsymm : -((q / 2 : ℕ) : ℤ) = -(((q - 1) / 2 : ℕ) : ℤ) := by
    rcases hodd with ⟨m, rfl⟩; omega
  rw [centeredUnifGridMeasure_def, hsymm, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun x : ℝ ↦ -x) ∘ (fun k : ℤ ↦ (k : ℝ) / q) =
      (fun k : ℤ ↦ (k : ℝ) / q) ∘ (fun k : ℤ ↦ -k) := by
    ext k; simp [neg_div]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_neg_uniformOn_Icc_int, neg_neg]

/-- Mean of `centeredUnifGridMeasure q` when `q` is even: `-1 / (2 * q)`. -/
theorem integral_centeredUnifGridMeasure_of_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) :
    ∫ x, x ∂centeredUnifGridMeasure q = -1 / (2 * q) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hsum : -((q / 2 : ℕ) : ℤ) + (((q - 1) / 2 : ℕ) : ℤ) = -1 := by
    rcases heven with ⟨m, rfl⟩; omega
  rw [centeredUnifGridMeasure_def, integral_map (by fun_prop) (by fun_prop), integral_div,
    TauCeti.Probability.integral_intCast_uniformOn_Icc (by omega)]
  have hsumR : ((-((q / 2 : ℕ) : ℤ) : ℝ) + ((((q - 1) / 2 : ℕ) : ℤ) : ℝ)) = -1 := by
    exact_mod_cast hsum
  simp only [Int.cast_neg, Int.cast_natCast] at hsumR ⊢
  rw [hsumR]
  field_simp [hqR]

/-- Mean of `centeredUnifGridMeasure q` when `q` is odd: `0`. -/
theorem integral_centeredUnifGridMeasure_of_odd {q : ℕ} (hodd : Odd q) :
    ∫ x, x ∂centeredUnifGridMeasure q = 0 := by
  have hsum : -((q / 2 : ℕ) : ℤ) + (((q - 1) / 2 : ℕ) : ℤ) = 0 := by
    rcases hodd with ⟨m, rfl⟩; omega
  rw [centeredUnifGridMeasure_def, integral_map (by fun_prop) (by fun_prop), integral_div,
    TauCeti.Probability.integral_intCast_uniformOn_Icc (by omega)]
  have hsumR : ((-((q / 2 : ℕ) : ℤ) : ℝ) + ((((q - 1) / 2 : ℕ) : ℤ) : ℝ)) = 0 := by
    exact_mod_cast hsum
  simp only [Int.cast_neg, Int.cast_natCast] at hsumR ⊢
  rw [hsumR]
  simp

/-- Variance of `centeredUnifGridMeasure q` for `1 ≤ q`: `(q ^ 2 - 1) / (12 * q ^ 2)`. -/
theorem variance_centeredUnifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    variance id (centeredUnifGridMeasure q) = (q ^ 2 - 1 : ℝ) / (12 * q ^ 2) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hcard : (((q - 1) / 2 : ℕ) : ℤ) - (-((q / 2 : ℕ) : ℤ)) + 1 = q := by omega
  rw [centeredUnifGridMeasure_def, variance_id_map (by fun_prop),
    show (fun k : ℤ ↦ (k : ℝ) / q) = fun k : ℤ ↦ (q : ℝ)⁻¹ * (k : ℝ) by ext k; ring,
    variance_const_mul, TauCeti.Probability.variance_intCast_uniformOn_Icc (by omega)]
  have hcardR : ((((q - 1) / 2 : ℕ) : ℤ) : ℝ) - (-((q / 2 : ℕ) : ℤ) : ℝ) + 1 = q := by
    exact_mod_cast hcard
  simp only [Int.cast_neg, Int.cast_natCast] at hcardR ⊢
  rw [hcardR]
  field_simp [hqR]

/-- `id` belongs to `L^r(unifGridMeasure q)` for all `r : ℝ≥0∞` and `1 ≤ q`. -/
theorem memLp_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) (r : ℝ≥0∞) :
    MemLp id r (unifGridMeasure q) := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_unifGridMeasure_floor_eq_zero hq] with x hx
  rw [Int.floor_eq_zero_iff, Set.mem_Ico] at hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.le

/-- `id` belongs to `L^r(centeredUnifGridMeasure q)` for all `r : ℝ≥0∞` and `1 ≤ q`. -/
theorem memLp_centeredUnifGridMeasure {q : ℕ} (hq : 1 ≤ q) (r : ℝ≥0∞) :
    MemLp id r (centeredUnifGridMeasure q) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  refine MemLp.of_bound aestronglyMeasurable_id (1 / 2) ?_
  filter_upwards [ae_centeredUnifGridMeasure_roundHalfUp_eq_zero hq] with x hx
  rw [roundHalfUp_eq_zero_iff] at hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Characteristic function of `-U_q`, where `U_q ~ unifGridMeasure q`: equals
`roundingKernel q`. -/
theorem charFun_map_neg_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun ((unifGridMeasure q).map (fun x ↦ -x)) t = roundingKernel q t := by
  rw [unifGridMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), TauCeti.Probability.integral_uniformOn_Icc_int]
  have hN : (((q : ℤ) - 1 + 1 - 0).toNat : ℝ) = q := by
    have hZ : ((q : ℤ) - 1 + 1 - 0).toNat = q := by omega
    rw [hZ]
  rw [hN, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, roundingKernel_def]
  congr 1
  refine Finset.sum_bij' (fun k _ ↦ k.toNat) (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro _ _; simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_cast : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by
      have hZ : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
      exact_mod_cast hZ
    congr 1
    rw [hk_cast]
    simp only [Function.comp_apply]
    push_cast
    ring

private lemma map_neg_map_neg (μ : Measure ℝ) :
    (μ.map (fun x : ℝ ↦ -x)).map ((-1 : ℝ) * ·) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id using 2
  ext x
  simp

/-- Characteristic function of `unifGridMeasure q`: `roundingKernel q (-t)`. -/
theorem charFun_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun (unifGridMeasure q) t = roundingKernel q (-t) := by
  conv_lhs => rw [← map_neg_map_neg (unifGridMeasure q)]
  rw [charFun_map_mul, charFun_map_neg_unifGridMeasure hq]
  simp

/-- Characteristic function of `unifGridMeasure q` as `star (roundingKernel q t)`. -/
theorem charFun_unifGridMeasure_eq_star {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun (unifGridMeasure q) t = star (roundingKernel q t) := by
  rw [← neg_neg t, charFun_neg, charFun_unifGridMeasure hq (-t), neg_neg]
  rfl

/-- Characteristic function of `-\tilde{U}_q`, where `\tilde{U}_q ~ centeredUnifGridMeasure q`:
equals `centeredRoundingKernel q`. -/
theorem charFun_map_neg_centeredUnifGridMeasure {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun ((centeredUnifGridMeasure q).map (fun x ↦ -x)) t = centeredRoundingKernel q t := by
  rw [centeredUnifGridMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), TauCeti.Probability.integral_uniformOn_Icc_int]
  have hN : (((((q - 1) / 2 : ℕ) : ℤ) + 1 - (-((q / 2 : ℕ) : ℤ))).toNat : ℝ) = q := by
    have hZ : ((((q - 1) / 2 : ℕ) : ℤ) + 1 - (-((q / 2 : ℕ) : ℤ))).toNat = q := by omega
    rw [hZ]
  rw [hN, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    centeredRoundingKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Characteristic function of `centeredUnifGridMeasure q`: `centeredRoundingKernel q (-t)`. -/
theorem charFun_centeredUnifGridMeasure {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun (centeredUnifGridMeasure q) t = centeredRoundingKernel q (-t) := by
  conv_lhs => rw [← map_neg_map_neg (centeredUnifGridMeasure q)]
  rw [charFun_map_mul, charFun_map_neg_centeredUnifGridMeasure hq]
  simp

/-- Characteristic function of `centeredUnifGridMeasure q` as `star (centeredRoundingKernel q t)`.
-/
theorem charFun_centeredUnifGridMeasure_eq_star {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    charFun (centeredUnifGridMeasure q) t = star (centeredRoundingKernel q t) := by
  rw [← neg_neg t, charFun_neg, charFun_centeredUnifGridMeasure hq (-t), neg_neg]
  rfl

end Papers.arxiv_2504_06601

end
