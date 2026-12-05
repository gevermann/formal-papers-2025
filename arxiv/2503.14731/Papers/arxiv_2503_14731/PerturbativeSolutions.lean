module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chiaro, Yaxing Zhang, "Active Leakage
   Cancellation in Single Qubit Gates", arXiv:2503.14731, https://arxiv.org/abs/2503.14731, DOI:
   https://doi.org/10.1103/4kz9-w97h. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_14731.Defs
public import Papers.arxiv_2503_14731.LeakageCancellation
public import Papers.arxiv_2503_14731.PulseSpectra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbative ALC Parameter Formulas and Raised-Cosine Witness (Appendix B, Part 2)

Formalizes the closed-form perturbative expressions for the optimal ALC drive amplitude
`A_alc` (`eq:expression_A_alc`, `main.tex:223`) and detuning `δ_alc` (`eq:expression_delta_alc`,
`main.tex:228`), proves quantitative `O(ε²)` and `O(|ε|³)` remainder bounds and the exact
first-order derivative at `ε = η + δ_alc = 0`, and constructs an unconditional non-degenerate
witness on the paper's raised-cosine pulse (`eq:raised_cosine`).

## Main definitions

* `alcCosZeroIntegral`, `alcSinLinearIntegral`: zeroth-order and first-order ALC pulse integrals
  (`main.tex:223, 228`).
* `approxAlcAmplitude`, `approxAlcDetuning`: closed-form perturbative estimates for `A_alc` and
  `δ_alc` (`eq:expression_A_alc`, `eq:expression_delta_alc`, `main.tex:223, 228`).

## Main results

* `alc_amplitude_exact_of_condition_1`, `alc_amplitude_approx_iff`: exact and zeroth-order
  amplitude formulas (`eq:expression_A_alc`, `main.tex:223`).
* `alc_ratio_eq_of_conditions`, `hasDerivAt_alcRatio_zero`, `alc_detuning_linearized_iff`: exact
  ratio equation, exact derivative at `ε = 0`, and first-order detuning solution
  (`eq:expression_delta_alc`, `main.tex:225-229`).
* `alcCosIntegral_sub_zero_abs_le`, `alcSinIntegral_sub_linear_abs_le`: quantitative `O(ε²)` and
  `O(|ε|³)` remainder bounds around `δ_alc = -η`.
* `centeredBlochAngle_raisedCosine`, `alcCosZeroIntegral_raisedCosine_neg`,
  `alcSinLinearIntegral_raisedCosine_neg`, `mainCosIntegral_raisedCosine_pos`,
  `mainSinIntegral_raisedCosine_pos`, `raisedCosine_alc_nonvacuity`: unconditional non-degenerate
  intended-domain witness on `raisedCosine t_gate`, confirming non-vanishing denominators and
  opposite-sign ALC amplitude (`main.tex:81, 105`).
-/

public section

namespace Papers.arxiv_2503_14731

open MeasureTheory Real

/-! ### Definitions -/

/-- Zeroth-order ALC cosine integral `∫₀^{t_gate/2} F'(t) sin(θ̃(t)/2) dt`
(`eq:expression_A_alc`, `main.tex:223`). -/
noncomputable def alcCosZeroIntegral (F : ℝ → ℝ) (t_gate : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2)

/-- First-order ALC sine-derivative integral `∫₀^{t_gate/2} F'(t) (2πt) cos(θ̃(t)/2) dt`
(`eq:expression_delta_alc`, `main.tex:228`). -/
noncomputable def alcSinLinearIntegral (F : ℝ → ℝ) (t_gate : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2)

/-- Approximate closed-form optimal ALC drive amplitude (`eq:expression_A_alc`,
`main.tex:223`). -/
noncomputable def approxAlcAmplitude (F : ℝ → ℝ) (t_gate η : ℝ) : ℝ :=
  (π / (4 * t_gate) ^ 2) * (mainCosIntegral F t_gate η / alcCosZeroIntegral F t_gate)

/-- Approximate closed-form optimal ALC drive detuning (`eq:expression_delta_alc`,
`main.tex:228`). -/
noncomputable def approxAlcDetuning (F : ℝ → ℝ) (t_gate η : ℝ) : ℝ :=
  -η - (mainSinIntegral F t_gate η * alcCosZeroIntegral F t_gate) /
    (mainCosIntegral F t_gate η * alcSinLinearIntegral F t_gate)

/-! ### Exact and perturbative amplitude and detuning formulas -/

/-- Exact solution of Eq. (`eq:condition_1_final`) for `A_alc`. -/
theorem alc_amplitude_exact_of_condition_1 {F : ℝ → ℝ} {t_gate η A_main A_alc δ_alc : ℝ}
    (hδ : δ_alc ≠ 0) (hJc : alcCosIntegral F t_gate (η + δ_alc) ≠ 0)
    (h1 : -(π / (4 * t_gate)) * (A_main / η) * mainCosIntegral F t_gate η =
      (A_alc / δ_alc) * alcCosIntegral F t_gate (η + δ_alc)) :
    A_alc = -(π / (4 * t_gate)) * (A_main * δ_alc / η) *
      (mainCosIntegral F t_gate η / alcCosIntegral F t_gate (η + δ_alc)) := by
  have hmul : A_alc * alcCosIntegral F t_gate (η + δ_alc) =
      -(π / (4 * t_gate)) * (A_main * δ_alc / η) * mainCosIntegral F t_gate η := by
    have hstep := congrArg (fun x ↦ x * δ_alc) h1
    have hrhs : (A_alc / δ_alc) * alcCosIntegral F t_gate (η + δ_alc) * δ_alc =
        A_alc * alcCosIntegral F t_gate (η + δ_alc) := by
      field_simp [hδ]
    rw [hrhs] at hstep
    rw [← hstep]
    ring
  calc
    A_alc = (A_alc * alcCosIntegral F t_gate (η + δ_alc)) /
        alcCosIntegral F t_gate (η + δ_alc) := (mul_div_cancel_right₀ A_alc hJc).symm
    _ = (-(π / (4 * t_gate)) * (A_main * δ_alc / η) * mainCosIntegral F t_gate η) /
        alcCosIntegral F t_gate (η + δ_alc) := by rw [hmul]
    _ = -(π / (4 * t_gate)) * (A_main * δ_alc / η) *
        (mainCosIntegral F t_gate η / alcCosIntegral F t_gate (η + δ_alc)) := by ring

/-- **Appendix B, Eq. (`eq:expression_A_alc`, `main.tex:220-224`)**:
Under `A_main = 1 / (4 t_gate)` and `δ_alc = -η` (`η ≠ 0`, `alcCosZeroIntegral ≠ 0`),
Eq. (`eq:condition_1_final`) holds if and only if `A_alc = approxAlcAmplitude F t_gate η`. -/
theorem alc_amplitude_approx_iff {F : ℝ → ℝ} {t_gate η A_alc : ℝ}
    (hη : η ≠ 0) (hJc0 : alcCosZeroIntegral F t_gate ≠ 0) :
    (-(π / (4 * t_gate)) * ((1 / (4 * t_gate)) / η) * mainCosIntegral F t_gate η =
      (A_alc / (-η)) * alcCosIntegral F t_gate (η + (-η))) ↔
      A_alc = approxAlcAmplitude F t_gate η := by
  have hzero : alcCosIntegral F t_gate (η + (-η)) = alcCosZeroIntegral F t_gate := by
    simp [alcCosIntegral_eq, alcCosZeroIntegral]
  rw [hzero, approxAlcAmplitude]
  constructor
  · intro h
    have hmul : A_alc * alcCosZeroIntegral F t_gate =
        (π / (4 * t_gate) ^ 2) * mainCosIntegral F t_gate η := by
      have h1 := congrArg (fun x ↦ (-η) * x) h
      have hlhs : (-η) * (-(π / (4 * t_gate)) * ((1 / (4 * t_gate)) / η) *
          mainCosIntegral F t_gate η) =
          (π / (4 * t_gate) ^ 2) * mainCosIntegral F t_gate η := by
        have h1' : -(π / (4 * t_gate)) * ((1 / (4 * t_gate)) / η) =
            -(π / (4 * t_gate) ^ 2) / η := by ring
        rw [h1']
        have hcancel : (-η) * (-(π / (4 * t_gate) ^ 2) / η) = π / (4 * t_gate) ^ 2 := by
          field_simp [hη]
        rw [show (-η) * (-(π / (4 * t_gate) ^ 2) / η * mainCosIntegral F t_gate η) =
            ((-η) * (-(π / (4 * t_gate) ^ 2) / η)) * mainCosIntegral F t_gate η by ring, hcancel]
      have hrhs : (-η) * ((A_alc / (-η)) * alcCosZeroIntegral F t_gate) =
          A_alc * alcCosZeroIntegral F t_gate := by
        field_simp [hη]
      linarith
    calc
      A_alc = (A_alc * alcCosZeroIntegral F t_gate) / alcCosZeroIntegral F t_gate :=
        (mul_div_cancel_right₀ A_alc hJc0).symm
      _ = ((π / (4 * t_gate) ^ 2) * mainCosIntegral F t_gate η) / alcCosZeroIntegral F t_gate := by
        rw [hmul]
      _ = (π / (4 * t_gate) ^ 2) * (mainCosIntegral F t_gate η / alcCosZeroIntegral F t_gate) := by
        ring
  · intro rfl
    have hcancel : ((π / (4 * t_gate) ^ 2) * (mainCosIntegral F t_gate η /
        alcCosZeroIntegral F t_gate) / (-η)) * alcCosZeroIntegral F t_gate =
        -(π / (4 * t_gate) ^ 2) / η * mainCosIntegral F t_gate η := by
      field_simp [hη, hJc0]
    rw [hcancel]
    ring

/-- **Appendix B (`main.tex:225`)**:
Dividing Eq. (`eq:condition_2_final`) by Eq. (`eq:condition_1_final`) eliminates `A_main`, `A_alc`,
`t_gate`, `η`, and `δ_alc`, yielding the exact ratio equation for `ε = η + δ_alc`. -/
theorem alc_ratio_eq_of_conditions {F : ℝ → ℝ} {t_gate η A_main A_alc δ_alc : ℝ}
    (ht_ne : t_gate ≠ 0) (hη : η ≠ 0) (hAm : A_main ≠ 0) (hAalc : A_alc ≠ 0) (hδ : δ_alc ≠ 0)
    (hIc : mainCosIntegral F t_gate η ≠ 0) (hJc : alcCosIntegral F t_gate (η + δ_alc) ≠ 0)
    (h1 : -(π / (4 * t_gate)) * (A_main / η) * mainCosIntegral F t_gate η =
      (A_alc / δ_alc) * alcCosIntegral F t_gate (η + δ_alc))
    (h2 : (π / (4 * t_gate)) * (A_main / η) * mainSinIntegral F t_gate η =
      (A_alc / δ_alc) * alcSinIntegral F t_gate (η + δ_alc)) :
    -(mainSinIntegral F t_gate η / mainCosIntegral F t_gate η) =
      alcSinIntegral F t_gate (η + δ_alc) / alcCosIntegral F t_gate (η + δ_alc) := by
  have hC : π / (4 * t_gate) * (A_main / η) ≠ 0 :=
    mul_ne_zero (div_ne_zero Real.pi_pos.ne' (mul_ne_zero (by norm_num) ht_ne))
      (div_ne_zero hAm hη)
  have hD : A_alc / δ_alc ≠ 0 := div_ne_zero hAalc hδ
  have hcross : -mainSinIntegral F t_gate η * alcCosIntegral F t_gate (η + δ_alc) =
      alcSinIntegral F t_gate (η + δ_alc) * mainCosIntegral F t_gate η := by
    have hmul : (-(π / (4 * t_gate) * (A_main / η)) * mainCosIntegral F t_gate η) *
        ((A_alc / δ_alc) * alcSinIntegral F t_gate (η + δ_alc)) =
        ((A_alc / δ_alc) * alcCosIntegral F t_gate (η + δ_alc)) *
        ((π / (4 * t_gate) * (A_main / η)) * mainSinIntegral F t_gate η) := by
      rw [show -(π / (4 * t_gate) * (A_main / η)) * mainCosIntegral F t_gate η =
          -(π / (4 * t_gate)) * (A_main / η) * mainCosIntegral F t_gate η by ring, h1, ← h2]
    have hCD : (π / (4 * t_gate) * (A_main / η)) * (A_alc / δ_alc) ≠ 0 := mul_ne_zero hC hD
    have hfac : ((π / (4 * t_gate) * (A_main / η)) * (A_alc / δ_alc)) *
        (-mainSinIntegral F t_gate η * alcCosIntegral F t_gate (η + δ_alc) -
          alcSinIntegral F t_gate (η + δ_alc) * mainCosIntegral F t_gate η) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hCD)
  field_simp [hIc, hJc]
  linarith

/-! ### Quantitative `O(ε²)` and `O(|ε|³)` error bounds and exact derivative at `ε = 0` -/

private lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hnonneg : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  rw [abs_of_nonneg hnonneg]
  have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    linarith [Real.cos_sq_add_sin_sq (x / 2)]
  rw [hid]
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)),
      abs_nonneg (x / 2)]
  nlinarith

private lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.sin y ∧ y - Real.sin y ≤ y ^ 3 / 6 := by
    intro y hy
    have h1 : y - Real.sin y = ∫ u in (0 : ℝ)..y, (1 - Real.cos u) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun s ↦ s - Real.sin s) (1 - Real.cos u) u :=
        fun u _ ↦ (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
      have hint : IntervalIntegrable (fun u : ℝ ↦ 1 - Real.cos u) volume 0 y :=
        (by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.cos u).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp
    have h2 : y ^ 3 / 6 = ∫ u in (0 : ℝ)..y, u ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun s ↦ s ^ 3 / 6) (u ^ 2 / 2) u := by
        intro u _
        have h := (hasDerivAt_pow 3 u).div_const 6
        have hval : ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 = u ^ 2 / 2 := by norm_num; ring
        rwa [hval] at h
      have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 / 2) volume 0 y :=
        (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2 / 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp
    rw [h1, h2]
    refine ⟨intervalIntegral.integral_nonneg hy fun u _ ↦ by linarith [Real.cos_le_one u], ?_⟩
    refine intervalIntegral.integral_mono_on hy
      ((by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.cos u).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2 / 2).intervalIntegrable _ _)
      fun u _ ↦ le_trans (le_abs_self _) (abs_one_sub_cos_le u)
  by_cases hx : 0 ≤ x
  · obtain ⟨hlo, hhi⟩ := hnonneg x hx
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
    linarith
  · have hnx : 0 ≤ -x := by linarith
    obtain ⟨hlo, hhi⟩ := hnonneg (-x) hnx
    rw [Real.sin_neg] at hlo hhi
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Quantitative `O(ε²)` error bound for replacing `alcCosIntegral F t_gate ε` by
`alcCosZeroIntegral F t_gate` (`main.tex:220-224`). -/
theorem alcCosIntegral_sub_zero_abs_le {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) (ε : ℝ) :
    |alcCosIntegral F t_gate ε - alcCosZeroIntegral F t_gate| ≤
      ((2 * π * ε) ^ 2 / 2) * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 2 := by
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  have hint1 : IntervalIntegrable
      (fun t ↦ deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t))
      volume 0 (t_gate / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t ↦ deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2))
      volume 0 (t_gate / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [alcCosIntegral_eq, alcCosZeroIntegral, ← intervalIntegral.integral_sub hint1 hint2]
  have hle_norm : |∫ t in (0 : ℝ)..(t_gate / 2),
      (deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t) -
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2))| ≤
      ∫ t in (0 : ℝ)..(t_gate / 2),
        |deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t) -
          deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2)| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (by linarith : (0 : ℝ) ≤ t_gate / 2)
      (f := fun t ↦ deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) *
        Real.cos (2 * π * ε * t) - deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2))
  refine hle_norm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    fun t _ ↦ ?_
  have hfac : deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t) -
      deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) =
      -(deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) *
        (1 - Real.cos (2 * π * ε * t))) := by
    ring
  rw [hfac, abs_neg, abs_mul, abs_mul]
  have hsin : |Real.sin (centeredBlochAngle F t_gate t / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |1 - Real.cos (2 * π * ε * t)| ≤ (2 * π * ε * t) ^ 2 / 2 := abs_one_sub_cos_le _
  have h1 : |deriv F t| * |Real.sin (centeredBlochAngle F t_gate t / 2)| ≤ |deriv F t| :=
    mul_le_of_le_one_right (abs_nonneg _) hsin
  calc
    |deriv F t| * |Real.sin (centeredBlochAngle F t_gate t / 2)| * |1 - Real.cos (2 * π * ε * t)|
      ≤ |deriv F t| * ((2 * π * ε * t) ^ 2 / 2) :=
        mul_le_mul h1 hcos (abs_nonneg _) (abs_nonneg _)
    _ = (2 * π * ε) ^ 2 / 2 * (|deriv F t| * t ^ 2) := by ring

/-- Quantitative `O(|ε|³)` error bound for the first-order linearization
`alcSinIntegral F t_gate ε ≈ ε * alcSinLinearIntegral F t_gate` (`main.tex:225-229`). -/
theorem alcSinIntegral_sub_linear_abs_le {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) (ε : ℝ) :
    |alcSinIntegral F t_gate ε - ε * alcSinLinearIntegral F t_gate| ≤
      (|2 * π * ε| ^ 3 / 6) * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 3 := by
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  have hint1 : IntervalIntegrable
      (fun t ↦ deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t))
      volume 0 (t_gate / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t ↦ ε * (deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2)))
      volume 0 (t_gate / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [alcSinIntegral_eq, alcSinLinearIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint1 hint2]
  have hle_norm : |∫ t in (0 : ℝ)..(t_gate / 2),
      (deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t) -
        ε * (deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2)))| ≤
      ∫ t in (0 : ℝ)..(t_gate / 2),
        |deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t) -
          ε * (deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2))| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (by linarith : (0 : ℝ) ≤ t_gate / 2)
      (f := fun t ↦ deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) *
        Real.sin (2 * π * ε * t) -
        ε * (deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2)))
  refine hle_norm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    fun t ht ↦ ?_
  have hfac : deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t) -
      ε * (deriv F t * (2 * π * t) * Real.cos (centeredBlochAngle F t_gate t / 2)) =
      deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) *
        (Real.sin (2 * π * ε * t) - 2 * π * ε * t) := by ring
  rw [hfac, abs_mul, abs_mul]
  have hcos : |Real.cos (centeredBlochAngle F t_gate t / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (2 * π * ε * t) - 2 * π * ε * t| ≤ |2 * π * ε * t| ^ 3 / 6 :=
    abs_sin_sub_le _
  have h1 : |deriv F t| * |Real.cos (centeredBlochAngle F t_gate t / 2)| ≤ |deriv F t| :=
    mul_le_of_le_one_right (abs_nonneg _) hcos
  have ht_nonneg : 0 ≤ t := ht.1
  calc
    |deriv F t| * |Real.cos (centeredBlochAngle F t_gate t / 2)| *
        |Real.sin (2 * π * ε * t) - 2 * π * ε * t|
      ≤ |deriv F t| * (|2 * π * ε * t| ^ 3 / 6) :=
        mul_le_mul h1 hsin (abs_nonneg _) (abs_nonneg _)
    _ = |2 * π * ε| ^ 3 / 6 * (|deriv F t| * t ^ 3) := by
      rw [abs_mul, mul_pow, abs_of_nonneg ht_nonneg]
      ring

/-- Derivative of `ε ↦ alcCosIntegral F t_gate ε` at `ε = 0` is `0`. -/
theorem hasDerivAt_alcCosIntegral_zero {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) :
    HasDerivAt (alcCosIntegral F t_gate) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set M : ℝ := (2 * π) ^ 2 / 2 * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 2
  have hbound : ∀ ε : ℝ,
      ‖ε⁻¹ • (alcCosIntegral F t_gate (0 + ε) - alcCosIntegral F t_gate 0)‖ ≤ M * |ε| := by
    intro ε
    by_cases hε : ε = 0
    · subst hε
      simp
    · rw [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have h0 : alcCosIntegral F t_gate 0 = alcCosZeroIntegral F t_gate := by
        simp [alcCosIntegral_eq, alcCosZeroIntegral]
      rw [h0]
      have hle := alcCosIntegral_sub_zero_abs_le ht_pos hF_cont hF'_cont ε
      have hpos : 0 < |ε| := abs_pos.mpr hε
      calc
        |ε|⁻¹ * |alcCosIntegral F t_gate ε - alcCosZeroIntegral F t_gate|
          ≤ |ε|⁻¹ * (((2 * π * ε) ^ 2 / 2) * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 2) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
        _ = M * |ε| := by
          simp only [M]
          have hεsq : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
          rw [mul_pow, hεsq]
          field_simp [hpos.ne']
  have htend : Filter.Tendsto (fun ε : ℝ ↦ M * |ε|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ M * |ε|) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact squeeze_zero_norm hbound htend

/-- Derivative of `ε ↦ alcSinIntegral F t_gate ε` at `ε = 0` is `alcSinLinearIntegral F t_gate`. -/
theorem hasDerivAt_alcSinIntegral_zero {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) :
    HasDerivAt (alcSinIntegral F t_gate) (alcSinLinearIntegral F t_gate) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set M : ℝ := |2 * π| ^ 3 / 6 * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 3
  have hbound_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ,
      ‖ε⁻¹ • (alcSinIntegral F t_gate (0 + ε) - alcSinIntegral F t_gate 0) -
        alcSinLinearIntegral F t_gate‖ ≤ M * ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
    rw [zero_add, smul_eq_mul, Real.norm_eq_abs]
    have h0 : alcSinIntegral F t_gate 0 = 0 := by simp [alcSinIntegral_eq]
    rw [h0, sub_zero]
    have hfac : ε⁻¹ * alcSinIntegral F t_gate ε - alcSinLinearIntegral F t_gate =
        ε⁻¹ * (alcSinIntegral F t_gate ε - ε * alcSinLinearIntegral F t_gate) := by
      field_simp [hne]
    rw [hfac, abs_mul, abs_inv]
    have hle := alcSinIntegral_sub_linear_abs_le ht_pos hF_cont hF'_cont ε
    have hpos : 0 < |ε| := abs_pos.mpr hne
    calc
      |ε|⁻¹ * |alcSinIntegral F t_gate ε - ε * alcSinLinearIntegral F t_gate|
        ≤ |ε|⁻¹ * ((|2 * π * ε| ^ 3 / 6) * ∫ t in (0 : ℝ)..(t_gate / 2), |deriv F t| * t ^ 3) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = M * ε ^ 2 := by
        simp only [M]
        rw [abs_mul, mul_pow, ← sq_abs ε]
        field_simp [hpos.ne']
  have htend : Filter.Tendsto (fun ε : ℝ ↦ M * ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ M * ε ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [Metric.tendsto_nhds]
  intro r hr
  have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, M * ε ^ 2 < r :=
    htend.eventually (gt_mem_nhds hr)
  filter_upwards [hbound_ev, hsmall] with ε h1 h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) h2

/-- **Appendix B (`main.tex:225-228`)**:
Exact first-order derivative at `ε = 0` of the ALC integral ratio
`ε ↦ alcSinIntegral F t_gate ε / alcCosIntegral F t_gate ε`. -/
theorem hasDerivAt_alcRatio_zero {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F))
    (hJc0 : alcCosZeroIntegral F t_gate ≠ 0) :
    HasDerivAt (fun ε ↦ alcSinIntegral F t_gate ε / alcCosIntegral F t_gate ε)
      (alcSinLinearIntegral F t_gate / alcCosZeroIntegral F t_gate) 0 := by
  have hcos0 : alcCosIntegral F t_gate 0 = alcCosZeroIntegral F t_gate := by
    simp [alcCosIntegral_eq, alcCosZeroIntegral]
  have hsin0 : alcSinIntegral F t_gate 0 = 0 := by simp [alcSinIntegral_eq]
  have hdiv := (hasDerivAt_alcSinIntegral_zero ht_pos hF_cont hF'_cont).div
    (hasDerivAt_alcCosIntegral_zero ht_pos hF_cont hF'_cont) (by rwa [hcos0])
  rw [hcos0, hsin0] at hdiv
  have hval : (alcSinLinearIntegral F t_gate * alcCosZeroIntegral F t_gate - 0 * 0) /
      alcCosZeroIntegral F t_gate ^ 2 =
      alcSinLinearIntegral F t_gate / alcCosZeroIntegral F t_gate := by
    field_simp [hJc0]
    ring
  rwa [hval] at hdiv

/-- **Appendix B, Eq. (`eq:expression_delta_alc`, `main.tex:225-229`)**:
Solving the first-order linearization of the ratio equation at `ε = δ_alc + η = 0` gives
precisely `δ_alc = approxAlcDetuning F t_gate η`. -/
theorem alc_detuning_linearized_iff {F : ℝ → ℝ} {t_gate η δ_alc : ℝ}
    (hIc : mainCosIntegral F t_gate η ≠ 0) (hJc0 : alcCosZeroIntegral F t_gate ≠ 0)
    (hJs1 : alcSinLinearIntegral F t_gate ≠ 0) :
    ((alcSinLinearIntegral F t_gate / alcCosZeroIntegral F t_gate) * (δ_alc + η) =
      -(mainSinIntegral F t_gate η / mainCosIntegral F t_gate η)) ↔
      δ_alc = approxAlcDetuning F t_gate η := by
  unfold approxAlcDetuning
  constructor
  · intro h
    have hmul : δ_alc + η = -(mainSinIntegral F t_gate η * alcCosZeroIntegral F t_gate) /
        (mainCosIntegral F t_gate η * alcSinLinearIntegral F t_gate) := by
      field_simp [hIc, hJc0, hJs1] at h ⊢
      linarith
    have hneg : -(mainSinIntegral F t_gate η * alcCosZeroIntegral F t_gate) /
        (mainCosIntegral F t_gate η * alcSinLinearIntegral F t_gate) =
        -(mainSinIntegral F t_gate η * alcCosZeroIntegral F t_gate /
          (mainCosIntegral F t_gate η * alcSinLinearIntegral F t_gate)) :=
      neg_div _ _
    linarith
  · intro rfl
    field_simp [hIc, hJc0, hJs1]
    ring

/-! ### Concrete raised-cosine evaluation and joint non-vacuity witness -/

/-- Explicit closed-form centered Bloch angle for the raised-cosine envelope (`eq:raised_cosine`):
`θ̃(t) = π t / (2 t_gate) + sin(2π t / t_gate) / 4` on `[-t_gate / 2, t_gate / 2]`. -/
theorem centeredBlochAngle_raisedCosine {t_gate t : ℝ} (ht_pos : 0 < t_gate)
    (ht : |t| ≤ t_gate / 2) :
    centeredBlochAngle (raisedCosine t_gate) t_gate t =
      π * t / (2 * t_gate) + Real.sin (2 * π * t / t_gate) / 4 := by
  rw [centeredBlochAngle_eq]
  have hcongr : ∫ s in (0 : ℝ)..t, raisedCosine t_gate s =
      ∫ s in (0 : ℝ)..t, (1 + Real.cos (2 * π * s / t_gate)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_abs : |s| ≤ t_gate / 2 := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        exact h2.trans ((le_abs_self t).trans ht)
      · rw [abs_of_nonpos h2]
        have hle : -t ≤ t_gate / 2 := (neg_le_abs t).trans ht
        linarith
    exact raisedCosine_eq_one_add_cos ht_pos hs_abs
  rw [hcongr]
  let G : ℝ → ℝ := fun s ↦ s + (t_gate / (2 * π)) * Real.sin (2 * π * s / t_gate)
  have hG : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (1 + Real.cos (2 * π * s / t_gate)) s := by
    intro s _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * x / t_gate) (2 * π / t_gate) s := by
      have h1 : (fun x : ℝ ↦ 2 * π * x / t_gate) = fun x ↦ (2 * π / t_gate) * x := by
        funext x; ring
      rw [h1]
      simpa using (hasDerivAt_id s).const_mul (2 * π / t_gate)
    have hsin : HasDerivAt (fun y : ℝ ↦ (t_gate / (2 * π)) * Real.sin (2 * π * y / t_gate))
        ((t_gate / (2 * π)) * (Real.cos (2 * π * s / t_gate) * (2 * π / t_gate))) s :=
      hlin.sin.const_mul (t_gate / (2 * π))
    have hsum := (hasDerivAt_id s).add hsin
    have hval : 1 + (t_gate / (2 * π)) * (Real.cos (2 * π * s / t_gate) * (2 * π / t_gate)) =
        1 + Real.cos (2 * π * s / t_gate) := by
      field_simp [ht_pos.ne', Real.pi_pos.ne']
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 + Real.cos (2 * π * s / t_gate)) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, mul_zero, zero_div, Real.sin_zero, add_zero, sub_zero]
  field_simp [ht_pos.ne', Real.pi_pos.ne']
  ring

private lemma centeredBlochAngle_raisedCosine_mem_Ioo {t_gate t : ℝ} (ht_pos : 0 < t_gate)
    (ht : t ∈ Set.Ioo 0 (t_gate / 2)) :
    0 < centeredBlochAngle (raisedCosine t_gate) t_gate t / 2 ∧
      centeredBlochAngle (raisedCosine t_gate) t_gate t / 2 < π / 2 := by
  have habs : |t| ≤ t_gate / 2 := by rw [abs_of_pos ht.1]; exact ht.2.le
  have hle : |centeredBlochAngle (raisedCosine t_gate) t_gate t| ≤ π / 4 :=
    abs_centeredBlochAngle_le_pi_div_four ht_pos (continuous_raisedCosine ht_pos)
      (raisedCosine_even ht_pos) (raisedCosine_nonneg ht_pos) (integral_raisedCosine ht_pos) habs
  have hpos : 0 < centeredBlochAngle (raisedCosine t_gate) t_gate t := by
    rw [centeredBlochAngle_raisedCosine ht_pos habs]
    have harg_pos : 0 < 2 * π * t / t_gate := by have := ht.1; positivity
    have harg_lt : 2 * π * t / t_gate < π := by
      rw [div_lt_iff₀ ht_pos]; nlinarith [ht.2, Real.pi_pos]
    have hsin_pos : 0 < Real.sin (2 * π * t / t_gate) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
    have hlin_pos : 0 < π * t / (2 * t_gate) := by have := ht.1; positivity
    linarith
  exact ⟨by linarith, by linarith [(abs_le.mp hle).2, Real.pi_pos]⟩

/-- For the raised-cosine envelope, `alcCosZeroIntegral (raisedCosine t_gate) t_gate < 0`
(strictly nonzero denominator in `eq:expression_A_alc`). -/
theorem alcCosZeroIntegral_raisedCosine_neg {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    alcCosZeroIntegral (raisedCosine t_gate) t_gate < 0 := by
  have hTilde_cont : Continuous (centeredBlochAngle (raisedCosine t_gate) t_gate) :=
    continuous_centeredBlochAngle (continuous_raisedCosine ht_pos) t_gate
  have hneg_pos : 0 < ∫ t in (0 : ℝ)..(t_gate / 2),
      -(deriv (raisedCosine t_gate) t *
        Real.sin (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2)) := by
    refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_
    · have := continuous_deriv_raisedCosine ht_pos
      exact (by fun_prop : Continuous _).continuousOn
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [deriv_raisedCosine_pos_half ht_pos]
      · have hioo : t ∈ Set.Ioo 0 (t_gate / 2) := ⟨ht.1, hlt⟩
        have hd := deriv_raisedCosine_neg_of_mem_Ioo ht_pos hioo
        obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hioo
        have hs : 0 < Real.sin (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2) :=
          Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
        nlinarith
    · refine ⟨t_gate / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have hmem : t_gate / 4 ∈ Set.Ioo 0 (t_gate / 2) := ⟨by linarith, by linarith⟩
      have hd := deriv_raisedCosine_neg_of_mem_Ioo ht_pos hmem
      obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hmem
      have hs : 0 < Real.sin (centeredBlochAngle (raisedCosine t_gate) t_gate (t_gate / 4) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
      nlinarith
  rw [intervalIntegral.integral_neg] at hneg_pos
  unfold alcCosZeroIntegral
  linarith

/-- For the raised-cosine envelope, `alcSinLinearIntegral (raisedCosine t_gate) t_gate < 0`
(strictly nonzero denominator in `eq:expression_delta_alc`). -/
theorem alcSinLinearIntegral_raisedCosine_neg {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    alcSinLinearIntegral (raisedCosine t_gate) t_gate < 0 := by
  have hTilde_cont : Continuous (centeredBlochAngle (raisedCosine t_gate) t_gate) :=
    continuous_centeredBlochAngle (continuous_raisedCosine ht_pos) t_gate
  have hneg_pos : 0 < ∫ t in (0 : ℝ)..(t_gate / 2),
      -(deriv (raisedCosine t_gate) t * (2 * π * t) *
        Real.cos (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2)) := by
    refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_
    · have := continuous_deriv_raisedCosine ht_pos
      exact (by fun_prop : Continuous _).continuousOn
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [deriv_raisedCosine_pos_half ht_pos]
      · have hioo : t ∈ Set.Ioo 0 (t_gate / 2) := ⟨ht.1, hlt⟩
        have hd := deriv_raisedCosine_neg_of_mem_Ioo ht_pos hioo
        obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hioo
        have hc : 0 < Real.cos (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
        have h2pt : 0 < 2 * π * t := by have := ht.1; positivity
        have hmul : deriv (raisedCosine t_gate) t * (2 * π * t) < 0 := mul_neg_of_neg_of_pos hd h2pt
        nlinarith
    · refine ⟨t_gate / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have hmem : t_gate / 4 ∈ Set.Ioo 0 (t_gate / 2) := ⟨by linarith, by linarith⟩
      have hd := deriv_raisedCosine_neg_of_mem_Ioo ht_pos hmem
      obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hmem
      have hc : 0 < Real.cos (centeredBlochAngle (raisedCosine t_gate) t_gate (t_gate / 4) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
      have h2pt : 0 < 2 * π * (t_gate / 4) := by positivity
      have hmul : deriv (raisedCosine t_gate) (t_gate / 4) * (2 * π * (t_gate / 4)) < 0 :=
        mul_neg_of_neg_of_pos hd h2pt
      nlinarith
  rw [intervalIntegral.integral_neg] at hneg_pos
  unfold alcSinLinearIntegral
  linarith

/-- For the raised-cosine envelope with `0 < η` and `η * t_gate ≤ 1 / 2`,
`0 < mainCosIntegral (raisedCosine t_gate) t_gate η`. -/
theorem mainCosIntegral_raisedCosine_pos {t_gate η : ℝ} (ht_pos : 0 < t_gate) (hη_pos : 0 < η)
    (hprod : η * t_gate ≤ 1 / 2) :
    0 < mainCosIntegral (raisedCosine t_gate) t_gate η := by
  have hTilde_cont : Continuous (centeredBlochAngle (raisedCosine t_gate) t_gate) :=
    continuous_centeredBlochAngle (continuous_raisedCosine ht_pos) t_gate
  rw [mainCosIntegral_eq]
  refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_
  · have := continuous_raisedCosine ht_pos
    exact (by fun_prop : Continuous _).continuousOn
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [raisedCosine_pos_half ht_pos]
    · have hioo : t ∈ Set.Ioo 0 (t_gate / 2) := ⟨ht.1, hlt⟩
      have hF_pos := raisedCosine_pos_of_abs_lt ht_pos (by rw [abs_of_pos ht.1]; exact hlt)
      obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hioo
      have hc1 : 0 < Real.cos (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
      have h2pet_pos : 0 < 2 * π * η * t := by have := ht.1; positivity
      have h2pet_lt : 2 * π * η * t < π / 2 := by
        have h1 : η * t < η * (t_gate / 2) := mul_lt_mul_of_pos_left hlt hη_pos
        nlinarith [Real.pi_pos]
      have hc2 : 0 < Real.cos (2 * π * η * t) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2pet_lt⟩
      positivity
  · refine ⟨t_gate / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hmem : t_gate / 4 ∈ Set.Ioo 0 (t_gate / 2) := ⟨by linarith, by linarith⟩
    have hF_pos := raisedCosine_pos_of_abs_lt ht_pos
      (by rw [abs_of_pos (by linarith : 0 < t_gate / 4)]; linarith)
    obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hmem
    have hc1 : 0 < Real.cos (centeredBlochAngle (raisedCosine t_gate) t_gate (t_gate / 4) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
    have h2pet_pos : 0 < 2 * π * η * (t_gate / 4) := by positivity
    have h2pet_lt : 2 * π * η * (t_gate / 4) < π / 2 := by nlinarith [Real.pi_pos]
    have hc2 : 0 < Real.cos (2 * π * η * (t_gate / 4)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2pet_lt⟩
    positivity

/-- For the raised-cosine envelope with `0 < η` and `η * t_gate ≤ 1 / 2`,
`0 < mainSinIntegral (raisedCosine t_gate) t_gate η`. -/
theorem mainSinIntegral_raisedCosine_pos {t_gate η : ℝ} (ht_pos : 0 < t_gate) (hη_pos : 0 < η)
    (hprod : η * t_gate ≤ 1 / 2) :
    0 < mainSinIntegral (raisedCosine t_gate) t_gate η := by
  have hTilde_cont : Continuous (centeredBlochAngle (raisedCosine t_gate) t_gate) :=
    continuous_centeredBlochAngle (continuous_raisedCosine ht_pos) t_gate
  rw [mainSinIntegral_eq]
  refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_
  · have := continuous_raisedCosine ht_pos
    exact (by fun_prop : Continuous _).continuousOn
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [raisedCosine_pos_half ht_pos]
    · have hioo : t ∈ Set.Ioo 0 (t_gate / 2) := ⟨ht.1, hlt⟩
      have hF_pos := raisedCosine_pos_of_abs_lt ht_pos (by rw [abs_of_pos ht.1]; exact hlt)
      obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hioo
      have hs1 : 0 < Real.sin (centeredBlochAngle (raisedCosine t_gate) t_gate t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
      have h2pet_pos : 0 < 2 * π * η * t := by have := ht.1; positivity
      have h2pet_lt : 2 * π * η * t < π := by
        have h1 : η * t < η * (t_gate / 2) := mul_lt_mul_of_pos_left hlt hη_pos
        nlinarith [Real.pi_pos]
      have hs2 : 0 < Real.sin (2 * π * η * t) := Real.sin_pos_of_pos_of_lt_pi h2pet_pos h2pet_lt
      positivity
  · refine ⟨t_gate / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hmem : t_gate / 4 ∈ Set.Ioo 0 (t_gate / 2) := ⟨by linarith, by linarith⟩
    have hF_pos := raisedCosine_pos_of_abs_lt ht_pos
      (by rw [abs_of_pos (by linarith : 0 < t_gate / 4)]; linarith)
    obtain ⟨hlo, hhi⟩ := centeredBlochAngle_raisedCosine_mem_Ioo ht_pos hmem
    have hs1 : 0 < Real.sin (centeredBlochAngle (raisedCosine t_gate) t_gate (t_gate / 4) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
    have h2pet_pos : 0 < 2 * π * η * (t_gate / 4) := by positivity
    have h2pet_lt : 2 * π * η * (t_gate / 4) < π := by nlinarith [Real.pi_pos]
    have hs2 : 0 < Real.sin (2 * π * η * (t_gate / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi h2pet_pos h2pet_lt
    positivity

/-- **Unconditional non-degenerate intended-domain witness for Appendix B**:
On the paper's actual raised-cosine pulse `raisedCosine t_gate` with any `0 < t_gate`, `0 < η`,
and `η * t_gate ≤ 1 / 2`, all regularity, symmetry, boundary, normalization, and non-vanishing
denominator hypotheses of the Appendix B theorems hold simultaneously, and the closed-form ALC
amplitude has strictly negative sign (opposite to `A_main > 0`, `main.tex:81`) while the
linearized detuning is shifted below `-η`. -/
theorem raisedCosine_alc_nonvacuity {t_gate η : ℝ} (ht_pos : 0 < t_gate) (hη_pos : 0 < η)
    (hprod : η * t_gate ≤ 1 / 2) :
    Differentiable ℝ (raisedCosine t_gate) ∧
      Continuous (deriv (raisedCosine t_gate)) ∧
      (∀ s, raisedCosine t_gate (-s) = raisedCosine t_gate s) ∧
      raisedCosine t_gate (-t_gate / 2) = 0 ∧
      raisedCosine t_gate (t_gate / 2) = 0 ∧
      (∫ s in (-t_gate / 2)..(t_gate / 2), raisedCosine t_gate s = t_gate) ∧
      alcCosZeroIntegral (raisedCosine t_gate) t_gate ≠ 0 ∧
      alcSinLinearIntegral (raisedCosine t_gate) t_gate ≠ 0 ∧
      mainCosIntegral (raisedCosine t_gate) t_gate η ≠ 0 ∧
      approxAlcAmplitude (raisedCosine t_gate) t_gate η < 0 ∧
      approxAlcDetuning (raisedCosine t_gate) t_gate η < -η := by
  have hJc0 := alcCosZeroIntegral_raisedCosine_neg ht_pos
  have hJs1 := alcSinLinearIntegral_raisedCosine_neg ht_pos
  have hIc := mainCosIntegral_raisedCosine_pos ht_pos hη_pos hprod
  have hIs := mainSinIntegral_raisedCosine_pos ht_pos hη_pos hprod
  refine ⟨differentiable_raisedCosine ht_pos, continuous_deriv_raisedCosine ht_pos,
    raisedCosine_even ht_pos, raisedCosine_neg_half ht_pos, raisedCosine_pos_half ht_pos,
    integral_raisedCosine ht_pos, hJc0.ne, hJs1.ne, hIc.ne', ?_, ?_⟩
  · unfold approxAlcAmplitude
    have hcoeff : 0 < π / (4 * t_gate) ^ 2 := by positivity
    have hratio : mainCosIntegral (raisedCosine t_gate) t_gate η /
        alcCosZeroIntegral (raisedCosine t_gate) t_gate < 0 :=
      div_neg_of_pos_of_neg hIc hJc0
    nlinarith
  · unfold approxAlcDetuning
    have hnum : mainSinIntegral (raisedCosine t_gate) t_gate η *
        alcCosZeroIntegral (raisedCosine t_gate) t_gate < 0 :=
      mul_neg_of_pos_of_neg hIs hJc0
    have hden : mainCosIntegral (raisedCosine t_gate) t_gate η *
        alcSinLinearIntegral (raisedCosine t_gate) t_gate < 0 :=
      mul_neg_of_pos_of_neg hIc hJs1
    have hpos : 0 < (mainSinIntegral (raisedCosine t_gate) t_gate η *
        alcCosZeroIntegral (raisedCosine t_gate) t_gate) /
        (mainCosIntegral (raisedCosine t_gate) t_gate η *
          alcSinLinearIntegral (raisedCosine t_gate) t_gate) :=
      div_pos_of_neg_of_neg hnum hden
    linarith

end Papers.arxiv_2503_14731
