/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.Nonlinearity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Higher-Order Boussinesq System: Coercivity and Nehari Infimum

Quadratic coercivity bounds, sum-of-squares identities, energy-measure properties, positivity of
the Nehari ground-state level `S(ω)`, and the `J_{ω,p}` infimum characterization for
Capistrano-Filho, Muñoz, and Quintero (`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`,
Remark 2.2 `\label{rmk22}`, Lemma 2.3 `\label{inf}`/`\label{IG1}`/`\label{swn}`, and Remark 2.4).

## Main declarations

* `Papers.arxiv_2502_15106.coercivityConstM1`, `Papers.arxiv_2502_15106.coercivityConstM2`:
  lower and upper quadratic equivalence constants `M₁`, `M₂` for `I_ω` and `ρ`.
* `Papers.arxiv_2502_15106.rhoDensity_ge_M1_mul_sigmaDensity`,
  `Papers.arxiv_2502_15106.rhoDensity_le_M2_mul_sigmaDensity`,
  `Papers.arxiv_2502_15106.energyMeasure_apply_toReal`,
  `Papers.arxiv_2502_15106.energyMeasure_univ_toReal`: pointwise density bounds and Borel-measure
  evaluations.
* `Papers.arxiv_2502_15106.remark_2_2_first`,
  `Papers.arxiv_2502_15106.remark_2_2_second_repaired`: completed-square integral representations
  of `I_ω`.
* `Papers.arxiv_2502_15106.lemma_2_3_i`, `Papers.arxiv_2502_15106.lemma_2_3_ii`,
  `Papers.arxiv_2502_15106.Sω_pos`, `Papers.arxiv_2502_15106.exists_isMinimizingSeq`:
  coercivity/boundedness of `I_ω`, positivity of `S(ω)`, and characterization via `J_{ω,p}` on
  `{Ψ ≠ 0 : P_ω(Ψ) ≤ 0}`.
* `Papers.arxiv_2502_15106.remark_2_4_Sω_eq_inf_Iω`,
  `Papers.arxiv_2502_15106.not_bddBelow_Jω_on_Pω_nonpos_of_homogeneous`: homogeneous-case
  characterization of `S(ω)`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Remark 2.2 (`\label{rmk22}`, lines 405–421): `remark_2_2_first`,
    `remark_2_2_second_repaired`.
  * Lemma 2.3 (`\label{inf}`, lines 425–471): `lemma_2_3_i`,
    `lemma_2_3_ii`, `Sω_pos`.
  * Remark 2.4 (lines 510–527): `Jω_eq_mul_Iω_of_homogeneous_of_Pω_eq_zero`,
    `Jωp_eq_mul_Iω_of_homogeneous`, `remark_2_4_Sω_eq_inf_Iω`.
  * Equation (2.11) (`\label{IG2}`, lines 565–575): `rhoDensity_ge_M1_mul_sigmaDensity`,
    `rhoDensity_le_M2_mul_sigmaDensity`, `energyMeasure_apply_toReal`,
    `energyMeasure_univ_toReal`.

## Formalization Notes

* In Remark 2.2 (line 416), the second displayed sum-of-squares formula prints `|c|` and `|a|` in
  swapped positions (`(√|c| v' - (b ω / √|c|) ψ')² + (|a| - b² ω² / |c|) (ψ')²`);
  `remark_2_2_second_repaired` states the exact identity with `|a|` and `|c|` in their symmetric
  positions, while `Errata.lean` records a concrete counterexample when `a ≠ c`.
* In Remark 2.4 (line 513), the first displayed formula omits the subscript `p` in `J_{ω,p}` on
  `{Ψ ≠ 0 : P_ω(Ψ) ≤ 0}`; `not_bddBelow_Jω_on_Pω_nonpos_of_homogeneous` shows `J_ω` is unbounded
  below on `{Ψ ≠ 0 : P_ω(Ψ) ≤ 0}`, while line 525 (`remark_2_4_Sω_eq_inf_Iω`) holds verbatim.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2502_15106

/-! ### Coercivity Constants, Pointwise Density Bounds, and `energyMeasure` -/

/-- Lower quadratic equivalence constant
`M₁(ω) = min {1 - |ω|, -c - b|ω|, -a - b|ω|, a₂ - b₂|ω|, c₂ - b₂|ω|}`. -/
def coercivityConstM1 (a b c a₂ b₂ c₂ ω : ℝ) : ℝ :=
  min (1 - |ω|) (min (-c - b * |ω|) (min (-a - b * |ω|) (min (a₂ - b₂ * |ω|) (c₂ - b₂ * |ω|))))

/-- Upper quadratic equivalence constant
`M₂(ω) = max {1 + |ω|, |c| + b|ω|, |a| + b|ω|, a₂ + b₂|ω|, c₂ + b₂|ω|}`. -/
def coercivityConstM2 (a b c a₂ b₂ c₂ ω : ℝ) : ℝ :=
  max (1 + |ω|) (max (|c| + b * |ω|) (max (|a| + b * |ω|) (max (a₂ + b₂ * |ω|) (c₂ + b₂ * |ω|))))

theorem coercivityConstM1_def (a b c a₂ b₂ c₂ ω : ℝ) :
    coercivityConstM1 a b c a₂ b₂ c₂ ω =
      min (1 - |ω|)
        (min (-c - b * |ω|) (min (-a - b * |ω|) (min (a₂ - b₂ * |ω|) (c₂ - b₂ * |ω|)))) := (rfl)

theorem coercivityConstM2_def (a b c a₂ b₂ c₂ ω : ℝ) :
    coercivityConstM2 a b c a₂ b₂ c₂ ω =
      max (1 + |ω|)
        (max (|c| + b * |ω|) (max (|a| + b * |ω|) (max (a₂ + b₂ * |ω|) (c₂ + b₂ * |ω|)))) := (rfl)

/-- Under `|ω| < omegaMax a b c a₂ b₂ c₂` and `b, b₂ > 0`, `coercivityConstM1` is strictly
positive. -/
theorem coercivityConstM1_pos {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) :
    0 < coercivityConstM1 a b c a₂ b₂ c₂ ω := by
  rw [coercivityConstM1_def]
  have h1 := abs_lt_one_of_lt_omegaMax hω
  have h2 := mul_abs_lt_neg_c_of_lt_omegaMax hb hω
  have h3 := mul_abs_lt_neg_a_of_lt_omegaMax hb hω
  have h4 := mul_abs_lt_a₂_of_lt_omegaMax hb₂ hω
  have h5 := mul_abs_lt_c₂_of_lt_omegaMax hb₂ hω
  exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (by linarith))))

/-- `coercivityConstM2` is always strictly positive (`1 + |ω| ≥ 1 > 0`). -/
theorem coercivityConstM2_pos (a b c a₂ b₂ c₂ ω : ℝ) :
    0 < coercivityConstM2 a b c a₂ b₂ c₂ ω := by
  rw [coercivityConstM2_def]
  exact lt_of_lt_of_le (by positivity : 0 < 1 + |ω|) (le_max_left _ _)

/-- `coercivityConstM1` decreases as `|ω|` increases when `0 ≤ b` and `0 ≤ b₂`. -/
theorem coercivityConstM1_anti_abs {a b c a₂ b₂ c₂ ω₁ ω₂ : ℝ} (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (hω : |ω₁| ≤ |ω₂|) :
    coercivityConstM1 a b c a₂ b₂ c₂ ω₂ ≤ coercivityConstM1 a b c a₂ b₂ c₂ ω₁ := by
  rw [coercivityConstM1_def, coercivityConstM1_def]
  have hbw : b * |ω₁| ≤ b * |ω₂| := mul_le_mul_of_nonneg_left hω hb
  have hb2w : b₂ * |ω₁| ≤ b₂ * |ω₂| := mul_le_mul_of_nonneg_left hω hb₂
  exact min_le_min (by linarith) (min_le_min (by linarith) (min_le_min (by linarith)
    (min_le_min (by linarith) (by linarith))))

/-- Pointwise lower bound `M₁ σ(ψ, v) ≤ ρ(ψ, v)` (`\label{IG2}`, lines 458–467, 566). -/
theorem rhoDensity_ge_M1_mul_sigmaDensity {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (u : EnergySpace) (x : ℝ) :
    coercivityConstM1 a b c a₂ b₂ c₂ ω * sigmaDensity u x ≤
      rhoDensity a b c a₂ b₂ c₂ ω u x := by
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hm1 : M₁ ≤ 1 - |ω| := min_le_left _ _
  have hm2 : M₁ ≤ -c - b * |ω| := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : M₁ ≤ -a - b * |ω| :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : M₁ ≤ a₂ - b₂ * |ω| :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hm5 : M₁ ≤ c₂ - b₂ * |ω| :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hy0 : 2 * ω * (h2ValueL u.fst x * h2ValueL u.snd x) ≤
      |ω| * (h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2) := by
    have h1 : 2 * (ω * (h2ValueL u.fst x * h2ValueL u.snd x)) ≤
        2 * (|ω| * (|h2ValueL u.fst x| * |h2ValueL u.snd x|)) := by
      have := le_abs_self (ω * (h2ValueL u.fst x * h2ValueL u.snd x))
      rwa [abs_mul, abs_mul, ← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)] at this
    have h2 : 2 * (|h2ValueL u.fst x| * |h2ValueL u.snd x|) ≤
        h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 := by
      nlinarith [sq_nonneg (|h2ValueL u.fst x| - |h2ValueL u.snd x|),
        sq_abs (h2ValueL u.fst x), sq_abs (h2ValueL u.snd x)]
    nlinarith [abs_nonneg ω]
  have hy1 : 2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) ≤
      b * |ω| * (h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2) := by
    have h1 : 2 * (ω * (h2DerivL u.fst x * h2DerivL u.snd x)) ≤
        |ω| * (h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2) := by
      have ha := le_abs_self (ω * (h2DerivL u.fst x * h2DerivL u.snd x))
      rw [abs_mul, abs_mul] at ha
      have hb' : 2 * (|h2DerivL u.fst x| * |h2DerivL u.snd x|) ≤
          h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2 := by
        nlinarith [sq_nonneg (|h2DerivL u.fst x| - |h2DerivL u.snd x|),
          sq_abs (h2DerivL u.fst x), sq_abs (h2DerivL u.snd x)]
      nlinarith [abs_nonneg ω]
    have hmul := mul_le_mul_of_nonneg_left h1 hb
    linarith
  have hy2 : 2 * ω * (b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) ≤
      b₂ * |ω| * (h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2) := by
    have h1 : 2 * (ω * (h2SecondDerivL u.snd x * h2SecondDerivL u.fst x)) ≤
        |ω| * (h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2) := by
      have ha := le_abs_self (ω * (h2SecondDerivL u.snd x * h2SecondDerivL u.fst x))
      rw [abs_mul, abs_mul] at ha
      have hb' : 2 * (|h2SecondDerivL u.snd x| * |h2SecondDerivL u.fst x|) ≤
          h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2 := by
        nlinarith [sq_nonneg (|h2SecondDerivL u.fst x| - |h2SecondDerivL u.snd x|),
          sq_abs (h2SecondDerivL u.fst x), sq_abs (h2SecondDerivL u.snd x)]
      nlinarith [abs_nonneg ω]
    have hmul := mul_le_mul_of_nonneg_left h1 hb₂
    linarith
  rw [rhoDensity_def, sigmaDensity_def]
  nlinarith [sq_nonneg (h2ValueL u.fst x), sq_nonneg (h2ValueL u.snd x),
    sq_nonneg (h2DerivL u.fst x), sq_nonneg (h2DerivL u.snd x),
    sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]

/-- Pointwise upper bound `ρ(ψ, v) ≤ M₂ σ(ψ, v)` (`\label{IG2}`, lines 446–455, 566). -/
theorem rhoDensity_le_M2_mul_sigmaDensity {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (u : EnergySpace) (x : ℝ) :
    rhoDensity a b c a₂ b₂ c₂ ω u x ≤
      coercivityConstM2 a b c a₂ b₂ c₂ ω * sigmaDensity u x := by
  set M₂ := coercivityConstM2 a b c a₂ b₂ c₂ ω
  have hm1 : 1 + |ω| ≤ M₂ := le_max_left _ _
  have hm2 : |c| + b * |ω| ≤ M₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : |a| + b * |ω| ≤ M₂ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm4 : a₂ + b₂ * |ω| ≤ M₂ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm5 : c₂ + b₂ * |ω| ≤ M₂ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hy0 : -2 * ω * (h2ValueL u.fst x * h2ValueL u.snd x) ≤
      |ω| * (h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2) := by
    have ha := neg_le_abs (ω * (h2ValueL u.fst x * h2ValueL u.snd x))
    rw [abs_mul, abs_mul] at ha
    have hb' : 2 * (|h2ValueL u.fst x| * |h2ValueL u.snd x|) ≤
        h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 := by
      nlinarith [sq_nonneg (|h2ValueL u.fst x| - |h2ValueL u.snd x|),
        sq_abs (h2ValueL u.fst x), sq_abs (h2ValueL u.snd x)]
    nlinarith [abs_nonneg ω]
  have hy1 : -2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) ≤
      b * |ω| * (h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2) := by
    have h1 : -2 * (ω * (h2DerivL u.fst x * h2DerivL u.snd x)) ≤
        |ω| * (h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2) := by
      have ha := neg_le_abs (ω * (h2DerivL u.fst x * h2DerivL u.snd x))
      rw [abs_mul, abs_mul] at ha
      have hb' : 2 * (|h2DerivL u.fst x| * |h2DerivL u.snd x|) ≤
          h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2 := by
        nlinarith [sq_nonneg (|h2DerivL u.fst x| - |h2DerivL u.snd x|),
          sq_abs (h2DerivL u.fst x), sq_abs (h2DerivL u.snd x)]
      nlinarith [abs_nonneg ω]
    have hmul := mul_le_mul_of_nonneg_left h1 hb
    linarith
  have hy2 : -2 * ω * (b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) ≤
      b₂ * |ω| * (h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2) := by
    have h1 : -2 * (ω * (h2SecondDerivL u.snd x * h2SecondDerivL u.fst x)) ≤
        |ω| * (h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2) := by
      have ha := neg_le_abs (ω * (h2SecondDerivL u.snd x * h2SecondDerivL u.fst x))
      rw [abs_mul, abs_mul] at ha
      have hb' : 2 * (|h2SecondDerivL u.snd x| * |h2SecondDerivL u.fst x|) ≤
          h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2 := by
        nlinarith [sq_nonneg (|h2SecondDerivL u.fst x| - |h2SecondDerivL u.snd x|),
          sq_abs (h2SecondDerivL u.fst x), sq_abs (h2SecondDerivL u.snd x)]
      nlinarith [abs_nonneg ω]
    have hmul := mul_le_mul_of_nonneg_left h1 hb₂
    linarith
  have hc_le : -c ≤ |c| := neg_le_abs c
  have ha_le : -a ≤ |a| := neg_le_abs a
  rw [rhoDensity_def, sigmaDensity_def]
  nlinarith [sq_nonneg (h2ValueL u.fst x), sq_nonneg (h2ValueL u.snd x),
    sq_nonneg (h2DerivL u.fst x), sq_nonneg (h2DerivL u.snd x),
    sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]

/-- Pointwise nonnegativity `0 ≤ ρ(ψ, v)` under `|ω| < omegaMax`. -/
theorem rhoDensity_nonneg {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) (x : ℝ) :
    0 ≤ rhoDensity a b c a₂ b₂ c₂ ω u x :=
  (mul_nonneg (coercivityConstM1_pos hb hb₂ hω).le (sigmaDensity_nonneg u x)).trans
    (rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le u x)

/-- For every `u ∈ EnergySpace`, `energyMeasure` is a finite nonnegative Borel measure on `ℝ`. -/
theorem isFiniteMeasure_energyMeasure (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    IsFiniteMeasure (energyMeasure a b c a₂ b₂ c₂ ω u) := by
  rw [energyMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_rhoDensity a b c a₂ b₂ c₂ ω u).hasFiniteIntegral

/-- Evaluation of `(energyMeasure ... u s).toReal` as `∫ x in s, ρ(u) dx` when `|ω| < omegaMax`. -/
theorem energyMeasure_apply_toReal {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) {s : Set ℝ} (hs : MeasurableSet s) :
    (energyMeasure a b c a₂ b₂ c₂ ω u s).toReal =
      ∫ x in s, rhoDensity a b c a₂ b₂ c₂ ω u x := by
  rw [energyMeasure_def, withDensity_apply _ hs,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ rhoDensity_nonneg hb hb₂ hω u x)
      (integrable_rhoDensity a b c a₂ b₂ c₂ ω u).integrableOn.aestronglyMeasurable]

/-- Total mass `(energyMeasure ... u univ).toReal = I_ω(u)` when `|ω| < omegaMax`. -/
theorem energyMeasure_univ_toReal {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) :
    (energyMeasure a b c a₂ b₂ c₂ ω u univ).toReal = Iω a b c a₂ b₂ c₂ ω u := by
  rw [energyMeasure_apply_toReal hb hb₂ hω u MeasurableSet.univ, Measure.restrict_univ,
    Iω_eq_integral_rhoDensity]

/-! ### Remark 2.2: Completed-Square Representations of `I_ω` -/

/-- **Remark 2.2 (first display)** (`\label{rmk22}`, lines 409–410): exact completed-square
representation of `I_ω(ψ, v)` and nonnegativity. -/
theorem remark_2_2_first {a b c a₂ b₂ c₂ ω : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u =
      (∫ x, ((h2ValueL u.fst x - ω * h2ValueL u.snd x) ^ 2 +
        (Real.sqrt |c| * h2DerivL u.fst x - b * ω / Real.sqrt |c| * h2DerivL u.snd x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.snd x ^ 2 +
        (|a| - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.snd x ^ 2 +
        c₂ * (h2SecondDerivL u.fst x - ω * b₂ / c₂ * h2SecondDerivL u.snd x) ^ 2 +
        (a₂ - ω ^ 2 * b₂ ^ 2 / c₂) * h2SecondDerivL u.snd x ^ 2)) ∧
      0 ≤ Iω a b c a₂ b₂ c₂ ω u := by
  have hc_abs : |c| = -c := abs_of_neg hc
  have ha_abs : |a| = -a := abs_of_neg ha
  have hc_pos : 0 < |c| := abs_pos.mpr hc.ne
  have hsc_ne : Real.sqrt |c| ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hsc_sq : Real.sqrt |c| ^ 2 = -c := (Real.sq_sqrt hc_pos.le).trans hc_abs
  have hpt : ∀ x : ℝ, rhoDensity a b c a₂ b₂ c₂ ω u x =
      (h2ValueL u.fst x - ω * h2ValueL u.snd x) ^ 2 +
        (Real.sqrt |c| * h2DerivL u.fst x - b * ω / Real.sqrt |c| * h2DerivL u.snd x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.snd x ^ 2 +
        (|a| - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.snd x ^ 2 +
        c₂ * (h2SecondDerivL u.fst x - ω * b₂ / c₂ * h2SecondDerivL u.snd x) ^ 2 +
        (a₂ - ω ^ 2 * b₂ ^ 2 / c₂) * h2SecondDerivL u.snd x ^ 2 := fun x ↦ by
    rw [rhoDensity_def, sq_abs ω, ha_abs]
    have hmid : (Real.sqrt |c| * h2DerivL u.fst x - b * ω / Real.sqrt |c| * h2DerivL u.snd x) ^ 2 +
        (-a - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.snd x ^ 2 =
        -c * h2DerivL u.fst x ^ 2 - 2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) -
          a * h2DerivL u.snd x ^ 2 := by
      have hsq : (b * ω / Real.sqrt |c|) ^ 2 = b ^ 2 * ω ^ 2 / |c| := by
        rw [div_pow, Real.sq_sqrt hc_pos.le]; ring
      have hcross : 2 * (Real.sqrt |c| * h2DerivL u.fst x) *
          (b * ω / Real.sqrt |c| * h2DerivL u.snd x) =
          2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) := by
        field_simp [hsc_ne]
      calc (Real.sqrt |c| * h2DerivL u.fst x - b * ω / Real.sqrt |c| * h2DerivL u.snd x) ^ 2 +
            (-a - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.snd x ^ 2
          = Real.sqrt |c| ^ 2 * h2DerivL u.fst x ^ 2 -
              2 * (Real.sqrt |c| * h2DerivL u.fst x) *
                (b * ω / Real.sqrt |c| * h2DerivL u.snd x) +
              (b * ω / Real.sqrt |c|) ^ 2 * h2DerivL u.snd x ^ 2 +
              (-a - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.snd x ^ 2 := by ring
        _ = -c * h2DerivL u.fst x ^ 2 - 2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) -
              a * h2DerivL u.snd x ^ 2 := by rw [hsc_sq, hcross, hsq]; ring
    have hsec : c₂ * (h2SecondDerivL u.fst x - ω * b₂ / c₂ * h2SecondDerivL u.snd x) ^ 2 +
        (a₂ - ω ^ 2 * b₂ ^ 2 / c₂) * h2SecondDerivL u.snd x ^ 2 =
        c₂ * h2SecondDerivL u.fst x ^ 2 -
          2 * ω * (b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) +
          a₂ * h2SecondDerivL u.snd x ^ 2 := by
      field_simp [hc₂.ne']
      ring
    linarith
  refine ⟨by rw [Iω_eq_integral_rhoDensity]; exact integral_congr_ae (Eventually.of_forall hpt), ?_⟩
  rw [Iω_eq_integral_rhoDensity]
  exact integral_nonneg fun x ↦ rhoDensity_nonneg hb hb₂ hω u x

/-- **Remark 2.2 (second display, repaired)** (`\label{rmk22}`, lines 416–417): symmetric
completed-square representation of `I_ω(ψ, v)` with `|a|` and `|c|` in their exact roles. -/
theorem remark_2_2_second_repaired {a b c a₂ b₂ c₂ ω : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u =
      (∫ x, ((h2ValueL u.snd x - ω * h2ValueL u.fst x) ^ 2 +
        (Real.sqrt |a| * h2DerivL u.snd x - b * ω / Real.sqrt |a| * h2DerivL u.fst x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.fst x ^ 2 +
        (|c| - b ^ 2 * ω ^ 2 / |a|) * h2DerivL u.fst x ^ 2 +
        a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
        (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2)) ∧
      0 ≤ Iω a b c a₂ b₂ c₂ ω u := by
  have ha_abs : |a| = -a := abs_of_neg ha
  have hc_abs : |c| = -c := abs_of_neg hc
  have ha_pos : 0 < |a| := abs_pos.mpr ha.ne
  have hsa_ne : Real.sqrt |a| ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsa_sq : Real.sqrt |a| ^ 2 = -a := (Real.sq_sqrt ha_pos.le).trans ha_abs
  have hpt : ∀ x : ℝ, rhoDensity a b c a₂ b₂ c₂ ω u x =
      (h2ValueL u.snd x - ω * h2ValueL u.fst x) ^ 2 +
        (Real.sqrt |a| * h2DerivL u.snd x - b * ω / Real.sqrt |a| * h2DerivL u.fst x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.fst x ^ 2 +
        (|c| - b ^ 2 * ω ^ 2 / |a|) * h2DerivL u.fst x ^ 2 +
        a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
        (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2 := fun x ↦ by
    rw [rhoDensity_def, sq_abs ω, hc_abs]
    have hmid : (Real.sqrt |a| * h2DerivL u.snd x - b * ω / Real.sqrt |a| * h2DerivL u.fst x) ^ 2 +
        (-c - b ^ 2 * ω ^ 2 / |a|) * h2DerivL u.fst x ^ 2 =
        -a * h2DerivL u.snd x ^ 2 - 2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) -
          c * h2DerivL u.fst x ^ 2 := by
      have hsq : (b * ω / Real.sqrt |a|) ^ 2 = b ^ 2 * ω ^ 2 / |a| := by
        rw [div_pow, Real.sq_sqrt ha_pos.le]; ring
      have hcross : 2 * (Real.sqrt |a| * h2DerivL u.snd x) *
          (b * ω / Real.sqrt |a| * h2DerivL u.fst x) =
          2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) := by
        field_simp [hsa_ne]
      calc (Real.sqrt |a| * h2DerivL u.snd x - b * ω / Real.sqrt |a| * h2DerivL u.fst x) ^ 2 +
            (-c - b ^ 2 * ω ^ 2 / |a|) * h2DerivL u.fst x ^ 2
          = Real.sqrt |a| ^ 2 * h2DerivL u.snd x ^ 2 -
              2 * (Real.sqrt |a| * h2DerivL u.snd x) *
                (b * ω / Real.sqrt |a| * h2DerivL u.fst x) +
              (b * ω / Real.sqrt |a|) ^ 2 * h2DerivL u.fst x ^ 2 +
              (-c - b ^ 2 * ω ^ 2 / |a|) * h2DerivL u.fst x ^ 2 := by ring
        _ = -a * h2DerivL u.snd x ^ 2 - 2 * ω * (b * h2DerivL u.fst x * h2DerivL u.snd x) -
              c * h2DerivL u.fst x ^ 2 := by rw [hsa_sq, hcross, hsq]; ring
    have hsec : a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
        (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2 =
        a₂ * h2SecondDerivL u.snd x ^ 2 -
          2 * ω * (b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) +
          c₂ * h2SecondDerivL u.fst x ^ 2 := by
      field_simp [ha₂.ne']
      ring
    linarith
  refine ⟨by rw [Iω_eq_integral_rhoDensity]; exact integral_congr_ae (Eventually.of_forall hpt), ?_⟩
  rw [Iω_eq_integral_rhoDensity]
  exact integral_nonneg fun x ↦ rhoDensity_nonneg hb hb₂ hω u x

/-! ### Lemma 2.3 (i): Coercivity and Boundedness of `I_ω` -/

/-- **Lemma 2.3 (i)** (`\label{inf}`, lines 425–433): for `|ω| < omegaMax`, `I_ω` is
nonnegative and satisfies `M₁ ‖u‖_X² ≤ I_ω(u) ≤ M₂ ‖u‖_X²` with `M₁, M₂ > 0`. -/
theorem lemma_2_3_i {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) :
    0 ≤ Iω a b c a₂ b₂ c₂ ω u ∧
      coercivityConstM1 a b c a₂ b₂ c₂ ω * ‖u‖ ^ 2 ≤ Iω a b c a₂ b₂ c₂ ω u ∧
      Iω a b c a₂ b₂ c₂ ω u ≤ coercivityConstM2 a b c a₂ b₂ c₂ ω * ‖u‖ ^ 2 := by
  have hlo : coercivityConstM1 a b c a₂ b₂ c₂ ω * ‖u‖ ^ 2 ≤ Iω a b c a₂ b₂ c₂ ω u := by
    rw [← integral_sigmaDensity_eq_norm_sq, ← integral_const_mul, Iω_eq_integral_rhoDensity]
    exact integral_mono ((integrable_sigmaDensity u).const_mul _)
      (integrable_rhoDensity a b c a₂ b₂ c₂ ω u)
      fun x ↦ rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le u x
  have hhi : Iω a b c a₂ b₂ c₂ ω u ≤ coercivityConstM2 a b c a₂ b₂ c₂ ω * ‖u‖ ^ 2 := by
    rw [← integral_sigmaDensity_eq_norm_sq, ← integral_const_mul, Iω_eq_integral_rhoDensity]
    exact integral_mono (integrable_rhoDensity a b c a₂ b₂ c₂ ω u)
      ((integrable_sigmaDensity u).const_mul _)
      fun x ↦ rhoDensity_le_M2_mul_sigmaDensity hb.le hb₂.le u x
  exact ⟨(mul_nonneg (coercivityConstM1_pos hb hb₂ hω).le (sq_nonneg ‖u‖)).trans hlo, hlo, hhi⟩

/-- Strict positivity `0 < I_ω(u)` for every nonzero `u ∈ EnergySpace` when `|ω| < omegaMax`. -/
theorem Iω_pos_of_ne_zero {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) {u : EnergySpace} (hu : u ≠ 0) :
    0 < Iω a b c a₂ b₂ c₂ ω u := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact (mul_pos (coercivityConstM1_pos hb hb₂ hω) hpos).trans_le
    (lemma_2_3_i hb hb₂ hω u).2.1

/-- `I_ω(u) = 0 ↔ u = 0` when `|ω| < omegaMax`. -/
theorem Iω_eq_zero_iff {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ (Iω_pos_of_ne_zero hb hb₂ hω hne).ne' h, ?_⟩
  rintro rfl
  exact Iω_zero a b c a₂ b₂ c₂ ω

/-! ### Lemma 2.3 (ii): Positivity and `J_{ω,p}` Characterization -/

section NehariInfimum

variable {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}

/-- If `0 < N F u` and `|ω| < omegaMax`, there is a positive ray scaling `α > 0` placing `α • u`
in `M_ω \ {0}`. -/
theorem exists_pos_smul_mem_constraintManifold_of_N_pos
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hN : 0 < N F u) :
    ∃ α : ℝ, 0 < α ∧ α • u ∈ constraintManifold a b c a₂ b₂ c₂ ω F \ {0} := by
  have hu : u ≠ 0 := fun h0 ↦ by simp [h0] at hN
  have hIu : 0 < Iω a b c a₂ b₂ c₂ ω u := Iω_pos_of_ne_zero hb hb₂ hω hu
  set t₁ := min (1 / 2) (((Iω a b c a₂ b₂ c₂ ω u / (2 * N F u)) ^ (1 / p)) / 2)
  have ht₁_pos : 0 < t₁ := by
    have hr : 0 < (Iω a b c a₂ b₂ c₂ ω u / (2 * N F u)) ^ (1 / p) :=
      Real.rpow_pos_of_pos (div_pos hIu (by linarith)) _
    exact lt_min (by norm_num) (half_pos hr)
  have ht₁_le_one : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht₁_pow : t₁ ^ p < Iω a b c a₂ b₂ c₂ ω u / N F u := by
    have hlt : t₁ < (Iω a b c a₂ b₂ c₂ ω u / (2 * N F u)) ^ (1 / p) := by
      have hr : 0 < (Iω a b c a₂ b₂ c₂ ω u / (2 * N F u)) ^ (1 / p) :=
        Real.rpow_pos_of_pos (div_pos hIu (by linarith)) _
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    calc t₁ ^ p < ((Iω a b c a₂ b₂ c₂ ω u / (2 * N F u)) ^ (1 / p)) ^ p :=
          Real.rpow_lt_rpow ht₁_pos.le hlt hp
      _ = Iω a b c a₂ b₂ c₂ ω u / (2 * N F u) := by
          rw [← Real.rpow_mul (div_pos hIu (by linarith)).le, one_div_mul_cancel hp.ne',
            Real.rpow_one]
      _ < Iω a b c a₂ b₂ c₂ ω u / N F u := by
          have : Iω a b c a₂ b₂ c₂ ω u / (2 * N F u) = (Iω a b c a₂ b₂ c₂ ω u / N F u) / 2 := by
            ring
          rw [this]; exact half_lt_self (div_pos hIu hN)
  have hPt₁ : 0 ≤ Pω a b c a₂ b₂ c₂ ω F (t₁ • u) := by
    rw [Pω_def, Iω_smul]
    have hNle := lemma_2_1_iv_le hF hp hFa hq₁ hq₁₂ hC hFb ht₁_pos ht₁_le_one u
    have hpow : t₁ ^ (p + 2) = t₁ ^ 2 * t₁ ^ p := by
      rw [add_comm, Real.rpow_add ht₁_pos, Real.rpow_two]
    have hlt' : t₁ ^ p * N F u < Iω a b c a₂ b₂ c₂ ω u := (lt_div_iff₀ hN).mp ht₁_pow
    nlinarith [sq_pos_of_pos ht₁_pos]
  set t₂ := max 2 (((2 * Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p)))
  have ht₂_ge_one : 1 ≤ t₂ := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one ht₂_ge_one
  have ht₁₂ : t₁ ≤ t₂ := ht₁_le_one.trans ht₂_ge_one
  have ht₂_pow : Iω a b c a₂ b₂ c₂ ω u / N F u < t₂ ^ p := by
    have hge : (2 * Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p) ≤ t₂ := le_max_right _ _
    have hbase : 0 < 2 * Iω a b c a₂ b₂ c₂ ω u / N F u := div_pos (by linarith) hN
    calc Iω a b c a₂ b₂ c₂ ω u / N F u < 2 * (Iω a b c a₂ b₂ c₂ ω u / N F u) := by
          have hpos := div_pos hIu hN; linarith
      _ = 2 * Iω a b c a₂ b₂ c₂ ω u / N F u := by ring
      _ = ((2 * Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ t₂ ^ p := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase _).le hge hp.le
  have hPt₂ : Pω a b c a₂ b₂ c₂ ω F (t₂ • u) ≤ 0 := by
    rw [Pω_def, Iω_smul]
    have hNge := lemma_2_1_iv_ge hF hp hFa hq₁ hq₁₂ hC hFb ht₂_ge_one u
    have hpow : t₂ ^ (p + 2) = t₂ ^ 2 * t₂ ^ p := by
      rw [add_comm, Real.rpow_add ht₂_pos, Real.rpow_two]
    have hgt' : Iω a b c a₂ b₂ c₂ ω u < t₂ ^ p * N F u := (div_lt_iff₀ hN).mp ht₂_pow
    nlinarith [sq_pos_of_pos ht₂_pos]
  have hcont : Continuous (fun α : ℝ ↦ Pω a b c a₂ b₂ c₂ ω F (α • u)) :=
    (contDiff_one_Pω hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω).continuous.comp
      (continuous_id.smul continuous_const)
  have hmem : (0 : ℝ) ∈ Icc (Pω a b c a₂ b₂ c₂ ω F (t₂ • u)) (Pω a b c a₂ b₂ c₂ ω F (t₁ • u)) :=
    ⟨hPt₂, hPt₁⟩
  obtain ⟨α, hαI, hα0⟩ := intermediate_value_Icc' ht₁₂ hcont.continuousOn hmem
  have hα_pos : 0 < α := lt_of_lt_of_le ht₁_pos hαI.1
  exact ⟨α, hα_pos, (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mpr hα0,
    smul_ne_zero hα_pos.ne' hu⟩

/-- If `u ≠ 0` and `P_ω(u) < 0`, there is `α ∈ (0, 1)` such that `α • u ∈ M_ω \ {0}`. -/
theorem exists_Ioo_smul_mem_constraintManifold_of_Pω_neg
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ≠ 0) (hP : Pω a b c a₂ b₂ c₂ ω F u < 0) :
    ∃ α ∈ Ioo (0 : ℝ) 1, α • u ∈ constraintManifold a b c a₂ b₂ c₂ ω F \ {0} := by
  have hIu : 0 < Iω a b c a₂ b₂ c₂ ω u := Iω_pos_of_ne_zero hb hb₂ hω hu
  have hN : 0 < N F u := by rw [Pω_def] at hP; linarith
  have hratio : Iω a b c a₂ b₂ c₂ ω u / N F u < 1 := by
    rw [div_lt_one hN]; rw [Pω_def] at hP; linarith
  set t₁ := ((Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p)) / 2
  have hr_pos : 0 < (Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p) :=
    Real.rpow_pos_of_pos (div_pos hIu hN) _
  have hr_lt_one : (Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p) < 1 := by
    calc (Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p) < (1 : ℝ) ^ (1 / p) :=
          Real.rpow_lt_rpow (div_pos hIu hN).le hratio (one_div_pos.mpr hp)
      _ = 1 := Real.one_rpow _
  have ht₁_pos : 0 < t₁ := half_pos hr_pos
  have ht₁_lt_one : t₁ < 1 := (half_lt_self hr_pos).trans hr_lt_one
  have ht₁_pow : t₁ ^ p < Iω a b c a₂ b₂ c₂ ω u / N F u := by
    calc t₁ ^ p < ((Iω a b c a₂ b₂ c₂ ω u / N F u) ^ (1 / p)) ^ p :=
          Real.rpow_lt_rpow ht₁_pos.le (half_lt_self hr_pos) hp
      _ = Iω a b c a₂ b₂ c₂ ω u / N F u := by
          rw [← Real.rpow_mul (div_pos hIu hN).le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hPt₁ : 0 < Pω a b c a₂ b₂ c₂ ω F (t₁ • u) := by
    rw [Pω_def, Iω_smul]
    have hNle := lemma_2_1_iv_le hF hp hFa hq₁ hq₁₂ hC hFb ht₁_pos ht₁_lt_one.le u
    have hpow : t₁ ^ (p + 2) = t₁ ^ 2 * t₁ ^ p := by
      rw [add_comm, Real.rpow_add ht₁_pos, Real.rpow_two]
    have hlt' : t₁ ^ p * N F u < Iω a b c a₂ b₂ c₂ ω u := (lt_div_iff₀ hN).mp ht₁_pow
    nlinarith [sq_pos_of_pos ht₁_pos]
  have hP1 : Pω a b c a₂ b₂ c₂ ω F ((1 : ℝ) • u) < 0 := by simpa only [one_smul] using hP
  have hcont : Continuous (fun α : ℝ ↦ Pω a b c a₂ b₂ c₂ ω F (α • u)) :=
    (contDiff_one_Pω hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω).continuous.comp
      (continuous_id.smul continuous_const)
  obtain ⟨α, hαI, hα0⟩ := intermediate_value_Icc' ht₁_lt_one.le hcont.continuousOn
    ⟨hP1.le, hPt₁.le⟩
  have hα_ne_one : α ≠ 1 := fun h ↦ by rw [h] at hα0; exact hP1.ne hα0
  have hα_pos : 0 < α := lt_of_lt_of_le ht₁_pos hαI.1
  exact ⟨α, ⟨hα_pos, lt_of_le_of_ne hαI.2 hα_ne_one⟩,
    (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mpr hα0, smul_ne_zero hα_pos.ne' hu⟩

/-- Under assumptions (a), (b), (c) and `|ω| < omegaMax`, `M_ω \ {0}` is nonempty. -/
theorem nonempty_constraintManifold_sdiff_zero
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    (constraintManifold a b c a₂ b₂ c₂ ω F \ {0}).Nonempty := by
  obtain ⟨u, huK⟩ := hFc
  have hN : 0 < N F u :=
    (mul_pos (by linarith : 0 < p + 2) huK).trans_le (lemma_2_1_v hF hp hFa hq₁ hq₁₂ hC hFb hF0 u)
  obtain ⟨α, _, hmem⟩ :=
    exists_pos_smul_mem_constraintManifold_of_N_pos hb hb₂ hω hF hp hFa hq₁ hq₁₂ hC hFb hN
  exact ⟨α • u, hmem⟩

/-- Uniform positive norm barrier on `{u ≠ 0 : P_ω(u) ≤ 0}`. -/
theorem exists_norm_lower_bound_of_Pω_le_zero
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : EnergySpace, u ≠ 0 → Pω a b c a₂ b₂ c₂ ω F u ≤ 0 → δ ≤ ‖u‖ := by
  obtain ⟨C', hC'pos, hvii⟩ := lemma_2_1_vii hF hp hFa hq₁ hq₁₂ hC hFb hF0
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  set δ := min 1 ((M₁ / (2 * C')) ^ (1 / q₁))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ, hδ, fun u hu hP ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_lt_one : ‖u‖ < 1 := hlt.trans_le (min_le_left _ _)
  have hu_lt_r : ‖u‖ < (M₁ / (2 * C')) ^ (1 / q₁) := hlt.trans_le (min_le_right _ _)
  have hq₁_lt : ‖u‖ ^ q₁ < M₁ / (2 * C') := by
    calc ‖u‖ ^ q₁ < ((M₁ / (2 * C')) ^ (1 / q₁)) ^ q₁ :=
          Real.rpow_lt_rpow hu_pos.le hu_lt_r hq₁
      _ = M₁ / (2 * C') := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq₁.ne', Real.rpow_one]
  have hq₂_le : ‖u‖ ^ q₂ ≤ ‖u‖ ^ q₁ :=
    Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu_lt_one.le hq₁.le hq₁₂
  have hI_le_N : M₁ * ‖u‖ ^ 2 ≤ N F u := by
    have hcoerc := (lemma_2_3_i hb hb₂ hω u).2.1
    rw [Pω_def] at hP; linarith
  have hN_le : N F u ≤ C' * (‖u‖ ^ (q₁ + 2) + ‖u‖ ^ (q₂ + 2)) := by
    have h := hvii u
    linarith [le_abs_self (N F u), abs_nonneg (K F u), abs_nonneg (fderiv ℝ (N F) u u)]
  have hpow1 : ‖u‖ ^ (q₁ + 2) = ‖u‖ ^ q₁ * ‖u‖ ^ 2 := by
    rw [Real.rpow_add hu_pos, Real.rpow_two]
  have hpow2 : ‖u‖ ^ (q₂ + 2) = ‖u‖ ^ q₂ * ‖u‖ ^ 2 := by
    rw [Real.rpow_add hu_pos, Real.rpow_two]
  rw [hpow1, hpow2] at hN_le
  have hstrict : C' * (‖u‖ ^ q₁ + ‖u‖ ^ q₂) < M₁ := by
    have h1 : ‖u‖ ^ q₁ + ‖u‖ ^ q₂ < 2 * (M₁ / (2 * C')) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hC'pos
    have h3 : C' * (2 * (M₁ / (2 * C'))) = M₁ := by field_simp [hC'pos.ne']
    linarith
  have hprod := mul_lt_mul_of_pos_right hstrict (sq_pos_of_pos hu_pos)
  linarith

/-- Lower bound `(p / (2 (p + 2))) I_ω(u) ≤ J_{ω,p}(u)` from Lemma 2.1 (v). -/
theorem Jωp_ge_mul_Iω (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u ≤ Jωp a b c a₂ b₂ c₂ ω F p u := by
  have hp2 : (0 : ℝ) < p + 2 := by linarith
  rw [Jωp_eq_split hp2.ne']
  have hv := lemma_2_1_v hF hp hFa hq₁ hq₁₂ hC hFb hF0 u
  have hv' : K F u ≤ (1 / (p + 2)) * N F u := by
    rw [one_div_mul_eq_div, le_div_iff₀' hp2]; exact hv
  linarith

/-- Ray monotonicity of `α ↦ J_{ω,p}(α • u)` on `[0, ∞)` when `0 ≤ I_ω(u)`. -/
theorem monotoneOn_Jωp_smul (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hIu : 0 ≤ Iω a b c a₂ b₂ c₂ ω u) :
    MonotoneOn (fun α : ℝ ↦ Jωp a b c a₂ b₂ c₂ ω F p (α • u)) (Ici 0) := by
  have hp2 : (0 : ℝ) < p + 2 := by linarith
  intro α hα β hβ hαβ
  change Jωp a b c a₂ b₂ c₂ ω F p (α • u) ≤ Jωp a b c a₂ b₂ c₂ ω F p (β • u)
  rw [Jωp_eq_split hp2.ne', Jωp_eq_split hp2.ne', Iω_smul, Iω_smul]
  have hsq : α ^ 2 ≤ β ^ 2 := sq_le_sq₀ hα (hα.trans hαβ) |>.mpr hαβ
  have h1 : p / (2 * (p + 2)) * (α ^ 2 * Iω a b c a₂ b₂ c₂ ω u) ≤
      p / (2 * (p + 2)) * (β ^ 2 * Iω a b c a₂ b₂ c₂ ω u) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hIu) (by positivity)
  have h2 := monotoneOn_div_N_sub_K hF hp hFa hq₁ hq₁₂ hC hFb hF0 u hα hβ hαβ
  linarith

/-- `J_ω` is bounded below by `0` on `M_ω \ {0}`. -/
theorem bddBelow_Jω_image_constraintManifold
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) :
    BddBelow (Jω a b c a₂ b₂ c₂ ω F '' (constraintManifold a b c a₂ b₂ c₂ ω F \ {0})) := by
  refine ⟨0, forall_mem_image.mpr fun u hu ↦ ?_⟩
  have hP : Pω a b c a₂ b₂ c₂ ω F u = 0 := (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hu.1
  rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := p) hP]
  exact (mul_nonneg (by positivity) (lemma_2_3_i hb hb₂ hω u).1).trans
    (Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u)

/-- If `u ≠ 0` and `P_ω(u) = 0`, then `S(ω) ≤ J_ω(u)`. -/
theorem Sω_le_Jω_of_mem_constraintManifold
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ≠ 0) (hP : Pω a b c a₂ b₂ c₂ ω F u = 0) :
    Sω a b c a₂ b₂ c₂ ω F ≤ Jω a b c a₂ b₂ c₂ ω F u := by
  rw [Sω_def]
  exact csInf_le
    (bddBelow_Jω_image_constraintManifold hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb)
    ⟨u, ⟨(mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mpr hP, hu⟩, rfl⟩

/-- Key variational comparison: if `u ≠ 0` and `P_ω(u) ≤ 0`, then `S(ω) ≤ J_{ω,p}(u)`. -/
theorem Sω_le_Jωp_of_Pω_le_zero
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ≠ 0) (hP : Pω a b c a₂ b₂ c₂ ω F u ≤ 0) :
    Sω a b c a₂ b₂ c₂ ω F ≤ Jωp a b c a₂ b₂ c₂ ω F p u := by
  rcases hP.eq_or_lt with hP0 | hPneg
  · rw [Jωp_eq_Jω_of_Pω_eq_zero hP0]
    exact Sω_le_Jω_of_mem_constraintManifold hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu hP0
  · obtain ⟨α, ⟨hα0, hα1⟩, hmem, hne⟩ :=
      exists_Ioo_smul_mem_constraintManifold_of_Pω_neg hb hb₂ hω hF hp hFa hq₁ hq₁₂ hC hFb
        hu hPneg
    have hPα : Pω a b c a₂ b₂ c₂ ω F (α • u) = 0 :=
      (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hmem
    calc Sω a b c a₂ b₂ c₂ ω F ≤ Jω a b c a₂ b₂ c₂ ω F (α • u) :=
          Sω_le_Jω_of_mem_constraintManifold hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
            hne hPα
      _ = Jωp a b c a₂ b₂ c₂ ω F p (α • u) := (Jωp_eq_Jω_of_Pω_eq_zero hPα).symm
      _ ≤ Jωp a b c a₂ b₂ c₂ ω F p ((1 : ℝ) • u) :=
          monotoneOn_Jωp_smul hF hF0 hp hFa hq₁ hq₁₂ hC hFb (lemma_2_3_i hb hb₂ hω u).1
            hα0.le zero_le_one hα1.le
      _ = Jωp a b c a₂ b₂ c₂ ω F p u := by rw [one_smul]

/-- Strict positivity `0 < S(ω)` under assumptions (a), (b), (c) and `|ω| < omegaMax`. -/
theorem Sω_pos (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    0 < Sω a b c a₂ b₂ c₂ ω F := by
  obtain ⟨δ, hδ, hbar⟩ :=
    exists_norm_lower_bound_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  have hne :=
    nonempty_constraintManifold_sdiff_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  have hc₀ : 0 < p / (2 * (p + 2)) * (M₁ * δ ^ 2) := by positivity
  refine hc₀.trans_le ?_
  rw [Sω_def]
  refine le_csInf (hne.image _) (forall_mem_image.mpr fun u hu ↦ ?_)
  have hP0 : Pω a b c a₂ b₂ c₂ ω F u = 0 :=
    (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hu.1
  have hδu : δ ≤ ‖u‖ := hbar u hu.2 hP0.le
  have hsq : δ ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq₀ hδ.le (norm_nonneg u) |>.mpr hδu
  calc p / (2 * (p + 2)) * (M₁ * δ ^ 2)
      ≤ p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hsq hM₁.le).trans (lemma_2_3_i hb hb₂ hω u).2.1)
          (by positivity)
    _ ≤ Jωp a b c a₂ b₂ c₂ ω F p u :=
        Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u
    _ = Jω a b c a₂ b₂ c₂ ω F u := Jωp_eq_Jω_of_Pω_eq_zero hP0

/-- **Lemma 2.3 (ii)** (`\label{inf}`, lines 434–443): `S(ω) > 0` and
`S(ω) = inf {J_{ω,p}(Ψ) : Ψ ≠ 0, P_ω(Ψ) ≤ 0}`. -/
theorem lemma_2_3_ii (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    0 < Sω a b c a₂ b₂ c₂ ω F ∧
      Sω a b c a₂ b₂ c₂ ω F =
        sInf (Jωp a b c a₂ b₂ c₂ ω F p ''
          {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F u ≤ 0}) := by
  have hpos := Sω_pos hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  refine ⟨hpos, le_antisymm ?_ ?_⟩
  · obtain ⟨u₀, hu₀⟩ :=
      nonempty_constraintManifold_sdiff_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
    have hsub_ne : ({u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F u ≤ 0}).Nonempty :=
      ⟨u₀, hu₀.2, ((mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hu₀.1).le⟩
    refine le_csInf (hsub_ne.image _) (forall_mem_image.mpr fun u hu ↦ ?_)
    exact Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu.1 hu.2
  · have hbdd : BddBelow (Jωp a b c a₂ b₂ c₂ ω F p ''
        {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F u ≤ 0}) :=
      ⟨Sω a b c a₂ b₂ c₂ ω F, forall_mem_image.mpr fun u hu ↦
        Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu.1 hu.2⟩
    have hne :=
      nonempty_constraintManifold_sdiff_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
    rw [Sω_def]
    refine le_csInf (hne.image _) (forall_mem_image.mpr fun u hu ↦ ?_)
    have hP0 : Pω a b c a₂ b₂ c₂ ω F u = 0 :=
      (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hu.1
    rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := p) hP0]
    exact csInf_le hbdd ⟨u, ⟨hu.2, hP0.le⟩, rfl⟩

/-- Existence of a minimizing sequence `(u_n)_n ⊂ M_ω \ {0}` with `J_ω(u_n) → S(ω)`. -/
theorem exists_isMinimizingSeq (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    ∃ u : ℕ → EnergySpace, IsMinimizingSeq a b c a₂ b₂ c₂ ω F u := by
  have hne :=
    nonempty_constraintManifold_sdiff_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  have hbdd :=
    bddBelow_Jω_image_constraintManifold hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
  have hstep : ∀ n : ℕ, ∃ u ∈ constraintManifold a b c a₂ b₂ c₂ ω F \ {0},
      Jω a b c a₂ b₂ c₂ ω F u < Sω a b c a₂ b₂ c₂ ω F + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : Sω a b c a₂ b₂ c₂ ω F < Sω a b c a₂ b₂ c₂ ω F + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [Sω_def] at hlt
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
    exact ⟨u, hu, by rwa [← Sω_def] at hy⟩
  choose u hu hlt using hstep
  refine ⟨u, (isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mpr
    ⟨hu, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩⟩
  refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ norm_nonneg _)
    (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.norm_eq_abs]
  have hge : Sω a b c a₂ b₂ c₂ ω F ≤ Jω a b c a₂ b₂ c₂ ω F (u n) := by
    rw [Sω_def]; exact csInf_le hbdd ⟨u n, hu n, rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith [hlt n]

end NehariInfimum

/-! ### Remark 2.4 (lines 510–527): Homogeneous Case -/

section HomogeneousCase

variable {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}

/-- If `F` is `(p + 2)`-homogeneous on `(0, ∞)`, then `N(u) = (p + 2) K(u)`. -/
theorem N_eq_mul_K_of_homogeneous (hF : ContDiff ℝ 2 F)
    (hhom : ∀ (t : ℝ) (w : R4), 0 < t → F (t • w) = t ^ (p + 2) * F w)
    (u : EnergySpace) :
    N F u = (p + 2) * K F u := by
  rw [N_def, K_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact radialDeriv_eq_of_homogeneous
    ((hF.of_le (by norm_num)).differentiable one_ne_zero (jet1 u x))
    (fun t ht ↦ hhom t (jet1 u x) ht)

/-- Under `(p + 2)`-homogeneity, `J_{ω,p}(u) = (p / (2 (p + 2))) I_ω(u)` identically (line 521). -/
theorem Jωp_eq_mul_Iω_of_homogeneous (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hhom : ∀ (t : ℝ) (w : R4), 0 < t → F (t • w) = t ^ (p + 2) * F w)
    (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Jωp a b c a₂ b₂ c₂ ω F p u = p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u := by
  have hp2 : p + 2 ≠ 0 := by linarith
  rw [Jωp_eq_split hp2, N_eq_mul_K_of_homogeneous hF hhom u]
  field_simp [hp2]
  ring

/-- Under `(p + 2)`-homogeneity and `P_ω(u) = 0`, `J_ω(u) = (p / (2 (p + 2))) I_ω(u)` (line 521). -/
theorem Jω_eq_mul_Iω_of_homogeneous_of_Pω_eq_zero (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hhom : ∀ (t : ℝ) (w : R4), 0 < t → F (t • w) = t ^ (p + 2) * F w)
    {u : EnergySpace} (hP : Pω a b c a₂ b₂ c₂ ω F u = 0) :
    Jω a b c a₂ b₂ c₂ ω F u = p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u := by
  rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := p) hP]
  exact Jωp_eq_mul_Iω_of_homogeneous hF hp hhom a b c a₂ b₂ c₂ ω u

/-- **Remark 2.4 (line 525)**: in the `(p + 2)`-homogeneous case,
`S(ω) = inf {(p / (2 (p + 2))) I_ω(Ψ) : Ψ ≠ 0, P_ω(Ψ) ≤ 0}`. -/
theorem remark_2_4_Sω_eq_inf_Iω
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    (hhom : ∀ (t : ℝ) (w : R4), 0 < t → F (t • w) = t ^ (p + 2) * F w) :
    Sω a b c a₂ b₂ c₂ ω F =
      sInf ((fun u ↦ p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u) ''
        {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F u ≤ 0}) := by
  rw [(lemma_2_3_ii hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc).2]
  congr 1
  ext y
  simp only [mem_image]
  refine ⟨fun ⟨u, hu, hy⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hy⟩ ↦ ⟨u, hu, ?_⟩⟩
  · rwa [Jωp_eq_mul_Iω_of_homogeneous hF hp hhom] at hy
  · rwa [Jωp_eq_mul_Iω_of_homogeneous hF hp hhom]

/-- In the `(p + 2)`-homogeneous case, the unshifted functional `J_ω` (without subtracting
`(1 / (p + 2)) P_ω`) is unbounded below on `{u ≠ 0 : P_ω(u) ≤ 0}`. -/
theorem not_bddBelow_Jω_on_Pω_nonpos_of_homogeneous
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    (hhom : ∀ (t : ℝ) (w : R4), 0 < t → F (t • w) = t ^ (p + 2) * F w) :
    ¬ BddBelow (Jω a b c a₂ b₂ c₂ ω F ''
      {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F u ≤ 0}) := by
  obtain ⟨u, huK⟩ := hFc
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0, hF0] at huK
  have hK_smul : ∀ t : ℝ, 0 < t → K F (t • u) = t ^ (p + 2) * K F u := fun t ht ↦ by
    rw [K_def, K_def, ← integral_const_mul]
    refine integral_congr_ae ((jet1_smul_ae t u).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, hhom t (jet1 u x) ht]
  rintro ⟨B, hB⟩
  set C₁ := max (Iω a b c a₂ b₂ c₂ ω u) 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M := max (C₁ / K F u) ((2 * (max (-B) 0 + C₁) / K F u))
  have hM : 0 < M := lt_of_lt_of_le (div_pos hC₁ huK) (le_max_left _ _)
  set t := max 2 ((M + 1) ^ (1 / p))
  have ht_ge_one : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_pow : M < t ^ p := by
    have hbase : 0 < M + 1 := by linarith
    calc M < M + 1 := by linarith
      _ = ((M + 1) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ t ^ p := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase _).le (le_max_right _ _) hp.le
  have ht_p2 : t ^ (p + 2) = t ^ 2 * t ^ p := by
    rw [add_comm, Real.rpow_add ht_pos, Real.rpow_two]
  have hP_le : Pω a b c a₂ b₂ c₂ ω F (t • u) ≤ 0 := by
    rw [Pω_def, Iω_smul, N_eq_mul_K_of_homogeneous hF hhom (t • u), hK_smul t ht_pos, ht_p2]
    have h1 : C₁ / K F u < t ^ p := (le_max_left _ _).trans_lt ht_pow
    have h2 : C₁ < t ^ p * K F u := (div_lt_iff₀ huK).mp h1
    have hI : Iω a b c a₂ b₂ c₂ ω u ≤ C₁ := le_max_left _ _
    have hp1 : 1 ≤ p + 2 := by linarith
    have h3 : t ^ p * K F u ≤ (p + 2) * (t ^ p * K F u) :=
      le_mul_of_one_le_left (mul_pos (Real.rpow_pos_of_pos ht_pos p) huK).le hp1
    have h4 : Iω a b c a₂ b₂ c₂ ω u < (p + 2) * (t ^ p * K F u) := hI.trans_lt (h2.trans_le h3)
    have h5 := mul_lt_mul_of_pos_left h4 (sq_pos_of_pos ht_pos)
    linarith
  have hJ_lt : Jω a b c a₂ b₂ c₂ ω F (t • u) < B := by
    rw [Jω_def, Iω_smul, hK_smul t ht_pos, ht_p2]
    have h1 : 2 * (max (-B) 0 + C₁) / K F u < t ^ p := (le_max_right _ _).trans_lt ht_pow
    have h2 : 2 * (max (-B) 0 + C₁) < t ^ p * K F u := (div_lt_iff₀ huK).mp h1
    have hI : Iω a b c a₂ b₂ c₂ ω u ≤ C₁ := le_max_left _ _
    have hB' : -B ≤ max (-B) 0 := le_max_left _ _
    have ht_sq : 1 ≤ t ^ 2 := by nlinarith
    have h3 : max (-B) 0 < t ^ p * K F u - (1 / 2) * Iω a b c a₂ b₂ c₂ ω u := by
      linarith [le_max_right (-B) 0]
    have h4 : t ^ 2 * max (-B) 0 < t ^ 2 * (t ^ p * K F u - (1 / 2) * Iω a b c a₂ b₂ c₂ ω u) :=
      mul_lt_mul_of_pos_left h3 (sq_pos_of_pos ht_pos)
    have h5 : max (-B) 0 ≤ t ^ 2 * max (-B) 0 := le_mul_of_one_le_left (le_max_right _ _) ht_sq
    linarith
  have hmem : Jω a b c a₂ b₂ c₂ ω F (t • u) ∈
      Jω a b c a₂ b₂ c₂ ω F '' {v : EnergySpace | v ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω F v ≤ 0} :=
    ⟨t • u, ⟨smul_ne_zero ht_pos.ne' hu_ne, hP_le⟩, rfl⟩
  linarith [hB hmem]

end HomogeneousCase

end Papers.arxiv_2502_15106
