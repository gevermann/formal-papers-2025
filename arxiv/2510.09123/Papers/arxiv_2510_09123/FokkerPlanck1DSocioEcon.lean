module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2510_09123.FokkerPlanck1DOpinion
public import Papers.arxiv_2510_09123.FokkerPlanck1DWealth

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Socio-Economic 1D Fokker–Planck Equilibria and Opinion Decay Counterexample

This module exports the wealth-distribution Fokker–Planck module
(`Papers/arxiv_2510_09123/FokkerPlanck1DWealth.lean`) and the opinion-formation Fokker–Planck core
(`Papers/arxiv_2510_09123/FokkerPlanck1DOpinion.lean`), and formalizes the stationary Beta
equilibrium, explicit linear-in-`x` decay solution, and Eq. `(3.13)` dissipation-coefficient
counterexample of Section 3.4 of Auricchio and Toscani, *"Energy distance and evolution problems:
a promising tool for kinetic equations"* (`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.opinionBetaDensity`,
  `Papers.arxiv_2510_09123.opinionBetaDensity_stationary`,
  `Papers.arxiv_2510_09123.opinionEquilibriumOpinionFP1D`: Beta stationary equilibrium density on
  `(-1, 1)` and concrete `OpinionFP1D` instance for all `λ > 0`, `m ∈ (-1, 1)`.
* `Papers.arxiv_2510_09123.opinionLinearDecaySol`,
  `Papers.arxiv_2510_09123.opinionDecay_coeff_erratum`,
  `Papers.arxiv_2510_09123.opinionLinearDecay_exp_decay`: explicit non-stationary
  `OpinionFP1D 1 0` solution, refutation of the printed `-λ / 2` coefficient in Eq. `(3.13)`,
  and non-degenerate exponential decay to the uniform equilibrium.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 438–466):
  - Eq. `(3.12)`–`(3.13)`: `opinionBetaDensity`,
    `opinionBetaDensity_stationary`, `opinionEquilibriumOpinionFP1D`, `opinionLinearDecaySol`,
    `opinionDecay_coeff_erratum`, `opinionLinearDecay_exp_decay`.

## Formalization Notes

* In Section 3 (`\label{dec-op}`, Eq. `(3.13)`), the diffusion dissipation coefficient in the
  opinion-formation Cramér decay identity for `\label{op-FP}` is printed as `-λ / 2` rather than
  `-λ`. Refuted on genuine `OpinionFP1D 1 0` solutions in `opinionDecay_coeff_erratum`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-- Beta stationary equilibrium density on `(-1, 1)` for the opinion-formation Fokker–Planck
equation with parameters `λ > 0` and `m ∈ (-1, 1)`. -/
def opinionBetaDensity (lam m x : ℝ) : ℝ :=
  betaPDFReal ((1 + m) / lam) ((1 - m) / lam) ((x + 1) / 2) / 2

lemma opinionBetaDensity_def (lam m x : ℝ) :
    opinionBetaDensity lam m x =
      betaPDFReal ((1 + m) / lam) ((1 - m) / lam) ((x + 1) / 2) / 2 := rfl

private lemma opinionBetaDensity_eq {lam m : ℝ} (hlam : 0 < lam) (hm : m ∈ Ioo (-1 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let a := (1 + m) / lam
    let b := (1 - m) / lam
    let C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    opinionBetaDensity lam m x = C * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1) := by
  intro a b C
  have ha : 0 < a := div_pos (by linarith [hm.1]) hlam
  have hb : 0 < b := div_pos (by linarith [hm.2]) hlam
  have hu : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1u : 1 - (x + 1) / 2 = (1 - x) / 2 := by ring
  rw [opinionBetaDensity_def, betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩, one_div]
  rw [h1u, show (x + 1) / 2 = (1 + x) * 2⁻¹ by ring, show (1 - x) / 2 = (1 - x) * 2⁻¹ by ring,
    Real.mul_rpow (by linarith [hx.1]) (by positivity),
    Real.mul_rpow (by linarith [hx.2]) (by positivity)]
  have h2pow : (2 : ℝ)⁻¹ ^ (a - 1) * (2 : ℝ)⁻¹ ^ (b - 1) / 2 = 2 ^ (1 - a - b) := by
    rw [Real.inv_rpow zero_le_two, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_neg zero_le_two, div_eq_mul_inv, show (2 : ℝ)⁻¹ = 2 ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  dsimp only [C]
  calc (beta a b)⁻¹ * ((1 + x) ^ (a - 1) * (2 : ℝ)⁻¹ ^ (a - 1)) *
          ((1 - x) ^ (b - 1) * (2 : ℝ)⁻¹ ^ (b - 1)) / 2
      = (beta a b)⁻¹ * ((2 : ℝ)⁻¹ ^ (a - 1) * (2 : ℝ)⁻¹ ^ (b - 1) / 2) *
          (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1) := by ring
    _ = (beta a b)⁻¹ * 2 ^ (1 - a - b) * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1) := by
        rw [h2pow]

/-- Verification that `opinionBetaDensity lam m` has unit mass on `(-1, 1)` and satisfies the
stationary opinion flux balance `(λ/2)(-2 x f + (1 - x²) ∂_x f) + (x - m) f = 0`. -/
theorem opinionBetaDensity_stationary {lam m : ℝ} (hlam : 0 < lam) (hm : m ∈ Ioo (-1 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let a := (1 + m) / lam
    let b := (1 - m) / lam
    let C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    let f := opinionBetaDensity lam m
    let fx := fun y : ℝ ↦ C * ((a - 1) * (1 + y) ^ (a - 2) * (1 - y) ^ (b - 1) -
      (b - 1) * (1 + y) ^ (a - 1) * (1 - y) ^ (b - 2))
    ∫ y in Ioo (-1 : ℝ) 1, f y = 1 ∧
      HasDerivAt f (fx x) x ∧
      (lam / 2) * (-2 * x * f x + (1 - x ^ 2) * fx x) + (x - m) * f x = 0 := by
  intro a b C f fx
  have ha : 0 < a := div_pos (by linarith [hm.1]) hlam
  have hb : 0 < b := div_pos (by linarith [hm.2]) hlam
  have hmass : ∫ y in Ioo (-1 : ℝ) 1, f y = 1 := by
    have hcomp : ∫ y in (-1 : ℝ)..1, f y =
        ∫ u in (0 : ℝ)..1, betaPDFReal a b u := by
      simp only [f, opinionBetaDensity]
      have h1 : (∫ y in (-1 : ℝ)..1, betaPDFReal a b ((y + 1) / 2) / 2) =
          (2 : ℝ)⁻¹ * ∫ y in (-1 : ℝ)..1, betaPDFReal a b ((y + 1) / 2) := by
        simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, intervalIntegral.integral_const_mul]
      have h2 := intervalIntegral.integral_comp_add_right (fun z ↦ betaPDFReal a b (z / 2)) 1
        (a := -1) (b := 1)
      have h3 := intervalIntegral.integral_comp_div (fun u ↦ betaPDFReal a b u)
        (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := 2)
      rw [show (-1 : ℝ) + 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h2
      rw [show (0 : ℝ) / 2 = 0 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num, smul_eq_mul] at h3
      rw [h1, h2, h3]
      ring
    have hint_u : ∫ u in (0 : ℝ)..1, betaPDFReal a b u = 1 := by
      have hcongr : EqOn (betaPDFReal a b)
          (fun u ↦ (beta a b)⁻¹ * (u ^ (a - 1) * (1 - u) ^ (b - 1))) (Ioo 0 1) := by
        intro u hu
        rw [betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩, one_div, mul_assoc]
      rw [intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul,
        TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
        inv_mul_cancel₀ (beta_pos ha hb).ne']
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hcomp, hint_u]
  have hev : f =ᶠ[𝓝 x] fun y : ℝ ↦ C * (1 + y) ^ (a - 1) * (1 - y) ^ (b - 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact opinionBetaDensity_eq hlam hm hy
  have hp1 : 0 < 1 + x := by linarith [hx.1]
  have hp2 : 0 < 1 - x := by linarith [hx.2]
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (a - 1)) ((a - 1) * (1 + x) ^ (a - 2)) x := by
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).congr_deriv (zero_add 1)
    refine (hadd.rpow_const (p := a - 1) (Or.inl hp1.ne')).congr_deriv ?_
    rw [show a - 1 - 1 = a - 2 by ring]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (b - 1)) (-(b - 1) * (1 - x) ^ (b - 2)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
    refine (hsub.rpow_const (p := b - 1) (Or.inl hp2.ne')).congr_deriv ?_
    rw [show b - 1 - 1 = b - 2 by ring]; ring
  have hd_f : HasDerivAt f (fx x) x := by
    refine (((hd1.const_mul C).fun_mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [fx]; ring
  have hflux : (lam / 2) * (-2 * x * f x + (1 - x ^ 2) * fx x) + (x - m) * f x = 0 := by
    have hf_x : f x = C * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1) :=
      opinionBetaDensity_eq hlam hm hx
    have h1x : (1 - x ^ 2) * (1 + x) ^ (a - 2) = (1 - x) * (1 + x) ^ (a - 1) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_assoc]
      congr 1
      rw [mul_comm (1 + x) _, ← Real.rpow_add_one hp1.ne', show a - 2 + 1 = a - 1 by ring]
    have h2x : (1 - x ^ 2) * (1 - x) ^ (b - 2) = (1 + x) * (1 - x) ^ (b - 1) := by
      rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, mul_assoc]
      congr 1
      rw [mul_comm (1 - x) _, ← Real.rpow_add_one hp2.ne', show b - 2 + 1 = b - 1 by ring]
    have h_fx_w : (1 - x ^ 2) * fx x =
        ((a - 1) * (1 - x) - (b - 1) * (1 + x)) * f x := by
      dsimp only [fx]
      rw [hf_x]
      calc (1 - x ^ 2) * (C * ((a - 1) * (1 + x) ^ (a - 2) * (1 - x) ^ (b - 1) -
            (b - 1) * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 2)))
          = C * ((a - 1) * ((1 - x ^ 2) * (1 + x) ^ (a - 2)) * (1 - x) ^ (b - 1) -
              (b - 1) * (1 + x) ^ (a - 1) * ((1 - x ^ 2) * (1 - x) ^ (b - 2))) := by ring
        _ = C * ((a - 1) * ((1 - x) * (1 + x) ^ (a - 1)) * (1 - x) ^ (b - 1) -
              (b - 1) * (1 + x) ^ (a - 1) * ((1 + x) * (1 - x) ^ (b - 1))) := by rw [h1x, h2x]
        _ = ((a - 1) * (1 - x) - (b - 1) * (1 + x)) *
              (C * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1)) := by ring
    rw [h_fx_w]
    have hcalc : (lam / 2) * (-2 * x * f x + ((a - 1) * (1 - x) - (b - 1) * (1 + x)) * f x) +
        (x - m) * f x =
      ((lam / 2) * (-2 * x + (a - 1) * (1 - x) - (b - 1) * (1 + x)) + (x - m)) * f x := by ring
    rw [hcalc]
    have h0 : (lam / 2) * (-2 * x + (a - 1) * (1 - x) - (b - 1) * (1 + x)) + (x - m) = 0 := by
      dsimp only [a, b]
      field_simp [hlam.ne']; ring
    rw [h0, zero_mul]
  exact ⟨hmass, hd_f, hflux⟩

/-- Integrability of the Beta equilibrium `opinionBetaDensity lam m` on `(-1, 1)` for `λ > 0`
and `m ∈ (-1, 1)`. -/
theorem opinionBetaDensity_integrableOn {lam m : ℝ} (hlam : 0 < lam)
    (hm : m ∈ Ioo (-1 : ℝ) 1) : IntegrableOn (opinionBetaDensity lam m) (Ioo (-1) 1) := by
  have ha : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
  have hb : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
  have hi := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul
    (beta ((1 + m) / lam) ((1 - m) / lam))⁻¹
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  have hint_u : IntervalIntegrable (betaPDFReal ((1 + m) / lam) ((1 - m) / lam)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.congr_fun hi (fun u hu ↦ ?_) measurableSet_Ioo
    rw [betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩, one_div, mul_assoc]
  have h1 := IntervalIntegrable.comp_add_right
    (IntervalIntegrable.comp_mul_right hint_u (c := (2 : ℝ)⁻¹)) 1
  rw [show (0 : ℝ) / (2 : ℝ)⁻¹ - 1 = -1 by norm_num,
    show (1 : ℝ) / (2 : ℝ)⁻¹ - 1 = 1 by norm_num] at h1
  simp_rw [← div_eq_mul_inv] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (IntervalIntegrable.div_const h1 2)

/-- Concrete stationary `OpinionFP1D lam m` instance given by the Beta equilibrium
`opinionBetaDensity lam m` for any `λ > 0` and `m ∈ (-1, 1)`. -/
def opinionEquilibriumOpinionFP1D {lam m : ℝ} (hlam : 0 < lam) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    OpinionFP1D lam m where
  f _ x := opinionBetaDensity lam m x
  ft _ _ := 0
  fx _ x :=
    let a := (1 + m) / lam
    let b := (1 - m) / lam
    let C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    C * ((a - 1) * (1 + x) ^ (a - 2) * (1 - x) ^ (b - 1) -
      (b - 1) * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 2))
  fxx _ x :=
    let a := (1 + m) / lam
    let b := (1 - m) / lam
    let C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    C * ((a - 1) * ((a - 2) * (1 + x) ^ (a - 3) * (1 - x) ^ (b - 1) -
        (b - 1) * (1 + x) ^ (a - 2) * (1 - x) ^ (b - 2)) -
      (b - 1) * ((a - 1) * (1 + x) ^ (a - 2) * (1 - x) ^ (b - 2) -
        (b - 2) * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 3)))
  tNeg := 1
  htNeg := one_pos
  hlam := hlam
  hm := hm
  nonneg _ _ x _ := by
    have ha : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
    have hb : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
    dsimp only [opinionBetaDensity]
    exact div_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha hb ((x + 1) / 2)) zero_le_two
  integrable _ _ := opinionBetaDensity_integrableOn hlam hm
  mass_one _ _ := (opinionBetaDensity_stationary hlam hm (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).1
  hasDerivAt_t _ _ x _ := hasDerivAt_const _ _
  hasDerivAt_x _ _ x hx := (opinionBetaDensity_stationary hlam hm hx).2.1
  hasDerivAt_xx _ _ x hx := by
    set a := (1 + m) / lam
    set b := (1 - m) / lam
    set C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    have hp1 : 0 < 1 + x := by linarith [hx.1]
    have hp2 : 0 < 1 - x := by linarith [hx.2]
    have hd_1 (k : ℝ) : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ k) (k * (1 + x) ^ (k - 1)) x := by
      have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).congr_deriv (zero_add 1)
      simpa using hadd.rpow_const (p := k) (Or.inl hp1.ne')
    have hd_2 (k : ℝ) : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ k) (-k * (1 - x) ^ (k - 1)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
      refine (hsub.rpow_const (p := k) (Or.inl hp2.ne')).congr_deriv ?_; ring
    have hA := ((hd_1 (a - 2)).fun_mul (hd_2 (b - 1))).const_mul (a - 1)
    have hB := ((hd_1 (a - 1)).fun_mul (hd_2 (b - 2))).const_mul (b - 1)
    refine (((hA.fun_sub hB).const_mul C).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only; ring)).congr_deriv ?_
    rw [show a - 2 - 1 = a - 3 by ring, show b - 1 - 1 = b - 2 by ring,
      show a - 1 - 1 = a - 2 by ring, show b - 2 - 1 = b - 3 by ring]
    ring
  continuous_fx _ _ := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hp1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hp2 : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    refine continuousAt_const.mul ?_
    refine ContinuousAt.sub ?_ ?_
    · exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
        continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
        continuousAt_const (Or.inl hp2)))
    · exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
        continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
        continuousAt_const (Or.inl hp2)))
  continuous_fxx _ _ := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hp1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hp2 : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
    · refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
      · exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
          continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
          continuousAt_const (Or.inl hp2))
      · exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
          continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
          continuousAt_const (Or.inl hp2))
    · refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
      · exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
          continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
          continuousAt_const (Or.inl hp2))
      · exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
          continuousAt_const (Or.inl hp1))).mul ((continuousAt_const.sub continuousAt_id).rpow
          continuousAt_const (Or.inl hp2))
  integrable_ft _ _ := integrableOn_zero
  integrable_weight_fx _ _ := by
    have ha : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
    have hb : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
    have hint_f : IntegrableOn (opinionBetaDensity lam m) (Ioo (-1) 1) :=
      opinionBetaDensity_integrableOn hlam hm
    have hcont : ContinuousOn (fun x ↦ (1 - x ^ 2) * ((beta ((1 + m) / lam) ((1 - m) / lam))⁻¹ *
        2 ^ (1 - (1 + m) / lam - (1 - m) / lam) * (((1 + m) / lam - 1) *
          (1 + x) ^ ((1 + m) / lam - 2) * (1 - x) ^ ((1 - m) / lam - 1) -
          ((1 - m) / lam - 1) * (1 + x) ^ ((1 + m) / lam - 1) *
            (1 - x) ^ ((1 - m) / lam - 2)))) (Ioo (-1) 1) := by
      intro x hx
      refine ((continuousOn_const.sub (continuousOn_id.pow 2)).continuousAt
        (Ioo_mem_nhds hx.1 hx.2)).mul ?_ |>.continuousWithinAt
      have hp1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
      have hp2 : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
      exact continuousAt_const.mul ((continuousAt_const.mul ((continuousAt_const.add
        continuousAt_id).rpow continuousAt_const (Or.inl hp1)) |>.mul
        ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl hp2))).sub
        (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
        continuousAt_const (Or.inl hp1)) |>.mul
        ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl hp2))))
    refine (hint_f.const_mul (2 + 4 / lam)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h0 := (opinionBetaDensity_stationary hlam hm hx).2.2
    set a := (1 + m) / lam
    set b := (1 - m) / lam
    set C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    set fx_val := C * ((a - 1) * (1 + x) ^ (a - 2) * (1 - x) ^ (b - 1) -
      (b - 1) * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 2))
    have heq : (1 - x ^ 2) * fx_val = (2 * x - 2 / lam * (x - m)) * opinionBetaDensity lam m x := by
      field_simp [hlam.ne'] at h0 ⊢; linarith
    have hf_nn : 0 ≤ opinionBetaDensity lam m x := by
      dsimp only [opinionBetaDensity]
      exact div_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha hb ((x + 1) / 2)) zero_le_two
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_nonneg hf_nn]
    have hbd : |2 * x - 2 / lam * (x - m)| ≤ 2 + 4 / lam := by
      have h1 : |2 * x| ≤ 2 := by
        rw [abs_mul, abs_of_pos two_pos]
        linarith [abs_le.mpr ⟨hx.1.le, hx.2.le⟩]
      have h2 : |2 / lam * (x - m)| ≤ 4 / lam := by
        rw [abs_mul, abs_of_pos (div_pos two_pos hlam)]
        have : |x - m| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩
        calc 2 / lam * |x - m|
            ≤ 2 / lam * 2 := mul_le_mul_of_nonneg_left this (div_pos two_pos hlam).le
          _ = 4 / lam := by ring
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    exact mul_le_mul_of_nonneg_right hbd hf_nn
  integrable_weight_f_sq _ _ := by
    set a := (1 + m) / lam
    set b := (1 - m) / lam
    have ha : 0 < a := div_pos (by linarith [hm.1]) hlam
    have hb : 0 < b := div_pos (by linarith [hm.2]) hlam
    have hi2 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 2 * a) (b := 2 * b)
      (by positivity) (by positivity) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have h1 := IntervalIntegrable.comp_add_right
      (IntervalIntegrable.comp_mul_right hi2 (c := (2 : ℝ)⁻¹)) 1
    rw [show (0 : ℝ) / (2 : ℝ)⁻¹ - 1 = -1 by norm_num,
      show (1 : ℝ) / (2 : ℝ)⁻¹ - 1 = 1 by norm_num] at h1
    simp_rw [← div_eq_mul_inv] at h1
    have hIoo := intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) |>.mp h1
    set K := ((beta a b)⁻¹ * 2 ^ (1 - a - b)) ^ 2 * 2 ^ (2 * a + 2 * b - 2)
    have hcongr : EqOn (fun x ↦ (1 - x ^ 2) * opinionBetaDensity lam m x ^ 2)
        (fun x ↦ K * (((x + 1) / 2) ^ (2 * a - 1) * (1 - (x + 1) / 2) ^ (2 * b - 1)))
        (Ioo (-1) 1) := fun x hx ↦ by
      dsimp only
      rw [opinionBetaDensity_eq hlam hm hx]
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hp2 : 0 < 1 - x := by linarith [hx.2]
      have h12 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      have hu1 : ((x + 1) / 2) ^ (2 * a - 1) =
          (1 + x) ^ (2 * a - 1) * (2 : ℝ) ^ (1 - 2 * a) := by
        rw [show (x + 1) / 2 = (1 + x) * 2⁻¹ by ring,
          Real.mul_rpow hp1.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, show -(2 * a - 1) = 1 - 2 * a by ring]
      have hu2 : (1 - (x + 1) / 2) ^ (2 * b - 1) =
          (1 - x) ^ (2 * b - 1) * (2 : ℝ) ^ (1 - 2 * b) := by
        rw [show 1 - (x + 1) / 2 = (1 - x) * 2⁻¹ by ring,
          Real.mul_rpow hp2.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, show -(2 * b - 1) = 1 - 2 * b by ring]
      have hpow1 : (1 + x) * ((1 + x) ^ (a - 1)) ^ 2 = (1 + x) ^ (2 * a - 1) := by
        rw [← Real.rpow_natCast ((1 + x) ^ (a - 1)) 2, ← Real.rpow_mul hp1.le]
        rw [mul_comm (1 + x) _, ← Real.rpow_add_one hp1.ne']; congr 1; ring
      have hpow2 : (1 - x) * ((1 - x) ^ (b - 1)) ^ 2 = (1 - x) ^ (2 * b - 1) := by
        rw [← Real.rpow_natCast ((1 - x) ^ (b - 1)) 2, ← Real.rpow_mul hp2.le]
        rw [mul_comm (1 - x) _, ← Real.rpow_add_one hp2.ne']; congr 1; ring
      have hpowK : (2 : ℝ) ^ (2 * a + 2 * b - 2) *
          ((2 : ℝ) ^ (1 - 2 * a) * (2 : ℝ) ^ (1 - 2 * b)) = 1 := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          show 2 * a + 2 * b - 2 + (1 - 2 * a + (1 - 2 * b)) = (0 : ℝ) by ring,
          Real.rpow_zero]
      dsimp only [K]
      rw [h12, hu1, hu2]
      calc (1 + x) * (1 - x) * ((beta a b)⁻¹ * 2 ^ (1 - a - b) *
            (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1)) ^ 2
          = ((beta a b)⁻¹ * 2 ^ (1 - a - b)) ^ 2 *
              ((1 + x) * ((1 + x) ^ (a - 1)) ^ 2) *
              ((1 - x) * ((1 - x) ^ (b - 1)) ^ 2) := by ring
        _ = ((beta a b)⁻¹ * 2 ^ (1 - a - b)) ^ 2 * (1 + x) ^ (2 * a - 1) *
              (1 - x) ^ (2 * b - 1) := by rw [hpow1, hpow2]
        _ = ((beta a b)⁻¹ * 2 ^ (1 - a - b)) ^ 2 * ((2 : ℝ) ^ (2 * a + 2 * b - 2) *
              ((2 : ℝ) ^ (1 - 2 * a) * (2 : ℝ) ^ (1 - 2 * b))) *
              (1 + x) ^ (2 * a - 1) * (1 - x) ^ (2 * b - 1) := by rw [hpowK, mul_one]
        _ = ((beta a b)⁻¹ * 2 ^ (1 - a - b)) ^ 2 * 2 ^ (2 * a + 2 * b - 2) *
              ((1 + x) ^ (2 * a - 1) * 2 ^ (1 - 2 * a) *
                ((1 - x) ^ (2 * b - 1) * 2 ^ (1 - 2 * b))) := by ring
    exact IntegrableOn.congr_fun (hIoo.const_mul K) hcongr.symm measurableSet_Ioo
  pde _ _ x hx := by
    set a := (1 + m) / lam
    set b := (1 - m) / lam
    set C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    let f := opinionBetaDensity lam m
    let fx := fun y : ℝ ↦ C * ((a - 1) * (1 + y) ^ (a - 2) * (1 - y) ^ (b - 1) -
      (b - 1) * (1 + y) ^ (a - 1) * (1 - y) ^ (b - 2))
    let fxx := fun y : ℝ ↦ C * ((a - 1) * ((a - 2) * (1 + y) ^ (a - 3) * (1 - y) ^ (b - 1) -
        (b - 1) * (1 + y) ^ (a - 2) * (1 - y) ^ (b - 2)) -
      (b - 1) * ((a - 1) * (1 + y) ^ (a - 2) * (1 - y) ^ (b - 2) -
        (b - 2) * (1 + y) ^ (a - 1) * (1 - y) ^ (b - 3)))
    let J := fun y : ℝ ↦ (lam / 2) * (-2 * y * f y + (1 - y ^ 2) * fx y) + (y - m) * f y
    have hJ0 : J =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (opinionBetaDensity_stationary hlam hm hy).2.2
    have hd0 : HasDerivAt J 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hJ0
    have hf' := (opinionBetaDensity_stationary hlam hm hx).2.1
    have hfx' : HasDerivAt fx (fxx x) x := by
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hp2 : 0 < 1 - x := by linarith [hx.2]
      have hd_1 (k : ℝ) : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ k) (k * (1 + x) ^ (k - 1)) x := by
        have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).congr_deriv (zero_add 1)
        simpa using hadd.rpow_const (p := k) (Or.inl hp1.ne')
      have hd_2 (k : ℝ) : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ k) (-k * (1 - x) ^ (k - 1)) x := by
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
        refine (hsub.rpow_const (p := k) (Or.inl hp2.ne')).congr_deriv ?_; ring
      have hA := ((hd_1 (a - 2)).fun_mul (hd_2 (b - 1))).const_mul (a - 1)
      have hB := ((hd_1 (a - 1)).fun_mul (hd_2 (b - 2))).const_mul (b - 1)
      refine (((hA.fun_sub hB).const_mul C).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only [fx]; ring)).congr_deriv ?_
      dsimp only [fxx]
      rw [show a - 2 - 1 = a - 3 by ring, show b - 1 - 1 = b - 2 by ring,
        show a - 1 - 1 = a - 2 by ring, show b - 2 - 1 = b - 3 by ring]
      ring
    have hdJ : HasDerivAt J
        ((lam / 2) * (-2 * f x - 4 * x * fx x + (1 - x ^ 2) * fxx x) +
          (f x + (x - m) * fx x)) x := by
      have h1 := ((hasDerivAt_id' x).const_mul (-2)).fun_mul hf'
      have h2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).fun_mul hfx'
      have h3 := ((hasDerivAt_id' x).sub_const m).fun_mul hf'
      refine (((h1.fun_add h2).const_mul (lam / 2)).fun_add h3).congr_deriv ?_
      norm_num; ring
    exact hd0.unique hdJ
  loc_dom_ft _ _ := ⟨1, one_pos, fun _ ↦ 0, integrableOn_zero,
    fun _ _ ↦ (((measurable_betaPDFReal _ _).comp
      ((measurable_id.add measurable_const).div_const 2)).div_const
        2).aestronglyMeasurable.restrict,
    fun _ _ ↦ aestronglyMeasurable_zero, ae_of_all _ fun _ _ _ ↦ by simp,
    ae_restrict_of_forall_mem measurableSet_Ioo fun x _ s _ ↦ hasDerivAt_const s _⟩
  loc_dom_flux _ _ := ⟨1, one_pos, fun _ ↦ 0, integrableOn_zero,
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx _ _ ↦ by
      rw [Real.norm_eq_abs, (opinionBetaDensity_stationary hlam hm hx).2.2, abs_zero]⟩
  tendsto_flux_zero _ _ := by
    have hev : (fun x ↦ (lam / 2) * (-2 * x * opinionBetaDensity lam m x + (1 - x ^ 2) *
          ((beta ((1 + m) / lam) ((1 - m) / lam))⁻¹ *
            2 ^ (1 - (1 + m) / lam - (1 - m) / lam) *
            (((1 + m) / lam - 1) * (1 + x) ^ ((1 + m) / lam - 2) *
              (1 - x) ^ ((1 - m) / lam - 1) -
            ((1 - m) / lam - 1) * (1 + x) ^ ((1 + m) / lam - 1) *
              (1 - x) ^ ((1 - m) / lam - 2)))) +
          (x - m) * opinionBetaDensity lam m x) =ᶠ[𝓝[>] (-1)] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact (opinionBetaDensity_stationary hlam hm hx).2.2
    exact tendsto_const_nhds.congr' hev.symm
  tendsto_weight_f_zero _ _ := by
    set a := (1 + m) / lam
    set b := (1 - m) / lam
    set C := (beta a b)⁻¹ * 2 ^ (1 - a - b)
    have ha : 0 < a := div_pos (by linarith [hm.1]) hlam
    have hb : 0 < b := div_pos (by linarith [hm.2]) hlam
    have hev : ∀ F : Filter ℝ, (∀ᶠ x in F, x ∈ Ioo (-1 : ℝ) 1) →
        (fun x ↦ (1 - x ^ 2) * opinionBetaDensity lam m x) =ᶠ[F]
          fun x ↦ C * (1 + x) ^ a * (1 - x) ^ b := fun F hF ↦ by
      filter_upwards [hF] with x hx
      rw [opinionBetaDensity_eq hlam hm hx]
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hp2 : 0 < 1 - x := by linarith [hx.2]
      have h1 : (1 + x) * (1 + x) ^ (a - 1) = (1 + x) ^ a := by
        rw [mul_comm (1 + x) _, ← Real.rpow_add_one hp1.ne', show a - 1 + 1 = a by ring]
      have h2 : (1 - x) * (1 - x) ^ (b - 1) = (1 - x) ^ b := by
        rw [mul_comm (1 - x) _, ← Real.rpow_add_one hp2.ne', show b - 1 + 1 = b by ring]
      rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
      calc (1 + x) * (1 - x) * (C * (1 + x) ^ (a - 1) * (1 - x) ^ (b - 1))
          = C * ((1 + x) * (1 + x) ^ (a - 1)) * ((1 - x) * (1 - x) ^ (b - 1)) := by ring
        _ = C * (1 + x) ^ a * (1 - x) ^ b := by rw [h1, h2]
    have hca : Continuous fun x : ℝ ↦ (1 + x) ^ a :=
      (continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr ha.le)
    have hcb : Continuous fun x : ℝ ↦ (1 - x) ^ b :=
      (continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr hb.le)
    constructor
    · refine Tendsto.congr' (hev (𝓝[>] (-1)) (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))).symm ?_
      have hc1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ a) (𝓝[>] (-1)) (𝓝 0) := by
        have h : Tendsto (fun x : ℝ ↦ (1 + x) ^ a) (𝓝[>] (-1)) (𝓝 ((1 + (-1 : ℝ)) ^ a)) :=
          hca.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [Real.zero_rpow ha.ne'] using h
      have hc2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ b) (𝓝[>] (-1)) (𝓝 ((2 : ℝ) ^ b)) := by
        have h : Tendsto (fun x : ℝ ↦ (1 - x) ^ b) (𝓝[>] (-1)) (𝓝 ((1 - (-1 : ℝ)) ^ b)) :=
          hcb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using h
      simpa using (tendsto_const_nhds.mul hc1).mul hc2
    · refine Tendsto.congr' (hev (𝓝[<] 1) (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))).symm ?_
      have hc1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ a) (𝓝[<] 1) (𝓝 ((2 : ℝ) ^ a)) := by
        have h : Tendsto (fun x : ℝ ↦ (1 + x) ^ a) (𝓝[<] 1) (𝓝 ((1 + (1 : ℝ)) ^ a)) :=
          hca.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
      have hc2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ b) (𝓝[<] 1) (𝓝 0) := by
        have h : Tendsto (fun x : ℝ ↦ (1 - x) ^ b) (𝓝[<] 1) (𝓝 ((1 - (1 : ℝ)) ^ b)) :=
          hcb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [Real.zero_rpow hb.ne'] using h
      simpa using (tendsto_const_nhds.mul hc1).mul hc2

/-- Explicit non-stationary solution `f(t, x) = 1/2 + (1/4) e^{-t} x` to the opinion-formation
Fokker–Planck equation `OpinionFP1D 1 0` on `(-1, 1)`. -/
def opinionLinearDecaySol : OpinionFP1D 1 0 where
  f t x := 1 / 2 + 1 / 4 * Real.exp (-t) * x
  ft t x := -(1 / 4) * Real.exp (-t) * x
  fx t _ := 1 / 4 * Real.exp (-t)
  fxx _ _ := 0
  tNeg := 1 / 2
  htNeg := by norm_num
  hlam := one_pos
  hm := by norm_num
  nonneg t ht x hx := by
    have hexp : Real.exp (-t) < 2 := by
      have h1 : -t < 1 / 2 := by linarith
      have hhalf := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      rw [Real.exp_neg] at hhalf
      have hexp_half : Real.exp (1 / 2) < 2 := by
        have hmul : (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2) <
            (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
          mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
        linarith
      exact (Real.exp_lt_exp.mpr h1).trans hexp_half
    have hbd : |1 / 4 * Real.exp (-t) * x| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
        abs_of_pos (Real.exp_pos _)]
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
      nlinarith [Real.exp_pos (-t)]
    linarith [neg_abs_le (1 / 4 * Real.exp (-t) * x)]
  integrable t _ :=
    ((continuous_const.add ((continuous_const.mul continuous_const).mul
      continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  mass_one t _ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ 1 / 2 * y + 1 / 8 * Real.exp (-t) * y ^ 2)
          (1 / 2 + 1 / 4 * Real.exp (-t) * x) x := fun x _ ↦ by
      have h := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).fun_add
        ((hasDerivAt_pow 2 x).const_mul (1 / 8 * Real.exp (-t)))
      refine h.congr_deriv ?_; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop :
          Continuous fun x : ℝ ↦ 1 / 2 + 1 / 4 * Real.exp (-t) * x).intervalIntegrable (-1) 1)]
    ring
  hasDerivAt_t t _ x _ := by
    have hd := (hasDerivAt_const t (1 / 2 : ℝ)).fun_add
      ((((hasDerivAt_id' t).fun_neg).exp.const_mul (1 / 4 : ℝ)).mul_const x)
    refine hd.congr_deriv ?_; ring
  hasDerivAt_x t _ x _ := by
    have hd := (hasDerivAt_const x (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_id' x).const_mul (1 / 4 * Real.exp (-t)))
    refine hd.congr_deriv ?_; ring
  hasDerivAt_xx _ _ x _ := hasDerivAt_const x _
  continuous_fx _ _ := continuousOn_const
  continuous_fxx _ _ := continuousOn_const
  integrable_ft t _ :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  integrable_weight_fx t _ :=
    (((continuous_const.sub (continuous_id.pow 2)).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  integrable_weight_f_sq t _ :=
    (((continuous_const.sub (continuous_id.pow 2)).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow
        2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  pde _ _ x _ := by ring
  loc_dom_ft t₀ _ := ⟨1, one_pos, fun _ ↦ Real.exp (-(t₀ - 1)),
    integrableOn_const (hs := measure_Ioo_lt_top.ne),
    fun t _ ↦ by fun_prop, fun t _ ↦ by fun_prop,
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 4), abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-t) ≤ Real.exp (-(t₀ - 1)) := Real.exp_le_exp.mpr (by linarith)
      have hx1 : |x| ≤ 1 := (abs_lt.mpr ⟨hx.1, hx.2⟩).le
      nlinarith [Real.exp_pos (-t)],
    ae_restrict_of_forall_mem measurableSet_Ioo fun x _ t _ ↦ by
      have hd := (hasDerivAt_const t (1 / 2 : ℝ)).fun_add
        ((((hasDerivAt_id' t).fun_neg).exp.const_mul (1 / 4 : ℝ)).mul_const x)
      exact hd.congr_deriv (by ring)⟩
  loc_dom_flux t₀ _ := ⟨1, one_pos, fun _ ↦ Real.exp (-(t₀ - 1)),
    integrableOn_const (hs := measure_Ioo_lt_top.ne),
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have hflux : (1 / 2 : ℝ) * (-2 * x * (1 / 2 + 1 / 4 * Real.exp (-t) * x) +
          (1 - x ^ 2) * (1 / 4 * Real.exp (-t))) +
          (x - 0) * (1 / 2 + 1 / 4 * Real.exp (-t) * x) =
        1 / 8 * (1 - x ^ 2) * Real.exp (-t) := by ring
      rw [hflux, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (by nlinarith [hx.1, hx.2])) (Real.exp_pos _).le)]
      have hw : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have h1 : Real.exp (-t) ≤ Real.exp (-(t₀ - 1)) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos (-t)]⟩
  tendsto_flux_zero t _ := by
    have hrw : (fun x : ℝ ↦ (1 / 2 : ℝ) * (-2 * x * (1 / 2 + 1 / 4 * Real.exp (-t) * x) +
          (1 - x ^ 2) * (1 / 4 * Real.exp (-t))) +
          (x - 0) * (1 / 2 + 1 / 4 * Real.exp (-t) * x)) =
        fun x ↦ 1 / 8 * (1 - x ^ 2) * Real.exp (-t) := by ext x; ring
    rw [hrw]
    have hlim : Tendsto (fun x : ℝ ↦ 1 / 8 * (1 - x ^ 2) * Real.exp (-t)) (𝓝[>] (-1))
        (𝓝 (1 / 8 * (1 - (-1 : ℝ) ^ 2) * Real.exp (-t))) :=
      (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using hlim
  tendsto_weight_f_zero t _ := by
    have hc : Continuous (fun x : ℝ ↦ (1 - x ^ 2) * (1 / 2 + 1 / 4 * Real.exp (-t) * x)) := by
      fun_prop
    constructor
    · have h : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) * (1 / 2 + 1 / 4 * Real.exp (-t) * x))
          (𝓝[>] (-1)) (𝓝 ((1 - (-1 : ℝ) ^ 2) * (1 / 2 + 1 / 4 * Real.exp (-t) * (-1)))) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    · have h : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) * (1 / 2 + 1 / 4 * Real.exp (-t) * x))
          (𝓝[<] 1) (𝓝 ((1 - (1 : ℝ) ^ 2) * (1 / 2 + 1 / 4 * Real.exp (-t) * 1))) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h

private lemma opinionLinearDecay_f0 (x : ℝ) :
    opinionLinearDecaySol.f 0 x = 1 / 2 + x / 4 := by
  dsimp only [opinionLinearDecaySol]
  rw [neg_zero, Real.exp_zero, mul_one]; ring

private lemma opinionUniform_f0 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (opinionEquilibriumOpinionFP1D one_pos (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).f 0 x =
      1 / 2 := by
  dsimp only [opinionEquilibriumOpinionFP1D]
  rw [opinionBetaDensity_eq one_pos (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hx]
  have hb11 : beta 1 1 = 1 := by simp [ProbabilityTheory.beta_one_right]
  norm_num [hb11]

private lemma opinionLinearDecay_cramer0 :
    let sol₁ := opinionLinearDecaySol
    let sol₂ := opinionEquilibriumOpinionFP1D one_pos (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2 = 1 / 60 := by
  intro sol₁ sol₂
  have hcdf_diff : ∀ x ∈ Ioo (-1 : ℝ) 1,
      sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x = (x ^ 2 - 1) / 8 := fun x hx ↦ by
    have hsub : Ioc (-1 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx.2⟩
    have hi1 : IntegrableOn (sol₁.f 0) (Ioc (-1) x) :=
      (sol₁.integrable 0 (by linarith [sol₁.htNeg])).mono_set hsub
    have hi2 : IntegrableOn (sol₂.f 0) (Ioc (-1) x) :=
      (sol₂.integrable 0 (by linarith [sol₂.htNeg])).mono_set hsub
    rw [OpinionFP1D.cdfIoo_def, OpinionFP1D.cdfIoo_def, ← integral_sub hi1 hi2]
    have hcongr : EqOn (fun y ↦ sol₁.f 0 y - sol₂.f 0 y) (fun y ↦ y / 4) (Ioc (-1) x) :=
      fun y hy ↦ by
        dsimp only
        rw [opinionLinearDecay_f0 y, opinionUniform_f0 ⟨hy.1, hy.2.trans_lt hx.2⟩]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hx.1.le]
    have hftc : ∀ y ∈ Set.uIcc (-1 : ℝ) x, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 8) (y / 4) y :=
      fun y _ ↦ ((hasDerivAt_pow 2 y).div_const 8).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      ((by fun_prop : Continuous fun y : ℝ ↦ y / 4).intervalIntegrable (-1) x)]
    ring
  have hcongr : EqOn (fun x ↦ (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2)
      (fun x ↦ (x ^ 4 - 2 * x ^ 2 + 1) / 64) (Ioo (-1) 1) := fun x hx ↦ by
    dsimp only; rw [hcdf_diff x hx]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hftc : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (y ^ 5 / 5 - 2 * y ^ 3 / 3 + y) / 64)
        ((x ^ 4 - 2 * x ^ 2 + 1) / 64) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 5 x).div_const 5).fun_sub
      (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)
    have h2 := h1.fun_add (hasDerivAt_id x : HasDerivAt (fun y : ℝ ↦ y) 1 x)
    exact (h2.div_const 64).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ 4 - 2 * x ^ 2 + 1) / 64).intervalIntegrable
      (-1) 1)]
  norm_num

/-- Counterexample on genuine `OpinionFP1D 1 0` solutions refuting the printed `-λ / 2`
diffusion dissipation coefficient: between `opinionLinearDecaySol` and the uniform stationary
equilibrium `opinionBetaDensity 1 0 = 1/2`, the exact time derivative at `t = 0` is `-1 / 30`,
whereas substituting `-λ / 2 = -1 / 2` yields `-1 / 40 ≠ -1 / 30`. -/
theorem opinionDecay_coeff_erratum :
    let sol₁ := opinionLinearDecaySol
    let sol₂ := opinionEquilibriumOpinionFP1D one_pos (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    HasDerivAt (fun s ↦ ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo s x - sol₂.cdfIoo s x) ^ 2)
      (-(1 : ℝ) / 30) 0 ∧
      -(1 : ℝ) / 2 * (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f 0 x - sol₂.f 0 x) ^ 2) -
        ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2 = -(1 : ℝ) / 40 ∧
      (-(1 : ℝ) / 40 ≠ -(1 : ℝ) / 30) := by
  intro sol₁ sol₂
  have hd := OpinionFP1D.hasDerivAt_cramerDist sol₁ sol₂ le_rfl
  have hI1 : ∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f 0 x - sol₂.f 0 x) ^ 2 = 1 / 60 := by
    have hcongr : EqOn (fun x ↦ (1 - x ^ 2) * (sol₁.f 0 x - sol₂.f 0 x) ^ 2)
        (fun x ↦ (x ^ 2 - x ^ 4) / 16) (Ioo (-1) 1) := fun x hx ↦ by
      dsimp only; rw [opinionLinearDecay_f0 x, opinionUniform_f0 hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hftc : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ (y ^ 3 / 3 - y ^ 5 / 5) / 16) ((x ^ 2 - x ^ 4) / 16) x := by
      intro x _
      have h := ((hasDerivAt_pow 3 x).div_const 3).fun_sub ((hasDerivAt_pow 5 x).div_const 5)
      exact (h.div_const 16).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - x ^ 4) / 16).intervalIntegrable (-1) 1)]
    norm_num
  have hI2 : ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2 = 1 / 60 :=
    opinionLinearDecay_cramer0
  rw [hI1, hI2] at hd
  refine ⟨hd.congr_deriv (by norm_num), ?_, by norm_num⟩
  rw [hI1, hI2]; norm_num

/-- Non-degenerate application of `OpinionFP1D.cramerDist_exp_decay` between
`opinionLinearDecaySol` and the uniform equilibrium `opinionEquilibriumOpinionFP1D 1 0`. -/
theorem opinionLinearDecay_exp_decay {t : ℝ} (ht : 0 ≤ t) :
    let sol₁ := opinionLinearDecaySol
    let sol₂ := opinionEquilibriumOpinionFP1D one_pos (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    0 < ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2 ∧
      ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 ≤
        (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2) * Real.exp (-t) := by
  intro sol₁ sol₂
  refine ⟨?_, OpinionFP1D.cramerDist_exp_decay sol₁ sol₂ ht⟩
  rw [opinionLinearDecay_cramer0]; norm_num


end

end Papers.arxiv_2510_09123
