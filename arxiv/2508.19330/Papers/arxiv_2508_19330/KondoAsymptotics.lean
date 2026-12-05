module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Kondo Low-Temperature Asymptotics and Multi-Tower Entropy Decomposition

This module formalizes the low-temperature Fermi-liquid asymptotics in the Kondo phase and the
exact multi-tower mixing-plus-activation entropy decompositions and overshoot theorems across the
Yu–Shiba–Rusinov (YSR) and unscreened phases.

## Main results

- **Kondo low-temperature expansion and Fermi-liquid specific heat**:
  `kondoTemp_pos`, `kondoAsympIntegral_eq`, `abs_kondoAsympIntegral_sub_le`,
  `isBigO_kondoAsympIntegral`, `isBigO_kondoCorrectionFreeEnergy`,
  `differentiableAt_kondoCorrectionFreeEnergy`, `abs_impuritySpecificHeat_kondo_sub_le`,
  `isBigO_impuritySpecificHeat_kondo`, `isBigO_impuritySpecificHeat_kondo_scaled`.
- **General multi-tower entropy derivative and mixing + activation decompositions**:
  `impurityEntropy_multiTowerFreeEnergy`, `impurityEntropy_multiTowerFreeEnergy_shiftedLinear`,
  `impurityEntropy_multiTowerFreeEnergy_shift_const`, `ysrI_impurityEntropy_eq`,
  `ysrII_impurityEntropy_eq`, `fixedNYsrI_impurityEntropy_eq`, `fixedNYsrII_impurityEntropy_eq`,
  `unscreened_impurityEntropy_eq`.
- **Entropy overshoot theorems and mixing / activation bump limits**:
  `ysrII_multiTower_entropy_overshoot`, `ysrI_multiTower_entropy_overshoot`,
  `tendsto_activation_bump_nhdsGT_zero`, `tendsto_activation_bump_atTop`,
  `ysrI_activation_tendsto_nhdsGT_zero`, `ysrI_activation_tendsto_atTop`,
  `fixedNYsrII_activation_tendsto_nhdsGT_zero`, `fixedNYsrII_activation_tendsto_atTop`,
  `strictMonoOn_mixing_term`, `tendsto_mixing_term_nhdsGT_zero`, `tendsto_mixing_term_atTop`,
  `fixedNYsrII_mixing_tendsto_nhdsGT_zero`, `fixedNYsrII_mixing_tendsto_atTop`.

## Source correspondence

- `main.tex`: Eqs. (11), (S.43)--(S.49), YSR II mixing/activation
  decomposition (`main.tex:941--956`), unscreened mixing formula (`main.tex:987--995`),
  fixed odd-$N$ YSR II entropy (`main.tex:1107--1125`), and analytical overshoots above $\ln 2$
  (`main.tex:229--241`).
-/

public section

noncomputable section

open Real MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### 1. Kondo Temperature, Exact Integral Reduction, and Exponential Moments -/

/-- The Kondo temperature scale is strictly positive whenever the mass gap is positive. -/
theorem kondoTemp_pos {m : ℝ} (hm : 0 < m) (d : ℝ) : 0 < kondoTemp m d := by
  rw [kondoTemp_def]
  positivity

/-- The function $u \mapsto u^n e^{-u}$ is integrable on $(0, \infty)$ for all
$n \in \mathbb{N}$. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]

/-- Standard exponential moments on $(0, \infty)$: $\int_0^\infty u^n e^{-u}\,du = n!$. -/
theorem integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) = (Nat.factorial n : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(1 * t)) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]
  rw [heq] at h
  rw [h, div_one, one_rpow, one_mul, Real.Gamma_nat_eq_factorial]

/-- Zeroth exponential moment $\int_0^\infty e^{-u}\,du = 1$. -/
theorem integral_Ioi_exp_neg : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 :=
  integral_exp_neg_Ioi_zero

/-- Second exponential moment $\int_0^\infty u^2 e^{-u}\,du = 2$. -/
theorem integral_Ioi_sq_mul_exp_neg :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-u) = 2 := by
  rw [integral_pow_mul_exp_neg_Ioi 2]
  norm_num

/-- Fourth exponential moment $\int_0^\infty u^4 e^{-u}\,du = 24$. -/
theorem integral_Ioi_pow_four_mul_exp_neg :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 4 * Real.exp (-u) = 24 := by
  rw [integral_pow_mul_exp_neg_Ioi 4]
  norm_num

private lemma abs_setIntegral_Ioi_le_of_le {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (hfg : ∀ u ∈ Set.Ioi (0 : ℝ), |f u| ≤ g u) :
    |∫ u in Set.Ioi (0 : ℝ), f u| ≤ ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on hf.norm hg measurableSet_Ioi fun u hu ↦ ?_
  simpa [Real.norm_eq_abs] using hfg u hu

private lemma integrable_exp_neg_abs_local : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma two_cosh_ge_exp_abs (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]

private lemma integrable_exp_neg_exp_div_two_cosh {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-Real.exp x / t) / (2 * Real.cosh x)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-Real.exp x / t) / (2 * Real.cosh x)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity [Real.cosh_pos x]
  refine integrable_exp_neg_abs_local.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hcosh_pos : 0 < 2 * Real.cosh x := by positivity [Real.cosh_pos x]
  have hexp_le : Real.exp (-Real.exp x / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.exp_pos x).le) ht.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hcosh_pos.le)]
  calc
    Real.exp (-Real.exp x / t) / (2 * Real.cosh x)
        ≤ 1 / (2 * Real.cosh x) := div_le_div_of_nonneg_right hexp_le hcosh_pos.le
    _ ≤ 1 / Real.exp |x| :=
        one_div_le_one_div_of_le (Real.exp_pos _) (two_cosh_ge_exp_abs x)
    _ = Real.exp (-|x|) := by rw [Real.exp_neg, one_div]

private lemma integrable_exp_neg_exp_neg_div_two_cosh {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-Real.exp (-x) / t) / (2 * Real.cosh x)) := by
  have h := (integrable_exp_neg_exp_div_two_cosh ht).comp_neg
  refine h.congr (.of_forall fun x ↦ ?_)
  simp [Real.cosh_neg]

/-- Integrability of $u \mapsto e^{-u} / (1 + t^2 u^2)$ on $(0, \infty)$. -/
theorem integrableOn_exp_neg_div_one_add_sq (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / (1 + t ^ 2 * u ^ 2)) (Set.Ioi 0) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u) / (1 + t ^ 2 * u ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun u ↦ by positivity
  refine (integrableOn_exp_neg_Ioi 0).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  have hden : 1 ≤ 1 + t ^ 2 * u ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg u]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
  exact div_le_self (Real.exp_pos _).le hden

/-- Exact reduction of the Kondo low-temperature integral for $t > 0$:
$I(t) = 2 t \int_0^\infty \frac{e^{-u}}{1 + t^2 u^2}\,du$. -/
theorem kondoAsympIntegral_eq {t : ℝ} (ht : 0 < t) :
    kondoAsympIntegral t =
      2 * t * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 + t ^ 2 * u ^ 2) := by
  rw [kondoAsympIntegral_def]
  have hf1 := integrable_exp_neg_exp_div_two_cosh ht
  have hf2 := integrable_exp_neg_exp_neg_div_two_cosh ht
  have hsplit : (fun x : ℝ ↦
      (Real.exp (-Real.exp x / t) + Real.exp (-Real.exp (-x) / t)) / (2 * Real.cosh x)) =
      fun x : ℝ ↦ Real.exp (-Real.exp x / t) / (2 * Real.cosh x) +
        Real.exp (-Real.exp (-x) / t) / (2 * Real.cosh x) := by
    ext x; ring
  have hneg : ∫ x : ℝ, Real.exp (-Real.exp (-x) / t) / (2 * Real.cosh x) =
      ∫ x : ℝ, Real.exp (-Real.exp x / t) / (2 * Real.cosh x) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ Real.exp (-Real.exp x / t) / (2 * Real.cosh x)) (-1)
    simpa [Real.cosh_neg] using hcomp
  rw [hsplit, integral_add hf1 hf2, hneg, ← two_mul]
  have h2 : 2 * ∫ x : ℝ, Real.exp (-Real.exp x / t) / (2 * Real.cosh x) =
      ∫ x : ℝ, Real.exp x • (2 * Real.exp (-(t⁻¹ * Real.exp x)) / (1 + Real.exp x ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hepos : 0 < Real.exp x := Real.exp_pos x
    have hch : Real.cosh x = ((Real.exp x) ^ 2 + 1) / (2 * Real.exp x) := by
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [hepos.ne']
    rw [smul_eq_mul, hch, neg_div, div_eq_inv_mul, mul_comm t⁻¹ (Real.exp x)]
    have hden1 : (Real.exp x) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp x) ^ 2 ≠ 0 := by positivity
    field_simp [hepos.ne', hden1, hden2]
    ring
  rw [h2, integral_comp_exp (fun v : ℝ ↦ 2 * Real.exp (-(t⁻¹ * v)) / (1 + v ^ 2))]
  have hmul := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ 2 * Real.exp (-(t⁻¹ * v)) / (1 + v ^ 2)) 0 ht
  rw [mul_zero, smul_eq_mul] at hmul
  have hscale : ∫ v in Set.Ioi (0 : ℝ), 2 * Real.exp (-(t⁻¹ * v)) / (1 + v ^ 2) =
      t * ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(t⁻¹ * (t * u))) / (1 + (t * u) ^ 2) := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hscale]
  have hsimpl : ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(t⁻¹ * (t * u))) / (1 + (t * u) ^ 2) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 + t ^ 2 * u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, mul_pow]
    ring
  rw [hsimpl]
  ring

/-! ### 2. Remainder Bounds and Asymptotics of $I(t)$ and $\delta F_{\mathrm{imp}}(T)$ -/

/-- Exact rational remainder bounds for $0 \le y$:
$0 \le \frac{1}{1 + y} - (1 - y) \le y^2$. -/
theorem one_div_one_add_sub_one_sub_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ 1 / (1 + y) - (1 - y) ∧ 1 / (1 + y) - (1 - y) ≤ y ^ 2 := by
  have hden : 0 < 1 + y := by linarith
  have heq : 1 / (1 + y) - (1 - y) = y ^ 2 / (1 + y) := by
    field_simp [hden.ne']; ring
  rw [heq]
  exact ⟨div_nonneg (sq_nonneg y) hden.le, div_le_self (sq_nonneg y) (by linarith)⟩

private def kondoJ (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 + t ^ 2 * u ^ 2)

private lemma abs_kondoJ_sub_one_sub_le (t : ℝ) :
    |kondoJ t - (1 - 2 * t ^ 2)| ≤ 24 * t ^ 4 := by
  have hint0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hint2 : IntegrableOn (fun u : ℝ ↦ t ^ 2 * (u ^ 2 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2).const_mul _
  have hint02 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) - t ^ 2 * (u ^ 2 * Real.exp (-u)))
      (Set.Ioi 0) := hint0.sub hint2
  have hint4 : IntegrableOn (fun u : ℝ ↦ t ^ 4 * (u ^ 4 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 4).const_mul _
  have hintJ := integrableOn_exp_neg_div_one_add_sq t
  have hpoly : ∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (-u) - t ^ 2 * (u ^ 2 * Real.exp (-u))) = 1 - 2 * t ^ 2 := by
    rw [integral_sub hint0 hint2, integral_const_mul, integral_Ioi_exp_neg,
      integral_Ioi_sq_mul_exp_neg]
    ring
  have hdiff : ∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (-u) / (1 + t ^ 2 * u ^ 2) -
        (Real.exp (-u) - t ^ 2 * (u ^ 2 * Real.exp (-u)))) =
      kondoJ t - (1 - 2 * t ^ 2) := by
    simpa only [Pi.sub_apply, kondoJ, hpoly] using integral_sub hintJ hint02
  have hint_diff : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / (1 + t ^ 2 * u ^ 2) -
      (Real.exp (-u) - t ^ 2 * (u ^ 2 * Real.exp (-u)))) (Set.Ioi 0) :=
    hintJ.sub hint02
  rw [← hdiff]
  refine (abs_setIntegral_Ioi_le_of_le hint_diff hint4 fun u _ ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_Ioi_pow_four_mul_exp_neg]; ring)
  obtain ⟨h0, h1⟩ := one_div_one_add_sub_one_sub_bounds (mul_nonneg (sq_nonneg t) (sq_nonneg u))
  have hfac : Real.exp (-u) / (1 + t ^ 2 * u ^ 2) -
      (Real.exp (-u) - t ^ 2 * (u ^ 2 * Real.exp (-u))) =
      Real.exp (-u) * (1 / (1 + t ^ 2 * u ^ 2) - (1 - t ^ 2 * u ^ 2)) := by ring
  rw [hfac, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
  calc
    Real.exp (-u) * (1 / (1 + t ^ 2 * u ^ 2) - (1 - t ^ 2 * u ^ 2))
        ≤ Real.exp (-u) * (t ^ 2 * u ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = t ^ 4 * (u ^ 4 * Real.exp (-u)) := by ring

/-- Quantitative $\mathcal{O}(t^5)$ remainder bound for the Kondo integral for all $t > 0$:
$|I(t) - (2t - 4t^3)| \le 48 t^5$. -/
theorem abs_kondoAsympIntegral_sub_le {t : ℝ} (ht : 0 < t) :
    |kondoAsympIntegral t - (2 * t - 4 * t ^ 3)| ≤ 48 * t ^ 5 := by
  have heq : kondoAsympIntegral t - (2 * t - 4 * t ^ 3) =
      2 * t * (kondoJ t - (1 - 2 * t ^ 2)) := by
    rw [kondoAsympIntegral_eq ht]; dsimp [kondoJ]; ring
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
  calc
    2 * t * |kondoJ t - (1 - 2 * t ^ 2)| ≤ 2 * t * (24 * t ^ 4) :=
      mul_le_mul_of_nonneg_left (abs_kondoJ_sub_one_sub_le t) (by positivity)
    _ = 48 * t ^ 5 := by ring

/-- Small-$t$ asymptotic expansion $I(t) = 2t - 4t^3 + \mathcal{O}(t^5)$ as $t \to 0^+$. -/
theorem isBigO_kondoAsympIntegral :
    (fun t : ℝ ↦ kondoAsympIntegral t - (2 * t - 4 * t ^ 3)) =O[𝓝[>] 0] (fun t ↦ t ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨48, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht 5)]
  exact abs_kondoAsympIntegral_sub_le ht

/-- Quantitative $\mathcal{O}(T^6)$ remainder bound for $\delta F_{\mathrm{imp}}(T)$ at $T > 0$.
-/
theorem abs_kondoCorrectionFreeEnergy_sub_le {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) :
    |kondoCorrectionFreeEnergy m d T -
        (-T ^ 2 / (Real.pi * kondoTemp m d) + 2 * T ^ 4 / (Real.pi * kondoTemp m d ^ 3))| ≤
      (24 / (Real.pi * kondoTemp m d ^ 5)) * T ^ 6 := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  have ht : 0 < T / kondoTemp m d := div_pos hT hTK
  have heq : kondoCorrectionFreeEnergy m d T -
      (-T ^ 2 / (Real.pi * kondoTemp m d) + 2 * T ^ 4 / (Real.pi * kondoTemp m d ^ 3)) =
      -(T / (2 * Real.pi)) *
        (kondoAsympIntegral (T / kondoTemp m d) -
          (2 * (T / kondoTemp m d) - 4 * (T / kondoTemp m d) ^ 3)) := by
    rw [kondoCorrectionFreeEnergy_def]
    field_simp [hTK.ne', Real.pi_ne_zero]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < T / (2 * Real.pi))]
  calc
    T / (2 * Real.pi) *
        |kondoAsympIntegral (T / kondoTemp m d) -
          (2 * (T / kondoTemp m d) - 4 * (T / kondoTemp m d) ^ 3)|
        ≤ T / (2 * Real.pi) * (48 * (T / kondoTemp m d) ^ 5) :=
          mul_le_mul_of_nonneg_left (abs_kondoAsympIntegral_sub_le ht) (by positivity)
    _ = 24 / (Real.pi * kondoTemp m d ^ 5) * T ^ 6 := by
          field_simp [Real.pi_ne_zero, hTK.ne']; norm_num

/-- Low-temperature free-energy asymptotic expansion
$\delta F_{\mathrm{imp}}(T) = -\frac{T^2}{\pi T_K} + \frac{2 T^4}{\pi T_K^3} + \mathcal{O}(T^6)$
as $T \to 0^+$. -/
theorem isBigO_kondoCorrectionFreeEnergy {m : ℝ} (hm : 0 < m) (d : ℝ) :
    (fun T : ℝ ↦ kondoCorrectionFreeEnergy m d T -
        (-T ^ 2 / (Real.pi * kondoTemp m d) + 2 * T ^ 4 / (Real.pi * kondoTemp m d ^ 3))) =O[
      𝓝[>] 0] (fun T ↦ T ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨24 / (Real.pi * kondoTemp m d ^ 5), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hT 6)]
  exact abs_kondoCorrectionFreeEnergy_sub_le hm d hT

/-! ### 3. Parametric Differentiation and Linear Kondo Specific Heat -/

private def kondoF (t u : ℝ) : ℝ :=
  Real.exp (-u) / (1 + t ^ 2 * u ^ 2)

private def kondoF1 (t u : ℝ) : ℝ :=
  -2 * t * u ^ 2 * Real.exp (-u) / (1 + t ^ 2 * u ^ 2) ^ 2

private def kondoF2 (t u : ℝ) : ℝ :=
  -2 * u ^ 2 * Real.exp (-u) * (1 - 3 * t ^ 2 * u ^ 2) / (1 + t ^ 2 * u ^ 2) ^ 3

private def kondoJ1 (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kondoF1 t u

private def kondoJ2 (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kondoF2 t u

private lemma one_add_sq_mul_pos (t u : ℝ) : 0 < 1 + t ^ 2 * u ^ 2 := by
  nlinarith [sq_nonneg t, sq_nonneg u]

private lemma one_le_one_add_sq_mul (t u : ℝ) : 1 ≤ 1 + t ^ 2 * u ^ 2 := by
  nlinarith [sq_nonneg t, sq_nonneg u]

private lemma continuous_kondoF (t : ℝ) : Continuous (kondoF t) :=
  Continuous.div (by fun_prop) (by fun_prop) fun u ↦ (one_add_sq_mul_pos t u).ne'

private lemma continuous_kondoF1 (t : ℝ) : Continuous (kondoF1 t) :=
  Continuous.div (by fun_prop) (by fun_prop) fun u ↦
    (pow_pos (one_add_sq_mul_pos t u) 2).ne'

private lemma continuous_kondoF2 (t : ℝ) : Continuous (kondoF2 t) :=
  Continuous.div (by fun_prop) (by fun_prop) fun u ↦
    (pow_pos (one_add_sq_mul_pos t u) 3).ne'

private lemma hasDerivAt_kondoF (t u : ℝ) :
    HasDerivAt (fun x ↦ kondoF x u) (kondoF1 t u) t := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 * u ^ 2) (2 * t * u ^ 2) t := by
    convert ((hasDerivAt_pow 2 t).mul_const (u ^ 2)).const_add (1 : ℝ) using 1
    ring
  have hq := (hasDerivAt_const t (Real.exp (-u))).div hden (one_add_sq_mul_pos t u).ne'
  refine hq.congr_deriv ?_
  dsimp [kondoF1]
  have hp : 1 + t ^ 2 * u ^ 2 ≠ 0 := (one_add_sq_mul_pos t u).ne'
  field_simp [hp]
  ring

private lemma hasDerivAt_kondoF1 (t u : ℝ) :
    HasDerivAt (fun x ↦ kondoF1 x u) (kondoF2 t u) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x * u ^ 2 * Real.exp (-u))
      (-2 * u ^ 2 * Real.exp (-u)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (-2 * u ^ 2 * Real.exp (-u))).congr_deriv (mul_one _)
    refine h1.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    dsimp only [id_eq]; ring
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 * u ^ 2) (2 * t * u ^ 2) t := by
    convert ((hasDerivAt_pow 2 t).mul_const (u ^ 2)).const_add (1 : ℝ) using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2 * u ^ 2) ^ 2)
      (2 * (1 + t ^ 2 * u ^ 2) ^ 1 * (2 * t * u ^ 2)) t := hbase.pow 2
  have hq := hnum.fun_div hden (pow_pos (one_add_sq_mul_pos t u) 2).ne'
  refine hq.congr_deriv ?_
  dsimp [kondoF2]
  have hp : 1 + t ^ 2 * u ^ 2 ≠ 0 := (one_add_sq_mul_pos t u).ne'
  field_simp [hp]
  ring

private lemma hasDerivAt_kondoJ (t₀ : ℝ) : HasDerivAt kondoJ (kondoJ1 t₀) t₀ := by
  let R : ℝ := |t₀| + 1
  let bound : ℝ → ℝ := fun u ↦ 2 * R * (u ^ 2 * Real.exp (-u))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2).const_mul (2 * R)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ (continuous_kondoF t).aestronglyMeasurable)
    (integrableOn_exp_neg_div_one_add_sq t₀)
    (continuous_kondoF1 t₀).aestronglyMeasurable
    (.of_forall fun u t ht ↦ ?_) hbound_int
    (.of_forall fun u t _ ↦ hasDerivAt_kondoF t u)
  · exact h.2
  · have htd : |t| ≤ R := by
      have hball : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have htri : |t| ≤ |t - t₀| + |t₀| := by
        simpa [sub_add_cancel] using abs_add_le (t - t₀) t₀
      linarith
    have hden1 : (1 : ℝ) ≤ (1 + t ^ 2 * u ^ 2) ^ 2 := by
      have h1 := one_le_one_add_sq_mul t u
      nlinarith
    rw [Real.norm_eq_abs, kondoF1, abs_div,
      abs_of_pos (pow_pos (one_add_sq_mul_pos t u) 2)]
    refine (div_le_self (abs_nonneg _) hden1).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos _)]
    have hnonneg : 0 ≤ 2 * u ^ 2 * Real.exp (-u) := by positivity
    calc
      2 * |t| * u ^ 2 * Real.exp (-u) = |t| * (2 * u ^ 2 * Real.exp (-u)) := by ring
      _ ≤ R * (2 * u ^ 2 * Real.exp (-u)) := mul_le_mul_of_nonneg_right htd hnonneg
      _ = bound u := by simp only [bound]; ring

private lemma integrableOn_kondoF1 (t : ℝ) : IntegrableOn (kondoF1 t) (Set.Ioi 0) := by
  refine ((integrableOn_pow_mul_exp_neg_Ioi 2).const_mul (2 * |t|)).mono'
    (continuous_kondoF1 t).aestronglyMeasurable ?_
  filter_upwards with u
  have hden1 : (1 : ℝ) ≤ (1 + t ^ 2 * u ^ 2) ^ 2 := by
    have h1 := one_le_one_add_sq_mul t u; nlinarith
  rw [Real.norm_eq_abs, kondoF1, abs_div, abs_of_pos (pow_pos (one_add_sq_mul_pos t u) 2)]
  refine (div_le_self (abs_nonneg _) hden1).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg u),
    abs_of_pos (Real.exp_pos _)]
  ring

private lemma hasDerivAt_kondoJ1 (t₀ : ℝ) : HasDerivAt kondoJ1 (kondoJ2 t₀) t₀ := by
  let R : ℝ := |t₀| + 1
  let bound : ℝ → ℝ := fun u ↦ 2 * (u ^ 2 * Real.exp (-u)) + 6 * R ^ 2 * (u ^ 4 * Real.exp (-u))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_pow_mul_exp_neg_Ioi 2).const_mul 2).add
      ((integrableOn_pow_mul_exp_neg_Ioi 4).const_mul (6 * R ^ 2))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ (continuous_kondoF1 t).aestronglyMeasurable)
    (integrableOn_kondoF1 t₀)
    (continuous_kondoF2 t₀).aestronglyMeasurable
    (.of_forall fun u t ht ↦ ?_) hbound_int
    (.of_forall fun u t _ ↦ hasDerivAt_kondoF1 t u)
  · exact h.2
  · have htd : |t| ≤ R := by
      have hball : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have htri : |t| ≤ |t - t₀| + |t₀| := by
        simpa [sub_add_cancel] using abs_add_le (t - t₀) t₀
      linarith
    have htsq : t ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs t]
      exact sq_le_sq' (by linarith [abs_nonneg t]) htd
    have hden1 : (1 : ℝ) ≤ (1 + t ^ 2 * u ^ 2) ^ 3 := by
      have h1 := one_le_one_add_sq_mul t u
      nlinarith [sq_nonneg (1 + t ^ 2 * u ^ 2)]
    rw [Real.norm_eq_abs, kondoF2, abs_div,
      abs_of_pos (pow_pos (one_add_sq_mul_pos t u) 3)]
    refine (div_le_self (abs_nonneg _) hden1).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos _)]
    have hsub : |1 - 3 * t ^ 2 * u ^ 2| ≤ 1 + 3 * R ^ 2 * u ^ 2 := by
      calc
        |1 - 3 * t ^ 2 * u ^ 2| ≤ |1| + |3 * t ^ 2 * u ^ 2| := abs_sub 1 _
        _ = 1 + 3 * t ^ 2 * u ^ 2 := by rw [abs_one, abs_of_nonneg (by positivity)]
        _ ≤ 1 + 3 * R ^ 2 * u ^ 2 := by gcongr
    have hnonneg : 0 ≤ 2 * u ^ 2 * Real.exp (-u) := by positivity
    calc
      2 * u ^ 2 * Real.exp (-u) * |1 - 3 * t ^ 2 * u ^ 2|
          ≤ 2 * u ^ 2 * Real.exp (-u) * (1 + 3 * R ^ 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hsub hnonneg
      _ = bound u := by simp only [bound]; ring

private lemma integrableOn_kondoF2 (t : ℝ) : IntegrableOn (kondoF2 t) (Set.Ioi 0) := by
  refine (((integrableOn_pow_mul_exp_neg_Ioi 2).const_mul 2).add
    ((integrableOn_pow_mul_exp_neg_Ioi 4).const_mul (6 * t ^ 2))).mono'
    (continuous_kondoF2 t).aestronglyMeasurable ?_
  filter_upwards with u
  have hden1 : (1 : ℝ) ≤ (1 + t ^ 2 * u ^ 2) ^ 3 := by
    have h1 := one_le_one_add_sq_mul t u
    nlinarith [sq_nonneg (1 + t ^ 2 * u ^ 2)]
  rw [Real.norm_eq_abs, kondoF2, abs_div, abs_of_pos (pow_pos (one_add_sq_mul_pos t u) 3)]
  refine (div_le_self (abs_nonneg _) hden1).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg u),
    abs_of_pos (Real.exp_pos _)]
  have hsub : |1 - 3 * t ^ 2 * u ^ 2| ≤ 1 + 3 * t ^ 2 * u ^ 2 := by
    calc
      |1 - 3 * t ^ 2 * u ^ 2| ≤ |1| + |3 * t ^ 2 * u ^ 2| := abs_sub 1 _
      _ = 1 + 3 * t ^ 2 * u ^ 2 := by rw [abs_one, abs_of_nonneg (by positivity)]
  have hnonneg : 0 ≤ 2 * u ^ 2 * Real.exp (-u) := by positivity
  calc
    2 * u ^ 2 * Real.exp (-u) * |1 - 3 * t ^ 2 * u ^ 2|
        ≤ 2 * u ^ 2 * Real.exp (-u) * (1 + 3 * t ^ 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hsub hnonneg
    _ = 2 * (u ^ 2 * Real.exp (-u)) + 6 * t ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring

private lemma abs_kondoJ_sub_one_le (t : ℝ) : |kondoJ t - 1| ≤ 2 * t ^ 2 := by
  have hint0 := integrableOn_exp_neg_Ioi 0
  have hintJ := integrableOn_exp_neg_div_one_add_sq t
  have hint2 : IntegrableOn (fun u : ℝ ↦ t ^ 2 * (u ^ 2 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2).const_mul _
  have hdiff : ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) / (1 + t ^ 2 * u ^ 2) - Real.exp (-u)) =
      kondoJ t - 1 := by
    simpa only [Pi.sub_apply, kondoJ, integral_Ioi_exp_neg] using integral_sub hintJ hint0
  have hint_diff : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / (1 + t ^ 2 * u ^ 2) - Real.exp (-u))
      (Set.Ioi 0) := hintJ.sub hint0
  rw [← hdiff]
  refine (abs_setIntegral_Ioi_le_of_le hint_diff hint2 fun u _ ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_Ioi_sq_mul_exp_neg]; ring)
  have hden : 0 < 1 + t ^ 2 * u ^ 2 := one_add_sq_mul_pos t u
  have heq : Real.exp (-u) / (1 + t ^ 2 * u ^ 2) - Real.exp (-u) =
      -(t ^ 2 * (u ^ 2 * Real.exp (-u)) / (1 + t ^ 2 * u ^ 2)) := by
    field_simp [hden.ne']; ring
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hden.le)]
  exact div_le_self (by positivity) (one_le_one_add_sq_mul t u)

private lemma abs_kondoJ1_le (t : ℝ) : |kondoJ1 t| ≤ 4 * |t| := by
  have hintF1 := integrableOn_kondoF1 t
  have hint2 : IntegrableOn (fun u : ℝ ↦ 2 * |t| * (u ^ 2 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2).const_mul _
  rw [kondoJ1]
  refine (abs_setIntegral_Ioi_le_of_le hintF1 hint2 fun u _ ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_Ioi_sq_mul_exp_neg]; ring)
  have hden1 : (1 : ℝ) ≤ (1 + t ^ 2 * u ^ 2) ^ 2 := by
    have h1 := one_le_one_add_sq_mul t u; nlinarith
  rw [kondoF1, abs_div, abs_of_pos (pow_pos (one_add_sq_mul_pos t u) 2)]
  refine (div_le_self (abs_nonneg _) hden1).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg u),
    abs_of_pos (Real.exp_pos _)]
  ring

private lemma one_sub_one_sub_three_div_cube_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ 1 - (1 - 3 * y) / (1 + y) ^ 3 ∧ 1 - (1 - 3 * y) / (1 + y) ^ 3 ≤ 6 * y := by
  have hden : 0 < (1 + y) ^ 3 := pow_pos (by linarith) 3
  have heq : 1 - (1 - 3 * y) / (1 + y) ^ 3 = (6 * y + 3 * y ^ 2 + y ^ 3) / (1 + y) ^ 3 := by
    field_simp [hden.ne']; ring
  rw [heq]
  exact ⟨div_nonneg (by positivity) hden.le,
    (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)])⟩

private lemma abs_kondoJ2_add_four_le (t : ℝ) : |kondoJ2 t + 4| ≤ 288 * t ^ 2 := by
  have hintF2 := integrableOn_kondoF2 t
  have hint2 : IntegrableOn (fun u : ℝ ↦ -2 * (u ^ 2 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2).const_mul _
  have hint4 : IntegrableOn (fun u : ℝ ↦ 12 * t ^ 2 * (u ^ 4 * Real.exp (-u))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 4).const_mul _
  have h4 : ∫ u in Set.Ioi (0 : ℝ), -2 * (u ^ 2 * Real.exp (-u)) = -4 := by
    rw [integral_const_mul, integral_Ioi_sq_mul_exp_neg]; ring
  have hdiff : ∫ u in Set.Ioi (0 : ℝ), (kondoF2 t u - -2 * (u ^ 2 * Real.exp (-u))) =
      kondoJ2 t + 4 := by
    have hs := integral_sub hintF2 hint2
    rw [hs, ← kondoJ2, h4]
    ring
  have hint_diff : IntegrableOn (fun u : ℝ ↦ kondoF2 t u - -2 * (u ^ 2 * Real.exp (-u)))
      (Set.Ioi 0) := hintF2.sub hint2
  rw [← hdiff]
  refine (abs_setIntegral_Ioi_le_of_le hint_diff hint4 fun u _ ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_Ioi_pow_four_mul_exp_neg]; ring)
  obtain ⟨h0, h1⟩ := one_sub_one_sub_three_div_cube_bounds
    (mul_nonneg (sq_nonneg t) (sq_nonneg u))
  have hfac : kondoF2 t u - -2 * (u ^ 2 * Real.exp (-u)) =
      2 * u ^ 2 * Real.exp (-u) *
        (1 - (1 - 3 * (t ^ 2 * u ^ 2)) / (1 + t ^ 2 * u ^ 2) ^ 3) := by
    dsimp [kondoF2]; ring
  rw [hfac, abs_of_nonneg (mul_nonneg (by positivity) h0)]
  calc
    2 * u ^ 2 * Real.exp (-u) *
        (1 - (1 - 3 * (t ^ 2 * u ^ 2)) / (1 + t ^ 2 * u ^ 2) ^ 3)
        ≤ 2 * u ^ 2 * Real.exp (-u) * (6 * (t ^ 2 * u ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 12 * t ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring

private def kondoG (t : ℝ) : ℝ := t ^ 2 * kondoJ t
private def kondoG1 (t : ℝ) : ℝ := 2 * t * kondoJ t + t ^ 2 * kondoJ1 t
private def kondoG2 (t : ℝ) : ℝ := 2 * kondoJ t + 4 * t * kondoJ1 t + t ^ 2 * kondoJ2 t

private lemma hasDerivAt_kondoG (t : ℝ) : HasDerivAt kondoG (kondoG1 t) t := by
  refine ((hasDerivAt_pow 2 t).fun_mul (hasDerivAt_kondoJ t)).congr_deriv ?_
  dsimp [kondoG1]; ring

private lemma hasDerivAt_kondoG1 (t : ℝ) : HasDerivAt kondoG1 (kondoG2 t) t := by
  have h1 := ((hasDerivAt_id t).const_mul 2).fun_mul (hasDerivAt_kondoJ t)
  have h2 := (hasDerivAt_pow 2 t).fun_mul (hasDerivAt_kondoJ1 t)
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [kondoG2, id_eq]
  ring

private lemma abs_kondoG2_sub_two_le (t : ℝ) :
    |kondoG2 t - 2| ≤ 24 * t ^ 2 + 288 * t ^ 4 := by
  have heq : kondoG2 t - 2 =
      2 * (kondoJ t - 1) + 4 * t * kondoJ1 t + t ^ 2 * (kondoJ2 t + 4) - 4 * t ^ 2 := by
    dsimp [kondoG2]; ring
  have h1 := abs_kondoJ_sub_one_le t
  have h2 := abs_kondoJ1_le t
  have h3 := abs_kondoJ2_add_four_le t
  have htri : |kondoG2 t - 2| ≤
      2 * |kondoJ t - 1| + 4 * |t| * |kondoJ1 t| + t ^ 2 * |kondoJ2 t + 4| + 4 * t ^ 2 := by
    rw [heq]
    calc
      |2 * (kondoJ t - 1) + 4 * t * kondoJ1 t + t ^ 2 * (kondoJ2 t + 4) - 4 * t ^ 2|
          ≤ |2 * (kondoJ t - 1) + 4 * t * kondoJ1 t + t ^ 2 * (kondoJ2 t + 4)| + |4 * t ^ 2| :=
            abs_sub _ _
      _ ≤ |2 * (kondoJ t - 1) + 4 * t * kondoJ1 t| + |t ^ 2 * (kondoJ2 t + 4)| + |4 * t ^ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|2 * (kondoJ t - 1)| + |4 * t * kondoJ1 t|) + |t ^ 2 * (kondoJ2 t + 4)| +
            |4 * t ^ 2| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = 2 * |kondoJ t - 1| + 4 * |t| * |kondoJ1 t| + t ^ 2 * |kondoJ2 t + 4| + 4 * t ^ 2 := by
            rw [abs_mul, abs_two, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
              abs_mul, abs_of_nonneg (sq_nonneg t), abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sq_nonneg t)]
  have hmul_t : 4 * |t| * |kondoJ1 t| ≤ 16 * t ^ 2 := by
    calc
      4 * |t| * |kondoJ1 t| ≤ 4 * |t| * (4 * |t|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 16 * |t| ^ 2 := by ring
      _ = 16 * t ^ 2 := by rw [sq_abs]
  have hmul_t2 : t ^ 2 * |kondoJ2 t + 4| ≤ 288 * t ^ 4 := by
    calc
      t ^ 2 * |kondoJ2 t + 4| ≤ t ^ 2 * (288 * t ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      _ = 288 * t ^ 4 := by ring
  linarith

private lemma kondoCorrectionFreeEnergy_eq_kondoG {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) :
    kondoCorrectionFreeEnergy m d T =
      -(kondoTemp m d / Real.pi) * kondoG (T / kondoTemp m d) := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  rw [kondoCorrectionFreeEnergy_def, kondoAsympIntegral_eq (div_pos hT hTK)]
  dsimp [kondoG, kondoJ]
  field_simp [hTK.ne', Real.pi_ne_zero]

private lemma hasDerivAt_kondoCorrectionFreeEnergy {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (kondoCorrectionFreeEnergy m d)
      (-(1 / Real.pi) * kondoG1 (T / kondoTemp m d)) T := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  have hscale : HasDerivAt (fun x : ℝ ↦ x / kondoTemp m d) (1 / kondoTemp m d) T := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id T).div_const (kondoTemp m d)
  have hG : HasDerivAt (fun x : ℝ ↦ -(kondoTemp m d / Real.pi) * kondoG (x / kondoTemp m d))
      (-(1 / Real.pi) * kondoG1 (T / kondoTemp m d)) T := by
    have hcomp := ((hasDerivAt_kondoG (T / kondoTemp m d)).comp T hscale).const_mul
      (-(kondoTemp m d / Real.pi))
    refine hcomp.congr_deriv ?_
    field_simp [hTK.ne', Real.pi_ne_zero]
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with x (hx : 0 < x)
  exact kondoCorrectionFreeEnergy_eq_kondoG hm d hx

/-- Differentiability of $\delta F_{\mathrm{imp}}(T)$ on $(0, \infty)$ when $m > 0$. -/
theorem differentiableAt_kondoCorrectionFreeEnergy {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) : DifferentiableAt ℝ (kondoCorrectionFreeEnergy m d) T :=
  (hasDerivAt_kondoCorrectionFreeEnergy hm d hT).differentiableAt

private lemma iteratedDeriv_two_kondoCorrectionFreeEnergy {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) :
    iteratedDeriv 2 (kondoCorrectionFreeEnergy m d) T =
      -(1 / (Real.pi * kondoTemp m d)) * kondoG2 (T / kondoTemp m d) := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv_eq : deriv (kondoCorrectionFreeEnergy m d) =ᶠ[𝓝 T]
      fun x : ℝ ↦ -(1 / Real.pi) * kondoG1 (x / kondoTemp m d) := by
    filter_upwards [Ioi_mem_nhds hT] with x (hx : 0 < x)
    exact (hasDerivAt_kondoCorrectionFreeEnergy hm d hx).deriv
  have hscale : HasDerivAt (fun x : ℝ ↦ x / kondoTemp m d) (1 / kondoTemp m d) T := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id T).div_const (kondoTemp m d)
  have hG1 : HasDerivAt (fun x : ℝ ↦ -(1 / Real.pi) * kondoG1 (x / kondoTemp m d))
      (-(1 / (Real.pi * kondoTemp m d)) * kondoG2 (T / kondoTemp m d)) T := by
    have hcomp := ((hasDerivAt_kondoG1 (T / kondoTemp m d)).comp T hscale).const_mul
      (-(1 / Real.pi))
    refine hcomp.congr_deriv ?_
    field_simp [hTK.ne', Real.pi_ne_zero]
  rw [hderiv_eq.deriv_eq, hG1.deriv]

/-- Quantitative Fermi-liquid specific-heat bound for $T > 0$ when $m > 0$:
$|C_{\mathrm{imp}}(T) - \frac{2}{\pi}\frac{T}{T_K}| \le
\frac{24}{\pi T_K^3} T^3 + \frac{288}{\pi T_K^5} T^5$. -/
theorem abs_impuritySpecificHeat_kondo_sub_le {m : ℝ} (hm : 0 < m) (d : ℝ) {T : ℝ}
    (hT : 0 < T) :
    |impuritySpecificHeat (kondoCorrectionFreeEnergy m d) T -
        (2 / Real.pi) * (T / kondoTemp m d)| ≤
      (24 / (Real.pi * kondoTemp m d ^ 3)) * T ^ 3 +
        (288 / (Real.pi * kondoTemp m d ^ 5)) * T ^ 5 := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  have hC : impuritySpecificHeat (kondoCorrectionFreeEnergy m d) T -
      (2 / Real.pi) * (T / kondoTemp m d) =
      (T / (Real.pi * kondoTemp m d)) * (kondoG2 (T / kondoTemp m d) - 2) := by
    rw [impuritySpecificHeat_def, iteratedDeriv_two_kondoCorrectionFreeEnergy hm d hT]
    field_simp [Real.pi_ne_zero, hTK.ne']
  rw [hC, abs_mul, abs_of_pos (by positivity : 0 < T / (Real.pi * kondoTemp m d))]
  calc
    T / (Real.pi * kondoTemp m d) * |kondoG2 (T / kondoTemp m d) - 2|
        ≤ T / (Real.pi * kondoTemp m d) *
            (24 * (T / kondoTemp m d) ^ 2 + 288 * (T / kondoTemp m d) ^ 4) :=
          mul_le_mul_of_nonneg_left (abs_kondoG2_sub_two_le (T / kondoTemp m d)) (by positivity)
    _ = 24 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 +
          288 / (Real.pi * kondoTemp m d ^ 5) * T ^ 5 := by
          field_simp [Real.pi_ne_zero, hTK.ne']

/-- Fermi-liquid linear specific heat in the Kondo phase:
$C_{\mathrm{imp}}(T) = \frac{2}{\pi}\frac{T}{T_K} + \mathcal{O}(T^3)$ as $T \to 0^+$. -/
theorem isBigO_impuritySpecificHeat_kondo {m : ℝ} (hm : 0 < m) (d : ℝ) :
    (fun T : ℝ ↦ impuritySpecificHeat (kondoCorrectionFreeEnergy m d) T -
        (2 / Real.pi) * (T / kondoTemp m d)) =O[𝓝[>] 0] (fun T ↦ T ^ 3) := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  rw [Asymptotics.isBigO_iff]
  refine ⟨312 / (Real.pi * kondoTemp m d ^ 3), ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hTK] with T (hT : 0 < T) hT_lt
  have hT_le : T ≤ kondoTemp m d := hT_lt.2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hT 3)]
  have hsub := abs_impuritySpecificHeat_kondo_sub_le hm d hT
  have hT5 : T ^ 5 ≤ kondoTemp m d ^ 2 * T ^ 3 := by
    have hsq : T ^ 2 ≤ kondoTemp m d ^ 2 := sq_le_sq' (by linarith) hT_le
    calc
      T ^ 5 = T ^ 2 * T ^ 3 := by ring
      _ ≤ kondoTemp m d ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right hsq (pow_nonneg hT.le 3)
  have hcoeff : 288 / (Real.pi * kondoTemp m d ^ 5) * T ^ 5 ≤
      288 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 := by
    calc
      288 / (Real.pi * kondoTemp m d ^ 5) * T ^ 5
          ≤ 288 / (Real.pi * kondoTemp m d ^ 5) * (kondoTemp m d ^ 2 * T ^ 3) :=
            mul_le_mul_of_nonneg_left hT5 (by positivity)
      _ = 288 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 := by
            field_simp [Real.pi_ne_zero, hTK.ne']
  have h312 : 24 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 +
      288 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 =
      312 / (Real.pi * kondoTemp m d ^ 3) * T ^ 3 := by ring
  linarith

/-- Scaled form of the Fermi-liquid specific heat remainder:
$C_{\mathrm{imp}}(T) - \frac{2}{\pi}\frac{T}{T_K} = \mathcal{O}\bigl((T/T_K)^3\bigr)$ as
$T \to 0^+$. -/
theorem isBigO_impuritySpecificHeat_kondo_scaled {m : ℝ} (hm : 0 < m) (d : ℝ) :
    (fun T : ℝ ↦ impuritySpecificHeat (kondoCorrectionFreeEnergy m d) T -
        (2 / Real.pi) * (T / kondoTemp m d)) =O[𝓝[>] 0] (fun T ↦ (T / kondoTemp m d) ^ 3) := by
  have hTK : 0 < kondoTemp m d := kondoTemp_pos hm d
  have hbase := isBigO_impuritySpecificHeat_kondo hm d
  refine hbase.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨kondoTemp m d ^ 3, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hT 3),
    abs_of_pos (pow_pos (div_pos hT hTK) 3)]
  field_simp [hTK.ne']
  rfl

/-! ### 4. Multi-Tower Entropy Formula and Mixing + Activation Decompositions -/

/-- General multi-tower impurity entropy identity at any nonzero temperature `T ≠ 0` for
differentiable tower free energies `F i`:
$S_{\mathrm{imp}}(T) = \ln Z + \sum_i p_i \bigl(F_i(T)/T + S_{\mathrm{imp}}^{(i)}(T)\bigr)$,
where $Z = \sum_i e^{-F_i(T)/T}$ and $p_i = e^{-F_i(T)/T}/Z$. -/
theorem impurityEntropy_multiTowerFreeEnergy {k : ℕ} (F : Fin k → ℝ → ℝ) {T : ℝ}
    (hT : T ≠ 0) (hF : ∀ i : Fin k, DifferentiableAt ℝ (F i) T) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t)) T =
      Real.log (∑ i : Fin k, Real.exp (-F i T / T)) +
        ∑ i : Fin k,
          (Real.exp (-F i T / T) / ∑ j : Fin k, Real.exp (-F j T / T)) *
            (F i T / T + impurityEntropy (F i) T) := by
  by_cases hk : k = 0
  · subst hk
    simp only [impurityEntropy_def, multiTowerFreeEnergy_def, Finset.univ_eq_empty,
      Finset.sum_empty, Real.log_zero, mul_zero, deriv_const', neg_zero, add_zero]
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    let Z : ℝ → ℝ := fun t ↦ ∑ i : Fin k, Real.exp (-F i t / t)
    have hZ_pos : 0 < Z T :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    have hterm : ∀ i : Fin k,
        HasDerivAt (fun t ↦ Real.exp (-F i t / t))
          (Real.exp (-F i T / T) * ((F i T / T - deriv (F i) T) / T)) T := fun i ↦ by
      have hFi : HasDerivAt (F i) (deriv (F i) T) T := (hF i).hasDerivAt
      have hquot : HasDerivAt (fun t ↦ -F i t / t)
          ((F i T / T - deriv (F i) T) / T) T := by
        have hq := hFi.fun_neg.fun_div (hasDerivAt_id T) hT
        refine hq.congr_deriv ?_
        simp only [id_eq]
        field_simp [hT]
        ring
      exact hquot.exp
    have hZ_deriv : HasDerivAt Z
        (∑ i : Fin k, Real.exp (-F i T / T) * ((F i T / T - deriv (F i) T) / T)) T := by
      simpa [Z] using HasDerivAt.fun_sum fun i _ ↦ hterm i
    have hlog_deriv : HasDerivAt (fun t ↦ Real.log (Z t))
        ((∑ i : Fin k, Real.exp (-F i T / T) * ((F i T / T - deriv (F i) T) / T)) / Z T) T :=
      hZ_deriv.log hZ_pos.ne'
    have hFtot_deriv : HasDerivAt (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t))
        (-1 * Real.log (Z T) +
          (-T) * ((∑ i : Fin k, Real.exp (-F i T / T) * ((F i T / T - deriv (F i) T) / T)) /
            Z T)) T := by
      have hfun : (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t)) =
          fun t ↦ -t * Real.log (Z t) := by
        ext t; rw [multiTowerFreeEnergy_def]
      rw [hfun]
      exact (hasDerivAt_id T).neg.fun_mul hlog_deriv
    rw [impurityEntropy_def, hFtot_deriv.deriv]
    have hsum :
        -(-1 * Real.log (Z T) +
          (-T) * ((∑ i : Fin k, Real.exp (-F i T / T) * ((F i T / T - deriv (F i) T) / T)) /
            Z T)) =
        Real.log (Z T) +
          ∑ i : Fin k, (Real.exp (-F i T / T) / Z T) * (F i T / T - deriv (F i) T) := by
      have hmul : T * ((∑ i : Fin k, Real.exp (-F i T / T) *
          ((F i T / T - deriv (F i) T) / T)) / Z T) =
          ∑ i : Fin k, (Real.exp (-F i T / T) / Z T) * (F i T / T - deriv (F i) T) := by
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hT, hZ_pos.ne']
      linarith
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [impurityEntropy_def, sub_eq_add_neg]

/-- Mixing-plus-activation entropy decomposition for `k` towers with constant entropies `S₀ i`
and energy shifts `Δ i` ($F_i(T) = \Delta_i - T S_{0,i}$). -/
theorem impurityEntropy_multiTowerFreeEnergy_shiftedLinear {k : ℕ} (Δ S₀ : Fin k → ℝ) {T : ℝ}
    (hT : T ≠ 0) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ Δ i - t * S₀ i)) T =
      Real.log (∑ i : Fin k, Real.exp (S₀ i - Δ i / T)) +
        ∑ i : Fin k,
          (Δ i / T) *
            (Real.exp (S₀ i - Δ i / T) / ∑ j : Fin k, Real.exp (S₀ j - Δ j / T)) := by
  have hdiff : ∀ i : Fin k, DifferentiableAt ℝ (fun t : ℝ ↦ Δ i - t * S₀ i) T := fun i ↦
    (differentiableAt_const _).sub (differentiableAt_id.mul_const _)
  rw [impurityEntropy_multiTowerFreeEnergy (fun i t ↦ Δ i - t * S₀ i) hT hdiff]
  have hexp : ∀ i : Fin k, -(Δ i - T * S₀ i) / T = S₀ i - Δ i / T := fun i ↦ by
    field_simp [hT]; ring
  have hent : ∀ i : Fin k, (Δ i - T * S₀ i) / T +
      impurityEntropy (fun t : ℝ ↦ Δ i - t * S₀ i) T = Δ i / T := fun i ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Δ i - t * S₀ i) (-S₀ i) T := by
      simpa using (hasDerivAt_const T (Δ i)).fun_sub ((hasDerivAt_id T).mul_const (S₀ i))
    rw [impurityEntropy_def, hd.deriv]
    field_simp [hT]; ring
  simp_rw [hexp, hent]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Shifting every tower free energy by the same temperature-independent constant `c` leaves the
total impurity entropy invariant when `0 < k` and `T ≠ 0`. -/
theorem impurityEntropy_multiTowerFreeEnergy_shift_const {k : ℕ} (hk : 0 < k)
    (F : Fin k → ℝ → ℝ) (c : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t + c)) T =
      impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t)) T := by
  have heq : (fun t ↦ multiTowerFreeEnergy t (fun i ↦ F i t + c)) =ᶠ[𝓝 T]
      fun t ↦ c + multiTowerFreeEnergy t (fun i ↦ F i t) := by
    filter_upwards [isOpen_ne.mem_nhds hT] with t (ht : t ≠ 0)
    have hZ_pos : 0 < ∑ i : Fin k, Real.exp (-F i t / t) :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hsum : ∑ i : Fin k, Real.exp (-(F i t + c) / t) =
        Real.exp (-c / t) * ∑ i : Fin k, Real.exp (-F i t / t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      field_simp [ht]; ring
    rw [multiTowerFreeEnergy_def, multiTowerFreeEnergy_def, hsum,
      Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    field_simp [ht]; ring
  rw [impurityEntropy_def, impurityEntropy_def, heq.deriv_eq, deriv_const_add]

/-- YSR I two-tower mixing-plus-activation entropy formula, where tower $\mathcal{T}_1$ is
lifted by $|E_\delta|$ relative to $\mathcal{T}_2$. -/
theorem ysrI_impurityEntropy_eq (m δ S₁ S₂ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t ![|ysrEnergy m δ| - t * S₁, -t * S₂]) T =
      Real.log (Real.exp (S₁ - |ysrEnergy m δ| / T) + Real.exp S₂) +
        (|ysrEnergy m δ| / T) * Real.exp (S₁ - |ysrEnergy m δ| / T) /
          (Real.exp (S₁ - |ysrEnergy m δ| / T) + Real.exp S₂) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![|ysrEnergy m δ| - t * S₁, -t * S₂]) =
      fun t ↦ multiTowerFreeEnergy t
        (fun i : Fin 2 ↦ ![|ysrEnergy m δ|, 0] i - t * ![S₁, S₂] i) := by
    ext t; congr 1; ext i; fin_cases i <;> simp
  rw [hfun,
    impurityEntropy_multiTowerFreeEnergy_shiftedLinear ![|ysrEnergy m δ|, 0] ![S₁, S₂] hT]
  simp [Fin.sum_univ_two]
  ring

/-- YSR II three-tower mixing-plus-activation entropy formula, where tower $\mathcal{T}_2$ is
lifted by $E_\delta$. -/
theorem ysrII_impurityEntropy_eq (m δ S₁ S₂ S₃ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, ysrEnergy m δ - t * S₂, -t * S₃]) T =
      Real.log (Real.exp S₁ + Real.exp (S₂ - ysrEnergy m δ / T) + Real.exp S₃) +
        (ysrEnergy m δ / T) * Real.exp (S₂ - ysrEnergy m δ / T) /
          (Real.exp S₁ + Real.exp (S₂ - ysrEnergy m δ / T) + Real.exp S₃) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, ysrEnergy m δ - t * S₂, -t * S₃]) =
      fun t ↦ multiTowerFreeEnergy t
        (fun i : Fin 3 ↦ ![0, ysrEnergy m δ, 0] i - t * ![S₁, S₂, S₃] i) := by
    ext t; congr 1; ext i; fin_cases i <;> simp
  rw [hfun, impurityEntropy_multiTowerFreeEnergy_shiftedLinear
    ![0, ysrEnergy m δ, 0] ![S₁, S₂, S₃] hT]
  simp [Fin.sum_univ_three]
  ring

/-- Fixed odd-$N$ YSR I two-tower mixing-plus-activation entropy formula with hole-shifted gap
$m + |E_\delta|$. -/
theorem fixedNYsrI_impurityEntropy_eq (m δ S₁ S₂ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, m + |ysrEnergy m δ| - t * S₂]) T =
      Real.log (Real.exp S₁ + Real.exp (S₂ - (m + |ysrEnergy m δ|) / T)) +
        ((m + |ysrEnergy m δ|) / T) * Real.exp (S₂ - (m + |ysrEnergy m δ|) / T) /
          (Real.exp S₁ + Real.exp (S₂ - (m + |ysrEnergy m δ|) / T)) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, m + |ysrEnergy m δ| - t * S₂]) =
      fun t ↦ multiTowerFreeEnergy t
        (fun i : Fin 2 ↦ ![0, m + |ysrEnergy m δ|] i - t * ![S₁, S₂] i) := by
    ext t; congr 1; ext i; fin_cases i <;> simp
  rw [hfun, impurityEntropy_multiTowerFreeEnergy_shiftedLinear
    ![0, m + |ysrEnergy m δ|] ![S₁, S₂] hT]
  simp [Fin.sum_univ_two]
  ring

/-- Fixed odd-$N$ YSR II three-tower mixing-plus-activation entropy formula, where
$\mathcal{T}_1$ and $\mathcal{T}_3$ are shifted by $m$ and $\mathcal{T}_2$ by $E_\delta$,
giving effective barrier $E_\delta - m$. -/
theorem fixedNYsrII_impurityEntropy_eq (m δ S₁ S₂ S₃ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t
          ![m - t * S₁, ysrEnergy m δ - t * S₂, m - t * S₃]) T =
      Real.log (Real.exp S₁ + Real.exp (S₂ - (ysrEnergy m δ - m) / T) + Real.exp S₃) +
        ((ysrEnergy m δ - m) / T) * Real.exp (S₂ - (ysrEnergy m δ - m) / T) /
          (Real.exp S₁ + Real.exp (S₂ - (ysrEnergy m δ - m) / T) + Real.exp S₃) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t
        ![m - t * S₁, ysrEnergy m δ - t * S₂, m - t * S₃]) =
      fun t ↦ multiTowerFreeEnergy t
        (fun i : Fin 3 ↦ (![0, ysrEnergy m δ - m, 0] i - t * ![S₁, S₂, S₃] i) + m) := by
    ext t; congr 1; ext i; fin_cases i <;> simp <;> ring
  rw [hfun, impurityEntropy_multiTowerFreeEnergy_shift_const (by omega : 0 < 3) _ m hT,
    impurityEntropy_multiTowerFreeEnergy_shiftedLinear
      ![0, ysrEnergy m δ - m, 0] ![S₁, S₂, S₃] hT]
  simp [Fin.sum_univ_three]
  ring

/-- Unscreened three-tower pure mixing entropy formula when all three towers have zero shift. -/
theorem unscreened_impurityEntropy_eq (S₁ S₂ S₃ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, -t * S₂, -t * S₃]) T =
      Real.log (Real.exp S₁ + Real.exp S₂ + Real.exp S₃) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![-t * S₁, -t * S₂, -t * S₃]) =
      fun t ↦ multiTowerFreeEnergy t
        (fun i : Fin 3 ↦ (0 : Fin 3 → ℝ) i - t * ![S₁, S₂, S₃] i) := by
    ext t; congr 1; ext i; fin_cases i <;> simp
  rw [hfun, impurityEntropy_multiTowerFreeEnergy_shiftedLinear 0 ![S₁, S₂, S₃] hT]
  simp [Fin.sum_univ_three]

/-! ### 5. Analytical Entropy Overshoot Theorems and Activation Bump Limits -/

private lemma ysrII_entropy_overshoot {E T : ℝ} (hE : 0 < E) (hT : 0 < T) :
    Real.log (2 + Real.exp (-E / T)) +
      (E / T) * Real.exp (-E / T) / (2 + Real.exp (-E / T)) > Real.log 2 := by
  have hexp : 0 < Real.exp (-E / T) := Real.exp_pos _
  have hlog : Real.log 2 < Real.log (2 + Real.exp (-E / T)) :=
    Real.log_lt_log zero_lt_two (by linarith)
  have hact : 0 < (E / T) * Real.exp (-E / T) / (2 + Real.exp (-E / T)) := by positivity
  linarith

private lemma ysrEnergy_pos_of_ysrII_local {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    0 < ysrEnergy m δ := by
  rw [isYSRIIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (δ - 1)) := by
    rw [show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hpos : 0 < Real.sin (Real.pi * (δ - 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [hsin]
  nlinarith

/-- YSR II low-temperature three-tower impurity entropy with asymptotic tower entropies
$S_1 = \ln(3/2)$, $S_2 = 0$, $S_3 = -\ln 2$ strictly exceeds $\ln 2$ at every $T > 0$. -/
theorem ysrII_multiTower_entropy_overshoot {m δ T : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ)
    (hT : 0 < T) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t
          ![-t * Real.log (3 / 2), ysrEnergy m δ - t * 0, -t * (-Real.log 2)]) T >
      Real.log 2 := by
  rw [ysrII_impurityEntropy_eq m δ (Real.log (3 / 2)) 0 (-Real.log 2) hT.ne']
  have hsimp : Real.exp (Real.log (3 / 2)) + Real.exp (0 - ysrEnergy m δ / T) +
      Real.exp (-Real.log 2) = 2 + Real.exp (-ysrEnergy m δ / T) := by
    rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log zero_lt_two, zero_sub, neg_div]
    norm_num; ring
  rw [hsimp, zero_sub, neg_div]
  simpa [neg_div] using ysrII_entropy_overshoot (ysrEnergy_pos_of_ysrII_local hm hδ) hT

private def ysrIModelEntropy (x : ℝ) : ℝ :=
  Real.log (1 + 2 * Real.exp (-x)) + 2 * x * Real.exp (-x) / (1 + 2 * Real.exp (-x))

private lemma hasDerivAt_ysrIModelEntropy (x : ℝ) :
    HasDerivAt ysrIModelEntropy
      (-2 * x * Real.exp (-x) / (1 + 2 * Real.exp (-x)) ^ 2) x := by
  have hden_pos : 0 < 1 + 2 * Real.exp (-x) := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.exp (-t)) (-2 * Real.exp (-x)) x := by
    have he := ((hasDerivAt_id x).neg.exp).const_mul 2
    simpa using he.const_add (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 2 * Real.exp (-t)))
      (-2 * Real.exp (-x) / (1 + 2 * Real.exp (-x))) x := hden.log hden_pos.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.exp (-t))
      (2 * Real.exp (-x) - 2 * x * Real.exp (-x)) x := by
    have hm := ((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_id x).neg.exp
    refine hm.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]
    ring
  have hq := hnum.fun_div hden hden_pos.ne'
  refine (hlog.fun_add hq).congr_deriv ?_
  field_simp [hden_pos.ne']
  ring

private lemma strictAntiOn_ysrIModelEntropy : StrictAntiOn ysrIModelEntropy (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.add (Continuous.log (by fun_prop) fun x ↦ ?_)
      (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
    · positivity
    · positivity
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_ysrIModelEntropy x).deriv]
    have hx_pos : 0 < x := hx
    have hden : 0 < (1 + 2 * Real.exp (-x)) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith [Real.exp_pos (-x)]) hden

private lemma ysrIModelEntropy_one_gt_log_two : Real.log 2 < ysrIModelEntropy 1 := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp_lt
  have hden_gt : (5 / 3 : ℝ) < 1 + 2 * Real.exp (-1) := by linarith
  have hlog1 : Real.log (5 / 3) < Real.log (1 + 2 * Real.exp (-1)) :=
    Real.log_lt_log (by norm_num) hden_gt
  have hfrac_gt : (2 / 5 : ℝ) < 2 * 1 * Real.exp (-1) / (1 + 2 * Real.exp (-1)) := by
    have hpos : 0 < 1 + 2 * Real.exp (-1) := by positivity
    rw [mul_one, lt_div_iff₀ hpos]
    linarith
  have hexp_2_5 : (6 / 5 : ℝ) < Real.exp (2 / 5) := by
    have h := Real.add_one_lt_exp (by norm_num : (2 / 5 : ℝ) ≠ 0)
    linarith
  have hlog2 : Real.log (6 / 5) < 2 / 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_2_5
  have hsum_log : Real.log 2 = Real.log (5 / 3) + Real.log (6 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  dsimp [ysrIModelEntropy]
  linarith

private lemma ysrI_entropy_overshoot {E T : ℝ} (hE : 0 < E) (hET : E ≤ T) :
    Real.log (1 + 2 * Real.exp (-E / T)) +
      (2 * (E / T) * Real.exp (-E / T)) / (1 + 2 * Real.exp (-E / T)) > Real.log 2 := by
  have hT : 0 < T := hE.trans_le hET
  have hx0 : 0 ≤ E / T := (div_pos hE hT).le
  have hx1 : E / T ≤ 1 := (div_le_one hT).mpr hET
  have hmono : ysrIModelEntropy 1 ≤ ysrIModelEntropy (E / T) := by
    rcases eq_or_lt_of_le hx1 with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_ysrIModelEntropy hx0 (by norm_num) hlt).le
  have hgt := ysrIModelEntropy_one_gt_log_two.trans_le hmono
  simpa [ysrIModelEntropy, neg_div] using hgt

private lemma abs_ysrEnergy_pos_of_ysrI_local {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    0 < |ysrEnergy m δ| := by
  rw [isYSRIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [abs_pos]
  nlinarith

/-- YSR I two-tower impurity entropy with low-temperature asymptotic tower entropies
$S_1 = \ln 2$ and $S_2 = 0$ strictly exceeds $\ln 2$ whenever $T \ge |E_\delta|$. -/
theorem ysrI_multiTower_entropy_overshoot {m δ T : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ)
    (hT : |ysrEnergy m δ| ≤ T) :
    impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t ![|ysrEnergy m δ| - t * Real.log 2, -t * 0]) T >
      Real.log 2 := by
  have hE : 0 < |ysrEnergy m δ| := abs_ysrEnergy_pos_of_ysrI_local hm hδ
  have hT_pos : 0 < T := hE.trans_le hT
  rw [ysrI_impurityEntropy_eq m δ (Real.log 2) 0 hT_pos.ne']
  have hsimp : Real.exp (Real.log 2 - |ysrEnergy m δ| / T) + Real.exp 0 =
      1 + 2 * Real.exp (-|ysrEnergy m δ| / T) := by
    rw [Real.exp_sub, Real.exp_log zero_lt_two, Real.exp_zero, neg_div, Real.exp_neg]
    ring
  have hnum : |ysrEnergy m δ| / T * Real.exp (Real.log 2 - |ysrEnergy m δ| / T) =
      2 * (|ysrEnergy m δ| / T) * Real.exp (-|ysrEnergy m δ| / T) := by
    rw [Real.exp_sub, Real.exp_log zero_lt_two, neg_div, Real.exp_neg]
    ring
  rw [hsimp, hnum]
  exact ysrI_entropy_overshoot hE hT

/-- General activation-bump term vanishes in the zero-temperature limit $T \to 0^+$ when
$E > 0$ and $b > 0$. -/
theorem tendsto_activation_bump_nhdsGT_zero {E : ℝ} (a : ℝ) {b : ℝ} (hE : 0 < E) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ (E / T) * Real.exp (-E / T) / (a * Real.exp (-E / T) + b))
      (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun T : ℝ ↦ E / T) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop hE tendsto_inv_nhdsGT_zero
  have hnum : Tendsto (fun T : ℝ ↦ (E / T) * Real.exp (-E / T)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    simpa [Function.comp_def, pow_one, neg_div] using h1
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-E / T)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
    simpa [Function.comp_def, neg_div] using h1
  have hden : Tendsto (fun T : ℝ ↦ a * Real.exp (-E / T) + b) (𝓝[>] 0) (𝓝 b) := by
    simpa using (hexp0.const_mul a).add tendsto_const_nhds
  simpa [Pi.div_def, zero_div] using hnum.div hden hb.ne'

/-- General activation-bump term vanishes in the high-temperature limit $T \to +\infty$ when
$a \ge 0$ and $b > 0$. -/
theorem tendsto_activation_bump_atTop {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ (E / T) * Real.exp (-E / T) / (a * Real.exp (-E / T) + b))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun T : ℝ ↦ E / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexp1 : Tendsto (fun T : ℝ ↦ Real.exp (-E / T)) atTop (𝓝 1) := by
    have hneg : Tendsto (fun T : ℝ ↦ -E / T) atTop (𝓝 0) := by
      simpa [neg_div] using hx.neg
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hneg
  have hnum : Tendsto (fun T : ℝ ↦ (E / T) * Real.exp (-E / T)) atTop (𝓝 0) := by
    simpa using hx.mul hexp1
  have hden : Tendsto (fun T : ℝ ↦ a * Real.exp (-E / T) + b) atTop (𝓝 (a + b)) := by
    simpa using (hexp1.const_mul a).add tendsto_const_nhds
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  simpa [Pi.div_def, zero_div] using hnum.div hden hab

/-- The YSR I activation bump vanishes as $T \to 0^+$ for $E > 0$. -/
theorem ysrI_activation_tendsto_nhdsGT_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun T : ℝ ↦
        (2 * (E / T) * Real.exp (-E / T)) / (1 + 2 * Real.exp (-E / T)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_activation_bump_nhdsGT_zero 2 hE zero_lt_one).const_mul 2
  refine (h.congr fun T ↦ ?_).trans (by simp)
  ring

/-- The YSR I activation bump vanishes as $T \to +\infty$. -/
theorem ysrI_activation_tendsto_atTop (E : ℝ) :
    Tendsto (fun T : ℝ ↦
        (2 * (E / T) * Real.exp (-E / T)) / (1 + 2 * Real.exp (-E / T)))
      atTop (𝓝 0) := by
  have h := (tendsto_activation_bump_atTop (E := E) (a := 2) (b := 1)
    (by norm_num) zero_lt_one).const_mul 2
  refine (h.congr fun T ↦ ?_).trans (by simp)
  ring

/-- In fixed odd-$N$ YSR II ($E_\delta - m < 0$), the activation term vanishes as $T \to +\infty$.
-/
theorem fixedNYsrII_activation_tendsto_atTop (Δ S₁ S₂ S₃ : ℝ) :
    Tendsto (fun T : ℝ ↦
        (Δ / T) * Real.exp (S₂ - Δ / T) /
          (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun T : ℝ ↦ Δ / T) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Δ)).div_atTop tendsto_id
  have hlin : Tendsto (fun T : ℝ ↦ S₂ - Δ / T) atTop (𝓝 S₂) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (S₂ - Δ / T)) atTop (𝓝 (Real.exp S₂)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlin
  have hnum : Tendsto (fun T : ℝ ↦ (Δ / T) * Real.exp (S₂ - Δ / T)) atTop (𝓝 0) := by
    simpa using hdiv.mul hexp
  have hden : Tendsto
      (fun T : ℝ ↦ Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃)
      atTop (𝓝 (Real.exp S₁ + Real.exp S₂ + Real.exp S₃)) :=
    (tendsto_const_nhds.add hexp).add tendsto_const_nhds
  have hpos : Real.exp S₁ + Real.exp S₂ + Real.exp S₃ ≠ 0 := by positivity
  simpa [Pi.div_def, zero_div] using hnum.div hden hpos

/-- In fixed odd-$N$ YSR II ($\Delta = E_\delta - m < 0$), the activation term diverges negatively
($\to -\infty$) as $T \to 0^+$. -/
theorem fixedNYsrII_activation_tendsto_nhdsGT_zero {Δ : ℝ} (hΔ : Δ < 0) (S₁ S₂ S₃ : ℝ) :
    Tendsto (fun T : ℝ ↦
        (Δ / T) * Real.exp (S₂ - Δ / T) /
          (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃))
      (𝓝[>] 0) atBot := by
  have hpos_neg : 0 < -Δ := neg_pos.mpr hΔ
  have hdiv_top : Tendsto (fun T : ℝ ↦ -Δ / T) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop hpos_neg tendsto_inv_nhdsGT_zero
  have hdiv_bot : Tendsto (fun T : ℝ ↦ Δ / T) (𝓝[>] 0) atBot := by
    have h := Filter.tendsto_neg_atTop_atBot.comp hdiv_top
    simpa [Function.comp_def, neg_div] using h
  have hexp_inv : Tendsto (fun T : ℝ ↦ Real.exp (-(S₂ - Δ / T))) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ ↦ S₂ - Δ / T) (𝓝[>] 0) atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.tendsto_atTop.mp hdiv_top (B - S₂)] with T hT
      have hneg : -Δ / T = -(Δ / T) := by ring
      linarith
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlim
  have hweight : Tendsto (fun T : ℝ ↦
      Real.exp (S₂ - Δ / T) / (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃))
      (𝓝[>] 0) (𝓝 1) := by
    have hden_lim : Tendsto (fun T : ℝ ↦
        1 + (Real.exp S₁ + Real.exp S₃) * Real.exp (-(S₂ - Δ / T))) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hexp_inv.const_mul _)
    have hinv := hden_lim.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun T ↦ ?_
    have hexp_pos : 0 < Real.exp (S₂ - Δ / T) := Real.exp_pos _
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
    ring
  rw [Filter.tendsto_atBot]
  intro B
  filter_upwards [Filter.tendsto_atBot.mp hdiv_bot (min (2 * B) (-1)),
    hweight.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with T hT1 hT2
  have hT1a : Δ / T ≤ 2 * B := hT1.trans (min_le_left _ _)
  have hT1b : Δ / T ≤ -1 := hT1.trans (min_le_right _ _)
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (S₂ - Δ / T) /
      (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃) := le_of_lt hT2
  have hw : (Δ / T) * (Real.exp (S₂ - Δ / T) /
      (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃)) ≤ (Δ / T) * (1 / 2) :=
    mul_le_mul_of_nonpos_left hhalf (by linarith)
  have hmul : (Δ / T) *
      (Real.exp (S₂ - Δ / T) / (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃)) =
      (Δ / T) * Real.exp (S₂ - Δ / T) /
        (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃) := by ring
  linarith

/-- For positive gap $E > 0$, weight $a > 0$, and offset $b \ge 0$, the two-tower mixing term
$\ln(a e^{-E/T} + b)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_mixing_term {E a b : ℝ} (hE : 0 < E) (ha : 0 < a) (hb : 0 ≤ b) :
    StrictMonoOn (fun T : ℝ ↦ Real.log (a * Real.exp (-E / T) + b)) (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have hdiv : -E / T₁ < -E / T₂ := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hE hT₁ hlt
  have hexp : a * Real.exp (-E / T₁) + b < a * Real.exp (-E / T₂) + b := by
    linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) ha]
  have hpos1 : 0 < a * Real.exp (-E / T₁) + b := by positivity
  exact Real.log_lt_log hpos1 hexp

/-- For $E > 0$ and $b > 0$, the mixing term $\ln(a e^{-E/T} + b)$ converges to $\ln b$ as
$T \to 0^+$. -/
theorem tendsto_mixing_term_nhdsGT_zero {E : ℝ} (a : ℝ) {b : ℝ} (hE : 0 < E) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ Real.log (a * Real.exp (-E / T) + b)) (𝓝[>] 0) (𝓝 (Real.log b)) := by
  have hx : Tendsto (fun T : ℝ ↦ E / T) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop hE tendsto_inv_nhdsGT_zero
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-E / T)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
  have harg : Tendsto (fun T : ℝ ↦ a * Real.exp (-E / T) + b) (𝓝[>] 0) (𝓝 b) := by
    simpa using (hexp0.const_mul a).add tendsto_const_nhds
  exact (Real.continuousAt_log hb.ne').tendsto.comp harg

/-- For $a + b > 0$, the mixing term $\ln(a e^{-E/T} + b)$ converges to $\ln(a + b)$ as
$T \to +\infty$. -/
theorem tendsto_mixing_term_atTop {E a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun T : ℝ ↦ Real.log (a * Real.exp (-E / T) + b)) atTop (𝓝 (Real.log (a + b))) := by
  have hx : Tendsto (fun T : ℝ ↦ -E / T) atTop (𝓝 0) := by
    simpa [neg_div] using ((tendsto_const_nhds (x := E)).div_atTop tendsto_id).neg
  have hexp1 : Tendsto (fun T : ℝ ↦ Real.exp (-E / T)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hx
  have harg : Tendsto (fun T : ℝ ↦ a * Real.exp (-E / T) + b) atTop (𝓝 (a + b)) := by
    simpa using (hexp1.const_mul a).add tendsto_const_nhds
  exact (Real.continuousAt_log hab.ne').tendsto.comp harg

/-- In fixed odd-$N$ YSR II ($\Delta = E_\delta - m < 0$), the mixing term diverges to $+\infty$
as $T \to 0^+$. -/
theorem fixedNYsrII_mixing_tendsto_nhdsGT_zero {Δ : ℝ} (hΔ : Δ < 0) (S₁ S₂ S₃ : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃))
      (𝓝[>] 0) atTop := by
  have hpos_neg : 0 < -Δ := neg_pos.mpr hΔ
  have hdiv_top : Tendsto (fun T : ℝ ↦ -Δ / T) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop hpos_neg tendsto_inv_nhdsGT_zero
  have harg : Tendsto (fun T : ℝ ↦ Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃)
      (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hexp_top : Tendsto (fun T : ℝ ↦ Real.exp (S₂ - Δ / T)) (𝓝[>] 0) atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [Filter.tendsto_atTop.mp hdiv_top (M - S₂)] with T hT
      have hneg : -Δ / T = -(Δ / T) := by ring
      linarith
    filter_upwards [Filter.tendsto_atTop.mp hexp_top B] with T hT
    linarith [Real.exp_pos S₁, Real.exp_pos S₃]
  exact Real.tendsto_log_atTop.comp harg

/-- In fixed odd-$N$ YSR II, the mixing term approaches $\ln(e^{S_1} + e^{S_2} + e^{S_3})$ as
$T \to +\infty$ (which equals $\ln 2$ for the high-temperature tower entropies). -/
theorem fixedNYsrII_mixing_tendsto_atTop (Δ S₁ S₂ S₃ : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃))
      atTop (𝓝 (Real.log (Real.exp S₁ + Real.exp S₂ + Real.exp S₃))) := by
  have hlin : Tendsto (fun T : ℝ ↦ S₂ - Δ / T) atTop (𝓝 S₂) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := Δ)).div_atTop tendsto_id)
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (S₂ - Δ / T)) atTop (𝓝 (Real.exp S₂)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlin
  have harg : Tendsto (fun T : ℝ ↦ Real.exp S₁ + Real.exp (S₂ - Δ / T) + Real.exp S₃)
      atTop (𝓝 (Real.exp S₁ + Real.exp S₂ + Real.exp S₃)) :=
    (tendsto_const_nhds.add hexp).add tendsto_const_nhds
  have hpos : Real.exp S₁ + Real.exp S₂ + Real.exp S₃ ≠ 0 := by positivity
  exact (Real.continuousAt_log hpos).tendsto.comp harg

end Papers.arxiv_2508_19330

end

end
