module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Temme Coordinate Change, IBP Amplitude Hierarchy, and Asymptotic Coefficients

This module develops the smooth Temme coordinate transformation `t(η) = exp(temmeLogT η)`
inverting `η(λ) = sgn(λ - 1) √(2 (λ - 1 - log λ))` across all `λ ∈ (0, ∞)` (`η ∈ ℝ`), together
with the integration-by-parts amplitude hierarchy `temmeF k`, `temmeG k`, inverse-Gamma power
series coefficients `temmeInvGammaCoeff`, and globally bounded `C^∞` uniform asymptotic
coefficients `temmeCoeff j : ℝ → ℝ` supporting Appendix A, Lemma `Q representation` of Offer
Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2511_12654.temmeEta`, `Papers.arxiv_2511_12654.temmeRemainder`,
  `Papers.arxiv_2511_12654.q_temme_representation`: Temme deviation map, remainder, and
  corrected `erfc` representation.
* `Papers.arxiv_2511_12654.temmeLogT`, `Papers.arxiv_2511_12654.temmeT`: smooth inverse of
  the Temme deviation variable on `ℝ`.
* `Papers.arxiv_2511_12654.temmeF`, `Papers.arxiv_2511_12654.temmeG`,
  `Papers.arxiv_2511_12654.temmeInvGammaCoeff`: repeated integration-by-parts hierarchy and
  Stirling inverse coefficients.
* `Papers.arxiv_2511_12654.temmeCoeff`, `Papers.arxiv_2511_12654.temmeCoeff_zero_eq`,
  `Papers.arxiv_2511_12654.temmeCoeff_zero_at_zero`,
  `Papers.arxiv_2511_12654.contDiff_temmeCoeff`,
  `Papers.arxiv_2511_12654.temmeCoeff_bounded`: globally bounded `C^∞` uniform asymptotic
  coefficients `c_j(η)` for all `j : ℕ`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Interval

namespace Papers.arxiv_2511_12654

/-! ### 1. Temme Deviation Map, Smooth Log-Inverse, and `C^∞` Regularity -/

/-- Temme's signed distance variable
`η(λ) = sgn(λ - 1) * √(2 (λ - 1 - log λ))` for `λ > 0`. -/
@[expose] def temmeEta (lam : ℝ) : ℝ :=
  if lam = 1 then 0 else (lam - 1) * Real.sqrt (2 * (lam - 1 - Real.log lam) / (lam - 1) ^ 2)

/-- Unfolding lemma for `temmeEta`. -/
theorem temmeEta_def (lam : ℝ) :
    temmeEta lam =
      if lam = 1 then 0
      else (lam - 1) * Real.sqrt (2 * (lam - 1 - Real.log lam) / (lam - 1) ^ 2) :=
  rfl

/-- At `λ = 1`, `temmeEta 1 = 0`. -/
@[simp]
theorem temmeEta_one : temmeEta 1 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma sub_one_sub_log_nonneg {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ lam - 1 - Real.log lam := by
  linarith [Real.log_le_sub_one_of_pos hlam]

private lemma sub_one_sub_log_pos {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) :
    0 < lam - 1 - Real.log lam := by
  have hlog_ne : Real.log lam ≠ 0 := Real.log_ne_zero.mpr ⟨hlam.ne', hne, by linarith⟩
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hlam] at hlt
  linarith

/-- Quadratic identity `(1 / 2) * a * temmeEta lam ^ 2 = a * (lam - 1 - Real.log lam)`
for `lam > 0`. -/
theorem temmeEta_sq_mul_half {a lam : ℝ} (hlam : 0 < lam) :
    (1 / 2) * a * (temmeEta lam) ^ 2 = a * (lam - 1 - Real.log lam) := by
  by_cases h1 : lam = 1
  · subst h1; simp
  · rw [temmeEta_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1, mul_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (sub_one_sub_log_nonneg hlam))
        (sq_nonneg _))]
    have hne : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h1)
    field_simp [hne]

/-- Positivity of `temmeEta lam` for `1 < lam`. -/
theorem temmeEta_pos_of_one_lt {lam : ℝ} (hlam : 1 < lam) : 0 < temmeEta lam := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  rw [temmeEta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam.ne']
  exact mul_pos (sub_pos.mpr hlam) (Real.sqrt_pos.mpr (div_pos
    (mul_pos two_pos (sub_one_sub_log_pos hpos hlam.ne')) (sq_pos_of_pos (sub_pos.mpr hlam))))

/-- Formula `temmeEta lam = -√(2 * (lam - 1 - log lam))` for `0 < lam ≤ 1`. -/
theorem temmeEta_eq_neg_sqrt_of_le_one {lam : ℝ} (hpos : 0 < lam) (hlam : lam ≤ 1) :
    temmeEta lam = -Real.sqrt (2 * (lam - 1 - Real.log lam)) := by
  rcases hlam.eq_or_lt with rfl | hlt
  · simp
  · have hsub : 0 < 1 - lam := sub_pos.mpr hlt
    rw [temmeEta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      show (lam - 1) ^ 2 = (1 - lam) ^ 2 by ring,
      Real.sqrt_div (mul_nonneg zero_le_two (sub_one_sub_log_nonneg hpos)),
      Real.sqrt_sq hsub.le]
    field_simp [hsub.ne']
    ring

/-- Temme remainder term `R_a(η) = Q(a, z) - (1 / 2) * erfc (η * √(a / 2))`. -/
@[expose] def temmeRemainder (a z : ℝ) : ℝ :=
  Real.regularizedUpperGamma a z -
    (1 / 2) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2))

/-- Unfolding lemma for `temmeRemainder`. -/
theorem temmeRemainder_def (a z : ℝ) :
    temmeRemainder a z =
      Real.regularizedUpperGamma a z -
        (1 / 2) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2)) :=
  rfl

/-- Corrected Temme representation `Q(a, z) = (1 / 2) * erfc (η * √(a / 2)) + R_a(η)`. -/
theorem q_temme_representation (a z : ℝ) :
    Real.regularizedUpperGamma a z =
      (1 / 2) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2)) + temmeRemainder a z := by
  rw [temmeRemainder_def]; ring

private def temmeJLog (u : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * Real.exp (θ * u)

private def expDivSubOne (u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, Real.exp (θ * u)

private def etaOfLog (u : ℝ) : ℝ :=
  u * Real.sqrt (temmeJLog u)

private lemma temmeJLog_pos (u : ℝ) : 0 < temmeJLog u := by
  dsimp only [temmeJLog]
  refine mul_pos two_pos ?_
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  · exact (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * Real.exp (θ * u)).continuousOn
  · intro θ hθ
    exact mul_nonneg (sub_nonneg.mpr hθ.2) (Real.exp_pos _).le

private lemma expDivSubOne_pos (u : ℝ) : 0 < expDivSubOne u := by
  dsimp only [expDivSubOne]
  exact intervalIntegral.integral_pos zero_lt_one
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (θ * u)).continuousOn
    (fun θ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, by positivity⟩

private lemma temmeJLog_zero : temmeJLog 0 = 1 := by
  dsimp only [temmeJLog]
  have heq : (fun θ : ℝ ↦ (1 - θ) * Real.exp (θ * 0)) = fun θ ↦ 1 - θ := by
    ext θ; simp
  have h1 : ∫ θ in (0 : ℝ)..1, (1 - θ) = (1 / 2 : ℝ) := by
    let F : ℝ → ℝ := fun θ ↦ θ - θ ^ 2 / 2
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - θ) θ := fun θ _ ↦
      ((hasDerivAt_id' θ).sub ((hasDerivAt_pow 2 θ).div_const 2)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - θ).intervalIntegrable 0 1)
    dsimp only [F] at hftc
    rw [hftc]; norm_num
  rw [heq, h1]; norm_num

private lemma expDivSubOne_zero : expDivSubOne 0 = 1 := by
  dsimp only [expDivSubOne]
  have heq : (fun θ : ℝ ↦ Real.exp (θ * 0)) = fun _ ↦ (1 : ℝ) := by
    ext θ; simp
  rw [heq, intervalIntegral.integral_const]
  norm_num

private lemma mul_expDivSubOne (u : ℝ) : u * expDivSubOne u = Real.exp u - 1 := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp (t * u) / u) (Real.exp (θ * u)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * u) u θ := by simpa using (hasDerivAt_id' θ).mul_const u
      exact ((h1.exp).div_const u).congr_deriv (by field_simp [hu])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (θ * u)).intervalIntegrable 0 1)
    dsimp only [expDivSubOne]
    rw [hftc, one_mul, zero_mul, Real.exp_zero]
    field_simp [hu]

private lemma two_mul_exp_sub_one_sub_eq (u : ℝ) :
    2 * (Real.exp u - 1 - u) = u ^ 2 * temmeJLog u := by
  by_cases hu : u = 0
  · subst hu; simp
  · let F : ℝ → ℝ := fun θ ↦ ((1 - θ) * u + 1) * Real.exp (θ * u)
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - θ) * u ^ 2 * Real.exp (θ * u)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + 1) (-u) θ := by
        simpa using ((((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)).mul_const u).add_const
          (1 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) (Real.exp (θ * u) * u) θ := by
        simpa using (hasDerivAt_id' θ).mul_const u |>.exp
      exact (h1.mul h2).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * u ^ 2 * Real.exp (θ * u)).intervalIntegrable
        0 1)
    have hmul :
        ∫ θ in (0 : ℝ)..1, (1 - θ) * u ^ 2 * Real.exp (θ * u) =
          u ^ 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * Real.exp (θ * u) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    dsimp only [F] at hftc
    rw [hmul, one_mul, zero_mul, Real.exp_zero] at hftc
    dsimp only [temmeJLog]
    linarith

private lemma etaOfLog_eq_temmeEta_exp (u : ℝ) : etaOfLog u = temmeEta (Real.exp u) := by
  by_cases hu : u = 0
  · subst hu; simp [etaOfLog]
  · have hene : Real.exp u ≠ 1 := by simpa [Real.exp_eq_one_iff] using hu
    rw [etaOfLog, temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hene), Real.log_exp]
    have h2 := two_mul_exp_sub_one_sub_eq u
    have hdiv : 2 * (Real.exp u - 1 - u) / (Real.exp u - 1) ^ 2 =
        (u / (Real.exp u - 1)) ^ 2 * temmeJLog u := by
      rw [h2, div_pow]; ring
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hexp : Real.exp u - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt)
      rw [abs_of_neg hlt, abs_of_neg hexp]
      field_simp [hexp.ne]
    · have hexp : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)
      rw [abs_of_pos hgt, abs_of_pos hexp]
      field_simp [hexp.ne]

private lemma contDiff_temmeJLog : ContDiff ℝ ∞ temmeJLog := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) * Real.exp (p.2 * p.1)
  have hF : ContDiffOn ℝ ∞ F univ := (by fun_prop : ContDiff ℝ ∞ F).contDiffOn
  have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ trivial)
  have hcont : ContDiff ℝ ∞ fun u : ℝ ↦ ∫ θ in (0 : ℝ)..1, (1 - θ) * Real.exp (θ * u) := by
    rw [← contDiffOn_univ]
    refine hint.congr fun u _ ↦ ?_
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp [F]
  exact contDiff_const.mul hcont

private lemma contDiff_expDivSubOne : ContDiff ℝ ∞ expDivSubOne := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.2 * p.1)
  have hF : ContDiffOn ℝ ∞ F univ := (by fun_prop : ContDiff ℝ ∞ F).contDiffOn
  have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ trivial)
  rw [← contDiffOn_univ]
  refine hint.congr fun x _ ↦ ?_
  dsimp only [expDivSubOne]
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  simp [F]

private lemma contDiff_etaOfLog : ContDiff ℝ ∞ etaOfLog :=
  contDiff_id.mul (ContDiff.sqrt contDiff_temmeJLog fun u ↦ (temmeJLog_pos u).ne')

private lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x)| ≤ x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by decide)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum, sq_abs] at hb
  calc |Real.exp x - (1 + x)|
      ≤ x ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) := hb
    _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg x)
    _ = x ^ 2 := mul_one _

private lemma hasDerivAt_temmeJLog_zero : HasDerivAt temmeJLog (1 / 3) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 (c / 2), lt_min zero_lt_one (half_pos hc), fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu
  have hu1 : |u| ≤ 1 := (hu.trans_le (min_le_left _ _)).le
  have huc : 2 * |u| ≤ c := by linarith [hu.trans_le (min_le_right _ _)]
  have hlin :
      2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * (1 + θ * u) = 1 + u * (1 / 3 : ℝ) := by
    let G : ℝ → ℝ := fun θ ↦ θ + (u - 1) * θ ^ 2 / 2 - u * θ ^ 3 / 3
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G ((1 - θ) * (1 + θ * u)) θ := fun θ _ ↦ by
      have hd1 := hasDerivAt_id' θ
      have hd2 := ((hasDerivAt_pow 2 θ).const_mul (u - 1)).div_const 2
      have hd3 := ((hasDerivAt_pow 3 θ).const_mul u).div_const 3
      exact ((hd1.add hd2).sub hd3).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * (1 + θ * u)).intervalIntegrable 0 1)
    dsimp only [G] at hftc
    rw [hftc]
    ring
  have hsub :
      temmeJLog (0 + u) - temmeJLog 0 - u • (1 / 3 : ℝ) =
        2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * (Real.exp (θ * u) - (1 + θ * u)) := by
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * Real.exp (θ * u)) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * Real.exp (θ * u)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * (1 + θ * u)) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * (1 + θ * u)).intervalIntegrable 0 1
    have heq : (fun θ : ℝ ↦ (1 - θ) * (Real.exp (θ * u) - (1 + θ * u))) =
        fun θ ↦ (1 - θ) * Real.exp (θ * u) - (1 - θ) * (1 + θ * u) := by
      ext θ; ring
    calc temmeJLog (0 + u) - temmeJLog 0 - u • (1 / 3 : ℝ)
        = temmeJLog u - (1 + u * (1 / 3 : ℝ)) := by
          rw [zero_add, temmeJLog_zero, smul_eq_mul]; ring
      _ = 2 * (∫ θ in (0 : ℝ)..1, (1 - θ) * Real.exp (θ * u)) -
            2 * (∫ θ in (0 : ℝ)..1, (1 - θ) * (1 + θ * u)) := by rw [← hlin, temmeJLog]
      _ = 2 * ((∫ θ in (0 : ℝ)..1, (1 - θ) * Real.exp (θ * u)) -
            (∫ θ in (0 : ℝ)..1, (1 - θ) * (1 + θ * u))) := by ring
      _ = 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * (Real.exp (θ * u) - (1 + θ * u)) := by
          rw [← intervalIntegral.integral_sub hi1 hi2, ← heq]
  have hint_bd :
      ‖∫ θ in (0 : ℝ)..1, (1 - θ) * (Real.exp (θ * u) - (1 + θ * u))‖ ≤ u ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := u ^ 2) (f := fun θ : ℝ ↦ (1 - θ) * (Real.exp (θ * u) - (1 + θ * u))) fun θ hθ ↦ ?_
    · simpa using h1
    · rw [uIoc_of_le zero_le_one] at hθ
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ≤ 1 := hθ.2
      have h1θ : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      have hθu : |θ * u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hθ0]
        exact (mul_le_of_le_one_left (abs_nonneg u) hθ1).trans hu1
      have hθsq : (θ * u) ^ 2 ≤ u ^ 2 := by
        have hθ_sq : θ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      rw [Real.norm_eq_abs, abs_mul]
      calc |1 - θ| * |Real.exp (θ * u) - (1 + θ * u)|
          ≤ 1 * (θ * u) ^ 2 :=
            mul_le_mul h1θ (abs_exp_sub_one_sub_le hθu) (abs_nonneg _) zero_le_one
        _ ≤ u ^ 2 := by linarith
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  calc 2 * |∫ θ in (0 : ℝ)..1, (1 - θ) * (Real.exp (θ * u) - (1 + θ * u))|
      ≤ 2 * u ^ 2 := by simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hint_bd two_pos.le
    _ = (2 * |u|) * |u| := by rw [← sq_abs]; ring
    _ ≤ c * |u| := mul_le_mul_of_nonneg_right huc (abs_nonneg u)

private lemma hasDerivAt_expDivSubOne_zero : HasDerivAt expDivSubOne (1 / 2) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 c, lt_min zero_lt_one hc, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu
  have hu1 : |u| ≤ 1 := (hu.trans_le (min_le_left _ _)).le
  have huc : |u| ≤ c := (hu.trans_le (min_le_right _ _)).le
  have hlin : ∫ θ in (0 : ℝ)..1, (1 + θ * u) = 1 + u * (1 / 2 : ℝ) := by
    let G : ℝ → ℝ := fun θ ↦ θ + u * θ ^ 2 / 2
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt G (1 + θ * u) θ := fun θ _ ↦
      ((hasDerivAt_id' θ).add (((hasDerivAt_pow 2 θ).const_mul u).div_const 2)).congr_deriv
        (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 + θ * u).intervalIntegrable 0 1)
    dsimp only [G] at hftc
    rw [hftc]
    ring
  have hsub :
      expDivSubOne (0 + u) - expDivSubOne 0 - u • (1 / 2 : ℝ) =
        ∫ θ in (0 : ℝ)..1, (Real.exp (θ * u) - (1 + θ * u)) := by
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (θ * u)) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (θ * u)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ 1 + θ * u) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ ↦ 1 + θ * u).intervalIntegrable 0 1
    calc expDivSubOne (0 + u) - expDivSubOne 0 - u • (1 / 2 : ℝ)
        = expDivSubOne u - (1 + u * (1 / 2 : ℝ)) := by
          rw [zero_add, expDivSubOne_zero, smul_eq_mul]; ring
      _ = (∫ θ in (0 : ℝ)..1, Real.exp (θ * u)) - ∫ θ in (0 : ℝ)..1, (1 + θ * u) := by
          rw [← hlin, expDivSubOne]
      _ = ∫ θ in (0 : ℝ)..1, (Real.exp (θ * u) - (1 + θ * u)) := by
          rw [← intervalIntegral.integral_sub hi1 hi2]
  have hint_bd : ‖∫ θ in (0 : ℝ)..1, (Real.exp (θ * u) - (1 + θ * u))‖ ≤ u ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := u ^ 2) (f := fun θ : ℝ ↦ Real.exp (θ * u) - (1 + θ * u)) fun θ hθ ↦ ?_
    · simpa using h1
    · rw [uIoc_of_le zero_le_one] at hθ
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ≤ 1 := hθ.2
      have hθu : |θ * u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hθ0]
        exact (mul_le_of_le_one_left (abs_nonneg u) hθ1).trans hu1
      have hθsq : (θ * u) ^ 2 ≤ u ^ 2 := by
        have hθ_sq : θ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      rw [Real.norm_eq_abs]
      exact (abs_exp_sub_one_sub_le hθu).trans hθsq
  rw [hsub]
  calc ‖∫ θ in (0 : ℝ)..1, (Real.exp (θ * u) - (1 + θ * u))‖
      ≤ u ^ 2 := hint_bd
    _ = |u| * |u| := by rw [← sq_abs]; ring
    _ ≤ c * ‖u‖ := by simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right huc (abs_nonneg u)

private lemma hasDerivAt_etaOfLog (u : ℝ) :
    HasDerivAt etaOfLog (expDivSubOne u / Real.sqrt (temmeJLog u)) u := by
  have hd : HasDerivAt etaOfLog (deriv etaOfLog u) u :=
    (contDiff_etaOfLog.differentiable (by simp) u).hasDerivAt
  have hcont_deriv : Continuous (deriv etaOfLog) :=
    contDiff_etaOfLog.continuous_deriv (by simp)
  have hcont_rhs : Continuous fun x : ℝ ↦ expDivSubOne x / Real.sqrt (temmeJLog x) :=
    contDiff_expDivSubOne.continuous.div
      (ContDiff.sqrt contDiff_temmeJLog fun x ↦ (temmeJLog_pos x).ne').continuous
      fun x ↦ (Real.sqrt_pos.mpr (temmeJLog_pos x)).ne'
  have h_eq_ne : ∀ x : ℝ, x ≠ 0 → deriv etaOfLog x = expDivSubOne x / Real.sqrt (temmeJLog x) := by
    intro x hx
    have hsq : ∀ t : ℝ, (1 / 2 : ℝ) * (etaOfLog t) ^ 2 = Real.exp t - 1 - t := fun t ↦ by
      dsimp only [etaOfLog]
      rw [mul_pow, Real.sq_sqrt (temmeJLog_pos t).le, ← two_mul_exp_sub_one_sub_eq t]
      ring
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (etaOfLog t) ^ 2)
        (etaOfLog x * deriv etaOfLog x) x := by
      have hx' := (contDiff_etaOfLog.differentiable (by simp) x).hasDerivAt
      simpa using ((hx'.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp x - 1) x :=
      ((((Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ))).sub
        (hasDerivAt_id' x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have huniq := (hd_lhs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hsq t).symm)).unique
      hd_rhs
    rw [← mul_expDivSubOne x] at huniq
    dsimp only [etaOfLog] at huniq
    have hrt_ne : Real.sqrt (temmeJLog x) ≠ 0 := (Real.sqrt_pos.mpr (temmeJLog_pos x)).ne'
    calc deriv etaOfLog x
        = (x * Real.sqrt (temmeJLog x) * deriv etaOfLog x) /
            (x * Real.sqrt (temmeJLog x)) := by field_simp [hx, hrt_ne]
      _ = (x * expDivSubOne x) / (x * Real.sqrt (temmeJLog x)) := by rw [huniq]
      _ = expDivSubOne x / Real.sqrt (temmeJLog x) := by field_simp [hx, hrt_ne]
  have hdense : Dense {x : ℝ | x ≠ 0} := by
    rw [dense_iff_closure_eq]
    exact (dense_compl_singleton (0 : ℝ)).closure_eq
  have heq : deriv etaOfLog u = expDivSubOne u / Real.sqrt (temmeJLog u) :=
    congrFun (hcont_deriv.ext_on hdense hcont_rhs fun x hx ↦ h_eq_ne x hx) u
  exact heq ▸ hd

private lemma strictMono_etaOfLog : StrictMono etaOfLog := by
  refine strictMono_of_deriv_pos fun u ↦ ?_
  rw [(hasDerivAt_etaOfLog u).deriv]
  exact div_pos (expDivSubOne_pos u) (Real.sqrt_pos.mpr (temmeJLog_pos u))

private lemma tendsto_etaOfLog_atTop : Tendsto etaOfLog atTop atTop := by
  have hkl : Tendsto (fun u : ℝ ↦ Real.exp u - 1 - u) atTop atTop := by
    have hlin : Tendsto (fun u : ℝ ↦ u - 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' _ (eventually_ge_atTop (4 : ℝ) |>.mono fun u hu ↦ ?_) hlin
    have h2 : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.pow_div_factorial_le_exp u (by linarith : 0 ≤ u) 2
      simpa [Nat.factorial] using h
    nlinarith
  have hsq : Tendsto (fun u : ℝ ↦ etaOfLog u ^ 2) atTop atTop := by
    have heq : (fun u : ℝ ↦ etaOfLog u ^ 2) = fun u : ℝ ↦ 2 * (Real.exp u - 1 - u) := by
      ext u; dsimp only [etaOfLog]
      rw [mul_pow, Real.sq_sqrt (temmeJLog_pos u).le, ← two_mul_exp_sub_one_sub_eq u]
    rw [heq]
    exact hkl.const_mul_atTop two_pos
  rw [tendsto_atTop_atTop] at hsq ⊢
  intro b
  obtain ⟨u₀, hu₀⟩ := hsq ((max b 0) ^ 2)
  refine ⟨max u₀ 0, fun u hu ↦ ?_⟩
  have hu_nn : 0 ≤ u := (le_max_right _ _).trans hu
  have he_nn : 0 ≤ etaOfLog u := mul_nonneg hu_nn (Real.sqrt_nonneg _)
  have hsq_u := hu₀ u ((le_max_left _ _).trans hu)
  nlinarith [le_max_left b 0, le_max_right b 0]

private lemma tendsto_etaOfLog_atBot : Tendsto etaOfLog atBot atBot := by
  have hkl : Tendsto (fun u : ℝ ↦ Real.exp u - 1 - u) atBot atTop := by
    have hlin : Tendsto (fun u : ℝ ↦ -u - 1) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun u ↦ ?_) hlin
    linarith [Real.exp_pos u]
  have hsq : Tendsto (fun u : ℝ ↦ etaOfLog u ^ 2) atBot atTop := by
    have heq : (fun u : ℝ ↦ etaOfLog u ^ 2) = fun u : ℝ ↦ 2 * (Real.exp u - 1 - u) := by
      ext u; dsimp only [etaOfLog]
      rw [mul_pow, Real.sq_sqrt (temmeJLog_pos u).le, ← two_mul_exp_sub_one_sub_eq u]
    rw [heq]
    exact hkl.const_mul_atTop two_pos
  rw [tendsto_atBot_atBot]
  intro b
  obtain ⟨u₀, hu₀⟩ := tendsto_atBot_atTop.mp hsq ((max (-b) 0) ^ 2)
  refine ⟨min u₀ 0, fun u hu ↦ ?_⟩
  have hu_np : u ≤ 0 := hu.trans (min_le_right _ _)
  have he_np : etaOfLog u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu_np (Real.sqrt_nonneg _)
  have hsq_u := hu₀ u (hu.trans (min_le_left _ _))
  nlinarith [le_max_left (-b) 0, le_max_right (-b) 0]

private lemma exists_etaOfLog_eq (s : ℝ) : ∃! u : ℝ, etaOfLog u = s := by
  obtain ⟨a, ha⟩ := (tendsto_etaOfLog_atBot.eventually (eventually_le_atBot s)).exists
  obtain ⟨b, hb⟩ := (tendsto_etaOfLog_atTop.eventually (eventually_ge_atTop s)).exists
  obtain ⟨c, hcs⟩ :=
    intermediate_value_univ₂ contDiff_etaOfLog.continuous continuous_const ha hb
  exact ⟨c, hcs, fun _ h ↦ strictMono_etaOfLog.injective (h.trans hcs.symm)⟩

/-- Smooth inverse `s ↦ log λ(s)` of the Temme coordinate map on `ℝ`. -/
def temmeLogT (s : ℝ) : ℝ :=
  Classical.choose (exists_etaOfLog_eq s).exists

/-- Smooth inverse `s ↦ λ(s) = exp (temmeLogT s)` of the Temme coordinate map on `ℝ`. -/
def temmeT (s : ℝ) : ℝ :=
  Real.exp (temmeLogT s)

/-- Unfolding lemma for `temmeT`. -/
theorem temmeT_def (s : ℝ) : temmeT s = Real.exp (temmeLogT s) := by
  dsimp only [temmeT]

private lemma etaOfLog_temmeLogT (s : ℝ) : etaOfLog (temmeLogT s) = s :=
  Classical.choose_spec (exists_etaOfLog_eq s).exists

private lemma temmeLogT_etaOfLog (u : ℝ) : temmeLogT (etaOfLog u) = u :=
  strictMono_etaOfLog.injective (etaOfLog_temmeLogT (etaOfLog u))

/-- Identity `temmeLogT (temmeEta lam) = Real.log lam` for `lam > 0`. -/
theorem temmeLogT_temmeEta {lam : ℝ} (hlam : 0 < lam) :
    temmeLogT (temmeEta lam) = Real.log lam := by
  nth_rw 1 [← Real.exp_log hlam]
  rw [← etaOfLog_eq_temmeEta_exp, temmeLogT_etaOfLog]

/-- Image of `Ioi (temmeEta x)` under `temmeLogT` equals `Ioi (Real.log x)` for `x > 0`. -/
theorem temmeLogT_image_Ioi_temmeEta {x : ℝ} (hx : 0 < x) :
    temmeLogT '' Ioi (temmeEta x) = Ioi (Real.log x) := by
  have hη : temmeLogT (temmeEta x) = Real.log x := temmeLogT_temmeEta hx
  ext u; constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_Ioi, ← hη]
    have h1 : etaOfLog (temmeLogT (temmeEta x)) < etaOfLog (temmeLogT s) := by
      simpa [etaOfLog_temmeLogT] using hs
    by_contra hle
    exact (strictMono_etaOfLog.monotone (not_lt.mp hle)).not_gt h1
  · intro hu
    refine ⟨etaOfLog u, ?_, temmeLogT_etaOfLog u⟩
    rw [mem_Ioi] at hu ⊢
    have h1 : x < Real.exp u := by
      simpa [Real.exp_log hx] using Real.exp_lt_exp.mpr hu
    calc temmeEta x = etaOfLog (Real.log x) := by rw [etaOfLog_eq_temmeEta_exp, Real.exp_log hx]
      _ < etaOfLog u := strictMono_etaOfLog hu

/-- Bijectivity of `temmeLogT` on `ℝ` (`temmeLogT '' univ = univ`). -/
theorem temmeLogT_image_univ : temmeLogT '' univ = univ := by
  ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨etaOfLog u, trivial, temmeLogT_etaOfLog u⟩⟩

/-- Injectivity of `temmeLogT`. -/
theorem injective_temmeLogT : Function.Injective temmeLogT := fun s₁ s₂ h ↦ by
  have h' := congrArg etaOfLog h
  simpa [etaOfLog_temmeLogT] using h'

private lemma temmeLogT_zero : temmeLogT 0 = 0 := by
  simpa [etaOfLog] using temmeLogT_etaOfLog 0

/-- Positivity `0 < temmeT s` for all `s : ℝ`. -/
theorem temmeT_pos (s : ℝ) : 0 < temmeT s := by
  rw [temmeT_def]; exact Real.exp_pos _

private lemma temmeT_zero : temmeT 0 = 1 := by simp [temmeT, temmeLogT_zero]

private lemma temmeT_ne_one_iff {s : ℝ} : temmeT s ≠ 1 ↔ s ≠ 0 := by
  rw [ne_eq, ne_eq, temmeT, Real.exp_eq_one_iff]
  constructor
  · intro h hs; apply h; rw [hs, temmeLogT_zero]
  · intro h hu; apply h; rw [← etaOfLog_temmeLogT s, hu]; simp [etaOfLog]

private lemma strictMono_temmeLogT : StrictMono temmeLogT := fun s₁ s₂ hlt ↦ by
  by_contra hle
  have h1 := strictMono_etaOfLog.monotone (not_lt.mp hle)
  rw [etaOfLog_temmeLogT s₂, etaOfLog_temmeLogT s₁] at h1
  linarith

private lemma strictMono_temmeT : StrictMono temmeT :=
  Real.exp_strictMono.comp strictMono_temmeLogT

/-- Exponential KL identity `Real.exp (temmeLogT s) - 1 - temmeLogT s = (1 / 2) * s ^ 2`. -/
theorem temmeT_sub_one_sub_log (s : ℝ) :
    Real.exp (temmeLogT s) - 1 - temmeLogT s = (1 / 2) * s ^ 2 := by
  calc Real.exp (temmeLogT s) - 1 - temmeLogT s
      = (1 / 2 : ℝ) * ((temmeLogT s) ^ 2 * temmeJLog (temmeLogT s)) := by
        rw [← two_mul_exp_sub_one_sub_eq]; ring
    _ = (1 / 2 : ℝ) * etaOfLog (temmeLogT s) ^ 2 := by
        dsimp only [etaOfLog]; rw [mul_pow, Real.sq_sqrt (temmeJLog_pos _).le]
    _ = (1 / 2) * s ^ 2 := by rw [etaOfLog_temmeLogT]

private lemma contDiff_temmeLogT : ContDiff ℝ ∞ temmeLogT := by
  rw [contDiff_iff_contDiffAt]
  intro s
  set u := temmeLogT s
  have hu : etaOfLog u = s := etaOfLog_temmeLogT s
  set c : ℝ := expDivSubOne u / Real.sqrt (temmeJLog u)
  have hc_pos : 0 < c := div_pos (expDivSubOne_pos u) (Real.sqrt_pos.mpr (temmeJLog_pos u))
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [hc_pos.ne'])
    (fun y ↦ by simp [hc_pos.ne'])
  have hf' : HasFDerivAt etaOfLog (e : ℝ →L[ℝ] ℝ) u := by
    have hd := (hasDerivAt_etaOfLog u).hasFDerivAt
    convert hd using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [e, mul_comm, c]
  have hf_cd : ContDiffAt ℝ ∞ etaOfLog u := contDiff_etaOfLog.contDiffAt
  have hloc_cd : ContDiffAt ℝ ∞ (hf_cd.localInverse hf' (by simp)) s :=
    hu ▸ hf_cd.to_localInverse hf' (by simp)
  have hright := (hf_cd.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse
  rw [hu] at hright
  have heq : hf_cd.localInverse hf' (by simp) =ᶠ[𝓝 s] temmeLogT := by
    refine hright.mono fun y hy ↦ ?_
    exact strictMono_etaOfLog.injective (hy.trans (etaOfLog_temmeLogT y).symm)
  exact hloc_cd.congr_of_eventuallyEq heq.symm

private lemma contDiff_temmeT : ContDiff ℝ ∞ temmeT :=
  Real.contDiff_exp.comp contDiff_temmeLogT

/-! ### 2. Temme IBP Amplitude Hierarchy and Global Boundedness -/

/-- Recursive integration-by-parts amplitude sequence `f_k(η)` in Temme's uniform expansion. -/
def temmeF : ℕ → ℝ → ℝ
  | 0 => fun s ↦ Real.sqrt (temmeJLog (temmeLogT s)) / expDivSubOne (temmeLogT s)
  | k + 1 => fun s ↦ deriv (fun y ↦ ∫ θ in (0 : ℝ)..1, deriv (temmeF k) (θ * y)) s

/-- Difference quotient amplitude sequence `g_k(η) = (f_k(η) - f_k(0)) / η`. -/
def temmeG (k : ℕ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, deriv (temmeF k) (θ * s)

/-- Unfolding lemma for `temmeG`. -/
theorem temmeG_def (k : ℕ) (s : ℝ) :
    temmeG k s = ∫ θ in (0 : ℝ)..1, deriv (temmeF k) (θ * s) := by
  dsimp only [temmeG]

private lemma temmeF_succ_eq (k : ℕ) : temmeF (k + 1) = deriv (temmeG k) := rfl

/-- Normalization `temmeF 0 0 = 1`. -/
@[simp]
theorem temmeF_zero_at_zero : temmeF 0 0 = 1 := by
  simp [temmeF, temmeLogT_zero, temmeJLog_zero, expDivSubOne_zero]

/-- Positivity `0 < temmeF 0 s` for all `s : ℝ`. -/
theorem temmeF_zero_pos (s : ℝ) : 0 < temmeF 0 s :=
  div_pos (Real.sqrt_pos.mpr (temmeJLog_pos _)) (expDivSubOne_pos _)

/-- Derivative of `temmeLogT` equals `temmeF 0`. -/
theorem hasDerivAt_temmeLogT (s : ℝ) : HasDerivAt temmeLogT (temmeF 0 s) s := by
  have hd : HasDerivAt temmeLogT (deriv temmeLogT s) s :=
    (contDiff_temmeLogT.differentiable (by simp) s).hasDerivAt
  have hcomp := (hasDerivAt_etaOfLog (temmeLogT s)).comp s hd
  have h1 := (hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (etaOfLog_temmeLogT x).symm)).unique (hasDerivAt_id' s)
  have hJ_ne : Real.sqrt (temmeJLog (temmeLogT s)) ≠ 0 :=
    (Real.sqrt_pos.mpr (temmeJLog_pos _)).ne'
  have hE_ne : expDivSubOne (temmeLogT s) ≠ 0 := (expDivSubOne_pos _).ne'
  have hdv : deriv temmeLogT s = temmeF 0 s := by
    dsimp only [temmeF]
    calc deriv temmeLogT s
        = (expDivSubOne (temmeLogT s) / Real.sqrt (temmeJLog (temmeLogT s)) *
            deriv temmeLogT s) * (Real.sqrt (temmeJLog (temmeLogT s)) /
            expDivSubOne (temmeLogT s)) := by field_simp [hJ_ne, hE_ne]
      _ = 1 * (Real.sqrt (temmeJLog (temmeLogT s)) / expDivSubOne (temmeLogT s)) := by rw [h1]
      _ = Real.sqrt (temmeJLog (temmeLogT s)) / expDivSubOne (temmeLogT s) := one_mul _
  exact hdv ▸ hd

private lemma temmeF_zero_of_ne {s : ℝ} (hs : s ≠ 0) :
    temmeF 0 s = s / (temmeT s - 1) := by
  have hu : temmeLogT s ≠ 0 := fun h ↦ by
    apply hs; rw [← etaOfLog_temmeLogT s, h]; simp [etaOfLog]
  have hmul := mul_expDivSubOne (temmeLogT s)
  have heta : s = temmeLogT s * Real.sqrt (temmeJLog (temmeLogT s)) :=
    (etaOfLog_temmeLogT s).symm
  have hE_ne : expDivSubOne (temmeLogT s) ≠ 0 := (expDivSubOne_pos _).ne'
  dsimp only [temmeF, temmeT]
  calc Real.sqrt (temmeJLog (temmeLogT s)) / expDivSubOne (temmeLogT s)
      = (temmeLogT s * Real.sqrt (temmeJLog (temmeLogT s))) /
          (temmeLogT s * expDivSubOne (temmeLogT s)) := by
        field_simp [hu, hE_ne]
    _ = s / (Real.exp (temmeLogT s) - 1) := by rw [← heta, hmul]

private lemma hasDerivAt_temmeT_of_ne {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt temmeT (s * temmeT s / (temmeT s - 1)) s := by
  have h := (Real.hasDerivAt_exp (temmeLogT s)).comp s (hasDerivAt_temmeLogT s)
  refine h.congr_deriv ?_
  change Real.exp (temmeLogT s) * temmeF 0 s = s * temmeT s / (temmeT s - 1)
  rw [temmeF_zero_of_ne hs, temmeT]
  ring

private lemma contDiff_divDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..1, deriv h (θ * s)) := by
  have hd_cd : ContDiff ℝ ∞ (deriv h) := hh.deriv'
  let F : ℝ × ℝ → ℝ := fun p ↦ deriv h (p.2 * p.1)
  have hF : ContDiffOn ℝ ∞ F univ :=
    (hd_cd.comp (contDiff_snd.mul contDiff_fst)).contDiffOn
  have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ trivial)
  rw [← contDiffOn_univ]
  refine hint.congr fun s _ ↦ ?_
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  simp [F]

private lemma contDiff_temmeF_and_temmeG (k : ℕ) :
    ContDiff ℝ ∞ (temmeF k) ∧ ContDiff ℝ ∞ (temmeG k) := by
  induction k with
  | zero =>
    have hf0 : ContDiff ℝ ∞ (temmeF 0) :=
      (ContDiff.sqrt (contDiff_temmeJLog.comp contDiff_temmeLogT)
        fun _ ↦ (temmeJLog_pos _).ne').div
        (contDiff_expDivSubOne.comp contDiff_temmeLogT) fun _ ↦ (expDivSubOne_pos _).ne'
    exact ⟨hf0, contDiff_divDiff hf0⟩
  | succ k ih =>
    have hfk : ContDiff ℝ ∞ (temmeF (k + 1)) := by
      rw [temmeF_succ_eq]
      exact ih.2.deriv'
    exact ⟨hfk, contDiff_divDiff hfk⟩

/-- Smoothness (`C^∞`) of `temmeF k`. -/
theorem contDiff_temmeF (k : ℕ) : ContDiff ℝ ∞ (temmeF k) :=
  (contDiff_temmeF_and_temmeG k).1

/-- Smoothness (`C^∞`) of `temmeG k`. -/
theorem contDiff_temmeG (k : ℕ) : ContDiff ℝ ∞ (temmeG k) :=
  (contDiff_temmeF_and_temmeG k).2

/-- Derivative identity `HasDerivAt (temmeG k) (temmeF (k + 1) s) s`. -/
theorem hasDerivAt_temmeG (k : ℕ) (s : ℝ) :
    HasDerivAt (temmeG k) (temmeF (k + 1) s) s := by
  rw [temmeF_succ_eq]
  exact ((contDiff_temmeG k).differentiable (by simp) s).hasDerivAt

/-- Fundamental identity `s * temmeG k s = temmeF k s - temmeF k 0`. -/
theorem mul_temmeG_eq (k : ℕ) (s : ℝ) :
    s * temmeG k s = temmeF k s - temmeF k 0 := by
  have hcd := contDiff_temmeF k
  have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun θ' : ℝ ↦ temmeF k (θ' * s)) (deriv (temmeF k) (θ * s) * s) θ := fun θ _ ↦
    ((hcd.differentiable (by simp) (θ * s)).hasDerivAt.comp θ
      ((hasDerivAt_id' θ).mul_const s)).congr_deriv (by ring)
  have hcont : Continuous fun θ : ℝ ↦ deriv (temmeF k) (θ * s) * s :=
    ((hcd.continuous_deriv (by simp)).comp (continuous_id.mul continuous_const)).mul
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
  rw [one_mul, zero_mul, intervalIntegral.integral_mul_const] at hftc
  change temmeG k s * s = temmeF k s - temmeF k 0 at hftc
  linarith

private lemma temmeG_of_ne {k : ℕ} {s : ℝ} (hs : s ≠ 0) :
    temmeG k s = (temmeF k s - temmeF k 0) / s := by
  have h := mul_temmeG_eq k s
  field_simp [hs]
  linarith

private structure TailTerm where
  coeff : ℝ
  a : ℤ
  b : ℕ
  c : ℕ

private def TailTerm.eval (m : TailTerm) (s : ℝ) : ℝ :=
  m.coeff * s ^ m.a * (temmeT s) ^ m.b / (temmeT s - 1) ^ m.c

private def evalTerms (L : List TailTerm) (s : ℝ) : ℝ :=
  (L.map fun m ↦ m.eval s).sum

private lemma evalTerms_append (L₁ L₂ : List TailTerm) (s : ℝ) :
    evalTerms (L₁ ++ L₂) s = evalTerms L₁ s + evalTerms L₂ s := by
  simp [evalTerms]

private lemma evalTerms_singleton (m : TailTerm) (s : ℝ) :
    evalTerms [m] s = m.eval s := by
  simp [evalTerms]

private def derivTerm (m : TailTerm) : List TailTerm :=
  (if m.a = 0 then [] else [⟨m.coeff * m.a, m.a - 1, m.b, m.c⟩]) ++
  (if m.b = 0 then [] else [⟨m.coeff * m.b, m.a + 1, m.b, m.c + 1⟩]) ++
  (if m.c = 0 then [] else [⟨-m.coeff * m.c, m.a + 1, m.b + 1, m.c + 2⟩])

private def derivTerms (L : List TailTerm) : List TailTerm :=
  L.flatMap derivTerm

private def divTerms (L : List TailTerm) (c₀ : ℝ) : List TailTerm :=
  ⟨-c₀, -1, 0, 0⟩ :: L.map fun m ↦ ⟨m.coeff, m.a - 1, m.b, m.c⟩

private lemma hasDerivAt_tailTerm {m : TailTerm} {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt m.eval (evalTerms (derivTerm m) s) s := by
  set t := temmeT s
  have ht_ne : t - 1 ≠ 0 := sub_ne_zero.mpr (temmeT_ne_one_iff.mpr hs)
  have ht_deriv := hasDerivAt_temmeT_of_ne hs
  have h1 : HasDerivAt (fun x : ℝ ↦ m.coeff * x ^ m.a)
      (m.coeff * ((m.a : ℝ) * s ^ (m.a - 1))) s :=
    (hasDerivAt_zpow m.a s (Or.inl hs)).const_mul m.coeff
  have h2 : HasDerivAt (fun x : ℝ ↦ (temmeT x) ^ m.b)
      ((m.b : ℝ) * t ^ (m.b - 1) * (s * t / (t - 1))) s :=
    (ht_deriv.pow m.b).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ ((temmeT x - 1) ^ m.c)⁻¹)
      (-((m.c : ℝ) * (t - 1) ^ (m.c - 1) * (s * t / (t - 1))) / ((t - 1) ^ m.c) ^ 2) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ temmeT x - 1) (s * t / (t - 1)) s := ht_deriv.sub_const 1
    have hpow : HasDerivAt (fun x : ℝ ↦ (temmeT x - 1) ^ m.c)
        ((m.c : ℝ) * (t - 1) ^ (m.c - 1) * (s * t / (t - 1))) s :=
      (hsub.pow m.c).congr_deriv (by ring)
    exact hpow.inv (pow_ne_zero m.c ht_ne)
  have hprod := (h1.mul h2).mul h3
  have hp1 : evalTerms (if m.a = 0 then [] else [⟨m.coeff * m.a, m.a - 1, m.b, m.c⟩]) s =
      m.coeff * ((m.a : ℝ) * s ^ (m.a - 1)) * t ^ m.b * ((t - 1) ^ m.c)⁻¹ := by
    by_cases ha : m.a = 0
    · simp [ha, evalTerms]
    · simp only [ha, ↓reduceIte, evalTerms_singleton, TailTerm.eval, div_eq_mul_inv, t]
      ring
  have hp2 : evalTerms (if m.b = 0 then [] else [⟨m.coeff * m.b, m.a + 1, m.b, m.c + 1⟩]) s =
      m.coeff * s ^ m.a * ((m.b : ℝ) * t ^ (m.b - 1) * (s * t / (t - 1))) *
        ((t - 1) ^ m.c)⁻¹ := by
    by_cases hb : m.b = 0
    · simp [hb, evalTerms]
    · cases hb_eq : m.b with
      | zero => exact absurd hb_eq hb
      | succ b' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, evalTerms_singleton,
          TailTerm.eval, Nat.add_sub_cancel, pow_succ, zpow_add₀ hs, zpow_one, t]
        field_simp [ht_ne]
  have hp3 : evalTerms (if m.c = 0 then [] else [⟨-m.coeff * m.c, m.a + 1, m.b + 1, m.c + 2⟩]) s =
      m.coeff * s ^ m.a * t ^ m.b *
        (-((m.c : ℝ) * (t - 1) ^ (m.c - 1) * (s * t / (t - 1))) / ((t - 1) ^ m.c) ^ 2) := by
    by_cases hc : m.c = 0
    · simp [hc, evalTerms]
    · cases hc_eq : m.c with
      | zero => exact absurd hc_eq hc
      | succ c' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, evalTerms_singleton,
          TailTerm.eval, Nat.add_sub_cancel, pow_succ, zpow_add₀ hs, zpow_one, t]
        field_simp [ht_ne]
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply, TailTerm.eval]
    ring
  · rw [derivTerm, evalTerms_append, evalTerms_append, hp1, hp2, hp3]
    dsimp only [Pi.mul_apply, t]
    ring

private lemma hasDerivAt_evalTerms {L : List TailTerm} {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (evalTerms L) (evalTerms (derivTerms L) s) s := by
  induction L with
  | nil =>
    have heq : evalTerms [] = fun _ ↦ (0 : ℝ) := rfl
    have hdv : evalTerms (derivTerms []) s = 0 := rfl
    rw [heq, hdv]
    exact hasDerivAt_const s (0 : ℝ)
  | cons m L ih =>
    have heq : m.eval + evalTerms L = evalTerms (m :: L) := by
      ext x; simp [evalTerms]
    have hsum := (hasDerivAt_tailTerm (m := m) hs).add ih
    have hval : evalTerms (derivTerm m) s + evalTerms (derivTerms L) s =
        evalTerms (derivTerms (m :: L)) s := by
      simp [derivTerms, evalTerms_append]
    rw [heq, hval] at hsum
    exact hsum

private lemma evalTerms_divTerms {L : List TailTerm} {c₀ s : ℝ} (hs : s ≠ 0) :
    evalTerms (divTerms L c₀) s = (evalTerms L s - c₀) / s := by
  have heq : evalTerms (L.map fun m ↦ ⟨m.coeff, m.a - 1, m.b, m.c⟩) s = evalTerms L s / s := by
    induction L with
    | nil => simp [evalTerms]
    | cons m L ih =>
      have hm : (TailTerm.mk m.coeff (m.a - 1) m.b m.c).eval s = m.eval s / s := by
        simp only [TailTerm.eval, zpow_sub₀ hs, zpow_one]
        ring
      simp only [List.map_cons, evalTerms] at ih ⊢
      rw [List.sum_cons, hm, List.sum_cons, ih]
      ring
  simp only [divTerms, evalTerms, List.map_cons, List.sum_cons, TailTerm.eval, pow_zero, div_one,
    mul_one, zpow_neg, zpow_one] at heq ⊢
  rw [heq]
  ring

private def posOk (L : List TailTerm) : Prop :=
  ∀ m ∈ L, m.b ≤ m.c ∧ m.a + 2 * ((m.b : ℤ) - m.c) ≤ -1

private lemma posOk_derivTerms {L : List TailTerm} (hL : posOk L) : posOk (derivTerms L) := by
  intro m' hm'
  simp only [derivTerms, List.mem_flatMap] at hm'
  obtain ⟨m, hm, hm'⟩ := hm'
  obtain ⟨hbc, hdeg⟩ := hL m hm
  simp only [derivTerm, List.mem_append] at hm'
  rcases hm' with (hm' | hm') | hm'
  · split_ifs at hm' with h
    · contradiction
    · simp only [List.mem_singleton] at hm'; subst hm'; exact ⟨hbc, by dsimp only; omega⟩
  · split_ifs at hm' with h
    · contradiction
    · simp only [List.mem_singleton] at hm'; subst hm'
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · split_ifs at hm' with h
    · contradiction
    · simp only [List.mem_singleton] at hm'; subst hm'
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private lemma posOk_divTerms {L : List TailTerm} (hL : posOk L) (c₀ : ℝ) :
    posOk (divTerms L c₀) := by
  intro m' hm'
  simp only [divTerms, List.mem_cons, List.mem_map] at hm'
  rcases hm' with rfl | ⟨m, hm, rfl⟩
  · dsimp only; exact ⟨le_rfl, by decide⟩
  · obtain ⟨hbc, hdeg⟩ := hL m hm
    dsimp only; exact ⟨hbc, by omega⟩

private lemma exists_posOk_rep (k : ℕ) :
    (∃ Lf : List TailTerm, posOk Lf ∧ ∀ s : ℝ, s ≠ 0 → temmeF k s = evalTerms Lf s) ∧
    (∃ Lg : List TailTerm, posOk Lg ∧ ∀ s : ℝ, s ≠ 0 → temmeG k s = evalTerms Lg s) := by
  induction k with
  | zero =>
    let Lf₀ : List TailTerm := [⟨1, 1, 0, 1⟩]
    have hLf₀ : posOk Lf₀ := by
      intro m hm; simp only [Lf₀, List.mem_singleton] at hm; subst hm
      dsimp only; exact ⟨by decide, by decide⟩
    have hf₀ : ∀ s : ℝ, s ≠ 0 → temmeF 0 s = evalTerms Lf₀ s := fun s hs ↦ by
      rw [temmeF_zero_of_ne hs]
      simp [Lf₀, evalTerms, TailTerm.eval]
    refine ⟨⟨Lf₀, hLf₀, hf₀⟩, ⟨divTerms Lf₀ (temmeF 0 0), posOk_divTerms hLf₀ _, fun s hs ↦ ?_⟩⟩
    rw [temmeG_of_ne hs, evalTerms_divTerms hs, hf₀ s hs]
  | succ k ih =>
    obtain ⟨⟨Lf, hLf, hf⟩, ⟨Lg, hLg, hg⟩⟩ := ih
    let Lf' := derivTerms Lg
    have hLf' := posOk_derivTerms hLg
    have hf' : ∀ s : ℝ, s ≠ 0 → temmeF (k + 1) s = evalTerms Lf' s := fun s hs ↦ by
      have hd1 := hasDerivAt_temmeG k s
      have hd2 := (hasDerivAt_evalTerms (L := Lg) hs).congr_of_eventuallyEq
        ((eventually_ne_nhds hs).mono fun y hy ↦ hg y hy)
      exact hd1.unique hd2
    exact ⟨⟨Lf', hLf', hf'⟩, ⟨divTerms Lf' (temmeF (k + 1) 0), posOk_divTerms hLf' _, fun s hs ↦ by
      rw [temmeG_of_ne hs, evalTerms_divTerms hs, hf' s hs]⟩⟩

private lemma abs_evalTerms_pos_le {L : List TailTerm} (hL : posOk L) :
    ∃ C > 0, ∀ {s : ℝ}, 1 ≤ s → |evalTerms L s| ≤ C := by
  induction L with
  | nil =>
    exact ⟨1, zero_lt_one, fun _ ↦ by simp [evalTerms]⟩
  | cons m L ih =>
    have hLm : posOk L := fun x hx ↦ hL x (List.mem_cons_of_mem m hx)
    obtain ⟨C, hC, hbd⟩ := ih hLm
    obtain ⟨hbc, hdeg⟩ := hL m List.mem_cons_self
    refine ⟨C + |m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b), by positivity, fun {s} hs ↦ ?_⟩
    have hs_pos : 0 < s := by linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have ht_sub : s ^ 2 / 2 ≤ temmeT s - 1 := by
      have hlog_pos : 0 < temmeLogT s := by
        rw [← temmeLogT_zero]; exact strictMono_temmeLogT hs_pos
      have h1 := temmeT_sub_one_sub_log s
      change temmeT s - 1 - temmeLogT s = (1 / 2) * s ^ 2 at h1
      linarith
    have ht_sub_pos : 0 < temmeT s - 1 := by nlinarith
    have hinv_le : 1 / (temmeT s - 1) ≤ 2 / s ^ 2 := by
      rw [div_le_div_iff₀ ht_sub_pos (by positivity)]
      linarith
    have hfrac_le : temmeT s / (temmeT s - 1) ≤ 3 := by
      have h1 : temmeT s / (temmeT s - 1) = 1 + 1 / (temmeT s - 1) := by
        field_simp [ht_sub_pos.ne']; ring
      have h2 : 2 / s ^ 2 ≤ 2 := div_le_self (by norm_num) (by nlinarith)
      linarith
    have hpow_le : s ^ (m.a + 2 * ((m.b : ℤ) - m.c)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hs (by omega)
    have hmeval : |m.eval s| ≤ |m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b) := by
      dsimp only [TailTerm.eval]
      have hrew : (temmeT s) ^ m.b / (temmeT s - 1) ^ m.c =
          (temmeT s / (temmeT s - 1)) ^ m.b * (1 / (temmeT s - 1)) ^ (m.c - m.b) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbc
        rw [hd, Nat.add_sub_cancel_left, pow_add, div_pow, one_div, inv_pow]
        field_simp [ht_sub_pos.ne']
      rw [mul_div_assoc, hrew, abs_mul, abs_mul, abs_mul, abs_zpow, abs_of_pos hs_pos,
        abs_pow, abs_of_pos (div_pos (temmeT_pos s) ht_sub_pos),
        abs_pow, abs_of_pos (one_div_pos.mpr ht_sub_pos)]
      have hb1 : (temmeT s / (temmeT s - 1)) ^ m.b ≤ 3 ^ m.b :=
        pow_le_pow_left₀ (div_pos (temmeT_pos s) ht_sub_pos).le hfrac_le m.b
      have hb2 : (1 / (temmeT s - 1)) ^ (m.c - m.b) ≤ (2 / s ^ 2) ^ (m.c - m.b) :=
        pow_le_pow_left₀ (one_div_nonneg.mpr ht_sub_pos.le) hinv_le (m.c - m.b)
      have h2s : (2 / s ^ 2) ^ (m.c - m.b) = 2 ^ (m.c - m.b) * s ^ (2 * ((m.b : ℤ) - m.c)) := by
        rw [div_pow, div_eq_mul_inv, ← pow_mul, ← zpow_natCast s (2 * (m.c - m.b)), ← zpow_neg]
        congr 2; omega
      have hmul_s : s ^ m.a * s ^ (2 * ((m.b : ℤ) - m.c)) = s ^ (m.a + 2 * ((m.b : ℤ) - m.c)) :=
        (zpow_add₀ hs_ne _ _).symm
      calc |m.coeff| * s ^ m.a * ((temmeT s / (temmeT s - 1)) ^ m.b *
              (1 / (temmeT s - 1)) ^ (m.c - m.b))
          ≤ |m.coeff| * s ^ m.a * (3 ^ m.b * (2 / s ^ 2) ^ (m.c - m.b)) := by gcongr
        _ = |m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b) * s ^ (m.a + 2 * ((m.b : ℤ) - m.c)) := by
            rw [h2s]; linear_combination (|m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b)) * hmul_s
        _ ≤ |m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b) * 1 := by gcongr
        _ = |m.coeff| * 3 ^ m.b * 2 ^ (m.c - m.b) := mul_one _
    have hsplit : evalTerms (m :: L) s = m.eval s + evalTerms L s := by simp [evalTerms]
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [hbd hs])

private def negOk (L : List TailTerm) : Prop :=
  ∀ m ∈ L, 1 ≤ m.b ∨ (m.b = 0 ∧ m.c = 0 ∧ m.a ≤ 0)

private lemma negOk_derivTerms {L : List TailTerm} (hL : negOk L) : negOk (derivTerms L) := by
  intro m' hm'
  simp only [derivTerms, List.mem_flatMap] at hm'
  obtain ⟨m, hm, hm'⟩ := hm'
  rcases hL m hm with hb | ⟨hb0, hc0, ha0⟩
  · simp only [derivTerm, List.mem_append] at hm'
    rcases hm' with (hm' | hm') | hm'
    · split_ifs at hm' with h
      · contradiction
      · simp only [List.mem_singleton] at hm'; subst hm'; left; exact hb
    · split_ifs at hm' with h
      · contradiction
      · simp only [List.mem_singleton] at hm'; subst hm'; left; exact hb
    · split_ifs at hm' with h
      · contradiction
      · simp only [List.mem_singleton] at hm'; subst hm'; left; dsimp only; omega
  · simp only [derivTerm, hb0, hc0, ↓reduceIte, List.append_nil] at hm'
    split_ifs at hm' with h
    · contradiction
    · simp only [List.mem_singleton] at hm'; subst hm'
      right; dsimp only; exact ⟨rfl, rfl, by omega⟩

private lemma negOk_divTerms {L : List TailTerm} (hL : negOk L) (c₀ : ℝ) :
    negOk (divTerms L c₀) := by
  intro m' hm'
  simp only [divTerms, List.mem_cons, List.mem_map] at hm'
  rcases hm' with rfl | ⟨m, hm, rfl⟩
  · right; dsimp only; exact ⟨rfl, rfl, by decide⟩
  · rcases hL m hm with hb | ⟨hb0, hc0, ha0⟩
    · left; exact hb
    · right; dsimp only; exact ⟨hb0, hc0, by omega⟩

private lemma exists_negOk_rep (k : ℕ) :
    (∃ Lg : List TailTerm, negOk Lg ∧ ∀ s : ℝ, s ≠ 0 → temmeG k s = evalTerms Lg s) ∧
    (∃ Lf : List TailTerm, negOk Lf ∧ ∀ s : ℝ, s ≠ 0 → temmeF (k + 1) s = evalTerms Lf s) := by
  induction k with
  | zero =>
    let Lg₀ : List TailTerm := [⟨-1, 0, 0, 0⟩, ⟨-1, -1, 0, 0⟩, ⟨1, 0, 1, 1⟩]
    have hLg₀ : negOk Lg₀ := by
      intro m hm
      simp only [Lg₀, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · right; dsimp only; exact ⟨rfl, rfl, le_rfl⟩
      · right; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · left; exact le_rfl
    have hg₀ : ∀ s : ℝ, s ≠ 0 → temmeG 0 s = evalTerms Lg₀ s := fun s hs ↦ by
      have ht_ne : temmeT s - 1 ≠ 0 := sub_ne_zero.mpr (temmeT_ne_one_iff.mpr hs)
      rw [temmeG_of_ne hs, temmeF_zero_of_ne hs, temmeF_zero_at_zero]
      simp only [Lg₀, evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, TailTerm.eval, zpow_zero, pow_zero, zpow_neg, zpow_one, pow_one]
      field_simp [hs, ht_ne]
      ring
    let Lf₁ := derivTerms Lg₀
    have hLf₁ := negOk_derivTerms hLg₀
    have hf₁ : ∀ s : ℝ, s ≠ 0 → temmeF 1 s = evalTerms Lf₁ s := fun s hs ↦
      (hasDerivAt_temmeG 0 s).unique
        ((hasDerivAt_evalTerms (L := Lg₀) hs).congr_of_eventuallyEq
          ((eventually_ne_nhds hs).mono fun y hy ↦ hg₀ y hy))
    exact ⟨⟨Lg₀, hLg₀, hg₀⟩, ⟨Lf₁, hLf₁, hf₁⟩⟩
  | succ k ih =>
    obtain ⟨_, ⟨Lf, hLf, hf⟩⟩ := ih
    let Lg' := divTerms Lf (temmeF (k + 1) 0)
    have hLg' := negOk_divTerms hLf (temmeF (k + 1) 0)
    have hg' : ∀ s : ℝ, s ≠ 0 → temmeG (k + 1) s = evalTerms Lg' s := fun s hs ↦ by
      rw [temmeG_of_ne hs, evalTerms_divTerms hs, hf s hs]
    let Lf' := derivTerms Lg'
    have hLf' := negOk_derivTerms hLg'
    have hf' : ∀ s : ℝ, s ≠ 0 → temmeF (k + 2) s = evalTerms Lf' s := fun s hs ↦
      (hasDerivAt_temmeG (k + 1) s).unique
        ((hasDerivAt_evalTerms (L := Lg') hs).congr_of_eventuallyEq
          ((eventually_ne_nhds hs).mono fun y hy ↦ hg' y hy))
    exact ⟨⟨Lg', hLg', hg'⟩, ⟨Lf', hLf', hf'⟩⟩

private lemma zpow_abs_mul_exp_neg_half_sq_le (n : ℤ) {s : ℝ} (hs : s ≤ -1) :
    |s| ^ n * Real.exp (-(1 / 2) * s ^ 2) ≤
      (2 ^ n.natAbs * (n.natAbs.factorial : ℝ)) := by
  have hs_abs : 1 ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
  have h1 : |s| ^ n ≤ |s| ^ (2 * n.natAbs) := by
    have hle : n ≤ (2 * n.natAbs : ℕ) := by omega
    rw [← zpow_natCast |s| (2 * n.natAbs)]
    exact zpow_le_zpow_right₀ hs_abs hle
  have hpow : (s ^ 2 / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ) ≤ Real.exp (s ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (s ^ 2 / 2) (by positivity) n.natAbs
  have h2 : |s| ^ (2 * n.natAbs) * Real.exp (-(1 / 2) * s ^ 2) ≤
      2 ^ n.natAbs * (n.natAbs.factorial : ℝ) := by
    have hsq : |s| ^ (2 * n.natAbs) = (s ^ 2) ^ n.natAbs := by
      rw [pow_mul, sq_abs]
    rw [hsq, show -(1 / 2 : ℝ) * s ^ 2 = -(s ^ 2 / 2) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n.natAbs))).mp hpow
    rw [div_pow] at hdiv
    calc (s ^ 2) ^ n.natAbs
        = 2 ^ n.natAbs * ((s ^ 2) ^ n.natAbs / 2 ^ n.natAbs) := by field_simp
      _ ≤ 2 ^ n.natAbs * (Real.exp (s ^ 2 / 2) * (n.natAbs.factorial : ℝ)) := by gcongr
      _ = 2 ^ n.natAbs * (n.natAbs.factorial : ℝ) * Real.exp (s ^ 2 / 2) := by ring
  calc |s| ^ n * Real.exp (-(1 / 2) * s ^ 2)
      ≤ |s| ^ (2 * n.natAbs) * Real.exp (-(1 / 2) * s ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 2 ^ n.natAbs * (n.natAbs.factorial : ℝ) := h2

private lemma abs_evalTerms_neg_le {L : List TailTerm} (hL : negOk L) :
    ∃ C > 0, ∀ {s : ℝ}, s ≤ -1 → |evalTerms L s| ≤ C := by
  let c₁ : ℝ := 1 - Real.exp (-(1 / 2))
  have hc₁ : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  induction L with
  | nil => exact ⟨1, zero_lt_one, fun _ ↦ by simp [evalTerms]⟩
  | cons m L ih =>
    obtain ⟨C, hC, hbd⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem m hx)
    rcases hL m List.mem_cons_self with hb | ⟨hb0, hc0, ha0⟩
    · refine ⟨C + |m.coeff| * (2 ^ m.a.natAbs * (m.a.natAbs.factorial : ℝ)) / c₁ ^ m.c,
        by positivity, fun {s} hs ↦ ?_⟩
      have hs_neg : s < 0 := by linarith
      have ht_lt : temmeT s < 1 := by rw [← temmeT_zero]; exact strictMono_temmeT hs_neg
      have ht_pos : 0 < temmeT s := temmeT_pos s
      have hlog_le : Real.log (temmeT s) ≤ -(1 / 2) * s ^ 2 := by
        have h1 := temmeT_sub_one_sub_log s
        change Real.exp (temmeLogT s) - 1 - temmeLogT s = (1 / 2) * s ^ 2 at h1
        rw [temmeT, Real.log_exp]
        change Real.exp (temmeLogT s) < 1 at ht_lt
        linarith
      have ht_le : temmeT s ≤ Real.exp (-(1 / 2) * s ^ 2) := by
        calc temmeT s = Real.exp (Real.log (temmeT s)) := (Real.exp_log ht_pos).symm
          _ ≤ Real.exp (-(1 / 2) * s ^ 2) := Real.exp_le_exp.mpr hlog_le
      have htb_le : (temmeT s) ^ m.b ≤ Real.exp (-(1 / 2) * s ^ 2) := by
        obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le hb
        rw [hb', pow_add, pow_one]
        calc temmeT s * (temmeT s) ^ b' ≤ temmeT s * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht_lt.le) ht_pos.le
          _ = temmeT s := mul_one _
          _ ≤ Real.exp (-(1 / 2) * s ^ 2) := ht_le
      have hden_ge : c₁ ≤ |temmeT s - 1| := by
        rw [abs_of_neg (sub_neg.mpr ht_lt)]
        have hexp_half : Real.exp (-(1 / 2) * s ^ 2) ≤ Real.exp (-(1 / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith [ht_le, hexp_half]
      have hmeval : |m.eval s| ≤
          |m.coeff| * (2 ^ m.a.natAbs * (m.a.natAbs.factorial : ℝ)) / c₁ ^ m.c := by
        dsimp only [TailTerm.eval]
        rw [abs_div, abs_mul, abs_mul, abs_zpow, abs_pow, abs_of_pos ht_pos, abs_pow]
        have hnum_le : |m.coeff| * |s| ^ m.a * (temmeT s) ^ m.b ≤
            |m.coeff| * (|s| ^ m.a * Real.exp (-(1 / 2) * s ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htb_le (zpow_nonneg (abs_nonneg s) _)) (abs_nonneg _)
        calc |m.coeff| * |s| ^ m.a * (temmeT s) ^ m.b / |temmeT s - 1| ^ m.c
            ≤ |m.coeff| * (|s| ^ m.a * Real.exp (-(1 / 2) * s ^ 2)) / c₁ ^ m.c :=
              div_le_div₀ (by positivity) hnum_le (pow_pos hc₁ m.c)
                (pow_le_pow_left₀ hc₁.le hden_ge m.c)
          _ ≤ |m.coeff| * (2 ^ m.a.natAbs * (m.a.natAbs.factorial : ℝ)) / c₁ ^ m.c := by
              have hzm := zpow_abs_mul_exp_neg_half_sq_le m.a hs
              gcongr
      have hsplit : evalTerms (m :: L) s = m.eval s + evalTerms L s := by simp [evalTerms]
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith [hbd hs])
    · refine ⟨C + |m.coeff|, by positivity, fun {s} hs ↦ ?_⟩
      have hs_abs : 1 ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hmeval : |m.eval s| ≤ |m.coeff| := by
        simp only [TailTerm.eval, hb0, hc0, pow_zero, mul_one, div_one, abs_mul, abs_zpow]
        calc |m.coeff| * |s| ^ m.a ≤ |m.coeff| * 1 :=
              mul_le_mul_of_nonneg_left (zpow_le_one_of_nonpos₀ hs_abs ha0) (abs_nonneg _)
          _ = |m.coeff| := mul_one _
      have hsplit : evalTerms (m :: L) s = m.eval s + evalTerms L s := by simp [evalTerms]
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith [hbd hs])

/-- Global uniform boundedness of `temmeG k` on `ℝ`. -/
theorem temmeG_bounded (k : ℕ) : ∃ B > 0, ∀ s : ℝ, |temmeG k s| ≤ B := by
  obtain ⟨_, ⟨Lg_p, hLg_p, hg_p⟩⟩ := exists_posOk_rep k
  obtain ⟨⟨Lg_n, hLg_n, hg_n⟩, _⟩ := exists_negOk_rep k
  obtain ⟨Cp, hCp, hp⟩ := abs_evalTerms_pos_le hLg_p
  obtain ⟨Cn, hCn, hn⟩ := abs_evalTerms_neg_le hLg_n
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_temmeG k).continuous.continuousOn
  refine ⟨max (max Cp Cn) (max Cc 1), by positivity, fun s ↦ ?_⟩
  rcases le_or_gt s (-1) with hs1 | hs1
  · rw [hg_n s (by linarith)]
    exact (hn hs1).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · rcases le_or_gt 1 s with hs2 | hs2
    · rw [hg_p s (by linarith)]
      exact (hp hs2).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hCc s ⟨hs1.le, hs2.le⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Global uniform boundedness of `temmeF (k + 1)` on `ℝ`. -/
theorem temmeF_succ_bounded (k : ℕ) : ∃ B > 0, ∀ s : ℝ, |temmeF (k + 1) s| ≤ B := by
  obtain ⟨⟨Lf_p, hLf_p, hf_p⟩, _⟩ := exists_posOk_rep (k + 1)
  obtain ⟨_, ⟨Lf_n, hLf_n, hf_n⟩⟩ := exists_negOk_rep k
  obtain ⟨Cp, hCp, hp⟩ := abs_evalTerms_pos_le hLf_p
  obtain ⟨Cn, hCn, hn⟩ := abs_evalTerms_neg_le hLf_n
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_temmeF (k + 1)).continuous.continuousOn
  refine ⟨max (max Cp Cn) (max Cc 1), by positivity, fun s ↦ ?_⟩
  rcases le_or_gt s (-1) with hs1 | hs1
  · rw [hf_n s (by linarith)]
    exact (hn hs1).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · rcases le_or_gt 1 s with hs2 | hs2
    · rw [hf_p s (by linarith)]
      exact (hp hs2).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hCc s ⟨hs1.le, hs2.le⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma temmeF_zero_linear_bound : ∃ B > 0, ∀ s : ℝ, |temmeF 0 s| ≤ B * (1 + |s|) := by
  obtain ⟨⟨Lf_p, hLf_p, hf_p⟩, _⟩ := exists_posOk_rep 0
  obtain ⟨Cp, hCp, hp⟩ := abs_evalTerms_pos_le hLf_p
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_temmeF 0).continuous.continuousOn
  let c₁ : ℝ := 1 - Real.exp (-(1 / 2))
  have hc₁ : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨max (max Cp (1 / c₁)) (max Cc 1), by positivity, fun s ↦ ?_⟩
  set B := max (max Cp (1 / c₁)) (max Cc 1)
  have hB_nn : 0 ≤ B := by positivity
  rcases le_or_gt s (-1) with hs1 | hs1
  · have hs_neg : s < 0 := by linarith
    have ht_lt : temmeT s < 1 := by rw [← temmeT_zero]; exact strictMono_temmeT hs_neg
    have hlog_le : Real.log (temmeT s) ≤ -(1 / 2) * s ^ 2 := by
      have h1 := temmeT_sub_one_sub_log s
      change Real.exp (temmeLogT s) - 1 - temmeLogT s = (1 / 2) * s ^ 2 at h1
      rw [temmeT, Real.log_exp]
      change Real.exp (temmeLogT s) < 1 at ht_lt
      linarith
    have ht_le : temmeT s ≤ Real.exp (-(1 / 2) * s ^ 2) := by
      calc temmeT s = Real.exp (Real.log (temmeT s)) := (Real.exp_log (temmeT_pos s)).symm
        _ ≤ Real.exp (-(1 / 2) * s ^ 2) := Real.exp_le_exp.mpr hlog_le
    have hden_ge : c₁ ≤ |temmeT s - 1| := by
      rw [abs_of_neg (sub_neg.mpr ht_lt)]
      have hexp_half : Real.exp (-(1 / 2) * s ^ 2) ≤ Real.exp (-(1 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [ht_le, hexp_half]
    rw [temmeF_zero_of_ne hs_neg.ne, abs_div]
    calc |s| / |temmeT s - 1| ≤ |s| / c₁ := div_le_div_of_nonneg_left (abs_nonneg _) hc₁ hden_ge
      _ = (1 / c₁) * |s| := by ring
      _ ≤ B * (1 + |s|) := by
          have hcB : 1 / c₁ ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
          nlinarith [abs_nonneg s]
  · rcases le_or_gt 1 s with hs2 | hs2
    · rw [hf_p s (by linarith)]
      have hCpB : Cp ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      exact (hp hs2).trans (by nlinarith [abs_nonneg s])
    · have hCcB : Cc ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      exact (hCc s ⟨hs1.le, hs2.le⟩).trans (by nlinarith [abs_nonneg s])

/-- Global linear growth bound on `temmeF k` for every `k : ℕ`. -/
theorem temmeF_linear_bound (k : ℕ) : ∃ B > 0, ∀ s : ℝ, |temmeF k s| ≤ B * (1 + |s|) := by
  cases k with
  | zero => exact temmeF_zero_linear_bound
  | succ k =>
    obtain ⟨B, hB, hbd⟩ := temmeF_succ_bounded k
    exact ⟨B, hB, fun s ↦ (hbd s).trans (by nlinarith [abs_nonneg s])⟩

/-- Formal inverse coefficients `γ*_n` inverting `∑ temmeF k 0 / a^k` in power series. -/
@[expose] def temmeInvGammaCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => -∑ k ∈ Finset.range (n + 1), temmeF (k + 1) 0 * temmeInvGammaCoeff (n - k)

/-- Unfolding lemma for `temmeInvGammaCoeff 0`. -/
@[simp]
theorem temmeInvGammaCoeff_zero : temmeInvGammaCoeff 0 = 1 := by
  rw [temmeInvGammaCoeff]

private lemma temmeInvGammaCoeff_succ (n : ℕ) :
    temmeInvGammaCoeff (n + 1) =
      -∑ k ∈ Finset.range (n + 1), temmeF (k + 1) 0 * temmeInvGammaCoeff (n - k) := by
  rw [temmeInvGammaCoeff]

/-- Cauchy-product identity `∑_{k=0}^n temmeF k 0 * temmeInvGammaCoeff (n - k) = δ_{n,0}`. -/
theorem temmeInvGammaCoeff_cauchy (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), temmeF k 0 * temmeInvGammaCoeff (n - k) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [temmeF_zero_at_zero]
  | succ n =>
    rw [Finset.sum_range_succ', Nat.sub_zero, temmeF_zero_at_zero, one_mul,
      ite_eq_right_iff.mpr (by omega)]
    have hrew :
        (∑ k ∈ Finset.range (n + 1), temmeF (k + 1) 0 * temmeInvGammaCoeff (n + 1 - (k + 1))) =
          ∑ k ∈ Finset.range (n + 1), temmeF (k + 1) 0 * temmeInvGammaCoeff (n - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ]
    rw [hrew, temmeInvGammaCoeff_succ]
    ring

/-- Temme's uniform asymptotic coefficients `c_j(η)` for `j : ℕ` and `η : ℝ`. -/
def temmeCoeff (j : ℕ) (η : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), temmeInvGammaCoeff m * temmeG (j - m) η

/-- Unfolding lemma for `temmeCoeff`. -/
theorem temmeCoeff_def (j : ℕ) (η : ℝ) :
    temmeCoeff j η = ∑ m ∈ Finset.range (j + 1), temmeInvGammaCoeff m * temmeG (j - m) η := by
  dsimp only [temmeCoeff]

private lemma etaOfLog_zero_iff {u : ℝ} : etaOfLog u = 0 ↔ u = 0 := by
  constructor
  · intro h; exact strictMono_etaOfLog.injective (by simpa [etaOfLog] using h)
  · intro h; subst h; simp [etaOfLog]

/-- Explicit zeroth Temme coefficient `c₀(η) = 1 / (λ - 1) - 1 / η` for `λ > 0`, `λ ≠ 1`. -/
theorem temmeCoeff_zero_eq {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) :
    temmeCoeff 0 (temmeEta lam) = 1 / (lam - 1) - 1 / temmeEta lam := by
  have hη : temmeEta lam ≠ 0 := by
    rw [← Real.exp_log hlam, ← etaOfLog_eq_temmeEta_exp]
    have hlog : Real.log lam ≠ 0 := Real.log_ne_zero.mpr ⟨hlam.ne', hne, by linarith⟩
    intro h; exact hlog (etaOfLog_zero_iff.mp h)
  have ht : temmeT (temmeEta lam) = lam := by
    rw [temmeT, temmeLogT_temmeEta hlam, Real.exp_log hlam]
  rw [temmeCoeff_def, Finset.sum_range_one, Nat.sub_zero, temmeInvGammaCoeff_zero, one_mul,
    temmeG_of_ne hη, temmeF_zero_of_ne hη, temmeF_zero_at_zero, ht]
  field_simp [hη, sub_ne_zero.mpr hne]

/-- Value of the zeroth Temme coefficient at the transition point: `c₀(0) = -1 / 3`. -/
theorem temmeCoeff_zero_at_zero : temmeCoeff 0 0 = -1 / 3 := by
  rw [temmeCoeff_def, Finset.sum_range_one, Nat.sub_zero, temmeInvGammaCoeff_zero, one_mul,
    temmeG_def]
  have hconst : (fun θ : ℝ ↦ deriv (temmeF 0) (θ * 0)) = fun _ ↦ deriv (temmeF 0) 0 := by
    ext θ; simp
  rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  have hd_logT : HasDerivAt temmeLogT 1 0 := by
    simpa [temmeF_zero_at_zero] using hasDerivAt_temmeLogT 0
  have hd_num : HasDerivAt (fun s : ℝ ↦ Real.sqrt (temmeJLog (temmeLogT s))) (1 / 6) 0 := by
    have hJ0 : HasDerivAt temmeJLog (1 / 3) (temmeLogT 0) :=
      temmeLogT_zero.symm ▸ hasDerivAt_temmeJLog_zero
    have hJ : HasDerivAt (fun s : ℝ ↦ temmeJLog (temmeLogT s)) (1 / 3 * 1) 0 :=
      (hJ0.comp (0 : ℝ) hd_logT).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hrt := hJ.sqrt (by rw [temmeLogT_zero, temmeJLog_zero]; norm_num)
    refine hrt.congr_deriv ?_
    rw [temmeLogT_zero, temmeJLog_zero, Real.sqrt_one]
    norm_num
  have hd_den : HasDerivAt (fun s : ℝ ↦ expDivSubOne (temmeLogT s)) (1 / 2) 0 := by
    have hE0 : HasDerivAt expDivSubOne (1 / 2) (temmeLogT 0) :=
      temmeLogT_zero.symm ▸ hasDerivAt_expDivSubOne_zero
    exact ((hE0.comp (0 : ℝ) hd_logT).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_F0 : HasDerivAt (temmeF 0) (-1 / 3) 0 := by
    have hdiv := hd_num.div hd_den (by rw [temmeLogT_zero, expDivSubOne_zero]; norm_num)
    refine (hdiv.congr_deriv ?_)
    rw [temmeLogT_zero, temmeJLog_zero, Real.sqrt_one, expDivSubOne_zero]
    norm_num
  exact hd_F0.deriv

/-- Smoothness (`C^∞`) of every Temme coefficient `temmeCoeff j` on `ℝ`. -/
theorem contDiff_temmeCoeff (j : ℕ) : ContDiff ℝ ∞ (temmeCoeff j) := by
  have heq : temmeCoeff j = fun η ↦ ∑ m ∈ Finset.range (j + 1),
      temmeInvGammaCoeff m * temmeG (j - m) η := by
    ext η; exact temmeCoeff_def j η
  rw [heq]
  exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_temmeG (j - m))

/-- Global boundedness of every Temme coefficient `temmeCoeff j` on `ℝ` (`z ∈ (0, ∞)`). -/
theorem temmeCoeff_bounded (j : ℕ) : ∃ B > 0, ∀ η : ℝ, |temmeCoeff j η| ≤ B := by
  let C : ℕ → ℝ := fun m ↦ Classical.choose (temmeG_bounded (j - m))
  have hC : ∀ m η : ℝ, ∀ k : ℕ, |temmeG (j - k) η| ≤ C k := fun _ η k ↦
    (Classical.choose_spec (temmeG_bounded (j - k))).2 η
  refine ⟨1 + ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m| * C m, ?_, fun η ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m| * C m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _)
        (Classical.choose_spec (temmeG_bounded (j - m))).1.le
    linarith
  · rw [temmeCoeff_def]
    calc |∑ m ∈ Finset.range (j + 1), temmeInvGammaCoeff m * temmeG (j - m) η|
        ≤ ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m * temmeG (j - m) η| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m| * |temmeG (j - m) η| := by
          refine Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
      _ ≤ ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m| * C m := by
          refine Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left ((Classical.choose_spec (temmeG_bounded (j - m))).2 η)
              (abs_nonneg _)
      _ ≤ 1 + ∑ m ∈ Finset.range (j + 1), |temmeInvGammaCoeff m| * C m := by linarith

end Papers.arxiv_2511_12654

end
