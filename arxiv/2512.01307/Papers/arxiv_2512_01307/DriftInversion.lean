module

public import Papers.arxiv_2512_01307.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Drift Inversion for Stochastic Differential Equations

This module formalizes the one-dimensional drift-inversion results of Section 3.1 (`\label{sec3}`)
of Hongyu Liu and Zhihui Liu, *Inversions of stochastic processes from ergodic measures of Nonlinear
SDEs* (`arXiv:2512.01307`) (see `MultiDDriftInversion.lean` for Theorems 3.2 and 3.3):

* **1D Stationary Fokker–Planck ODE & Gibbs Representation** (`\eqref{eq-den}`, `\eqref{den}`,
  `\eqref{inv}`): reduction of `(D p)'' - (b p)' = 0` to the constant-flux equation
  `(D p)' - b p = C` (`fokker_planck_1d_first_integral`), integrating-factor solution
  (`fokker_planck_1d_integrating_factor`), verification that `gibbsDensity1D D U` solves the
  stationary Fokker–Planck equation (`gibbsDensity1D_solvesStationaryFP1D`), sharp uniqueness
  `C = 0` and Gibbs representation under Feller's non-exit scale condition
  (`fokker_planck_1d_eq_gibbs_of_nonexit`), and an explicit counterexample with integrable speed
  measure where `p ∈ L^1(ℝ)` has nonzero flux `C ≠ 0`
  (`erratum_fokker_planck_1d_nonzero_flux_counterexample`).
* **Theorem 3.1 (`\label{tm-b}`)**: unique identifiability of the 1D drift `b` from the Gibbs
  density `p_{b,D}` for a fixed diffusion coefficient `D > 0` (`drift_inversion_1d`,
  `drift_inversion_1d_admissible`).
* **Remark 3.1 (`\label{rk-bs}`)**: non-identifiability when both drift and diffusion vary
  simultaneously (`simultaneous_drift_diffusion_nonidentifiability`).

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307v1`), Section 3.1, lines 319–395.

## Formalization notes

* `SIP-20251201.tex`, proof of Theorem 3.1, line 354: the text states that `∫_{-∞}^∞ p(x) dx = 1`
  alone forces the integration constant `C = 0` in the general solution of `(D p)'' - (b p)' = 0`
  under Eq. (3.1). `erratum_fokker_planck_1d_nonzero_flux_counterexample` gives an explicit
  counterexample `D(x) = b(x) = e^{2x} + e^{-x}`, `U(x) = x`, `p(x) = c / (e^{2x} + e^{-x})`, and
  `fokker_planck_1d_eq_gibbs_of_nonexit` proves the adjusted formulation under Feller's non-exit
  scale condition `HasNonExitScale1D U x₀`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal

namespace Papers.arxiv_2512_01307

section PrivateHelpers

private lemma contDiff_deriv_real {m : WithTop ℕ∞} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) g) :
    ContDiff ℝ m (deriv g) := by
  have heq : deriv g = fun s : ℝ ↦ fderiv ℝ g s 1 := by
    ext s
    have hd : DifferentiableAt ℝ g s :=
      (hg.of_le (le_add_of_nonneg_left bot_le)).differentiable one_ne_zero s
    exact hd.hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContDiff.fderiv_right hg le_rfl).clm_apply contDiff_const

private lemma differentiable_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Differentiable ℝ g :=
  hg.differentiable one_ne_zero

private lemma const_of_deriv_eq_zero {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hzero : ∀ x : ℝ, deriv g x = 0) (x : ℝ) :
    g x = g 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      hg.continuous.continuousOn (fun z _ ↦ (hg z).hasDerivAt)
    rw [hzero c] at hc
    have hne : (0 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub0 : g 0 - g x = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
      hg.continuous.continuousOn (fun z _ ↦ (hg z).hasDerivAt)
    rw [hzero c] at hc
    have hne : x - (0 : ℝ) ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hsub0 : g x - g 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

private lemma integrable_exp_neg_abs :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) volume := by
    simpa using exp_neg_integrableOn_Ioi 0 zero_lt_one
  have h2 : IntegrableOn Real.exp (Iic 0) volume :=
    integrableOn_exp_Iic 0
  have h1' : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi 0) volume := by
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have h2' : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iic 0) volume := by
    refine h2.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  exact integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ))) ▸ (h2'.union h1'))

private lemma not_integrableOn_Ici_implies_unbounded {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ y : ℝ, 0 ≤ f y) {x₀ : ℝ}
    (hnot : ¬IntegrableOn f (Ici x₀) volume) (M : ℝ) :
    ∃ x ≥ x₀, M < ∫ y in x₀..x, f y := by
  by_contra! hle
  have hint_ioi : IntegrableOn f (Ioi x₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (max M 0) x₀
      (fun _ ↦ hf_cont.integrableOn_Ioc) tendsto_id
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [id_eq]
    have hnorm_fn : (fun y : ℝ ↦ ‖f y‖) = f := funext fun y ↦ Real.norm_of_nonneg (hf_nn y)
    rw [hnorm_fn]
    by_cases hx : x₀ ≤ x
    · exact (hle x hx).trans (le_max_left M 0)
    · push Not at hx
      rw [intervalIntegral.integral_of_ge hx.le]
      have hnn : 0 ≤ ∫ y in x..x₀, f y :=
        intervalIntegral.integral_nonneg hx.le (fun y _ ↦ hf_nn y)
      rw [intervalIntegral.integral_of_le hx.le] at hnn
      linarith [le_max_right M 0]
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hnot
  exact hnot hint_ioi

private lemma not_integrableOn_Iic_implies_unbounded {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ y : ℝ, 0 ≤ f y) {x₀ : ℝ}
    (hnot : ¬IntegrableOn f (Iic x₀) volume) (M : ℝ) :
    ∃ x ≤ x₀, M < ∫ y in x..x₀, f y := by
  by_contra! hle
  have hint_iic : IntegrableOn f (Iic x₀) volume := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (max M 0) x₀
      (fun _ ↦ hf_cont.integrableOn_Ioc) tendsto_id
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [id_eq]
    have hnorm_fn : (fun y : ℝ ↦ ‖f y‖) = f := funext fun y ↦ Real.norm_of_nonneg (hf_nn y)
    rw [hnorm_fn]
    by_cases hx : x ≤ x₀
    · exact (hle x hx).trans (le_max_left M 0)
    · push Not at hx
      rw [intervalIntegral.integral_of_ge hx.le]
      have hnn : 0 ≤ ∫ y in x₀..x, f y :=
        intervalIntegral.integral_nonneg hx.le (fun y _ ↦ hf_nn y)
      rw [intervalIntegral.integral_of_le hx.le] at hnn
      linarith [le_max_right M 0]
  exact hnot hint_iic

end PrivateHelpers

/-! ### 1. One-dimensional stationary Fokker–Planck ODE and Gibbs representation -/

/-- Integrating the 1D stationary Fokker–Planck equation `(D p)'' - (b p)' = 0` (`\eqref{eq-den}`)
once yields a constant probability flux `(D p)' - b p = C` on `ℝ`. -/
theorem fokker_planck_1d_first_integral {b D p : ℝ → ℝ}
    (hfp : SolvesStationaryFP1D b D p) :
    ∃ C : ℝ, ∀ x : ℝ, deriv (fun y ↦ D y * p y) x - b x * p x = C := by
  rw [solvesStationaryFP1D_iff] at hfp
  obtain ⟨hD, hb, hp, heq⟩ := hfp
  have hDp_cd : ContDiff ℝ 2 (fun y ↦ D y * p y) := hD.mul hp
  have hbp_cd : ContDiff ℝ 1 (fun y ↦ b y * p y) := hb.mul (hp.of_le (by norm_num))
  have hd1_diff : Differentiable ℝ (deriv (fun y ↦ D y * p y)) :=
    differentiable_of_contDiff_one (contDiff_deriv_real (m := 1) hDp_cd)
  have hbp_diff : Differentiable ℝ (fun y ↦ b y * p y) :=
    differentiable_of_contDiff_one hbp_cd
  let g : ℝ → ℝ := fun y ↦ deriv (fun z ↦ D z * p z) y - b y * p y
  have hg_diff : Differentiable ℝ g := hd1_diff.sub hbp_diff
  have hg_zero : ∀ x : ℝ, deriv g x = 0 := by
    intro x
    have hsub : deriv g x =
        deriv (deriv (fun y ↦ D y * p y)) x - deriv (fun y ↦ b y * p y) x :=
      deriv_sub (hd1_diff x) (hbp_diff x)
    rw [hsub, heq x]
  refine ⟨g 0, fun x ↦ const_of_deriv_eq_zero hg_diff hg_zero x⟩

/-- Integrating-factor identity for the constant-flux 1D Fokker–Planck ODE
`(D p)' - b p = C` with `U' = b / D` (`\eqref{den}`). -/
theorem fokker_planck_1d_integrating_factor {b D p U : ℝ → ℝ} {C : ℝ}
    (hD : ∀ x : ℝ, 0 < D x) (hD_cd : ContDiff ℝ 1 D) (hp_cd : ContDiff ℝ 1 p)
    (hU : HasPrimitive1D (fun x ↦ b x / D x) U)
    (hflux : ∀ x : ℝ, deriv (fun y ↦ D y * p y) x - b x * p x = C) :
    (∀ x : ℝ, deriv (fun y ↦ D y * p y * Real.exp (-U y)) x = C * Real.exp (-U x)) ∧
    (∀ x x₀ : ℝ, p x = (Real.exp (U x) / D x) *
      (D x₀ * p x₀ * Real.exp (-U x₀) + C * ∫ y in x₀..x, Real.exp (-U y))) := by
  rw [hasPrimitive1D_iff] at hU
  have hDp_diff : Differentiable ℝ (fun y ↦ D y * p y) :=
    (differentiable_of_contDiff_one hD_cd).mul (differentiable_of_contDiff_one hp_cd)
  have hU_diff : Differentiable ℝ U := differentiable_of_contDiff_one hU.1
  have hderiv : ∀ x : ℝ,
      deriv (fun y ↦ D y * p y * Real.exp (-U y)) x = C * Real.exp (-U x) := by
    intro x
    have h1 : HasDerivAt (fun y ↦ D y * p y) (deriv (fun y ↦ D y * p y) x) x :=
      (hDp_diff x).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ Real.exp (-U y)) (Real.exp (-U x) * (-deriv U x)) x :=
      ((hU_diff x).hasDerivAt.neg).exp
    have hmul : deriv (fun y ↦ D y * p y * Real.exp (-U y)) x =
        deriv (fun y ↦ D y * p y) x * Real.exp (-U x) +
          D x * p x * (Real.exp (-U x) * -deriv U x) :=
      (h1.mul h2).deriv
    rw [hmul, hU.2 x]
    have hcancel : D x * p x * (Real.exp (-U x) * -(b x / D x)) =
        -(b x * p x) * Real.exp (-U x) := by
      have hDne : D x ≠ 0 := (hD x).ne'
      field_simp [hDne]
    rw [hcancel, ← add_mul, ← sub_eq_add_neg, hflux x]
  refine ⟨hderiv, fun x x₀ ↦ ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ C * Real.exp (-U y)) :=
    continuous_const.mul (Real.continuous_exp.comp hU_diff.continuous.neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hderiv y) ▸ (((hDp_diff y).mul (hU_diff y).neg.exp).hasDerivAt))
    (hcont.intervalIntegrable x₀ x)
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [Pi.mul_apply, Pi.neg_apply] at hftc
  have hsolve : D x * p x * Real.exp (-U x) =
      D x₀ * p x₀ * Real.exp (-U x₀) + C * ∫ y in x₀..x, Real.exp (-U y) := by
    linarith
  have hDne : D x ≠ 0 := (hD x).ne'
  rw [← hsolve]
  have hexp : Real.exp (U x) * Real.exp (-U x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    p x = (Real.exp (U x) * Real.exp (-U x)) * (D x * p x) / D x := by
      rw [hexp, one_mul, mul_div_cancel_left₀ _ hDne]
    _ = Real.exp (U x) / D x * (D x * p x * Real.exp (-U x)) := by
      ring

/-- Every normalized 1D Gibbs density `p = gibbsDensity1D D U` (`\eqref{inv}`) with `b ∈ C^1`,
`D ∈ C^2` strictly positive, `U' = b / D`, and integrable speed measure satisfies the 1D
stationary Fokker–Planck equation `(D p)'' - (b p)' = 0` (`\eqref{eq-den}`,
`SIP-20251201.tex:362`). -/
theorem gibbsDensity1D_solvesStationaryFP1D {b D U : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hD : ContDiff ℝ 2 D)
    (hD_pos : ∀ x : ℝ, 0 < D x)
    (hU : HasPrimitive1D (fun x ↦ b x / D x) U)
    (hint : Integrable (fun x ↦ Real.exp (U x) / D x) volume) :
    SolvesStationaryFP1D b D (gibbsDensity1D D U) := by
  have hZ_pos : 0 < ∫ y : ℝ, Real.exp (U y) / D y :=
    speedMeasure_integral_pos ((isIntegrableSpeedMeasure1D_iff b D U).mpr ⟨hD_pos, hU, hint⟩)
  rw [hasPrimitive1D_iff] at hU
  have hU_diff : Differentiable ℝ U := differentiable_of_contDiff_one hU.1
  have hderivU_eq : deriv U = fun x ↦ b x / D x := funext hU.2
  have hderivU_cd1 : ContDiff ℝ 1 (deriv U) := by
    rw [hderivU_eq]
    exact hb.div (hD.of_le (by norm_num)) (fun x ↦ (hD_pos x).ne')
  have hU_cd2 : ContDiff ℝ 2 U :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hU_diff, fun hω ↦ by simp at hω, hderivU_cd1⟩
  have hp_cd2 : ContDiff ℝ 2 (gibbsDensity1D D U) := by
    have hfn : gibbsDensity1D D U =
        fun x ↦ (Real.exp (U x) / D x) / (∫ y : ℝ, Real.exp (U y) / D y) :=
      funext (gibbsDensity1D_def D U)
    rw [hfn]
    exact ((Real.contDiff_exp.comp hU_cd2).div hD (fun x ↦ (hD_pos x).ne')).div_const _
  let Z : ℝ := ∫ y : ℝ, Real.exp (U y) / D y
  have hDp_eq : (fun y : ℝ ↦ D y * gibbsDensity1D D U y) =
      fun y ↦ Real.exp (U y) / Z := by
    ext y
    rw [gibbsDensity1D_def]
    dsimp only [Z]
    have hDne : D y ≠ 0 := (hD_pos y).ne'
    field_simp [hDne]
  have hDp_deriv : deriv (fun y ↦ D y * gibbsDensity1D D U y) =
      fun y ↦ b y * gibbsDensity1D D U y := by
    ext x
    rw [hDp_eq]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (U y) / Z)
        ((Real.exp (U x) * deriv U x) / Z) x :=
      ((hU_diff x).hasDerivAt.exp).div_const Z
    rw [hd.deriv, hU.2 x, gibbsDensity1D_def]
    dsimp only [Z]
    have hDne : D x ≠ 0 := (hD_pos x).ne'
    field_simp [hDne]
  rw [solvesStationaryFP1D_iff]
  exact ⟨hD, hb, hp_cd2, fun x ↦ by rw [hDp_deriv, sub_self]⟩

/-- **Sharp repair of `SIP-20251201.tex:354`**: under Feller's non-exit scale condition
`HasNonExitScale1D U x₀`, every strictly positive integrable solution `p` of `(D p)'' - (b p)' = 0`
has zero flux `C = 0` and equals the normalized Gibbs density `gibbsDensity1D D U` (`\eqref{inv}`).
-/
theorem fokker_planck_1d_eq_gibbs_of_nonexit {b D p U : ℝ → ℝ} {x₀ : ℝ}
    (hfp : SolvesStationaryFP1D b D p)
    (hp : IsPositiveProbabilityDensity p volume)
    (hspeed : IsIntegrableSpeedMeasure1D b D U)
    (hnonexit : HasNonExitScale1D U x₀) :
    (∀ x : ℝ, deriv (fun y ↦ D y * p y) x - b x * p x = 0) ∧
    p = gibbsDensity1D D U := by
  obtain ⟨C, hflux⟩ := fokker_planck_1d_first_integral hfp
  have hZ_pos : 0 < ∫ y : ℝ, Real.exp (U y) / D y := speedMeasure_integral_pos hspeed
  rw [solvesStationaryFP1D_iff] at hfp
  rw [isPositiveProbabilityDensity_iff] at hp
  rw [isIntegrableSpeedMeasure1D_iff] at hspeed
  rw [hasNonExitScale1D_iff] at hnonexit
  obtain ⟨hD_cd2, _, hp_cd2, _⟩ := hfp
  obtain ⟨hp_pos, _, hp_one⟩ := hp
  obtain ⟨hD_pos, hU, _⟩ := hspeed
  obtain ⟨_, hsol⟩ := fokker_planck_1d_integrating_factor hD_pos
    (hD_cd2.of_le (by norm_num)) (hp_cd2.of_le (by norm_num)) hU hflux
  have hU_cont : Continuous (fun y : ℝ ↦ Real.exp (-U y)) :=
    Real.continuous_exp.comp
      ((differentiable_of_contDiff_one ((hasPrimitive1D_iff _ _).mp hU).1).continuous.neg)
  have hU_nn : ∀ y : ℝ, 0 ≤ Real.exp (-U y) := fun y ↦ (Real.exp_pos _).le
  let A : ℝ := D x₀ * p x₀ * Real.exp (-U x₀)
  have hA_pos : 0 < A := mul_pos (mul_pos (hD_pos x₀) (hp_pos x₀)) (Real.exp_pos _)
  have hC_zero : C = 0 := by
    by_contra hCne
    rcases lt_or_gt_of_ne hCne with hClt | hCgt
    · have hnegC : 0 < -C := neg_pos.mpr hClt
      obtain ⟨x, _, hgt⟩ := not_integrableOn_Ici_implies_unbounded hU_cont hU_nn
        hnonexit.1 (A / (-C))
      have hlin : A + C * ∫ y in x₀..x, Real.exp (-U y) < 0 := by
        have hmul := mul_lt_mul_of_pos_left hgt hnegC
        rw [mul_div_cancel₀ _ hnegC.ne'] at hmul
        linarith
      have hfac : 0 < Real.exp (U x) / D x := div_pos (Real.exp_pos _) (hD_pos x)
      have hpx_neg : p x < 0 := by
        rw [hsol x x₀]
        exact mul_neg_of_pos_of_neg hfac hlin
      linarith [hp_pos x]
    · obtain ⟨x, _, hgt⟩ := not_integrableOn_Iic_implies_unbounded hU_cont hU_nn
        hnonexit.2 (A / C)
      have hsymm : ∫ y in x₀..x, Real.exp (-U y) = -∫ y in x..x₀, Real.exp (-U y) :=
        intervalIntegral.integral_symm x x₀
      have hlin : A + C * ∫ y in x₀..x, Real.exp (-U y) < 0 := by
        rw [hsymm]
        have hmul := mul_lt_mul_of_pos_left hgt hCgt
        rw [mul_div_cancel₀ _ hCgt.ne'] at hmul
        linarith
      have hfac : 0 < Real.exp (U x) / D x := div_pos (Real.exp_pos _) (hD_pos x)
      have hpx_neg : p x < 0 := by
        rw [hsol x x₀]
        exact mul_neg_of_pos_of_neg hfac hlin
      linarith [hp_pos x]
  refine ⟨fun x ↦ by rw [hflux x, hC_zero], ?_⟩
  have hp_form : ∀ x : ℝ, p x = A * (Real.exp (U x) / D x) := by
    intro x
    rw [hsol x x₀, hC_zero, zero_mul, add_zero, mul_comm]
  have hint_eq : ∫ x : ℝ, p x = A * ∫ y : ℝ, Real.exp (U y) / D y := by
    have hfn : p = fun x ↦ A * (Real.exp (U x) / D x) := funext hp_form
    rw [hfn, integral_const_mul]
  rw [hp_one] at hint_eq
  have hA_eq : A = (∫ y : ℝ, Real.exp (U y) / D y)⁻¹ :=
    eq_inv_of_mul_eq_one_left hint_eq.symm
  ext x
  rw [hp_form x, hA_eq, gibbsDensity1D_def]
  ring

/-- **Counterexample (`README.md#formalization-notes` Item 1, `SIP-20251201.tex:354`)**: with
`D(x) = b(x) = e^{2x} + e^{-x}`, `U(x) = x`, and `p(x) = c / (e^{2x} + e^{-x})`, the speed
measure `∫_ℝ e^{U}/D dx < ∞` is integrable and `p` is a strictly positive smooth probability
density solving `(D p)'' - (b p)' = 0`, yet the probability flux `(D p)' - b p = -c ≠ 0` is
nonzero and `p ≠ gibbsDensity1D D U`. -/
theorem erratum_fokker_planck_1d_nonzero_flux_counterexample :
    ∃ (b D U p : ℝ → ℝ),
      IsIntegrableSpeedMeasure1D b D U ∧
      IsPositiveProbabilityDensity p volume ∧
      SolvesStationaryFP1D b D p ∧
      deriv (fun y ↦ D y * p y) 0 - b 0 * p 0 ≠ 0 ∧
      p ≠ gibbsDensity1D D U := by
  let D : ℝ → ℝ := fun x ↦ Real.exp (2 * x) + Real.exp (-x)
  let b : ℝ → ℝ := D
  let U : ℝ → ℝ := fun x ↦ x
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hD_cd2 : ContDiff ℝ 2 D :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp contDiff_neg)
  have hU_prim : HasPrimitive1D (fun x ↦ b x / D x) U := by
    rw [hasPrimitive1D_iff]
    refine ⟨contDiff_id.of_le le_top, fun x ↦ ?_⟩
    simp [U, b, div_self (hD_pos x).ne']
  have hspeed_int : Integrable (fun x : ℝ ↦ Real.exp (U x) / D x) volume := by
    refine integrable_exp_neg_abs.mono'
      ((Real.continuous_exp.comp continuous_id).div hD_cd2.continuous
        (fun x ↦ (hD_pos x).ne')).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hD_pos x).le)]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have hden : Real.exp (2 * x) ≤ D x := le_add_of_nonneg_right (Real.exp_pos _).le
      calc
        Real.exp x / D x ≤ Real.exp x / Real.exp (2 * x) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
        _ = Real.exp (-x) := by
          rw [← Real.exp_sub]; ring_nf
    · push Not at hx
      rw [abs_of_neg hx, neg_neg]
      have hden : Real.exp (-x) ≤ D x := le_add_of_nonneg_left (Real.exp_pos _).le
      calc
        Real.exp x / D x ≤ Real.exp x / Real.exp (-x) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
        _ = Real.exp (2 * x) := by
          rw [← Real.exp_sub]; ring_nf
        _ ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  have hinv_int : Integrable (fun x : ℝ ↦ (D x)⁻¹) volume := by
    refine integrable_exp_neg_abs.mono'
      (hD_cd2.continuous.inv₀ (fun x ↦ (hD_pos x).ne')).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hD_pos x).le)]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have hden : Real.exp (2 * x) ≤ D x := le_add_of_nonneg_right (Real.exp_pos _).le
      calc
        (D x)⁻¹ ≤ (Real.exp (2 * x))⁻¹ := inv_anti₀ (Real.exp_pos _) hden
        _ = Real.exp (-2 * x) := by rw [← Real.exp_neg]; ring_nf
        _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    · push Not at hx
      rw [abs_of_neg hx, neg_neg]
      have hden : Real.exp (-x) ≤ D x := le_add_of_nonneg_left (Real.exp_pos _).le
      calc
        (D x)⁻¹ ≤ (Real.exp (-x))⁻¹ := inv_anti₀ (Real.exp_pos _) hden
        _ = Real.exp x := by rw [← Real.exp_neg, neg_neg]
  have hZinv_pos : 0 < ∫ y : ℝ, (D y)⁻¹ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ inv_nonneg.mpr (hD_pos y).le) hinv_int]
    have hsupp : Function.support (fun y : ℝ ↦ (D y)⁻¹) = univ := by
      ext y; simp [Function.mem_support, (hD_pos y).ne']
    rw [hsupp]
    simp
  let c : ℝ := (∫ y : ℝ, (D y)⁻¹)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZinv_pos
  let p : ℝ → ℝ := fun x ↦ c * (D x)⁻¹
  have hp_pos_prob : IsPositiveProbabilityDensity p volume := by
    rw [isPositiveProbabilityDensity_iff]
    refine ⟨fun x ↦ mul_pos hc_pos (inv_pos.mpr (hD_pos x)), hinv_int.const_mul c, ?_⟩
    simp only [p, integral_const_mul, c, inv_mul_cancel₀ hZinv_pos.ne']
  have hDp_const : (fun y : ℝ ↦ D y * p y) = fun _ ↦ c := by
    ext y
    simp only [p]
    rw [mul_left_comm, mul_inv_cancel₀ (hD_pos y).ne', mul_one]
  have hfp : SolvesStationaryFP1D b D p := by
    rw [solvesStationaryFP1D_iff]
    refine ⟨hD_cd2, hD_cd2.of_le (by norm_num),
      contDiff_const.mul (hD_cd2.inv fun x ↦ (hD_pos x).ne'), fun x ↦ ?_⟩
    change deriv (deriv (fun y ↦ D y * p y)) x - deriv (fun y ↦ D y * p y) x = 0
    rw [hDp_const]
    simp
  have hflux_ne : deriv (fun y ↦ D y * p y) 0 - b 0 * p 0 ≠ 0 := by
    have hb0 : b 0 * p 0 = c := congrFun hDp_const 0
    rw [hDp_const, hb0]
    simp [hc_pos.ne']
  have hspeed : IsIntegrableSpeedMeasure1D b D U :=
    (isIntegrableSpeedMeasure1D_iff _ _ _).mpr ⟨hD_pos, hU_prim, hspeed_int⟩
  have hZ_pos : 0 < ∫ y : ℝ, Real.exp (U y) / D y := speedMeasure_integral_pos hspeed
  have hp_ne_gibbs : p ≠ gibbsDensity1D D U := by
    intro heq
    have h0 := congrArg (fun f : ℝ → ℝ ↦ D 0 * f 0) heq
    have h1 := congrArg (fun f : ℝ → ℝ ↦ D 1 * f 1) heq
    have hL0 : D 0 * p 0 = c := congrFun hDp_const 0
    have hL1 : D 1 * p 1 = c := congrFun hDp_const 1
    rw [hL0, gibbsDensity1D_def] at h0
    rw [hL1, gibbsDensity1D_def] at h1
    have hR0 : D 0 * (Real.exp (U 0) / D 0 / ∫ y : ℝ, Real.exp (U y) / D y) =
        Real.exp (U 0) / ∫ y : ℝ, Real.exp (U y) / D y := by
      have hD0 : D 0 ≠ 0 := (hD_pos 0).ne'
      field_simp [hD0]
    have hR1 : D 1 * (Real.exp (U 1) / D 1 / ∫ y : ℝ, Real.exp (U y) / D y) =
        Real.exp (U 1) / ∫ y : ℝ, Real.exp (U y) / D y := by
      have hD1 : D 1 ≠ 0 := (hD_pos 1).ne'
      field_simp [hD1]
    rw [hR0] at h0
    rw [hR1] at h1
    have hexp_eq : Real.exp (U 0) = Real.exp (U 1) :=
      (div_left_inj₀ hZ_pos.ne').mp (h0.symm.trans h1)
    have h01 : (0 : ℝ) = 1 := Real.exp_injective hexp_eq
    norm_num at h01
  exact ⟨b, D, U, p, hspeed, hp_pos_prob, hfp, hflux_ne, hp_ne_gibbs⟩

/-! ### 2. Theorem 3.1 (`\label{tm-b}`): 1D drift inversion -/

/-- **Theorem 3.1 (`\label{tm-b}`)**: for a fixed strictly positive diffusion coefficient
`D : ℝ → ℝ` and drifts `b₁, b₂` with integrable speed measures, `p_{b₁,D} = p_{b₂,D}` if and only
if `b₁ = b₂`. -/
theorem drift_inversion_1d {D b₁ b₂ U₁ U₂ : ℝ → ℝ}
    (h₁ : IsIntegrableSpeedMeasure1D b₁ D U₁)
    (h₂ : IsIntegrableSpeedMeasure1D b₂ D U₂) :
    gibbsDensity1D D U₁ = gibbsDensity1D D U₂ ↔ b₁ = b₂ := by
  constructor
  · intro heq
    have hZ₁ : 0 < ∫ y : ℝ, Real.exp (U₁ y) / D y := speedMeasure_integral_pos h₁
    have hZ₂ : 0 < ∫ y : ℝ, Real.exp (U₂ y) / D y := speedMeasure_integral_pos h₂
    rw [isIntegrableSpeedMeasure1D_iff] at h₁ h₂
    obtain ⟨hD_pos, hU₁, _⟩ := h₁
    obtain ⟨_, hU₂, _⟩ := h₂
    rw [hasPrimitive1D_iff] at hU₁ hU₂
    let Z₁ : ℝ := ∫ y : ℝ, Real.exp (U₁ y) / D y
    let Z₂ : ℝ := ∫ y : ℝ, Real.exp (U₂ y) / D y
    have hlog_eq : ∀ x : ℝ, U₁ x = U₂ x + (Real.log Z₁ - Real.log Z₂) := by
      intro x
      have hx := congrFun heq x
      simp only [gibbsDensity1D_def] at hx
      change (Real.exp (U₁ x) / D x) / Z₁ = (Real.exp (U₂ x) / D x) / Z₂ at hx
      have hmul : Real.exp (U₁ x) * Z₂ = Real.exp (U₂ x) * Z₁ := by
        have hDne : D x ≠ 0 := (hD_pos x).ne'
        have hZ₁ne : Z₁ ≠ 0 := hZ₁.ne'
        have hZ₂ne : Z₂ ≠ 0 := hZ₂.ne'
        field_simp [hDne, hZ₁ne, hZ₂ne] at hx
        linarith
      have hlog := congrArg Real.log hmul
      rw [Real.log_mul (Real.exp_ne_zero _) hZ₂.ne',
        Real.log_mul (Real.exp_ne_zero _) hZ₁.ne',
        Real.log_exp, Real.log_exp] at hlog
      linarith
    ext x
    have hderiv_eq : deriv U₁ x = deriv U₂ x := by
      have hfn : U₁ = fun y ↦ U₂ y + (Real.log Z₁ - Real.log Z₂) := funext hlog_eq
      rw [hfn, deriv_add_const]
    rw [hU₁.2 x, hU₂.2 x] at hderiv_eq
    exact (div_left_inj₀ (hD_pos x).ne').mp hderiv_eq
  · rintro rfl
    rw [isIntegrableSpeedMeasure1D_iff] at h₁ h₂
    exact gibbsDensity1D_congr_primitive h₁.2.1 h₂.2.1

/-- Canonical normalized 1D Gibbs density `p_{b,D}` associated to an admissible pair `(b, D) ∈ A`
(`\eqref{inv}`), independent of the choice of primitive. -/
def gibbsDensityOfAdmissible1D (b D : ℝ → ℝ) (h : IsAdmissible1D b D) : ℝ → ℝ :=
  gibbsDensity1D D (Classical.choose ((isAdmissible1D_iff b D).mp h).2.2.2)

theorem gibbsDensityOfAdmissible1D_def (b D : ℝ → ℝ) (h : IsAdmissible1D b D) :
    gibbsDensityOfAdmissible1D b D h =
      gibbsDensity1D D (Classical.choose ((isAdmissible1D_iff b D).mp h).2.2.2) := by
  simp [gibbsDensityOfAdmissible1D]

/-- Admissible-pair form of Theorem 3.1 (`\label{tm-b}`): for fixed `D` and admissible drifts
`b₁, b₂`, `p_{b₁,D} = p_{b₂,D}` if and only if `b₁ = b₂`. -/
theorem drift_inversion_1d_admissible {D b₁ b₂ : ℝ → ℝ}
    (h₁ : IsAdmissible1D b₁ D) (h₂ : IsAdmissible1D b₂ D) :
    gibbsDensityOfAdmissible1D b₁ D h₁ = gibbsDensityOfAdmissible1D b₂ D h₂ ↔ b₁ = b₂ :=
  drift_inversion_1d (Classical.choose_spec ((isAdmissible1D_iff b₁ D).mp h₁).2.2.2).1
    (Classical.choose_spec ((isAdmissible1D_iff b₂ D).mp h₂).2.2.2).1

/-! ### 3. Remark 3.1 (`\label{rk-bs}`): Simultaneous drift–diffusion non-identifiability -/

/-- **Remark 3.1 (`\label{rk-bs}`)**: given any `C^2` strictly positive probability density `p` on
`ℝ` and any two distinct `C^2` strictly positive diffusion coefficients `D₁ ≠ D₂`, defining
`b_k := (D_k p)' / p` produces two distinct pairs `(b₁, D₁) ≠ (b₂, D₂)` sharing the exact same
stationary Fokker–Planck density `p`. -/
theorem simultaneous_drift_diffusion_nonidentifiability {p D₁ D₂ : ℝ → ℝ}
    (hp_cd : ContDiff ℝ 2 p) (hp : IsPositiveProbabilityDensity p volume)
    (hD₁_cd : ContDiff ℝ 2 D₁) (hD₂_cd : ContDiff ℝ 2 D₂)
    (hD_ne : D₁ ≠ D₂) :
    let b₁ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ D₁ y * p y) x / p x
    let b₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ D₂ y * p y) x / p x
    (b₁, D₁) ≠ (b₂, D₂) ∧
    SolvesStationaryFP1D b₁ D₁ p ∧
    SolvesStationaryFP1D b₂ D₂ p := by
  rw [isPositiveProbabilityDensity_iff] at hp
  obtain ⟨hp_pos, _, _⟩ := hp
  let b₁ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ D₁ y * p y) x / p x
  let b₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ D₂ y * p y) x / p x
  have hfp_of : ∀ (D_k : ℝ → ℝ), ContDiff ℝ 2 D_k →
      SolvesStationaryFP1D (fun x ↦ deriv (fun y ↦ D_k y * p y) x / p x) D_k p := by
    intro D_k hDk
    rw [solvesStationaryFP1D_iff]
    have hDp_cd1 : ContDiff ℝ 1 (deriv (fun y ↦ D_k y * p y)) :=
      contDiff_deriv_real (m := 1) (hDk.mul hp_cd)
    have hp_cd1 : ContDiff ℝ 1 p := hp_cd.of_le (by norm_num)
    refine ⟨hDk, hDp_cd1.div hp_cd1 (fun x ↦ (hp_pos x).ne'), hp_cd, fun x ↦ ?_⟩
    have hbp_eq : (fun y : ℝ ↦ (deriv (fun z ↦ D_k z * p z) y / p y) * p y) =
        deriv (fun z ↦ D_k z * p z) := by
      ext y
      exact div_mul_cancel₀ _ (hp_pos y).ne'
    rw [hbp_eq, sub_self]
  refine ⟨fun hpair ↦ hD_ne (Prod.mk.inj hpair).2, hfp_of D₁ hD₁_cd, hfp_of D₂ hD₂_cd⟩

end Papers.arxiv_2512_01307
