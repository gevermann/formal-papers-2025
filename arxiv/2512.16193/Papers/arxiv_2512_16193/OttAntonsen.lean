module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Keisuke Taga, Riccardo Muolo,
   Bob Rink, Hiroya Nakao, "Emergence of higher-order interactions in systems of coupled
   Kuramoto oscillators with time delay", arXiv:2512.16193 (v1),
   https://arxiv.org/abs/2512.16193, DOI: https://doi.org/10.1103/s2n5-4ps2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_16193.Models

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ott--Antonsen Manifold Reduction, Cauchy Residue Closure, and Polar ODEs

Continuum continuity equation, Fourier mode hierarchy, Ott--Antonsen invariant manifold,
Lorentzian Cauchy residue closure (`z₂ = z₁²`), `γ → 0⁺` limit, and polar `(R, Ψ)` reduction
(`main.tex` Eqs. `(10)`--`(13)`, lines 259--297; Appendix A.3 Eqs. `(A11)`--`(A22)`, lines
801--907). See `README.md#formalization-notes` for the `m = 1` factor `-imω` vs `-iω` in
Eq. `(A14)` and the sign convention `ω₀ - iγ` vs `ω₀ + iγ` in Eq. `(A21)`.
-/

namespace Papers.arxiv_2512_16193

open scoped BigOperators
open Complex Real MeasureTheory Filter Topology

public section

/-! ### 1. Continuum Continuity Equation & Fourier Mode Hierarchy (Eqs. A11–A15) -/

/-- Continuum phase velocity `v(θ) = ω + (e^{-iθ} H - e^{iθ} H*) / (2i)` (`main.tex` Eq. A12). -/
noncomputable def continuumPhaseVel (ω : ℝ) (H : ℂ) (θ : ℝ) : ℝ :=
  ω + ((Complex.exp (-Complex.I * (θ : ℂ)) * H -
    Complex.exp (Complex.I * (θ : ℂ)) * star H) / (2 * Complex.I)).re
theorem continuumPhaseVel_def (ω : ℝ) (H : ℂ) (θ : ℝ) : continuumPhaseVel ω H θ =
    ω + ((Complex.exp (-Complex.I * (θ : ℂ)) * H -
      Complex.exp (Complex.I * (θ : ℂ)) * star H) / (2 * Complex.I)).re := by
  unfold continuumPhaseVel; rfl
/-- Complex-cast identity for `continuumPhaseVel`. -/
theorem continuumPhaseVel_ofReal (ω : ℝ) (H : ℂ) (θ : ℝ) :
    (continuumPhaseVel ω H θ : ℂ) = (ω : ℂ) + (Complex.exp (-Complex.I * (θ : ℂ)) * H -
      Complex.exp (Complex.I * (θ : ℂ)) * star H) / (2 * Complex.I) := by
  rw [continuumPhaseVel_def, Complex.ofReal_add]; congr 1
  set w : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * H
  rw [show Complex.exp (Complex.I * (θ : ℂ)) * star H = star w by
      simp only [w, star_mul', star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal]; ring,
    show (w - star w) / (2 * Complex.I) = (w.im : ℂ) by
      rw [star_def, Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero], Complex.ofReal_re]
/-- Continuum `m`-th lagged complex order parameter (`main.tex` Eq. A11). -/
noncomputable def continuumLaggedOrderParam (P : ℝ → ℝ → ℂ) (g : ℝ → ℝ) (τ : ℝ) (m : ℤ) : ℂ :=
  ∫ ω', ∫ θ' in (0 : ℝ)..(2 * Real.pi),
    Complex.exp ((m : ℂ) * Complex.I * ((θ' - ω' * τ : ℝ) : ℂ)) * P θ' ω' * (g ω' : ℂ)
theorem continuumLaggedOrderParam_def (P : ℝ → ℝ → ℂ) (g : ℝ → ℝ) (τ : ℝ) (m : ℤ) :
    continuumLaggedOrderParam P g τ m = ∫ ω', ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((m : ℂ) * Complex.I * ((θ' - ω' * τ : ℝ) : ℂ)) * P θ' ω' * (g ω' : ℂ) := by
  unfold continuumLaggedOrderParam; rfl
/-- `m`-th Fourier mode `Pₘ = ∫₀^{2π} P(θ) e^{-imθ} dθ` (`main.tex` Eq. A13). -/
noncomputable def phaseFourierMode (P : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))
theorem phaseFourierMode_def (P : ℝ → ℂ) (m : ℤ) : phaseFourierMode P m =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) := by
  unfold phaseFourierMode; rfl
/-- Expressing `continuumLaggedOrderParam` via `phaseFourierMode` (`main.tex` Eqs. A11, A13). -/
theorem continuumLaggedOrderParam_eq_integral_phaseFourierMode
    (P : ℝ → ℝ → ℂ) (g : ℝ → ℝ) (τ : ℝ) (m : ℤ) :
    continuumLaggedOrderParam P g τ m =
      ∫ ω', Complex.exp (-(m : ℂ) * Complex.I * ((ω' * τ : ℝ) : ℂ)) *
        phaseFourierMode (fun θ' ↦ P θ' ω') (-m) * (g ω' : ℂ) := by
  rw [continuumLaggedOrderParam_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
  simp only [phaseFourierMode_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
  rw [show Complex.exp ((m : ℂ) * Complex.I * ((θ' - ω' * τ : ℝ) : ℂ)) =
      Complex.exp (-(m : ℂ) * Complex.I * ((ω' * τ : ℝ) : ℂ)) *
        Complex.exp (-((-m : ℤ) : ℂ) * Complex.I * (θ' : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
/-- Reality symmetry `P_{-m} = star Pₘ` when `P(θ)` is real-valued (`main.tex` line 832). -/
theorem phaseFourierMode_neg_of_real (p : ℝ → ℝ) (m : ℤ)
    (hp : IntervalIntegrable (fun θ ↦ (p θ : ℂ) * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)))
      volume 0 (2 * Real.pi)) :
    phaseFourierMode (fun θ ↦ (p θ : ℂ)) (-m) = star (phaseFourierMode (fun θ ↦ (p θ : ℂ)) m) := by
  rw [phaseFourierMode_def, phaseFourierMode_def]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hp
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (p θ : ℂ) * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)))
  rw [← hcomm]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [← Complex.exp_conj]
/-- The forcing expression `G` in `main.tex` Eq. A15 coincides with `meanFieldCouplingField`. -/
theorem couplingFieldG_eq_meanFieldCouplingField (ε τ ω : ℝ) (z₁ z₂ : ℂ) :
    ((ε : ℂ) - ((ε ^ 2 * τ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω * τ : ℝ))) * z₁ +
      ((ε ^ 2 * τ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω * τ : ℝ)) * star z₁ * z₂ =
      meanFieldCouplingField ε τ ω z₁ z₂ := by
  rw [meanFieldCouplingField_def]; ring
private lemma hasDerivAt_continuumPhaseVel_complex (ω : ℝ) (H : ℂ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (continuumPhaseVel ω H x : ℂ))
      (((-Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) * H -
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) * star H) / (2 * Complex.I)) θ := by
  rw [show (fun x : ℝ ↦ (continuumPhaseVel ω H x : ℂ)) = fun x : ℝ ↦ (ω : ℂ) +
      (Complex.exp (-Complex.I * (x : ℂ)) * H - Complex.exp (Complex.I * (x : ℂ)) * star H) /
        (2 * Complex.I) from funext (continuumPhaseVel_ofReal ω H)]
  have hexp : ∀ c : ℂ, HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
      (c * Complex.exp (c * (θ : ℂ))) θ := fun c ↦ by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c).cexp
  exact ((((hexp (-Complex.I)).mul_const H).sub
    ((hexp Complex.I).mul_const (star H))).div_const (2 * Complex.I)).const_add _
/-- Spatial integration by parts on `[0, 2π]` for `-∂_θ(v(θ) f(θ))` (`main.tex` Eqs. A12–A14). -/
theorem integral_neg_deriv_flux_mul_exp (ω : ℝ) (H : ℂ) {f f' : ℝ → ℂ}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' θ) θ)
    (hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hper : f (2 * Real.pi) = f 0) (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), -deriv (fun θ' ↦ (continuumPhaseVel ω H θ' : ℂ) * f θ') θ *
        Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) =
      -Complex.I * (m : ℂ) * (ω : ℂ) * phaseFourierMode f m -
        ((m : ℂ) / 2) * (H * phaseFourierMode f (m + 1) - star H * phaseFourierMode f (m - 1)) := by
  set vC : ℝ → ℂ := fun θ ↦ (continuumPhaseVel ω H θ : ℂ)
  set eM : ℝ → ℂ := fun θ ↦ Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))
  have hv_deriv : ∀ θ : ℝ, HasDerivAt vC _ θ := hasDerivAt_continuumPhaseVel_complex ω H
  have hv_cont : Continuous vC := continuous_iff_continuousAt.mpr fun θ ↦ (hv_deriv θ).continuousAt
  have hdv_cont : Continuous (deriv vC) := by
    rw [show deriv vC = fun θ : ℝ ↦ ((-Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) * H -
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) * star H) / (2 * Complex.I) from
      funext fun θ ↦ (hv_deriv θ).deriv]
    have hc : Continuous (fun θ : ℝ ↦ (θ : ℂ)) := Complex.continuous_ofReal; fun_prop
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    fun θ hθ ↦ (hf θ hθ).continuousAt.continuousWithinAt
  have he_cont : ∀ k : ℤ, Continuous (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (θ : ℂ))) :=
    fun k ↦ by have hc : Continuous (fun θ : ℝ ↦ (θ : ℂ)) := Complex.continuous_ofReal; fun_prop
  have hvf_cont : ContinuousOn (deriv (fun x ↦ vC x * f x)) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    ((hdv_cont.continuousOn.mul hf_cont).add (hv_cont.continuousOn.mul hf'_cont)).congr
      fun θ hθ ↦ (by rw [(hv_deriv θ).deriv]; exact (hv_deriv θ).mul (hf θ hθ) :
        HasDerivAt (fun x ↦ vC x * f x) (deriv vC θ * f θ + vC θ * f' θ) θ).deriv
  have hprod_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun x ↦ vC x * f x * eM x)
      (deriv (fun x ↦ vC x * f x) θ * eM θ + vC θ * f θ * (-(m : ℂ) * Complex.I * eM θ)) θ := by
    rw [Set.uIcc_of_le (by positivity)]; intro θ hθ
    have hvf : HasDerivAt (fun x ↦ vC x * f x) _ θ := (hv_deriv θ).mul (hf θ hθ)
    rw [hvf.deriv]; exact hvf.mul (by simpa [eM, mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-(m : ℂ) * Complex.I)).cexp)
  have hint1 : IntervalIntegrable
      (fun θ ↦ deriv (fun x ↦ vC x * f x) θ * eM θ) volume 0 (2 * Real.pi) :=
    (hvf_cont.mul (he_cont m).continuousOn).intervalIntegrable_of_Icc (by positivity)
  have hint2 : IntervalIntegrable (fun θ ↦ vC θ * f θ * (-(m : ℂ) * Complex.I * eM θ))
      volume 0 (2 * Real.pi) := ((hv_cont.continuousOn.mul hf_cont).mul
    (continuous_const.mul (he_cont m)).continuousOn).intervalIntegrable_of_Icc (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  have h2pi : ∀ k : ℤ, Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
    fun k ↦ by rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hvper : vC (2 * Real.pi) = vC 0 := by
    simp only [vC, continuumPhaseVel_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        ((-1 : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        ((1 : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, h2pi, h2pi]
  have heM_per : eM (2 * Real.pi) = eM 0 := by
    simp only [eM, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show -(m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      ((-m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, h2pi]
  rw [hvper, hper, heM_per, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), -deriv (fun x ↦ vC x * f x) θ * eM θ) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun x ↦ vC x * f x) θ * eM θ) by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun θ _ ↦ by ring,
    eq_neg_of_add_eq_zero_left hftc, neg_neg]
  have hpoint : ∀ θ : ℝ, vC θ * f θ * (-(m : ℂ) * Complex.I * eM θ) =
      (-Complex.I * (m : ℂ) * (ω : ℂ)) * (f θ * eM θ) - ((m : ℂ) / 2) *
        (H * (f θ * Complex.exp (-((m + 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ))) -
          star H * (f θ * Complex.exp (-((m - 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)))) := fun θ ↦ by
    simp only [vC, eM, continuumPhaseVel_ofReal]
    rw [show Complex.exp (-((m + 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) = Complex.exp (-Complex.I *
          (θ : ℂ)) * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
      show Complex.exp (-((m - 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) = Complex.exp (Complex.I *
          (θ : ℂ)) * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    field_simp [Complex.I_ne_zero]; ring
  have h_int : ∀ k : ℤ, IntervalIntegrable
      (fun θ ↦ f θ * Complex.exp (-(k : ℂ) * Complex.I * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    fun k ↦ (hf_cont.mul (he_cont k).continuousOn).intervalIntegrable_of_Icc (by positivity)
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpoint θ, intervalIntegral.integral_sub
      ((h_int m).const_mul _) (((h_int (m + 1)).const_mul _).sub ((h_int (m - 1)).const_mul _)
        |>.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((h_int (m + 1)).const_mul _) ((h_int (m - 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [phaseFourierMode_def]
/-- Fourier mode ODE hierarchy (`main.tex` Eq. A14). -/
theorem fourierMode_continuity_ode (ω : ℝ) (H : ℂ) (P : ℝ → ℝ → ℂ) (P_θ : ℝ → ℂ) (t : ℝ)
    (m : ℤ) (dPm : ℂ)
    (hθ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ' ↦ P θ' t) (P_θ θ) θ)
    (hθ_cont : ContinuousOn P_θ (Set.Icc (0 : ℝ) (2 * Real.pi))) (hper : P (2 * Real.pi) t = P 0 t)
    (ht_deriv : HasDerivAt (fun s ↦ phaseFourierMode (fun θ ↦ P θ s) m) dPm t)
    (hpde : dPm = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -deriv (fun θ' ↦ (continuumPhaseVel ω H θ' : ℂ) * P θ' t) θ *
        Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) :
    HasDerivAt (fun s ↦ phaseFourierMode (fun θ ↦ P θ s) m)
      (-Complex.I * (m : ℂ) * (ω : ℂ) * phaseFourierMode (fun θ ↦ P θ t) m - ((m : ℂ) / 2) *
        (H * phaseFourierMode (fun θ ↦ P θ t) (m + 1) -
          star H * phaseFourierMode (fun θ ↦ P θ t) (m - 1))) t := by
  rwa [← integral_neg_deriv_flux_mul_exp ω H hθ_deriv hθ_cont hper m, ← hpde]
/-- Specializing `fourierMode_continuity_ode` to `m = 1` with `P₀ = 1` (`main.tex` Eq. A14). -/
theorem fourierMode_continuity_ode_one (ω : ℝ) (H : ℂ) (P : ℝ → ℝ → ℂ) (P_θ : ℝ → ℂ)
    (t : ℝ) (dP₁ : ℂ)
    (hθ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ' ↦ P θ' t) (P_θ θ) θ)
    (hθ_cont : ContinuousOn P_θ (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hper : P (2 * Real.pi) t = P 0 t) (hnorm : phaseFourierMode (fun θ ↦ P θ t) 0 = 1)
    (ht_deriv : HasDerivAt (fun s ↦ phaseFourierMode (fun θ ↦ P θ s) 1) dP₁ t)
    (hpde : dP₁ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -deriv (fun θ' ↦ (continuumPhaseVel ω H θ' : ℂ) * P θ' t) θ *
        Complex.exp (-((1 : ℤ) : ℂ) * Complex.I * (θ : ℂ))) :
    HasDerivAt (fun s ↦ phaseFourierMode (fun θ ↦ P θ s) 1)
      (-Complex.I * (ω : ℂ) * phaseFourierMode (fun θ ↦ P θ t) 1 -
        (1 / 2 : ℂ) * (H * phaseFourierMode (fun θ ↦ P θ t) 2 - star H)) t := by
  have h1 := fourierMode_continuity_ode ω H P P_θ t 1 dP₁ hθ_deriv hθ_cont hper ht_deriv hpde
  rw [show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) - 1 = 0 from rfl, hnorm] at h1
  convert h1 using 1; push_cast; ring

/-! ### 2. Ott–Antonsen Invariant Manifold Reduction (Eqs. A16–A18) -/

/-- Right-hand side of the Ott--Antonsen amplitude equation (`main.tex` Eq. A16). -/
noncomputable def ottAntonsenAlphaRHS (ω : ℝ) (H : ℂ) (α : ℂ) : ℂ :=
  -Complex.I * (ω : ℂ) * α - (1 / 2 : ℂ) * (α ^ 2 * H - star H)
theorem ottAntonsenAlphaRHS_def (ω : ℝ) (H : ℂ) (α : ℂ) : ottAntonsenAlphaRHS ω H α =
    -Complex.I * (ω : ℂ) * α - (1 / 2 : ℂ) * (α ^ 2 * H - star H) := by
  unfold ottAntonsenAlphaRHS; rfl
/-- Invariance of the Ott--Antonsen manifold `Pₘ = αᵐ` (`m ≥ 1`) (`main.tex` Eqs. A16–A17). -/
theorem ottAntonsen_manifold_invariance (ω : ℝ) (H : ℂ) (α : ℝ → ℂ) (t : ℝ)
    (hα : HasDerivAt α (ottAntonsenAlphaRHS ω H (α t)) t) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (fun s ↦ α s ^ m) (-Complex.I * (m : ℂ) * (ω : ℂ) * α t ^ m -
      ((m : ℂ) / 2) * (H * α t ^ (m + 1) - star H * α t ^ (m - 1))) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  convert hα.pow (k + 1) using 1
  rw [ottAntonsenAlphaRHS_def]; simp only [Nat.succ_sub_one, pow_succ]; ring
/-- Conjugate mode invariance `P_{-m} = (star α)ᵐ` (`m ≥ 1`). -/
theorem ottAntonsen_manifold_invariance_neg (ω : ℝ) (H : ℂ) (α : ℝ → ℂ) (t : ℝ)
    (hα : HasDerivAt α (ottAntonsenAlphaRHS ω H (α t)) t) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (fun s ↦ star (α s) ^ m) (-Complex.I * ((-m : ℤ) : ℂ) * (ω : ℂ) * star (α t) ^ m -
      (((-m : ℤ) : ℂ) / 2) * (H * star (α t) ^ (m - 1) - star H * star (α t) ^ (m + 1))) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  convert hα.star.pow (k + 1) using 1; rw [ottAntonsenAlphaRHS_def]; simp only [star_sub,
    star_mul', star_div₀, star_one, star_ofNat, star_def, starRingEnd_self_apply, map_neg,
    Complex.conj_I, Complex.conj_ofReal, star_pow, Nat.succ_sub_one, pow_succ, Int.cast_neg,
    Int.cast_natCast]; ring
/-- Exact evolution of `Complex.normSq (α t)`: `d/dt ‖α(t)‖² = (1 - ‖α(t)‖²) Re(α(t) H)`. -/
theorem hasDerivAt_normSq_ottAntonsen (ω : ℝ) (H : ℂ) (α : ℝ → ℂ) (t : ℝ)
    (hα : HasDerivAt α (ottAntonsenAlphaRHS ω H (α t)) t) :
    HasDerivAt (fun s ↦ Complex.normSq (α s)) ((1 - Complex.normSq (α t)) * (α t * H).re) t := by
  have hre : HasDerivAt (fun s ↦ (α s * star (α s)).re) ((ottAntonsenAlphaRHS ω H (α t) *
      star (α t) + α t * star (ottAntonsenAlphaRHS ω H (α t))).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hα.mul hα.star)
  rw [show (fun s ↦ Complex.normSq (α s)) = fun s ↦ (α s * star (α s)).re from
    funext fun s ↦ by rw [star_def, Complex.mul_conj, Complex.ofReal_re]]
  convert hre using 1; rw [ottAntonsenAlphaRHS_def]; set z : ℂ := α t
  simp only [Complex.normSq_apply, star_def, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sq]; norm_num; ring
/-- On the unit circle `‖α(t)‖ = 1`, `d/dt ‖α(t)‖² = 0`. -/
theorem ottAntonsen_unitCircle_invariant (ω : ℝ) (H : ℂ) (α : ℝ → ℂ) (t : ℝ)
    (hα : HasDerivAt α (ottAntonsenAlphaRHS ω H (α t)) t) (hunit : ‖α t‖ = 1) :
    HasDerivAt (fun s ↦ Complex.normSq (α s)) 0 t := by
  simpa [Complex.normSq_eq_norm_sq, hunit] using hasDerivAt_normSq_ottAntonsen ω H α t hα
/-- Forward-invariance of the open unit disk `‖α(t)‖ < 1` along `C¹` trajectories. -/
theorem ottAntonsen_unitDisk_invariant (ω : ℝ) (H : ℝ → ℂ) (α : ℝ → ℂ) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (hα : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt α (ottAntonsenAlphaRHS ω (H t) (α t)) t)
    (hinit : ‖α t₀‖ < 1) : ‖α t₁‖ < 1 := by
  let g : ℝ → ℝ := fun t ↦ (α t * H t).re
  have hα_cont : ContinuousOn α (Set.Icc t₀ t₁) :=
    fun t ht' ↦ (hα t ht').continuousAt.continuousWithinAt
  let g_ext : ℝ → ℝ := fun t ↦ g (max t₀ (min t₁ t))
  have hg_ext_cont : Continuous g_ext :=
    (Complex.continuous_re.comp_continuousOn (hα_cont.mul hH)).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun t ↦ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (∫ s in t₀..t, g_ext s)
  have hΦ_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt Φ (Φ t * g t) t := fun t ht' ↦ by
    have hftc := (intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable t₀ t)
      (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_ext_cont.continuousAt).exp
    rw [show g_ext t = g t by simp [g_ext, min_eq_right ht'.2, max_eq_right ht'.1]] at hftc
    simpa [Φ, mul_comm] using hftc
  let ψ : ℝ → ℝ := fun t ↦ (1 - Complex.normSq (α t)) * Φ t
  have hψ_const : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt ψ 0 t := fun t ht' ↦ by
    convert ((hasDerivAt_normSq_ottAntonsen ω (H t) α t (hα t ht')).const_sub 1).mul
      (hΦ_deriv t ht') using 1; ring
  have hψ_eq : ψ t₁ = ψ t₀ := by
    rcases eq_or_lt_of_le ht with rfl | hlt; · rfl
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hlt
      (fun t ht' ↦ (hψ_const t ht').continuousAt.continuousWithinAt)
      (fun t ht' ↦ hψ_const t (Set.Ioo_subset_Icc_self ht'))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  have hψ₀_pos : 0 < ψ t₀ := by
    simp only [ψ, Φ, intervalIntegral.integral_same, Real.exp_zero, mul_one,
      Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (α t₀)]
  have h1_sub_pos : 0 < 1 - Complex.normSq (α t₁) := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle
      (le_of_lt (Real.exp_pos (∫ s in t₀..t₁, g_ext s))), hψ_eq ▸ hψ₀_pos]
  rw [← sq_lt_one_iff₀ (norm_nonneg (α t₁)), ← Complex.normSq_eq_norm_sq]; linarith

/-! ### 3. Lorentzian Frequency Distribution & Cauchy Residue Evaluation (Eqs. A19–A22) -/

private lemma lorentzian_rect_bound {ω₀ γ M : ℝ} (hγ : 0 < γ) (hM_nonneg : 0 ≤ M)
    {F : ℂ → ℂ} {p_minus p_plus : ℂ} (hp_minus : p_minus = (ω₀ : ℂ) - Complex.I * (γ : ℂ))
    (hp_plus : p_plus = (ω₀ : ℂ) + Complex.I * (γ : ℂ)) (hF_cont : ContinuousOn F {z | z.im ≤ 0})
    (hF_holo : DifferentiableOn ℂ F {z | z.im < 0})
    (hF_bound : ∀ {u : ℂ}, u.im ≤ 0 → u ≠ p_minus →
      ‖F u‖ ≤ 2 * M * (γ / Real.pi) / (‖u - p_minus‖ * ‖u - p_plus‖)) {R : ℝ} (hR : γ < R) :
    ‖∫ x : ℝ in (ω₀ - R)..(ω₀ + R), F (x : ℂ)‖ ≤
      4 * M * (γ / Real.pi) * R / ((R - γ) * (R + γ)) + 4 * M * (γ / Real.pi) / R := by
  have hR_pos : 0 < R := lt_trans hγ hR; set c₀ : ℝ := γ / Real.pi
  have hbox := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F ⟨ω₀ - R, -R⟩ ⟨ω₀ + R, 0⟩
    (hF_cont.mono fun u hu ↦ (Set.uIcc_of_le (by linarith : -R ≤ 0) ▸ hu.2).2)
    (hF_holo.mono fun u hu ↦ by
      have him := hu.2; rw [min_eq_left (by linarith : -R ≤ 0),
        max_eq_right (by linarith : -R ≤ 0)] at him; exact him.2)
  change ((∫ x in (ω₀ - R)..(ω₀ + R), F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      ∫ x in (ω₀ - R)..(ω₀ + R), F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y in (-R)..(0 : ℝ), F (((ω₀ + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y in (-R)..(0 : ℝ), F (((ω₀ - R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 at hbox
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hbox
  set I_bot := ∫ x in (ω₀ - R)..(ω₀ + R), F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
  set I_r := ∫ y in (-R)..(0 : ℝ), F (((ω₀ + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  set I_l := ∫ y in (-R)..(0 : ℝ), F (((ω₀ - R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  rw [show (∫ x in (ω₀ - R)..(ω₀ + R), F (x : ℂ)) =
      I_bot + Complex.I * I_r - Complex.I * I_l by linear_combination -hbox]
  have hbot : ‖I_bot‖ ≤ 4 * M * c₀ * R / ((R - γ) * (R + γ)) := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * M * c₀ / ((R - γ) * (R + γ))) fun x _ ↦ ?_)
      (by rw [show (ω₀ + R) - (ω₀ - R) = 2 * R by ring, abs_of_nonneg (by linarith)]; ring_nf; rfl)
    set u : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    have hd1 : R - γ ≤ ‖u - p_minus‖ := (show |(u - p_minus).im| = R - γ by
      rw [show (u - p_minus).im = -R + γ by simp [u, hp_minus], abs_of_nonpos (by linarith)]
      ring) ▸ Complex.abs_im_le_norm _
    have hd2 : R + γ ≤ ‖u - p_plus‖ := (show |(u - p_plus).im| = R + γ by
      rw [show (u - p_plus).im = -R - γ by simp [u, hp_plus], abs_of_nonpos (by linarith)]
      ring) ▸ Complex.abs_im_le_norm _
    exact le_trans (hF_bound (by simp [u]; linarith) fun h ↦ by
      have := congrArg Complex.im h; simp [u, hp_minus] at this; linarith) (by gcongr)
  have hside : ∀ s : ℝ, |s| = R → ‖∫ y in (-R)..(0 : ℝ),
      F (((ω₀ + s : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * M * c₀ / R := fun s hs ↦ by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * M * c₀ / (R * R)) ?_)
      (by rw [sub_neg_eq_add, zero_add, abs_of_nonneg (by linarith)]
          field_simp [ne_of_gt hR_pos]; rfl)
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)]; intro y hy
    set u : ℂ := ((ω₀ + s : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (u - p_minus).re = s := by simp [u, hp_minus]
    have hre2 : (u - p_plus).re = s := by simp [u, hp_plus]
    have hd1 : R ≤ ‖u - p_minus‖ := hs ▸ hre1 ▸ Complex.abs_re_le_norm _
    have hd2 : R ≤ ‖u - p_plus‖ := hs ▸ hre2 ▸ Complex.abs_re_le_norm _
    exact le_trans (hF_bound (by simp [u]; linarith [hy.2]) fun h ↦ by
      have := congrArg (fun z : ℂ ↦ (z - p_minus).re) h
      simp only [hre1, Complex.zero_re, sub_self] at this; rw [this, abs_zero] at hs; linarith)
      (by gcongr)
  have h1 := norm_sub_le (I_bot + Complex.I * I_r) (Complex.I * I_l)
  have h2 := norm_add_le I_bot (Complex.I * I_r); rw [norm_mul, Complex.norm_I, one_mul] at h1 h2
  have hright : ‖I_r‖ ≤ 2 * M * c₀ / R := hside R (abs_of_pos hR_pos)
  have hleft : ‖I_l‖ ≤ 2 * M * c₀ / R := by
    simpa [I_l, sub_eq_add_neg] using hside (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  linarith [show 2 * M * c₀ / R + 2 * M * c₀ / R = 4 * M * c₀ / R by ring]

/-- Cauchy residue evaluation for the Lorentzian density (`main.tex` Eqs. A19–A20). -/
theorem integral_lorentzian_lowerHalfPlane (ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (h : ℂ → ℂ)
    (hcont : ContinuousOn h {z : ℂ | z.im ≤ 0}) (hholo : DifferentiableOn ℂ h {z : ℂ | z.im < 0})
    (hbound : ∃ M : ℝ, ∀ z : ℂ, z.im ≤ 0 → ‖h z‖ ≤ M) :
    (∫ ω' : ℝ, h (ω' : ℂ) * (lorentzianDensity ω₀ γ ω' : ℂ)) =
      h ((ω₀ : ℂ) - Complex.I * (γ : ℂ)) := by
  obtain ⟨M₀, hM₀⟩ := hbound; set M : ℝ := max M₀ 0
  have hM : ∀ z : ℂ, z.im ≤ 0 → ‖h z‖ ≤ M := fun z hz ↦ le_trans (hM₀ z hz) (le_max_left _ _)
  set p_minus : ℂ := (ω₀ : ℂ) - Complex.I * (γ : ℂ)
  set p_plus : ℂ := (ω₀ : ℂ) + Complex.I * (γ : ℂ)
  have hp_m : p_minus.im = -γ := by simp [p_minus]
  have hp_p : p_plus.im = γ := by simp [p_plus]
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hpmem : p_minus ∈ {z : ℂ | z.im < 0} := by change p_minus.im < 0; linarith
  have hne_p : ∀ u : ℂ, u.im ≤ 0 → u - p_plus ≠ 0 := fun u hu h0 ↦ by
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, hp_p, Complex.zero_im] at this; linarith
  let F : ℂ → ℂ := fun u ↦ dslope h p_minus u * (((γ / Real.pi : ℝ) : ℂ) / (u - p_plus))
  have hF_cont : ContinuousOn F {z : ℂ | z.im ≤ 0} :=
    ((continuousOn_dslope (Filter.mem_of_superset (hopen.mem_nhds hpmem)
        fun _ (hz : _ < 0) ↦ le_of_lt hz)).mpr
      ⟨hcont, hholo.differentiableAt (hopen.mem_nhds hpmem)⟩).mul
      (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn hne_p)
  have hF_holo : DifferentiableOn ℂ F {z : ℂ | z.im < 0} :=
    ((Complex.differentiableOn_dslope (hopen.mem_nhds hpmem)).mpr hholo).mul
      ((differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _))
        fun u hu ↦ hne_p u (le_of_lt hu))
  have hF_real : ∀ x : ℝ,
      F (x : ℂ) = (h (x : ℂ) - h p_minus) * (lorentzianDensity ω₀ γ x : ℂ) := fun x ↦ by
    have hne : (x : ℂ) ≠ p_minus := fun heq ↦ by
      have := congrArg Complex.im heq; simp only [Complex.ofReal_im, hp_m] at this; linarith
    have hprod : ((x : ℂ) - p_minus) * ((x : ℂ) - p_plus) =
        ((x : ℂ) - (ω₀ : ℂ)) ^ 2 + (γ : ℂ) ^ 2 := by
      simp only [p_minus, p_plus]; linear_combination -(γ : ℂ) ^ 2 * Complex.I_sq
    simp only [F, dslope_of_ne h hne, slope_def_field, lorentzianDensity_def, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub]
    rw [← hprod]; field_simp [sub_ne_zero.mpr hne, hne_p (x : ℂ) (by simp)]
  set c₀ : ℝ := γ / Real.pi
  have hF_bound : ∀ {u : ℂ}, u.im ≤ 0 → u ≠ p_minus →
      ‖F u‖ ≤ 2 * M * c₀ / (‖u - p_minus‖ * ‖u - p_plus‖) := fun {u} hu hne ↦ by
    simp only [F, dslope_of_ne h hne, slope_def_field, norm_mul, norm_div]
    have hnum : ‖h u - h p_minus‖ ≤ 2 * M :=
      le_trans (norm_sub_le _ _) (by linarith [hM u hu, hM p_minus (by simp [hp_m]; linarith)])
    have hc : ‖((c₀ : ℝ) : ℂ)‖ = c₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hγ.le Real.pi_pos.le)]
    calc (‖h u - h p_minus‖ / ‖u - p_minus‖) * (‖((c₀ : ℝ) : ℂ)‖ / ‖u - p_plus‖)
        = (‖h u - h p_minus‖ * ‖((c₀ : ℝ) : ℂ)‖) / (‖u - p_minus‖ * ‖u - p_plus‖) := by ring
      _ ≤ (2 * M * c₀) / (‖u - p_minus‖ * ‖u - p_plus‖) := by rw [hc]; gcongr
  let gC : ℝ → ℂ := fun x ↦ (lorentzianDensity ω₀ γ x : ℂ)
  let diffFn : ℝ → ℂ := fun x ↦ (h (x : ℂ) - h p_minus) * gC x
  have hh_cont : Continuous (fun x : ℝ ↦ h (x : ℂ)) :=
    hcont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp
  have hg_cont : Continuous (lorentzianDensity ω₀ γ) :=
    (continuous_const.div (by fun_prop) fun x ↦ by
      positivity : Continuous fun x ↦ (γ / Real.pi) / ((x - ω₀) ^ 2 + γ ^ 2)).congr
      fun x ↦ (lorentzianDensity_def ω₀ γ x).symm
  have hdiff_int : Integrable diffFn :=
    ((integrable_lorentzianDensity ω₀ hγ.le).const_mul (2 * M)).mono'
      ((hh_cont.sub continuous_const).mul
        (Complex.continuous_ofReal.comp hg_cont)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [diffFn, gC, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (lorentzianDensity_pos ω₀ hγ x).le]
        exact mul_le_mul_of_nonneg_right (le_trans (norm_sub_le _ _)
          (by linarith [hM (x : ℂ) (by simp), hM p_minus (by simp [hp_m]; linarith)]))
          (lorentzianDensity_pos ω₀ hγ x).le)
  let Rseq : ℕ → ℝ := fun n ↦ γ + 1 + (n : ℝ)
  have hR_lim : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_left atTop (γ + 1) tendsto_natCast_atTop_atTop
  have hint_lim : Tendsto (fun n ↦ ∫ x in (ω₀ - Rseq n)..(ω₀ + Rseq n), F (x : ℂ))
      atTop (𝓝 (∫ x, diffFn x)) := by
    rw [show (fun n ↦ ∫ x in (ω₀ - Rseq n)..(ω₀ + Rseq n), F (x : ℂ)) =
        fun n ↦ ∫ x in (ω₀ - Rseq n)..(ω₀ + Rseq n), diffFn x from
      funext fun n ↦ intervalIntegral.integral_congr fun x _ ↦ hF_real x]
    exact intervalIntegral_tendsto_integral hdiff_int
      ((by simpa [sub_eq_add_neg] using
        tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hR_lim)))
      (tendsto_const_nhds.add_atTop hR_lim)
  have hzero_lim :
      Tendsto (fun n ↦ ∫ x in (ω₀ - Rseq n)..(ω₀ + Rseq n), F (x : ℂ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 4 * M * c₀ / (Rseq n - γ) + 4 * M * c₀ / Rseq n)
        atTop (𝓝 0) := by simpa [sub_eq_add_neg] using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-γ) hR_lim)).add (tendsto_const_nhds.div_atTop hR_lim)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ le_trans (lorentzian_rect_bound hγ (le_max_right _ _) rfl rfl hF_cont hF_holo
        hF_bound (by simp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n])) ?_) hlim)
    have hgt : γ < Rseq n := by simp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub : 0 < Rseq n - γ := sub_pos.mpr hgt; have hadd : 0 < Rseq n + γ := by linarith
    have h1 : 4 * M * c₀ * Rseq n / ((Rseq n - γ) * (Rseq n + γ)) ≤ 4 * M * c₀ / (Rseq n - γ) := by
      rw [show 4 * M * c₀ * Rseq n / ((Rseq n - γ) * (Rseq n + γ)) =
        (4 * M * c₀ / (Rseq n - γ)) * (Rseq n / (Rseq n + γ)) by field_simp [hsub.ne', hadd.ne']]
      exact mul_le_of_le_one_right (div_nonneg (by positivity) hsub.le)
        ((div_le_one hadd).mpr (by linarith))
    linarith
  have hdiff_zero : (∫ x, diffFn x) = 0 := tendsto_nhds_unique hint_lim hzero_lim
  have h_int1 : Integrable (fun x : ℝ ↦ h (x : ℂ) * gC x) :=
    ((integrable_lorentzianDensity ω₀ hγ.le).const_mul M).mono'
      (hh_cont.mul (Complex.continuous_ofReal.comp hg_cont)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [gC, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (lorentzianDensity_pos ω₀ hγ x).le]
        exact mul_le_mul_of_nonneg_right (hM (x : ℂ) (by simp)) (lorentzianDensity_pos ω₀ hγ x).le)
  have hsplit : (∫ x, diffFn x) = (∫ x : ℝ, h (x : ℂ) * gC x) - ∫ x : ℝ, h p_minus * gC x := by
    rw [show diffFn = fun x : ℝ ↦ h (x : ℂ) * gC x - h p_minus * gC x from
      funext fun x ↦ sub_mul (h (x : ℂ)) (h p_minus) (gC x)]
    exact integral_sub h_int1
      ((Complex.ofRealCLM.integrable_comp (integrable_lorentzianDensity ω₀ hγ.le)).const_mul _)
  rw [hsplit, integral_const_mul, show (∫ x : ℝ, gC x) = 1 by
    change (∫ x : ℝ, Complex.ofRealCLM (lorentzianDensity ω₀ γ x)) = 1
    rw [Complex.ofRealCLM.integral_comp_comm (integrable_lorentzianDensity ω₀ hγ.le),
      integral_lorentzianDensity_eq_one ω₀ hγ]; rfl, mul_one] at hdiff_zero
  exact sub_eq_zero.mp hdiff_zero
private lemma schwarz_conj_differentiableOn {α : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ α {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (fun z : ℂ ↦ star (α (star z))) {z : ℂ | z.im < 0} := by
  intro z hz
  have hf' := hasDerivAt_iff_tendsto_slope_zero.mp (hholo.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by change 0 < (star z).im; simp only [star_def, Complex.conj_im, Left.neg_pos_iff]
          exact hz))).hasDerivAt
  have hstar_t : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [star_def] using
        (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ star_ne_zero.mpr ht)
  refine (HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope_zero.mpr
    (((Continuous.tendsto continuous_star (deriv α (star z))).comp
      (hf'.comp hstar_t)).congr fun t ↦ ?_))).differentiableWithinAt
  simp only [Function.comp_apply, smul_eq_mul, star_mul', star_inv₀, star_star, star_sub, star_add]
/-- Lorentzian closure `z₂ = z₁²` (`main.tex` Eqs. A19–A20). -/
theorem lorentzian_z1_z2_closure (ω₀ : ℝ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (α : ℂ → ℂ)
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im}) (hholo : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbound : ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ 1) :
    let z₁ : ℂ := ∫ ω' : ℝ, star (α (ω' : ℂ)) *
      Complex.exp (-Complex.I * ((ω' * τ : ℝ) : ℂ)) * (lorentzianDensity ω₀ γ ω' : ℂ)
    let z₂ : ℂ := ∫ ω' : ℝ, star (α (ω' : ℂ)) ^ 2 *
      Complex.exp (-2 * Complex.I * ((ω' * τ : ℝ) : ℂ)) * (lorentzianDensity ω₀ γ ω' : ℂ)
    z₁ = star (α ((ω₀ : ℂ) + Complex.I * (γ : ℂ))) *
        Complex.exp (-Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) ∧
      z₂ = z₁ ^ 2 := by
  intro z₁ z₂
  have heval : ∀ m : ℕ, (∫ ω' : ℝ, star (α (ω' : ℂ)) ^ m *
      Complex.exp (-(m : ℂ) * Complex.I * ((ω' * τ : ℝ) : ℂ)) * (lorentzianDensity ω₀ γ ω' : ℂ)) =
      star (α ((ω₀ : ℂ) + Complex.I * (γ : ℂ))) ^ m *
        Complex.exp (-(m : ℂ) * Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) := by
    intro m; let hm : ℂ → ℂ := fun z ↦
      star (α (star z)) ^ m * Complex.exp (-(m : ℂ) * Complex.I * (z * (τ : ℂ)))
    have hres := integral_lorentzian_lowerHalfPlane ω₀ hγ hm
      (((continuous_star.comp_continuousOn (hcont.comp continuous_star.continuousOn fun z hz ↦ by
        change 0 ≤ (star z).im; simp only [star_def, Complex.conj_im, Left.nonneg_neg_iff]
        exact hz)).pow m).mul (by fun_prop : Continuous fun z : ℂ ↦
          Complex.exp (-(m : ℂ) * Complex.I * (z * (τ : ℂ)))).continuousOn)
      (((schwarz_conj_differentiableOn hholo).pow m).mul
        (by fun_prop : Differentiable ℂ fun z : ℂ ↦
          Complex.exp (-(m : ℂ) * Complex.I * (z * (τ : ℂ)))).differentiableOn)
      ⟨1, fun z hz ↦ by
        have hn1 : ‖star (α (star z)) ^ m‖ ≤ 1 := by
          rw [norm_pow, norm_star]; exact pow_le_one₀ (norm_nonneg _)
            (hbound (star z) (by simp only [star_def, Complex.conj_im, Left.nonneg_neg_iff]
                                 exact hz))
        have hn2 : ‖Complex.exp (-(m : ℂ) * Complex.I * (z * (τ : ℂ)))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff,
            show (-(m : ℂ) * Complex.I * (z * (τ : ℂ))).re = (m : ℝ) * τ * z.im by
              simp [Complex.mul_re, Complex.mul_im]; ring]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg m) hτ) hz
        simpa [hm] using mul_le_mul hn1 hn2 (norm_nonneg _) zero_le_one⟩
    simp_rw [show ∀ ω' : ℝ, hm (ω' : ℂ) = star (α (ω' : ℂ)) ^ m *
        Complex.exp (-(m : ℂ) * Complex.I * ((ω' * τ : ℝ) : ℂ)) from
      fun ω' ↦ by simp only [hm, star_def, Complex.conj_ofReal, Complex.ofReal_mul]] at hres
    rw [hres]; simp only [hm, star_def, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I]
    ring_nf
  have hz₁ : z₁ = star (α ((ω₀ : ℂ) + Complex.I * (γ : ℂ))) *
      Complex.exp (-Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) := by
    simpa [z₁] using heval 1
  refine ⟨hz₁, ?_⟩
  rw [show z₂ = star (α ((ω₀ : ℂ) + Complex.I * (γ : ℂ))) ^ 2 *
      Complex.exp (-2 * Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) by
    simpa [z₂] using heval 2, hz₁, show Complex.exp (-2 * Complex.I * (((ω₀ : ℂ) - Complex.I *
    (γ : ℂ)) * (τ : ℂ))) = Complex.exp (-Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) *
    (τ : ℂ))) ^ 2 by rw [sq, ← Complex.exp_add]; congr 1; ring]; ring
/-- Complex growth coefficient for Lorentzian frequency width `γ` (`main.tex` Eqs. A16–A21). -/
noncomputable def lorentzianOrderParamCoeff (ω₀ γ ε τ rSq : ℝ) : ℂ :=
  let ω_c : ℂ := (ω₀ : ℂ) - Complex.I * (γ : ℂ)
  Complex.I * ω_c + ((ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω_c * (τ : ℂ))) -
    ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (ω_c * (τ : ℂ))) -
    (((ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω_c * (τ : ℂ))) - ((ε ^ 2 * τ / 4 : ℝ) : ℂ) -
      ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (ω_c * (τ : ℂ)))) * (rSq : ℂ) -
    ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * ((rSq ^ 2 : ℝ) : ℂ)
theorem lorentzianOrderParamCoeff_def (ω₀ γ ε τ rSq : ℝ) :
    lorentzianOrderParamCoeff ω₀ γ ε τ rSq =
      let ω_c : ℂ := (ω₀ : ℂ) - Complex.I * (γ : ℂ)
      Complex.I * ω_c + ((ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω_c * (τ : ℂ))) -
        ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (ω_c * (τ : ℂ))) -
        (((ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω_c * (τ : ℂ))) -
          ((ε ^ 2 * τ / 4 : ℝ) : ℂ) - ((ε ^ 2 * τ / 4 : ℝ) : ℂ) *
            Complex.exp (2 * Complex.I * (ω_c * (τ : ℂ)))) * (rSq : ℂ) -
        ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * ((rSq ^ 2 : ℝ) : ℂ) := by
  unfold lorentzianOrderParamCoeff; rfl
@[simp]
theorem lorentzianOrderParamCoeff_zero (ω₀ ε τ rSq : ℝ) :
    lorentzianOrderParamCoeff ω₀ 0 ε τ rSq = identicalOrderParamCoeff ω₀ ε τ rSq := by
  rw [lorentzianOrderParamCoeff_def, identicalOrderParamCoeff_def]; simp [Complex.ofReal_mul]
/-- Exact reduced order-parameter ODE right-hand side for Lorentzian width `γ`. -/
noncomputable def lorentzianOrderParamODE (ω₀ γ ε τ : ℝ) (z₁ : ℂ) : ℂ :=
  lorentzianOrderParamCoeff ω₀ γ ε τ (Complex.normSq z₁) * z₁
theorem lorentzianOrderParamODE_def (ω₀ γ ε τ : ℝ) (z₁ : ℂ) : lorentzianOrderParamODE ω₀ γ ε τ z₁ =
    lorentzianOrderParamCoeff ω₀ γ ε τ (Complex.normSq z₁) * z₁ := by
  unfold lorentzianOrderParamODE; rfl
@[simp]
theorem lorentzianOrderParamODE_zero (ω₀ ε τ : ℝ) (z₁ : ℂ) :
    lorentzianOrderParamODE ω₀ 0 ε τ z₁ = identicalOrderParamODE ω₀ ε τ z₁ := by
  rw [lorentzianOrderParamODE_def, identicalOrderParamODE_def, lorentzianOrderParamCoeff_zero]
/-- Exact ODE satisfied by `z₁(t) = α_bar(t) * exp(-i(ω₀ - iγ)τ)` (`main.tex` Eqs. A16–A20). -/
theorem lorentzian_z1_exact_ode (ω₀ γ ε τ : ℝ) (α_bar : ℝ → ℂ) (t : ℝ)
    (hα : let ω_c : ℂ := (ω₀ : ℂ) - Complex.I * (γ : ℂ)
      let z₁_t : ℂ := α_bar t * Complex.exp (-Complex.I * (ω_c * (τ : ℂ)))
      let z₂_t : ℂ := z₁_t ^ 2
      let H_pos : ℂ := ((ε : ℂ) - ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω_c * (τ : ℂ)))) * z₁_t +
        ((ε ^ 2 * τ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω_c * (τ : ℂ))) * star z₁_t * z₂_t
      let H_neg : ℂ := ((ε : ℂ) - ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω_c * (τ : ℂ)))) * star z₁_t +
        ((ε ^ 2 * τ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω_c * (τ : ℂ))) * z₁_t * star z₂_t
      HasDerivAt α_bar (Complex.I * ω_c * α_bar t -
        (1 / 2 : ℂ) * (α_bar t ^ 2 * H_neg - H_pos)) t) :
    let z₁ : ℝ → ℂ := fun s ↦
      α_bar s * Complex.exp (-Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ)))
    HasDerivAt z₁ (lorentzianOrderParamODE ω₀ γ ε τ (z₁ t)) t := by
  intro z₁; set ω_c : ℂ := (ω₀ : ℂ) - Complex.I * (γ : ℂ)
  set E : ℂ := Complex.exp (-Complex.I * (ω_c * (τ : ℂ)))
  set Ep : ℂ := Complex.exp (Complex.I * (ω_c * (τ : ℂ)))
  convert hα.mul_const E using 1
  have hEp_inv : Ep = E⁻¹ := eq_inv_of_mul_eq_one_left (by
    simp only [Ep, E, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring)
  have hE_sq : ∀ c : ℂ, Complex.exp (2 * c) = Complex.exp c ^ 2 :=
    fun c ↦ by rw [sq, ← Complex.exp_add]; congr 1; ring
  change lorentzianOrderParamCoeff ω₀ γ ε τ (Complex.normSq (z₁ t)) * z₁ t = _
  rw [lorentzianOrderParamCoeff_def, Complex.ofReal_pow,
    show (Complex.normSq (z₁ t) : ℂ) = z₁ t * star (z₁ t) by rw [star_def, Complex.mul_conj]]
  dsimp only [z₁, ω_c, E, Ep] at hEp_inv ⊢
  rw [show -2 * Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ)) =
      2 * (-Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) by ring, hE_sq,
    show 2 * Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ)) =
      2 * (Complex.I * (((ω₀ : ℂ) - Complex.I * (γ : ℂ)) * (τ : ℂ))) by ring, hE_sq, hEp_inv]
  simp only [star_pow]; field_simp [Complex.exp_ne_zero _]; push_cast; ring
/-- Identical-oscillator limit `γ → 0⁺` (`main.tex` Eq. 10 / Eq. A22). -/
theorem tendsto_lorentzian_z1_ode_zero (ω₀ ε τ : ℝ) (z₁ : ℂ) :
    Tendsto (fun γ : ℝ ↦ lorentzianOrderParamODE ω₀ γ ε τ z₁)
      (𝓝[>] 0) (𝓝 (identicalOrderParamODE ω₀ ε τ z₁)) := by
  have hcont : Continuous (fun γ : ℝ ↦ lorentzianOrderParamODE ω₀ γ ε τ z₁) := by
    simp_rw [lorentzianOrderParamODE_def, lorentzianOrderParamCoeff_def]
    have hc : Continuous (fun γ : ℝ ↦ (γ : ℂ)) := Complex.continuous_ofReal; fun_prop
  rw [← lorentzianOrderParamODE_zero ω₀ ε τ z₁]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
/-- Explicit witness documenting the sign discrepancy in `main.tex` Eq. A21 at `γ > 0`. -/
theorem appendixA3_eqA21_sign_discrepancy :
    let exactRHS := lorentzianOrderParamODE 0 1 0 1 1
    let printedEqA21RHS := lorentzianOrderParamODE 0 (-1) 0 1 1
    exactRHS = 1 ∧ printedEqA21RHS = -1 ∧ exactRHS ≠ printedEqA21RHS := by
  dsimp only; simp only [lorentzianOrderParamODE_def, lorentzianOrderParamCoeff_def]; simp; norm_num

/-! ### 4. Polar `(R, Ψ)` Amplitude-Phase ODE Reduction (Eqs. 12–13) -/

/-- Exact Euler-formula decomposition of `identicalOrderParamCoeff ω₀ ε τ (R ^ 2) * R`. -/
theorem identicalOrderParamCoeff_mul_ofReal_eq (ω₀ ε τ R : ℝ) :
    identicalOrderParamCoeff ω₀ ε τ (R ^ 2) * (R : ℂ) = (orderParamAmpRHS ω₀ ε τ R : ℂ) +
      Complex.I * (R : ℂ) * (orderParamPhaseRHS ω₀ ε τ R : ℂ) := by
  rw [identicalOrderParamCoeff_def, orderParamAmpRHS_def, orderParamPhaseRHS_def]
  have hpos : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) *
      Complex.I := fun x ↦ by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hneg : ∀ x : ℝ, Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) *
      Complex.I := fun x ↦ by
    rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]; ring
  rw [hneg (ω₀ * τ), hpos (ω₀ * τ), show -2 * Complex.I * ((ω₀ * τ : ℝ) : ℂ) =
      -Complex.I * ((2 * ω₀ * τ : ℝ) : ℂ) by push_cast; ring, hneg (2 * ω₀ * τ),
    show 2 * Complex.I * ((ω₀ * τ : ℝ) : ℂ) = Complex.I * ((2 * ω₀ * τ : ℝ) : ℂ) by push_cast; ring,
    hpos (2 * ω₀ * τ)]; push_cast; ring
/-- Polar `(R, Ψ)` amplitude-phase reduction (`main.tex` Eqs. 12–13). -/
theorem polar_orderParam_ode_equivalence (ω₀ ε τ : ℝ) (R Ψ : ℝ → ℝ) (t : ℝ)
    {dR dΨ : ℝ} (hR : HasDerivAt R dR t) (hΨ : HasDerivAt Ψ dΨ t) (hRpos : 0 < R t) :
    let z₁ : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * ((ω₀ * τ : ℝ) : ℂ)) *
      (R s : ℂ) * Complex.exp (Complex.I * (Ψ s : ℂ))
    HasDerivAt z₁ (identicalOrderParamODE ω₀ ε τ (z₁ t)) t ↔
      HasDerivAt R (orderParamAmpRHS ω₀ ε τ (R t)) t ∧
        HasDerivAt Ψ (orderParamPhaseRHS ω₀ ε τ (R t)) t := by
  intro z₁; set C₀ : ℂ := Complex.exp (-Complex.I * ((ω₀ * τ : ℝ) : ℂ))
  set EΨ : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (Ψ s : ℂ))
  have hRC : HasDerivAt (fun s : ℝ ↦ (R s : ℂ)) (dR : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hR
  have hz₁_deriv : HasDerivAt z₁ (C₀ * ((dR : ℂ) + Complex.I * (R t : ℂ) * (dΨ : ℂ)) * EΨ t) t := by
    rw [show z₁ = fun s ↦ C₀ * ((R s : ℂ) * EΨ s) from
      funext fun s ↦ by simp [z₁, C₀, EΨ, mul_assoc]]
    convert (hRC.mul (by simpa [EΨ, mul_comm, mul_left_comm] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hΨ).const_mul Complex.I).cexp)).const_mul
      C₀ using 1; ring
  have hnormSq : Complex.normSq (z₁ t) = R t ^ 2 := by
    simp only [z₁, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
  have hrhs : identicalOrderParamODE ω₀ ε τ (z₁ t) = C₀ * ((orderParamAmpRHS ω₀ ε τ (R t) : ℂ) +
      Complex.I * (R t : ℂ) * (orderParamPhaseRHS ω₀ ε τ (R t) : ℂ)) * EΨ t := by
    rw [identicalOrderParamODE_def, hnormSq, show identicalOrderParamCoeff ω₀ ε τ (R t ^ 2) *
      (C₀ * (R t : ℂ) * EΨ t) = C₀ * (identicalOrderParamCoeff ω₀ ε τ (R t ^ 2) * (R t : ℂ)) *
      EΨ t by ring, identicalOrderParamCoeff_mul_ofReal_eq]
  constructor
  · intro hz_ode; have heq := hz₁_deriv.unique hz_ode; rw [hrhs] at heq
    have hinner : (dR : ℂ) + Complex.I * (R t : ℂ) * (dΨ : ℂ) =
        (orderParamAmpRHS ω₀ ε τ (R t) : ℂ) +
          Complex.I * (R t : ℂ) * (orderParamPhaseRHS ω₀ ε τ (R t) : ℂ) :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) (mul_right_cancel₀ (Complex.exp_ne_zero _) heq)
    have him_eq := congrArg Complex.im hinner; simp at him_eq
    exact ⟨(by simpa using congrArg Complex.re hinner : dR = orderParamAmpRHS ω₀ ε τ (R t)) ▸ hR,
      (him_eq.resolve_right hRpos.ne') ▸ hΨ⟩
  · rintro ⟨hR_ode, hΨ_ode⟩; rw [hrhs, ← hR.unique hR_ode, ← hΨ.unique hΨ_ode]; exact hz₁_deriv

end

end Papers.arxiv_2512_16193
