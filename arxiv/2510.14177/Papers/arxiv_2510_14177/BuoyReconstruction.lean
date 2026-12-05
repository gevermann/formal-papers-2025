module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_2510_14177.CarrierGreenspan
public import Papers.arxiv_2510_14177.FourierBesselShoreline
public import Papers.arxiv_2510_14177.LaplaceInversion
public import Papers.arxiv_2510_14177.PiecewiseBathymetry
public import Papers.arxiv_2510_14177.TransferIdentity

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Laplace Buoy Reconstruction, Stitched Bathymetry Models, and Joint Non-Vacuity

This module formalizes, under standard Lean axioms, the inverse-Laplace recovery step, the
complete 4-step virtual-buoy reconstruction algorithm, the stitched piecewise-bathymetry
offshore inversion theorems (Hirota two-soliton Boussinesq and linear shallow water waves),
and an explicit smooth non-constant causal non-vacuity witness for `arXiv:2510.14177`:

1. **Unconditional Lerch uniqueness, right-half-plane decay, and Bromwich / Fourier inversion**:
   - `eqOn_buoyPsi_of_eqOn_shorelinePsi`: two $C^2$ buoy potentials with homogeneous initial data
     and bounded second derivatives on $[0, \infty)$ that yield identical shoreline traces coincide
     on $[0, \infty)$.
   - `hasHalfPlaneDecay_shorelineLaplaceQuotient`: under $\sigma_L > 0$, $\psi_b \in C^2$,
     $\psi_b(0) = \psi_b'(0) = 0$, and bounded $\psi_b''$ on $[0, \infty)$, the frequency-domain
     quotient $s \mapsto \mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$
     automatically satisfies `HasHalfPlaneDecay 0 0`.
   - `bromwich_buoyPsi_eq`: unconditional Bromwich contour inversion along any vertical line
     $\mathrm{Re}(s) = \sigma > 0$, recovering $\psi_b(\tau)$ for all $\tau \ge 0$ from
     $\mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$.
   - `bromwich_buoyPsi_eq_of_analyticExtension` and `fourier_axis_buoyPsi_eq`: contour shift to
     the imaginary axis $\sigma = 0$ whenever the Laplace quotient extends holomorphically with
     decay into a left half-plane $\{\mathrm{Re}(s) > \sigma_0\}$ ($\sigma_0 < 0$), justifying
     Fourier-axis / iFFT inversion.
2. **End-to-end 4-step virtual-buoy reconstruction**:
   - `hodograph_buoy_reconstruction`: Steps 2–4 composing Bromwich inversion, forward
     Fourier–Bessel reconstruction of $(\psi, \varphi)$, and inverse CGT evaluation on $\Gamma$.
   - `fourStep_buoy_reconstruction`: full Steps 1–4 linking physical NSWE run-up at the moving
     shoreline to the exact physical elevation $\eta(L, t_b)$ and velocity $u(L, t_b)$ at the
     virtual buoy $x = L$.
3. **Stitched piecewise-bathymetry offshore inversion**:
   - `stitched_boussinesq_twoSoliton_recovery`: combines nearshore Bromwich buoy recovery on a
     cropping window with Hirota's exact classical/dimensional two-soliton Boussinesq solution and
     crest-trajectory event-time inversion.
   - `stitched_linearSWE_travelingWave_recovery`, `stitched_synolakisSoliton_recovery`, and
     `stitched_synolakisNWave_recovery`: combine nearshore Bromwich recovery with flat-bottom
     linear shallow water traveling waves and Synolakis soliton / N-wave boundary profiles.
4. **Joint intended-domain non-vacuity witness**:
   - `witnessBuoyPsi τ = τ ^ 4 * Real.exp (-τ)` ($\tau > 0$, $0$ for $\tau \le 0$) simultaneously
     inhabits $C^3$ regularity, homogeneous initial data up to second order, global $\psi_b''$
     boundedness, exact Laplace transform $24 / (s + 1)^5$, `HasHalfPlaneDecay (-1/2) 3` and
     `HasHalfPlaneDecay 0 3`, Bromwich and imaginary-axis ($\sigma = 0$) recovery, hodograph
     compatibility, Steps 2–4 buoy reconstruction, and stitched linear SWE wave inversion.

## Main declarations

* `Papers.arxiv_2510_14177.eqOn_buoyPsi_of_eqOn_shorelinePsi`
* `Papers.arxiv_2510_14177.hasHalfPlaneDecay_shorelineLaplaceQuotient`
* `Papers.arxiv_2510_14177.bromwich_buoyPsi_eq`
* `Papers.arxiv_2510_14177.bromwich_buoyPsi_eq_of_analyticExtension`
* `Papers.arxiv_2510_14177.fourier_axis_buoyPsi_eq`
* `Papers.arxiv_2510_14177.hodograph_buoy_reconstruction`
* `Papers.arxiv_2510_14177.fourStep_buoy_reconstruction`
* `Papers.arxiv_2510_14177.stitched_boussinesq_twoSoliton_recovery`
* `Papers.arxiv_2510_14177.stitched_linearSWE_travelingWave_recovery`
* `Papers.arxiv_2510_14177.stitched_synolakisSoliton_recovery`
* `Papers.arxiv_2510_14177.stitched_synolakisNWave_recovery`
* `Papers.arxiv_2510_14177.witnessBuoyPsi`
* `Papers.arxiv_2510_14177.witnessBuoyPsi_joint_nonvacuity`

## Source correspondence

* `arXiv:2510.14177`, Section 2 (`\label{eq:inv_lap}`, Algorithm 1–4, `main.tex:311-326`):
  `eqOn_buoyPsi_of_eqOn_shorelinePsi`, `hasHalfPlaneDecay_shorelineLaplaceQuotient`,
  `bromwich_buoyPsi_eq`, `hodograph_buoy_reconstruction`, `fourStep_buoy_reconstruction`.
* `arXiv:2510.14177`, Section 2.2 & Section 5 (`main.tex:497,745`):
  `bromwich_buoyPsi_eq_of_analyticExtension`, `fourier_axis_buoyPsi_eq`.
* `arXiv:2510.14177`, Section 3 (`\label{sec:bouss}`, `main.tex:543-679`):
  `stitched_boussinesq_twoSoliton_recovery`.
* `arXiv:2510.14177`, Section 4 (`\label{sec:compare}`, `main.tex:681-724`):
  `stitched_linearSWE_travelingWave_recovery`, `stitched_synolakisSoliton_recovery`,
  `stitched_synolakisNWave_recovery`.

## Formalization notes

None (the Boussinesq nonlinear-term discrepancy in Eq. (29) is documented and
counterexampled in `PiecewiseBathymetry.lean`).
-/

public section

noncomputable section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2510_14177

/-! ### 1. Lerch Uniqueness, Right-Half-Plane Decay, and Bromwich / Fourier Inversion -/

private lemma integrableOn_real_exp_neg_mul_buoyPsi {ψ : ℝ → ℝ} {M r : ℝ} (hr : 0 < r)
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ψ 0 = 0) (hdψ0 : deriv ψ 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ τ| ≤ M) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-(r * τ)) * ψ τ) (Ioi 0) := by
  have hc := (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd
    (s := (r : ℂ)) (by simpa using hr)).1
  refine (Complex.reCLM.integrableOn_comp hc).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show -(r : ℂ) * (τ : ℂ) = ((-(r * τ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma abs_buoyPsi_le_mul_sq {ψ_b : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) :
    0 ≤ M ∧ ∀ τ ∈ Ici (0 : ℝ), |ψ_b τ| ≤ M * τ ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0 self_mem_Ici)
  have hd0 : Differentiable ℝ ψ_b := hψ.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv ψ_b) := by
    simpa [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv 1 (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 ψ_b) := hψ.continuous_iteratedDeriv' 2
  have hderiv_bd : ∀ τ ∈ Ici (0 : ℝ), |deriv ψ_b τ| ≤ M * τ := fun τ (hτ : 0 ≤ τ) ↦ by
    have hftc : deriv ψ_b τ - deriv ψ_b 0 = ∫ ξ in (0 : ℝ)..τ, iteratedDeriv 2 ψ_b ξ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ _ ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hd1 ξ).hasDerivAt)
        (hc2.intervalIntegrable 0 τ)).symm
    rw [hdψ0, sub_zero] at hftc
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
      (C := M) (f := iteratedDeriv 2 ψ_b) fun ξ hξ ↦ by
        rw [uIoc_of_le hτ] at hξ
        simpa [Real.norm_eq_abs] using hbdd ξ hξ.1.le
    rw [← hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hnorm
    exact hnorm
  refine ⟨hM, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩
  have hftc : ψ_b τ - ψ_b 0 = ∫ ξ in (0 : ℝ)..τ, deriv ψ_b ξ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ (hd0 ξ).hasDerivAt) (hd1.continuous.intervalIntegrable 0 τ)).symm
  rw [hψ0, sub_zero] at hftc
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
    (C := M * τ) (f := deriv ψ_b) fun ξ hξ ↦ by
      rw [uIoc_of_le hτ] at hξ
      rw [Real.norm_eq_abs]
      exact (hderiv_bd ξ hξ.1.le).trans (mul_le_mul_of_nonneg_left hξ.2 hM)
  rw [← hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hnorm
  exact hnorm.trans_eq (by ring)

private lemma integrableOn_Ioi_cube_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ 3 * Real.exp (-c * τ)) (Ioi 0) := by
  have hle : ∀ τ ∈ Ioi (0 : ℝ),
      ‖τ ^ 3 * Real.exp (-c * τ)‖ ≤ (6 * (2 / c) ^ 3) * Real.exp (-(c / 2) * τ) := by
    intro τ (hτ : 0 < τ)
    have hu : 0 ≤ (c / 2) * τ := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    simp only [Nat.factorial] at hsum
    have hpow3 : ((c / 2) * τ) ^ 3 / 6 ≤ Real.exp ((c / 2) * τ) := by
      have h0 : 0 ≤ 1 + (c / 2) * τ + ((c / 2) * τ) ^ 2 / 2 := by positivity
      linarith
    have htau3 : τ ^ 3 ≤ (6 * (2 / c) ^ 3) * Real.exp ((c / 2) * τ) := by
      have hmul := mul_le_mul_of_nonneg_left hpow3 (by positivity : 0 ≤ 6 * (2 / c) ^ 3)
      have heq : 6 * (2 / c) ^ 3 * (((c / 2) * τ) ^ 3 / 6) = τ ^ 3 := by
        field_simp [hc.ne']
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc τ ^ 3 * Real.exp (-c * τ)
        ≤ (6 * (2 / c) ^ 3) * Real.exp ((c / 2) * τ) * Real.exp (-c * τ) :=
          mul_le_mul_of_nonneg_right htau3 (Real.exp_pos _).le
      _ = (6 * (2 / c) ^ 3) * Real.exp (-(c / 2) * τ) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hbase : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(c / 2) * τ)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -(c / 2) < 0 by linarith) 0
  refine (hbase.const_mul (6 * (2 / c) ^ 3)).mono'
    ((by fun_prop : Continuous fun τ : ℝ ↦ τ ^ 3 * Real.exp (-c * τ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact hle τ hτ

private lemma differentiableOn_laplaceTransform_buoyPsi {ψ_b : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) :
    DifferentiableOn ℂ (laplaceTransform ψ_b) {z : ℂ | 0 < z.re} := by
  obtain ⟨hM, hval_bd⟩ := abs_buoyPsi_le_mul_sq hψ hψ0 hdψ0 hbdd
  intro z₀ (hz₀ : 0 < z₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  set ε : ℝ := z₀.re / 2
  have hε : 0 < ε := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun z τ ↦ Complex.exp (-z * (τ : ℂ)) * (ψ_b τ : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z τ ↦ -(τ : ℂ) * Complex.exp (-z * (τ : ℂ)) * (ψ_b τ : ℂ)
  let bound : ℝ → ℝ := fun τ ↦ M * (τ ^ 3 * Real.exp (-ε * τ))
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun z ↦ ?_
    exact ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ))).mul
      (Complex.continuous_ofReal.comp hψ.continuous)).aestronglyMeasurable
  have hint_F : Integrable (F z₀) (volume.restrict (Ioi 0)) :=
    (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hz₀).1
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ -(τ : ℂ) * Complex.exp (-z₀ * (τ : ℂ))).mul
      (Complex.continuous_ofReal.comp hψ.continuous)).aestronglyMeasurable
  have hbound_le : ∀ᵐ τ ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ ε, ‖F' z τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) z hz
    have hre : ε ≤ z.re := by
      have hdist : |z.re - z₀.re| < ε := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
          _ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 := (abs_lt.mp hdist).1
      dsimp only [ε] at h1 ⊢
      linarith
    have hexp_le : Real.exp (-z.re * τ) ≤ Real.exp (-ε * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.le,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real, Real.norm_eq_abs]
    calc τ * Real.exp (-z.re * τ) * |ψ_b τ|
        ≤ τ * Real.exp (-ε * τ) * (M * τ ^ 2) := by
          gcongr
          exact hval_bd τ hτ.le
      _ = M * (τ ^ 3 * Real.exp (-ε * τ)) := by ring
  have hint_bound : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_Ioi_cube_mul_exp_neg hε).const_mul M
  have hderiv_pt : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (fun w ↦ F w τ) (F' z τ) z := by
    refine Eventually.of_forall fun τ z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (τ : ℂ))
    exact (hlin.cexp.mul_const (ψ_b τ : ℂ)).congr_deriv (by ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    hmeas_F hint_F hmeas_F' hbound_le hint_bound hderiv_pt).2.differentiableAt
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by rw [laplaceTransform_def])

private lemma integral_Ioi_exp_neg_mul_eq {a : ℝ} (ha : 0 < a) :
    (∫ τ in Ioi (0 : ℝ), Real.exp (-a * τ)) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (show -a < 0 by linarith) 0
  rw [mul_zero, Real.exp_zero] at h
  rw [h]
  ring

/-- Unconditional right-half-plane decay of the shoreline Laplace quotient: for $\sigma_L > 0$ and
any $C^2$ buoy potential $\psi_b$ with $\psi_b(0) = \psi_b'(0) = 0$ and bounded $\psi_b''$ on
$[0, \infty)$, the quotient $s \mapsto \mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$
is holomorphic on $\{\mathrm{Re}(s) > 0\}$ and obeys $O((1 + \|s\|)^{-2})$ decay on every closed
sub-half-plane $\{\sigma_1 \le \mathrm{Re}(s)\}$ ($\sigma_1 > 0$). -/
theorem hasHalfPlaneDecay_shorelineLaplaceQuotient {σ_L M : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) :
    HasHalfPlaneDecay 0 0
      (fun s ↦ laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0 self_mem_Ici)
  have heq : ∀ s : ℂ, 0 < s.re →
      laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹ =
        laplaceTransform ψ_b s := fun s hs ↦
    (laplaceTransform_buoyPsi_eq_div_shorelineTransfer hσL hψ hψ0 hdψ0 hbdd hs).symm
  rw [hasHalfPlaneDecay_iff]
  refine ⟨(differentiableOn_laplaceTransform_buoyPsi hψ hψ0 hdψ0 hbdd).congr
    (fun z (hz : 0 < z.re) ↦ heq z hz), fun σ₁ (hσ₁ : 0 < σ₁) ↦ ?_⟩
  set C : ℝ := (M / σ₁) * (1 / σ₁ + 1) ^ 2
  refine ⟨C, by positivity, fun z (hz : σ₁ ≤ z.re) ↦ ?_⟩
  have hz_pos : 0 < z.re := hσ₁.trans_le hz
  have hz_norm : σ₁ ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hz_norm_pos : 0 < ‖z‖ := hσ₁.trans_le hz_norm
  have hlap2 := laplaceTransform_iteratedDeriv_two hψ hψ0 hdψ0 hbdd hz_pos
  have hnorm_lap2 : ‖laplaceTransform (iteratedDeriv 2 ψ_b) z‖ ≤ M / σ₁ := by
    rw [laplaceTransform_def]
    have hbase : IntegrableOn (fun τ : ℝ ↦ Real.exp (-σ₁ * τ)) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -σ₁ < 0 by linarith) 0
    have hle : ∀ τ ∈ Ioi (0 : ℝ),
        ‖Complex.exp (-z * (τ : ℂ)) * ((iteratedDeriv 2 ψ_b τ : ℝ) : ℂ)‖ ≤
          M * Real.exp (-σ₁ * τ) := fun τ (hτ : 0 < τ) ↦ by
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
        Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hbdd τ hτ.le) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le hM
    calc ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-z * (τ : ℂ)) * ((iteratedDeriv 2 ψ_b τ : ℝ) : ℂ)‖
        ≤ ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (-z * (τ : ℂ)) * ((iteratedDeriv 2 ψ_b τ : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), M * Real.exp (-σ₁ * τ) := by
          refine setIntegral_mono_on ?_ (hbase.const_mul M) measurableSet_Ioi hle
          exact (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hz_pos).2.2.norm
      _ = M * (∫ τ in Ioi (0 : ℝ), Real.exp (-σ₁ * τ)) := integral_const_mul M _
      _ = M / σ₁ := by rw [integral_Ioi_exp_neg_mul_eq hσ₁, div_eq_mul_inv]
  have hdiv : ‖laplaceTransform ψ_b z‖ ≤ (M / σ₁) / ‖z‖ ^ 2 := by
    have hmul : ‖z‖ ^ 2 * ‖laplaceTransform ψ_b z‖ ≤ M / σ₁ := by
      simpa only [← norm_pow, ← norm_mul, ← hlap2] using hnorm_lap2
    exact (le_div_iff₀ (pow_pos hz_norm_pos 2)).mpr (by rwa [mul_comm])
  have h1z : 1 + ‖z‖ ≤ (1 / σ₁ + 1) * ‖z‖ := by
    have h1le : (1 : ℝ) ≤ (1 / σ₁) * ‖z‖ := by
      rw [one_div_mul_eq_div, one_le_div hσ₁]
      exact hz_norm
    linarith
  have hsq : (1 + ‖z‖) ^ 2 ≤ (1 / σ₁ + 1) ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1z 2
  rw [heq z hz_pos]
  calc ‖laplaceTransform ψ_b z‖
      ≤ (M / σ₁) / ‖z‖ ^ 2 := hdiv
    _ ≤ C / (1 + ‖z‖) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hz_norm_pos 2) (by positivity)]
        dsimp only [C]
        nlinarith [div_nonneg hM hσ₁.le]

/-- Unconditional uniqueness of Step 2 via Lerch's theorem: two $C^2$ buoy potentials on a finite
sloping beach ($\sigma_L > 0$) with homogeneous initial data and bounded second derivatives on
$[0, \infty)$ that produce identical shoreline potentials on $[0, \infty)$ coincide everywhere on
$[0, \infty)$. -/
theorem eqOn_buoyPsi_of_eqOn_shorelinePsi {σ_L M₁ M₂ : ℝ} (hσ : 0 < σ_L)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁_0 : ψ₁ 0 = 0) (hdψ₁_0 : deriv ψ₁ 0 = 0)
    (hbdd₁ : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ₁ τ| ≤ M₁)
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂_0 : ψ₂ 0 = 0) (hdψ₂_0 : deriv ψ₂ 0 = 0)
    (hbdd₂ : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ₂ τ| ≤ M₂)
    (hsh : EqOn (shorelinePsi σ_L ψ₁) (shorelinePsi σ_L ψ₂) (Ici 0)) :
    EqOn ψ₁ ψ₂ (Ici 0) := by
  have hlap_eq : ∀ s : ℝ, 1 ≤ s →
      (∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * ψ₁ τ) =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * ψ₂ τ := fun s hs ↦ by
    have hs_re : 0 < (s : ℂ).re := by simpa using lt_of_lt_of_le zero_lt_one hs
    have hsh_lap : laplaceTransform (shorelinePsi σ_L ψ₁) (s : ℂ) =
        laplaceTransform (shorelinePsi σ_L ψ₂) (s : ℂ) := by
      rw [laplaceTransform_def, laplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by rw [hsh hτ.le]
    have hc_eq : laplaceTransform ψ₁ (s : ℂ) = laplaceTransform ψ₂ (s : ℂ) := by
      rw [laplaceTransform_buoyPsi_eq_div_shorelineTransfer hσ hψ₁ hψ₁_0 hdψ₁_0 hbdd₁ hs_re,
        laplaceTransform_buoyPsi_eq_div_shorelineTransfer hσ hψ₂ hψ₂_0 hdψ₂_0 hbdd₂ hs_re,
        hsh_lap]
    have hre := congrArg Complex.re hc_eq
    rw [laplaceTransform_ofReal, laplaceTransform_ofReal, Complex.ofReal_re, Complex.ofReal_re,
      realLaplaceTransform_def, realLaplaceTransform_def] at hre
    simpa only [neg_mul] using hre
  have hIoi := eq_of_laplace_eq_of_continuousOn hψ₁.continuous.continuousOn
    hψ₂.continuous.continuousOn
    (integrableOn_real_exp_neg_mul_buoyPsi zero_lt_one hψ₁ hψ₁_0 hdψ₁_0 hbdd₁)
    (integrableOn_real_exp_neg_mul_buoyPsi zero_lt_one hψ₂ hψ₂_0 hdψ₂_0 hbdd₂) hlap_eq
  intro τ (hτ : 0 ≤ τ)
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [hψ₁_0, hψ₂_0]
  · exact hIoi hpos

/-- Explicit Bromwich contour recovery of $\psi_b(\tau)$ on $[0, \infty)$ for any holomorphic
extension $F$ of $s \mapsto \mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$
satisfying `HasHalfPlaneDecay σ₀ 0 F` (allowing negative abscissas $\sigma_0 < 0$ as well as
$\sigma_0 \ge 0$) along any vertical contour $\sigma > \sigma_0$. -/
theorem bromwich_buoyPsi_eq_of_analyticExtension {σ_L M σ₀ σ : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M)
    {F : ℂ → ℂ} (hσ : σ₀ < σ) (hdecay : HasHalfPlaneDecay σ₀ 0 F)
    (hF_eq : ∀ s : ℂ, 0 < s.re →
      F s = laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹) :
    ∀ τ ∈ Ici (0 : ℝ), ψ_b τ = bromwichHalfPlaneReal σ F τ := by
  set r₀ : ℝ := max σ₀ 0 + 1
  have hr₀_gt : σ₀ < r₀ := by dsimp only [r₀]; linarith [le_max_left σ₀ 0]
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [le_max_right σ₀ 0]
  have hint_ψ : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(r₀ * τ)) * ψ_b τ) (Ioi 0) :=
    integrableOn_real_exp_neg_mul_buoyPsi hr₀_pos hψ hψ0 hdψ0 hbdd
  have hint_B : IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-(r₀ * τ)) * bromwichHalfPlaneReal σ F τ) (Ioi 0) :=
    (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdecay hσ hr₀_gt).congr_fun
      (fun τ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hlap_eq : ∀ r : ℝ, r₀ ≤ r →
      (∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * ψ_b τ) =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * bromwichHalfPlaneReal σ F τ := fun r hr ↦ by
    have hr_σ₀ : σ₀ < r := hr₀_gt.trans_le hr
    have hr_pos : 0 < r := hr₀_pos.trans_le hr
    have hB_lap := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdecay hσ hr_σ₀
    have hF_val : (F (r : ℂ)).re = ∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * ψ_b τ := by
      rw [hF_eq (r : ℂ) (by simpa using hr_pos),
        ← laplaceTransform_buoyPsi_eq_div_shorelineTransfer hσL hψ hψ0 hdψ0 hbdd
          (by simpa using hr_pos),
        laplaceTransform_ofReal, Complex.ofReal_re, realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul]
    rw [hF_val] at hB_lap
    exact hB_lap.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul])
  have hIoi := eq_of_laplace_eq_of_continuousOn hψ.continuous.continuousOn
    (continuous_bromwichHalfPlaneReal hdecay hσ).continuousOn hint_ψ hint_B hlap_eq
  intro τ (hτ : 0 ≤ τ)
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [hψ0, bromwichHalfPlaneReal_eq_zero_of_nonpos hdecay hσ le_rfl]
  · exact hIoi hpos

/-- Unconditional Bromwich contour recovery of $\psi_b(\tau)$ on $[0, \infty)$: for any
$\sigma_L > 0$, any vertical contour $\sigma > 0$, and any $C^2$ buoy potential $\psi_b$ with
$\psi_b(0) = \psi_b'(0) = 0$ and bounded $\psi_b''$ on $[0, \infty)$, `bromwichHalfPlaneReal σ`
applied to $s \mapsto \mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$ recovers
$\psi_b(\tau)$ for all $\tau \ge 0$. -/
theorem bromwich_buoyPsi_eq {σ_L M σ : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) (hσ : 0 < σ) :
    ∀ τ ∈ Ici (0 : ℝ),
      ψ_b τ = bromwichHalfPlaneReal σ
        (fun s ↦ laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹) τ :=
  bromwich_buoyPsi_eq_of_analyticExtension hσL hψ hψ0 hdψ0 hbdd hσ
    (hasHalfPlaneDecay_shorelineLaplaceQuotient hσL hψ hψ0 hdψ0 hbdd) fun _ _ ↦ rfl

/-- Imaginary-axis (Fourier / iFFT) recovery of $\psi_b(\tau)$ on $[0, \infty)$ when all
singularities of the Laplace quotient lie strictly in the left half-plane
$\{\mathrm{Re}(s) \le \sigma_0 < 0\}$: shifting the Bromwich contour to $\sigma = 0$ recovers
$\psi_b(\tau) = \mathrm{bromwichHalfPlaneReal}\ 0\ F\ \tau$ for all $\tau \ge 0$. -/
theorem fourier_axis_buoyPsi_eq {σ_L M σ₀ : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M)
    {F : ℂ → ℂ} (hσ₀ : σ₀ < 0) (hdecay : HasHalfPlaneDecay σ₀ 0 F)
    (hF_eq : ∀ s : ℂ, 0 < s.re →
      F s = laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹) :
    ∀ τ ∈ Ici (0 : ℝ), ψ_b τ = bromwichHalfPlaneReal 0 F τ :=
  bromwich_buoyPsi_eq_of_analyticExtension hσL hψ hψ0 hdψ0 hbdd hσ₀ hdecay hF_eq

/-! ### 2. End-to-End 4-Step Virtual Buoy Reconstruction Algorithm -/

private lemma laplaceTransform_congr_of_eqOn_Ici {f g : ℝ → ℝ} (heq : EqOn f g (Ici 0)) (s : ℂ) :
    laplaceTransform f s = laplaceTransform g s := by
  rw [laplaceTransform_def, laplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by rw [heq hτ.le]

private lemma bromwich_buoyPsi_eq_of_eqOn_Ici {σ_L M σ : ℝ} {ψ_sh ψ_b : ℝ → ℝ}
    (hσL : 0 < σ_L) (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    EqOn (bromwichHalfPlaneReal σ
      (fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹)) ψ_b (Ici 0) := by
  have hF_eq : (fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹) =
      fun s ↦ laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹ :=
    funext fun s ↦ by rw [laplaceTransform_congr_of_eqOn_Ici hψ_sh_eq s]
  intro t ht
  rw [hF_eq]
  exact (bromwich_buoyPsi_eq hσL hψ hψ0 hdψ0 hbdd hσ t ht).symm

private lemma iteratedDeriv_two_ae_eq_on_Ici {f g : ℝ → ℝ}
    (heq : EqOn f g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, ξ ∈ uIoc (0 : ℝ) t → iteratedDeriv 2 f ξ = iteratedDeriv 2 g ξ := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hno_t : ∀ᵐ ξ ∂volume, ξ ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hno_t] with ξ hξ_ne hξ_mem
    rw [uIoc_of_le hpos.le] at hξ_mem
    have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) t := ⟨hξ_mem.1, lt_of_le_of_ne hξ_mem.2 hξ_ne⟩
    have hev : f =ᶠ[𝓝 ξ] g :=
      eventually_of_mem (Ioo_mem_nhds hξ_Ioo.1 hξ_Ioo.2) fun y hy ↦ heq hy.1.le
    have hev1 : deriv f =ᶠ[𝓝 ξ] deriv g := hev.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hev1.deriv_eq

private lemma hodograph_eq_of_eqOn_Ici {f g : ℝ → ℝ}
    (heq : EqOn f g (Ici 0)) (σ_L σ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    hodographPsi σ_L f σ τ = hodographPsi σ_L g σ τ ∧
      hodographPhi σ_L f σ τ = hodographPhi σ_L g σ τ := by
  have hmc : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → modalCoeff σ_L f k t = modalCoeff σ_L g k t :=
    fun k {t} ht ↦ by
      rw [modalCoeff_def, modalCoeff_def]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [iteratedDeriv_two_ae_eq_on_Ici heq ht] with ξ hξ hmem
      rw [hξ hmem]
  have hmd : ∀ k : ℕ, modalIntCoeff σ_L f k τ = modalIntCoeff σ_L g k τ := fun k ↦ by
    rw [modalIntCoeff_def, modalIntCoeff_def]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hτ] at hξ
    exact hmc k hξ.1
  constructor
  · rw [hodographPsi_def, hodographPsi_def, heq hτ]
    congr 1
    exact tsum_congr fun k ↦ by rw [hmc k hτ]
  · rw [hodographPhi_def, hodographPhi_def]
    congr 1
    exact tsum_congr fun k ↦ by rw [hmd k]

/-- Hodograph-to-buoy reconstruction (Steps 2–4 of the inverse algorithm): given shoreline
potential data $\psi_{\mathrm{sh}}$ agreeing with `shorelinePsi σ_L ψ_b` on $[0, \infty)$ for a
$C^2$ buoy potential with homogeneous initial data and bounded $\psi_b''$, Bromwich inversion along
any vertical contour $\sigma > 0$ recovers $\psi_b$ on $[0, \infty)$, the Fourier–Bessel series
reconstructs both interior hodograph fields $(\psi, \varphi)$ at $(\sigma_\Gamma, \tau)$ (matching
$\psi_{\mathrm{sh}}$ at $\sigma = 0$ and $\psi_b$ at $\sigma = \sigma_L$), and inverse CGT on the
virtual buoy curve $\Gamma$ recovers the physical buoy coordinates and wave traces. -/
theorem hodograph_buoy_reconstruction {L σ_L M σ σ_Γ τ : ℝ}
    {ψ_sh ψ_b : ℝ → ℝ} (hσL : 0 < σ_L) (hτ : 0 ≤ τ)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ)
    (hΓ : IsBuoyCurveAt L (hodographPhi σ_L ψ_b) (hodographPsi σ_L ψ_b) σ_Γ τ) :
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    let ψ_rec : ℝ → ℝ := bromwichHalfPlaneReal σ F
    EqOn ψ_rec ψ_b (Ici 0) ∧
      (hodographPsi σ_L ψ_rec 0 τ = ψ_sh τ ∧
        hodographPsi σ_L ψ_rec σ_L τ = ψ_b τ ∧
        hodographPsi σ_L ψ_rec σ_Γ τ = hodographPsi σ_L ψ_b σ_Γ τ ∧
        hodographPhi σ_L ψ_rec σ_Γ τ = hodographPhi σ_L ψ_b σ_Γ τ) ∧
      (invCgCoord (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) (σ_Γ, τ) =
          (L, τ + hodographPhi σ_L ψ_b σ_Γ τ) ∧
        invCgEta (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) σ_Γ τ =
          hodographPsi σ_L ψ_b σ_Γ τ - (hodographPhi σ_L ψ_b σ_Γ τ) ^ 2 / 2 ∧
        invCgVel (hodographPhi σ_L ψ_rec) σ_Γ τ = hodographPhi σ_L ψ_b σ_Γ τ) := by
  intro F ψ_rec
  have hrec_eq : EqOn ψ_rec ψ_b (Ici 0) :=
    bromwich_buoyPsi_eq_of_eqOn_Ici hσL hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ
  have h0_hodo := (hodograph_eq_of_eqOn_Ici hrec_eq σ_L 0 hτ).1
  have hL_hodo := (hodograph_eq_of_eqOn_Ici hrec_eq σ_L σ_L hτ).1
  obtain ⟨hΓ_psi, hΓ_phi⟩ := hodograph_eq_of_eqOn_Ici hrec_eq σ_L σ_Γ hτ
  have hΓ_rec : IsBuoyCurveAt L (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) σ_Γ τ := by
    rw [isBuoyCurveAt_def] at hΓ ⊢
    rwa [hΓ_psi, hΓ_phi]
  obtain ⟨hinv_coord, hinv_eta, hinv_vel⟩ := buoyTrace_from_hodograph hΓ_rec
  refine ⟨hrec_eq, ⟨?_, ?_, hΓ_psi, hΓ_phi⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [h0_hodo, hodographPsi_zero_eq_shorelinePsi, (hψ_sh_eq hτ).symm]
  · rw [hL_hodo, hodographPsi_right_boundary hσL]
  · rwa [hΓ_phi] at hinv_coord
  · rwa [hΓ_psi, hΓ_phi] at hinv_eta
  · rwa [hΓ_phi] at hinv_vel

/-- Complete 4-step analytical reconstruction of physical wave elevation $\eta(L, t_b)$ and
velocity $u(L, t_b)$ at the virtual buoy $x = L$ from shoreline run-up data (`arXiv:2510.14177`,
Section 2, Algorithm 1–4):
1. **Shoreline CGT**: along the moving shoreline $x_{\mathrm{sh}}(t) + \eta(x_{\mathrm{sh}}(t), t)
   = 0$ of a physical NSWE solution $(\eta, u)$ linked to `hodographPsi σ_L ψ_b` by CGT, vertical
   run-up $R(t)$ determines $\tau_{\mathrm{sh}} = t_{\mathrm{sh}} + R'(t_{\mathrm{sh}})$ and
   $\psi_{\mathrm{sh}}(\tau_{\mathrm{sh}}) = R(t_{\mathrm{sh}}) +
   \frac{1}{2} R'(t_{\mathrm{sh}})^2$;
2. **Inverse Laplace Step**: Bromwich contour inversion along any $\sigma > 0$ of
   $\mathcal{L}\{\psi_{\mathrm{sh}}\}(s) (T_{\sigma_L}(s))^{-1}$ recovers $\psi_b$ on $[0, \infty)$;
3. **Forward Hodograph Series**: the Fourier–Bessel series built from $\psi_{\mathrm{rec}}$
   reproduces `hodographPsi σ_L ψ_b` and `hodographPhi σ_L ψ_b`;
4. **Inverse CGT on $\Gamma$**: at the hodograph image $(\sigma_\Gamma, \tau) =
   \mathrm{cgCoord}\ \eta\ u\ (L, t_b)$ of the virtual buoy, `IsBuoyCurveAt` holds and inverse CGT
   evaluated on the recovered hodograph fields reproduces $(L, t_b)$, $\eta(L, t_b)$, and
   $u(L, t_b)$. -/
theorem fourStep_buoy_reconstruction {L σ_L M σ σ_Γ τ t_sh t_b : ℝ}
    {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x_sh R ψ_sh ψ_b : ℝ → ℝ}
    (hσL : 0 < σ_L) (hτ : 0 ≤ τ) (hτ_sh : 0 ≤ shorelineTau R t_sh)
    (hx_diff : DifferentiableAt ℝ x_sh t_sh)
    (hx_sh : ∀ᶠ t' in 𝓝 t_sh, x_sh t' + η (x_sh t') t' = 0)
    (hR : ∀ᶠ t' in 𝓝 t_sh, R t' = η (x_sh t') t')
    (hNSWE : SolvesDimensionlessNSWEOn η u Ω)
    (hmem_sh : (x_sh t_sh, t_sh) ∈ Ω)
    (hslope : 1 + deriv (fun x' ↦ η x' t_sh) (x_sh t_sh) ≠ 0)
    (hCG_sh : hodographPsi σ_L ψ_b
        (cgCoord η u (x_sh t_sh, t_sh)).1 (cgCoord η u (x_sh t_sh, t_sh)).2 =
      cgPsiVal η u (x_sh t_sh) t_sh)
    (hCG_buoy_coord : cgCoord η u (L, t_b) = (σ_Γ, τ))
    (hCG_buoy_phi : hodographPhi σ_L ψ_b σ_Γ τ = cgPhiVal u L t_b)
    (hCG_buoy_psi : hodographPsi σ_L ψ_b σ_Γ τ = cgPsiVal η u L t_b)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    let ψ_rec : ℝ → ℝ := bromwichHalfPlaneReal σ F
    (u (x_sh t_sh) t_sh = -deriv R t_sh ∧
      cgCoord η u (x_sh t_sh, t_sh) = (0, shorelineTau R t_sh) ∧
      ψ_sh (shorelineTau R t_sh) = shorelinePsiFromRunup R t_sh) ∧
    EqOn ψ_rec ψ_b (Ici 0) ∧
    (hodographPsi σ_L ψ_rec 0 τ = ψ_sh τ ∧
      hodographPsi σ_L ψ_rec σ_L τ = ψ_b τ ∧
      hodographPsi σ_L ψ_rec σ_Γ τ = hodographPsi σ_L ψ_b σ_Γ τ ∧
      hodographPhi σ_L ψ_rec σ_Γ τ = hodographPhi σ_L ψ_b σ_Γ τ) ∧
    (IsBuoyCurveAt L (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) σ_Γ τ ∧
      invCgCoord (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) (σ_Γ, τ) = (L, t_b) ∧
      invCgEta (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) σ_Γ τ = η L t_b ∧
      invCgVel (hodographPhi σ_L ψ_rec) σ_Γ τ = u L t_b) := by
  intro F ψ_rec
  obtain ⟨hu_sh, hcg_sh, hpsi_sh⟩ := shoreline_cg_of_nswe hx_diff hx_sh hR hNSWE hmem_sh hslope
  have hsh_val : ψ_sh (shorelineTau R t_sh) = shorelinePsiFromRunup R t_sh := by
    rw [hψ_sh_eq hτ_sh, ← hodographPsi_zero_eq_shorelinePsi, ← hpsi_sh, ← hCG_sh, hcg_sh]
  have hσ_Γ_eq : σ_Γ = L + η L t_b := by
    have h1 := congrArg Prod.fst hCG_buoy_coord
    simpa [cgCoord_fst] using h1.symm
  have hτ_eq : τ = t_b - u L t_b := by
    have h2 := congrArg Prod.snd hCG_buoy_coord
    simpa [cgCoord_snd] using h2.symm
  have hΓ : IsBuoyCurveAt L (hodographPhi σ_L ψ_b) (hodographPsi σ_L ψ_b) σ_Γ τ := by
    rw [isBuoyCurveAt_def, hCG_buoy_phi, hCG_buoy_psi, cgPhiVal_apply, cgPsiVal_apply, hσ_Γ_eq]
    ring
  obtain ⟨hrec, ⟨h0, hL, hΓ_psi, hΓ_phi⟩, ⟨hinv_c, hinv_e, hinv_v⟩⟩ :=
    hodograph_buoy_reconstruction hσL hτ hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ hΓ
  have hΓ_rec : IsBuoyCurveAt L (hodographPhi σ_L ψ_rec) (hodographPsi σ_L ψ_rec) σ_Γ τ := by
    rw [isBuoyCurveAt_def] at hΓ ⊢
    rwa [hΓ_psi, hΓ_phi]
  refine ⟨⟨hu_sh, hcg_sh, hsh_val⟩, hrec, ⟨h0, hL, hΓ_psi, hΓ_phi⟩, ⟨hΓ_rec, ?_, ?_, ?_⟩⟩
  · rw [hinv_c, hCG_buoy_phi, cgPhiVal_apply, hτ_eq]
    exact Prod.ext rfl (by ring)
  · rw [hinv_e, hCG_buoy_phi, hCG_buoy_psi, cgPhiVal_apply, cgPsiVal_apply]
    ring
  · rw [hinv_v, hCG_buoy_phi, cgPhiVal_apply]

/-! ### 3. Stitched Piecewise-Bathymetry Offshore Inversion Theorems -/

/-- Stitched piecewise-bathymetry Boussinesq inversion (`arXiv:2510.14177`, Section 3):
when the nearshore buoy potential $\psi_b$ agrees with Hirota's two-soliton offshore trace
$\eta(L, t)$ on a cropping window $I \subseteq [0, \infty)$, Bromwich inversion along any
$\sigma > 0$ recovers the two-soliton boundary trace on $I$, the offshore field solves both the
dimensionless and dimensional classical Boussinesq PDEs, and the phase-zero crest positions of the
two solitons at event time $t_{\mathrm{ev}}$ are
$x_i = \varepsilon_i \sqrt{1 + 4 q_i^2}\,(t_{\mathrm{ev}} - t_i)$. -/
theorem stitched_boussinesq_twoSoliton_recovery {L σ_L M σ q₁ q₂ ε₁ ε₂ t₁ t₂ H₀ g : ℝ}
    {I : Set ℝ} {ψ_sh ψ_b : ℝ → ℝ}
    (hσL : 0 < σ_L) (hH₀ : 0 < H₀) (hg : 0 < g)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hne : (q₁, ε₁) ≠ (q₂, ε₂))
    (hI : I ⊆ Ici 0)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hstitch : EqOn ψ_b (boussinesqBuoyData L q₁ q₂ ε₁ ε₂ t₁ t₂) I)
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    let ηOff : ℝ → ℝ → ℝ := boussinesqTwoSoliton q₁ q₂ ε₁ ε₂ t₁ t₂
    (∀ t ∈ I, bromwichHalfPlaneReal σ F t = boussinesqBuoyData L q₁ q₂ ε₁ ε₂ t₁ t₂ t) ∧
      SolvesClassicalBoussinesq ηOff ∧
      SolvesDimensionalBoussinesq H₀ g (boussinesqDimEta H₀ g ηOff) ∧
      (∀ x₁ x₂ tEvent : ℝ,
        (solitonPhase q₁ ε₁ t₁ x₁ tEvent = 0 ↔ x₁ = ε₁ * solitonSpeed q₁ * (tEvent - t₁)) ∧
        (solitonPhase q₂ ε₂ t₂ x₂ tEvent = 0 ↔ x₂ = ε₂ * solitonSpeed q₂ * (tEvent - t₂))) := by
  intro F ηOff
  have hrec := bromwich_buoyPsi_eq_of_eqOn_Ici hσL hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ
  refine ⟨fun t ht ↦ (hrec (hI ht)).trans (hstitch ht),
    solvesClassicalBoussinesq_boussinesqTwoSoliton hq₁ hq₂ hε₁ hε₂ hne t₁ t₂,
    solvesDimensionalBoussinesq_boussinesqTwoSoliton hH₀ hg hq₁ hq₂ hε₁ hε₂ hne t₁ t₂,
    fun x₁ x₂ tEvent ↦ ?_⟩
  rw [solitonSpeed_def, solitonSpeed_def]
  exact ⟨solitonPhase_eq_zero_iff hq₁.ne' ε₁ t₁ x₁ tEvent,
    solitonPhase_eq_zero_iff hq₂.ne' ε₂ t₂ x₂ tEvent⟩

/-- Stitched piecewise-bathymetry linear shallow water inversion (`arXiv:2510.14177`, Section 4):
when a $C^2$ left-traveling offshore wave $\eta(x, t) = G(x + c t)$ ($c \neq 0$) matches the
nearshore buoy trace $\psi_b$ on a window $I \subseteq [0, \infty)$, $\eta$ solves the flat-bottom
linear SWE wave equation and its offshore elevation at any $(x, t_{\mathrm{ev}})$ with arrival time
$(x - L)/c + t_{\mathrm{ev}} \in I$ is recovered directly from the Bromwich shoreline inversion
along any $\sigma > 0$. -/
theorem stitched_linearSWE_travelingWave_recovery {L σ_L M σ c : ℝ}
    {I : Set ℝ} {ψ_sh ψ_b G : ℝ → ℝ}
    (hσL : 0 < σ_L) (hc : c ≠ 0) (hG : ContDiff ℝ 2 G)
    (hI : I ⊆ Ici 0)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hstitch : EqOn ψ_b (fun t ↦ leftTravelingWave c G L t) I)
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    SolvesLinearSWEWaveEq c (leftTravelingWave c G) ∧
      ∀ x tEvent : ℝ, (x - L) / c + tEvent ∈ I →
        leftTravelingWave c G x tEvent =
          bromwichHalfPlaneReal σ F ((x - L) / c + tEvent) := by
  intro F
  have hrec := bromwich_buoyPsi_eq_of_eqOn_Ici hσL hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ
  refine ⟨solvesLinearSWEWaveEq_leftTravelingWave c hG, fun x tEvent hmem ↦ ?_⟩
  rw [leftTravelingWave_event_eq_buoy hc G L x tEvent]
  exact (hstitch hmem).symm.trans (hrec (hI hmem)).symm

/-- Stitched Synolakis soliton offshore recovery (`arXiv:2510.14177`, Section 4.1) on any cropping
window $I \subseteq [0, \infty)$ with wave speed $c = \sqrt{g H_0}$ and Bromwich contour
$\sigma > 0$. -/
theorem stitched_synolakisSoliton_recovery {L σ_L M σ g H₀ : ℝ}
    {I : Set ℝ} {ψ_sh ψ_b : ℝ → ℝ}
    (hσL : 0 < σ_L) (hg : 0 < g) (hH₀ : 0 < H₀)
    (hI : I ⊆ Ici 0)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hstitch : EqOn ψ_b (fun t ↦ synolakisSoliton (linearWaveSpeed g H₀) g L t) I)
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    let c : ℝ := linearWaveSpeed g H₀
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    SolvesLinearSWEWaveEq c (synolakisSoliton c g) ∧
      ∀ x tEvent : ℝ, (x - L) / c + tEvent ∈ I →
        synolakisSoliton c g x tEvent =
          bromwichHalfPlaneReal σ F ((x - L) / c + tEvent) := by
  intro c F
  have hc : c ≠ 0 := (linearWaveSpeed_pos hg hH₀).ne'
  have hrec := bromwich_buoyPsi_eq_of_eqOn_Ici hσL hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ
  refine ⟨solvesLinearSWEWaveEq_synolakisSoliton c g, fun x tEvent hmem ↦ ?_⟩
  rw [synolakisSoliton_event_eq_buoy hc g L x tEvent]
  exact (hstitch hmem).symm.trans (hrec (hI hmem)).symm

/-- Stitched Synolakis N-wave offshore recovery (`arXiv:2510.14177`, Section 4.1) on any cropping
window $I \subseteq [0, \infty)$ with wave speed $c = \sqrt{g H_0}$ and Bromwich contour
$\sigma > 0$. -/
theorem stitched_synolakisNWave_recovery {L σ_L M σ g H₀ : ℝ}
    {I : Set ℝ} {ψ_sh ψ_b : ℝ → ℝ}
    (hσL : 0 < σ_L) (hg : 0 < g) (hH₀ : 0 < H₀)
    (hI : I ⊆ Ici 0)
    (hψ_sh_eq : EqOn ψ_sh (shorelinePsi σ_L ψ_b) (Ici 0))
    (hstitch : EqOn ψ_b (fun t ↦ synolakisNWave (linearWaveSpeed g H₀) g L t) I)
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) (hσ : 0 < σ) :
    let c : ℝ := linearWaveSpeed g H₀
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    SolvesLinearSWEWaveEq c (synolakisNWave c g) ∧
      ∀ x tEvent : ℝ, (x - L) / c + tEvent ∈ I →
        synolakisNWave c g x tEvent =
          bromwichHalfPlaneReal σ F ((x - L) / c + tEvent) := by
  intro c F
  have hc : c ≠ 0 := (linearWaveSpeed_pos hg hH₀).ne'
  have hrec := bromwich_buoyPsi_eq_of_eqOn_Ici hσL hψ_sh_eq hψ hψ0 hdψ0 hbdd hσ
  refine ⟨solvesLinearSWEWaveEq_synolakisNWave c g, fun x tEvent hmem ↦ ?_⟩
  rw [synolakisNWave_event_eq_buoy hc g L x tEvent]
  exact (hstitch hmem).symm.trans (hrec (hI hmem)).symm

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness (`witnessBuoyPsi`) -/

/-- Smooth causal non-constant buoy potential $\psi_b(\tau) = \tau^4 e^{-\tau}$ for $\tau > 0$
and $0$ for $\tau \le 0$, simultaneously witnessing regularity, homogeneous initial conditions,
second-derivative boundedness, rational Laplace decay, Bromwich and imaginary-axis ($\sigma = 0$)
inversion, hodograph compatibility, and stitched wave recovery. -/
def witnessBuoyPsi (τ : ℝ) : ℝ :=
  if 0 < τ then τ ^ 4 * Real.exp (-τ) else 0

/-- Unfolding formula for `witnessBuoyPsi`. -/
theorem witnessBuoyPsi_def (τ : ℝ) :
    witnessBuoyPsi τ = if 0 < τ then τ ^ 4 * Real.exp (-τ) else 0 := by rfl

@[simp, grind =]
theorem witnessBuoyPsi_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : witnessBuoyPsi τ = 0 := by
  rw [witnessBuoyPsi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

@[simp, grind =]
theorem witnessBuoyPsi_of_pos {τ : ℝ} (hτ : 0 < τ) :
    witnessBuoyPsi τ = τ ^ 4 * Real.exp (-τ) := by
  rw [witnessBuoyPsi_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

private def witnessDeriv1 (τ : ℝ) : ℝ :=
  if 0 < τ then (4 * τ ^ 3 - τ ^ 4) * Real.exp (-τ) else 0

private def witnessDeriv2 (τ : ℝ) : ℝ :=
  if 0 < τ then (12 * τ ^ 2 - 8 * τ ^ 3 + τ ^ 4) * Real.exp (-τ) else 0

private def witnessDeriv3 (τ : ℝ) : ℝ :=
  if 0 < τ then (24 * τ - 36 * τ ^ 2 + 12 * τ ^ 3 - τ ^ 4) * Real.exp (-τ) else 0

private lemma hasDerivAt_causal_piecewise {p q : ℝ → ℝ}
    (hpq : ∀ τ : ℝ, HasDerivAt p (q τ) τ) (hp0 : p 0 = 0) (hq0 : q 0 = 0) :
    ∀ τ : ℝ, HasDerivAt (fun t ↦ if 0 < t then p t else 0) (if 0 < τ then q τ else 0) τ := by
  intro τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), hasDerivAt_iff_tendsto_slope_zero]
    have h0_val : (if (0 : ℝ) < 0 then p 0 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
    have hp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * p t) (𝓝[≠] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hpq 0)
      simpa only [zero_add, hp0, sub_zero, hq0, smul_eq_mul] using h
    rw [tendsto_zero_iff_norm_tendsto_zero] at hp_lim ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hp_lim
    refine Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, h0_val, sub_zero, smul_eq_mul]
    by_cases ht : 0 < t
    · simp [ht]
    · simp only [ht, ↓reduceIte, mul_zero, norm_zero]; exact norm_nonneg _
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact (hpq τ).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)

private lemma hasDerivAt_witnessBuoyPsi (τ : ℝ) :
    HasDerivAt witnessBuoyPsi (witnessDeriv1 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ x ^ 4 * Real.exp (-x))
      ((4 * t ^ 3 - t ^ 4) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessDeriv1 (τ : ℝ) :
    HasDerivAt witnessDeriv1 (witnessDeriv2 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ (4 * x ^ 3 - x ^ 4) * Real.exp (-x))
      ((12 * t ^ 2 - 8 * t ^ 3 + t ^ 4) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3 - x ^ 4) (12 * t ^ 2 - 4 * t ^ 3) t := by
      have ha := (hasDerivAt_pow 3 t).const_mul 4
      have hb := hasDerivAt_pow 4 t
      exact (ha.sub hb).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise hpq (by simp) (by simp) τ

private lemma hasDerivAt_witnessDeriv2 (τ : ℝ) :
    HasDerivAt witnessDeriv2 (witnessDeriv3 τ) τ := by
  have hpq : ∀ t : ℝ, HasDerivAt (fun x ↦ (12 * x ^ 2 - 8 * x ^ 3 + x ^ 4) * Real.exp (-x))
      ((24 * t - 36 * t ^ 2 + 12 * t ^ 3 - t ^ 4) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 2 - 8 * x ^ 3 + x ^ 4)
        (24 * t - 24 * t ^ 2 + 4 * t ^ 3) t := by
      have ha := (hasDerivAt_pow 2 t).const_mul 12
      have hb := (hasDerivAt_pow 3 t).const_mul 8
      have hc := hasDerivAt_pow 4 t
      exact ((ha.sub hb).add hc).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  exact hasDerivAt_causal_piecewise hpq (by simp) (by simp) τ

private lemma continuous_witnessDeriv3 : Continuous witnessDeriv3 := by
  rw [continuous_iff_continuousAt]
  intro τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)).symm)
  · have hq_cont : Continuous fun t : ℝ ↦
        (24 * t - 36 * t ^ 2 + 12 * t ^ 3 - t ^ 4) * Real.exp (-t) := by fun_prop
    have hq_lim : Tendsto
        (fun t : ℝ ↦ (24 * t - 36 * t ^ 2 + 12 * t ^ 3 - t ^ 4) * Real.exp (-t))
        (𝓝 0) (𝓝 0) := by
      simpa using (hq_cont.continuousAt (x := 0)).tendsto
    rw [ContinuousAt, show witnessDeriv3 0 = 0 by simp [witnessDeriv3],
      tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hq_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hq_lim
    dsimp only [witnessDeriv3]
    by_cases ht : 0 < t
    · simp [ht]
    · simp only [ht, ↓reduceIte, norm_zero]; exact norm_nonneg _
  · exact (by fun_prop : Continuous fun t : ℝ ↦
        (24 * t - 36 * t ^ 2 + 12 * t ^ 3 - t ^ 4) * Real.exp (-t)).continuousAt.congr
      (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)

private lemma deriv_witnessBuoyPsi_eq : deriv witnessBuoyPsi = witnessDeriv1 :=
  funext fun τ ↦ (hasDerivAt_witnessBuoyPsi τ).deriv

private lemma iteratedDeriv_two_witnessBuoyPsi_eq :
    iteratedDeriv 2 witnessBuoyPsi = witnessDeriv2 := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_witnessBuoyPsi_eq]
  exact (hasDerivAt_witnessDeriv1 τ).deriv

/-- `witnessBuoyPsi` is globally $C^3(\mathbb{R})$. -/
theorem contDiff_witnessBuoyPsi : ContDiff ℝ 3 witnessBuoyPsi := by
  have hc2 : ContDiff ℝ 1 witnessDeriv2 := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessDeriv2 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessDeriv2 = witnessDeriv3 from
      funext fun τ ↦ (hasDerivAt_witnessDeriv2 τ).deriv]
    exact contDiff_zero.mpr continuous_witnessDeriv3
  have hc1 : ContDiff ℝ 2 witnessDeriv1 := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hasDerivAt_witnessDeriv1 τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessDeriv1 = witnessDeriv2 from
      funext fun τ ↦ (hasDerivAt_witnessDeriv1 τ).deriv]
    exact hc2
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun τ ↦ (hasDerivAt_witnessBuoyPsi τ).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [deriv_witnessBuoyPsi_eq]
  exact hc1

private lemma abs_iteratedDeriv_two_witnessBuoyPsi_le (τ : ℝ) (hτ : 0 ≤ τ) :
    |iteratedDeriv 2 witnessBuoyPsi τ| ≤ 96 := by
  rw [iteratedDeriv_two_witnessBuoyPsi_eq]
  dsimp only [witnessDeriv2]
  split_ifs with hpos
  · have hsum := Real.sum_le_exp_of_nonneg hτ 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    simp only [Nat.factorial] at hsum
    have h2 : τ ^ 2 ≤ 2 * Real.exp τ := by nlinarith [pow_nonneg hτ 3, pow_nonneg hτ 4]
    have h3 : τ ^ 3 ≤ 6 * Real.exp τ := by nlinarith [sq_nonneg τ, pow_nonneg hτ 4]
    have h4 : τ ^ 4 ≤ 24 * Real.exp τ := by nlinarith [sq_nonneg τ, pow_nonneg hτ 3]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have habs : |12 * τ ^ 2 - 8 * τ ^ 3 + τ ^ 4| ≤ 12 * τ ^ 2 + 8 * τ ^ 3 + τ ^ 4 := by
      calc |12 * τ ^ 2 - 8 * τ ^ 3 + τ ^ 4|
          ≤ |12 * τ ^ 2 - 8 * τ ^ 3| + |τ ^ 4| := abs_add_le _ _
        _ ≤ (|12 * τ ^ 2| + |8 * τ ^ 3|) + |τ ^ 4| := by gcongr; exact abs_sub _ _
        _ = 12 * τ ^ 2 + 8 * τ ^ 3 + τ ^ 4 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity)]
    linarith
  · norm_num

private lemma laplaceTransform_witnessBuoyPsi {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform witnessBuoyPsi s = (24 : ℂ) / (s + 1) ^ 5 := by
  set z : ℂ := s + 1
  have hz_re : 0 < z.re := by simp [z]; linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
  have hint : IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (witnessBuoyPsi τ : ℂ)) (Ioi 0) :=
    (integrableOn_buoyPsi_and_derivs_cexp (contDiff_witnessBuoyPsi.of_le (by norm_num))
      (witnessBuoyPsi_of_nonpos le_rfl)
      (by rw [deriv_witnessBuoyPsi_eq]; simp [witnessDeriv1])
      abs_iteratedDeriv_two_witnessBuoyPsi_le hs).1
  let P : ℝ → ℂ := fun τ ↦ -Complex.exp (-z * (τ : ℂ)) *
    ((τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2 + 12 * (τ : ℂ) ^ 2 / z ^ 3 +
      24 * (τ : ℂ) / z ^ 4 + 24 / z ^ 5)
  have hP_deriv : ∀ τ : ℝ, HasDerivAt P
      (Complex.exp (-z * (τ : ℂ)) * ((τ : ℂ) ^ 4)) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ -Complex.exp (-z * (t : ℂ)))
        (z * Complex.exp (-z * (τ : ℂ))) τ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-z)
      exact hlin.cexp.neg.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ ↦
        (t : ℂ) ^ 4 / z + 4 * (t : ℂ) ^ 3 / z ^ 2 + 12 * (t : ℂ) ^ 2 / z ^ 3 +
          24 * (t : ℂ) / z ^ 4 + 24 / z ^ 5)
        (4 * (τ : ℂ) ^ 3 / z + 12 * (τ : ℂ) ^ 2 / z ^ 2 + 24 * (τ : ℂ) / z ^ 3 +
          24 / z ^ 4) τ := by
      have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
      have h4 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 4 / z) (4 * (τ : ℂ) ^ 3 / z) τ :=
        ((ht.pow 4).div_const z).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have h3 : HasDerivAt (fun t : ℝ ↦ 4 * (t : ℂ) ^ 3 / z ^ 2)
          (12 * (τ : ℂ) ^ 2 / z ^ 2) τ :=
        (((ht.pow 3).const_mul 4).div_const (z ^ 2)).congr_deriv (by
          simp only [Nat.cast_ofNat]; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ 12 * (t : ℂ) ^ 2 / z ^ 3)
          (24 * (τ : ℂ) / z ^ 3) τ :=
        (((ht.pow 2).const_mul 12).div_const (z ^ 3)).congr_deriv (by
          simp only [Nat.cast_ofNat]; ring)
      have h1 : HasDerivAt (fun t : ℝ ↦ 24 * (t : ℂ) / z ^ 4) (24 / z ^ 4) τ :=
        ((ht.const_mul 24).div_const (z ^ 4)).congr_deriv (by ring)
      have h0 : HasDerivAt (fun _ : ℝ ↦ (24 : ℂ) / z ^ 5) 0 τ := hasDerivAt_const τ _
      exact ((((h4.add h3).add h2).add h1).add h0).congr_deriv (by ring)
    refine (hexp.mul hpoly).congr_deriv ?_
    field_simp [hz_ne]
    ring
  have hPT : Tendsto P atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : ∀ n : ℕ, Tendsto (fun τ : ℝ ↦ τ ^ n * Real.exp (-z.re * τ)) atTop (𝓝 0) :=
      fun n ↦ by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop hz_re)).const_mul ((z.re ^ n)⁻¹)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
      dsimp only [Function.comp_apply, id_eq]
      rw [mul_pow, ← neg_mul]
      field_simp [pow_ne_zero n hz_re.ne']
    set C : ℝ := 1 / ‖z‖ + 4 / ‖z‖ ^ 2 + 12 / ‖z‖ ^ 3 + 24 / ‖z‖ ^ 4 + 24 / ‖z‖ ^ 5
    have hlim : Tendsto (fun τ : ℝ ↦ C * (τ ^ 4 * Real.exp (-z.re * τ))) atTop (𝓝 0) := by
      simpa using (hpow 4).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ (hτ1 : 1 ≤ τ)
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
    have hp1 : τ ≤ τ ^ 4 := by simpa using pow_le_pow_right₀ hτ1 (by norm_num : 1 ≤ 4)
    have hp2 : τ ^ 2 ≤ τ ^ 4 := pow_le_pow_right₀ hτ1 (by norm_num)
    have hp3 : τ ^ 3 ≤ τ ^ 4 := pow_le_pow_right₀ hτ1 (by norm_num)
    have hp0 : 1 ≤ τ ^ 4 := one_le_pow₀ hτ1
    have hnorm_exp : ‖-Complex.exp (-z * (τ : ℂ))‖ = Real.exp (-z.re * τ) := by
      rw [norm_neg, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    rw [norm_mul, hnorm_exp]
    have htri : ‖(τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2 + 12 * (τ : ℂ) ^ 2 / z ^ 3 +
        24 * (τ : ℂ) / z ^ 4 + 24 / z ^ 5‖ ≤ C * τ ^ 4 := by
      have h1 := norm_add_le
        ((τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2 + 12 * (τ : ℂ) ^ 2 / z ^ 3 +
          24 * (τ : ℂ) / z ^ 4) (24 / z ^ 5)
      have h2 := norm_add_le
        ((τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2 + 12 * (τ : ℂ) ^ 2 / z ^ 3)
        (24 * (τ : ℂ) / z ^ 4)
      have h3 := norm_add_le
        ((τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2) (12 * (τ : ℂ) ^ 2 / z ^ 3)
      have h4 := norm_add_le ((τ : ℂ) ^ 4 / z) (4 * (τ : ℂ) ^ 3 / z ^ 2)
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0,
        Complex.norm_ofNat] at h1 h2 h3 h4
      have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have h_a : τ ^ 4 / ‖z‖ = (1 / ‖z‖) * τ ^ 4 := by ring
      have h_b : 4 * τ ^ 3 / ‖z‖ ^ 2 ≤ (4 / ‖z‖ ^ 2) * τ ^ 4 := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hp3 (by positivity)
      have h_c : 12 * τ ^ 2 / ‖z‖ ^ 3 ≤ (12 / ‖z‖ ^ 3) * τ ^ 4 := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hp2 (by positivity)
      have h_d : 24 * τ / ‖z‖ ^ 4 ≤ (24 / ‖z‖ ^ 4) * τ ^ 4 := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hp1 (by positivity)
      have h_e : 24 / ‖z‖ ^ 5 ≤ (24 / ‖z‖ ^ 5) * τ ^ 4 := by
        simpa using mul_le_mul_of_nonneg_left hp0 (by positivity : 0 ≤ 24 / ‖z‖ ^ 5)
      dsimp only [C]
      linarith
    calc Real.exp (-z.re * τ) *
            ‖(τ : ℂ) ^ 4 / z + 4 * (τ : ℂ) ^ 3 / z ^ 2 + 12 * (τ : ℂ) ^ 2 / z ^ 3 +
              24 * (τ : ℂ) / z ^ 4 + 24 / z ^ 5‖
        ≤ Real.exp (-z.re * τ) * (C * τ ^ 4) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = C * (τ ^ 4 * Real.exp (-z.re * τ)) := by ring
  have hP0 : -P 0 = (24 : ℂ) / z ^ 5 := by simp [P]
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 : Tendsto (fun T : ℝ ↦ P T - P 0) atTop (𝓝 ((24 : ℂ) / z ^ 5)) := by
    simpa [hP0] using hPT.sub_const (P 0)
  have hcongr : ∀ T : ℝ, 0 ≤ T →
      (∫ τ in (0 : ℝ)..T, Complex.exp (-s * (τ : ℂ)) * (witnessBuoyPsi τ : ℂ)) = P T - P 0 :=
    fun T hT ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hP_deriv τ)
        ((by fun_prop : Continuous _).intervalIntegrable 0 T)
      rw [← hftc]
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne0] with τ hτ_ne hτ_mem
      rw [uIoc_of_le hT] at hτ_mem
      rw [witnessBuoyPsi_of_pos hτ_mem.1]
      push_cast
      rw [mul_comm ((τ : ℂ) ^ 4), ← mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp only [z]
      ring
  rw [laplaceTransform_def]
  exact tendsto_nhds_unique hlim1 (hlim2.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using (hcongr T hT).symm))

private lemma hasHalfPlaneDecay_witnessLaplace :
    HasHalfPlaneDecay (-1 / 2) 3 (fun s : ℂ ↦ (24 : ℂ) / (s + 1) ^ 5) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · refine (differentiableOn_const (24 : ℂ)).div
      ((differentiableOn_id.add (differentiableOn_const 1)).pow 5) fun z (hz : -1 / 2 < z.re) ↦ ?_
    refine pow_ne_zero 5 fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  · have hσ₁_pos : 0 < σ₁ + 1 := by linarith
    set K : ℝ := 1 + 2 / (σ₁ + 1)
    have hK_pos : 0 < K := by positivity
    refine ⟨24 * K ^ 5, by positivity, fun z hz ↦ ?_⟩
    have hz1_re : σ₁ + 1 ≤ (z + 1).re := by simp; linarith
    have hz1_norm : σ₁ + 1 ≤ ‖z + 1‖ :=
      hz1_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (z + 1)))
    have hz1_pos : 0 < ‖z + 1‖ := hσ₁_pos.trans_le hz1_norm
    have h1z : 1 + ‖z‖ ≤ K * ‖z + 1‖ := by
      have htri : ‖z‖ ≤ ‖z + 1‖ + 1 := by
        have h := norm_add_le (z + 1) (-1 : ℂ)
        simpa using h
      have h2le : (2 : ℝ) ≤ (2 / (σ₁ + 1)) * ‖z + 1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ₁_pos]; linarith
      dsimp only [K]; nlinarith
    have hpow : (1 + ‖z‖) ^ 5 ≤ K ^ 5 * ‖z + 1‖ ^ 5 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1z 5
    rw [norm_div, Complex.norm_ofNat, norm_pow, div_le_div_iff₀ (pow_pos hz1_pos 5) (by positivity),
      show (3 + 2 : ℕ) = 5 from rfl]
    nlinarith [pow_pos hz1_pos 5]

/-- Joint intended-domain non-vacuity witness for `arXiv:2510.14177`: for every finite beach
parameter $\sigma_L > 0$ and Bromwich contour abscissa $\sigma > 0$, the non-constant $C^3$ causal
wave `witnessBuoyPsi` simultaneously inhabits the forward shoreline Laplace transfer equation,
right-half-plane decay `HasHalfPlaneDecay 0 3`, Bromwich recovery along $\mathrm{Re}(s) = \sigma$,
imaginary-axis ($\sigma = 0$) Fourier recovery, first-order hodograph compatibility
$\partial_\tau \varphi + \partial_\sigma \psi = 0$, Steps 2–4 buoy reconstruction at
$(\sigma_\Gamma, \tau) = (1, 1)$, and stitched flat-bottom linear SWE wave inversion. -/
theorem witnessBuoyPsi_joint_nonvacuity {σ_L σ : ℝ} (hσL : 0 < σ_L) (hσ : 0 < σ) :
    let ψ_sh : ℝ → ℝ := shorelinePsi σ_L witnessBuoyPsi
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer σ_L s)⁻¹
    let L_b : ℝ := 1 - hodographPsi σ_L witnessBuoyPsi 1 1 +
      (hodographPhi σ_L witnessBuoyPsi 1 1) ^ 2 / 2
    witnessBuoyPsi 1 = Real.exp (-1) ∧
      witnessBuoyPsi 1 ≠ 0 ∧
      ContDiff ℝ 3 witnessBuoyPsi ∧
      witnessBuoyPsi 0 = 0 ∧
      deriv witnessBuoyPsi 0 = 0 ∧
      iteratedDeriv 2 witnessBuoyPsi 0 = 0 ∧
      (∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 witnessBuoyPsi τ| ≤ 96) ∧
      (∀ s : ℂ, 0 < s.re → laplaceTransform witnessBuoyPsi s = (24 : ℂ) / (s + 1) ^ 5) ∧
      HasHalfPlaneDecay 0 3 F ∧
      (∀ τ ∈ Ici (0 : ℝ), witnessBuoyPsi τ = bromwichHalfPlaneReal σ F τ) ∧
      (∀ τ ∈ Ici (0 : ℝ),
        witnessBuoyPsi τ = bromwichHalfPlaneReal 0 (fun s : ℂ ↦ (24 : ℂ) / (s + 1) ^ 5) τ) ∧
      deriv (fun τ' ↦ hodographPhi σ_L witnessBuoyPsi σ_L τ') 1 +
        deriv (fun σ' ↦ hodographPsi σ_L witnessBuoyPsi σ' 1) σ_L = 0 ∧
      (IsBuoyCurveAt L_b (hodographPhi σ_L witnessBuoyPsi) (hodographPsi σ_L witnessBuoyPsi) 1 1 ∧
        invCgCoord (hodographPhi σ_L (bromwichHalfPlaneReal σ F))
            (hodographPsi σ_L (bromwichHalfPlaneReal σ F)) (1, 1) =
          (L_b, 1 + hodographPhi σ_L witnessBuoyPsi 1 1)) ∧
      (SolvesLinearSWEWaveEq 1 (leftTravelingWave 1 (fun z ↦ witnessBuoyPsi (z - L_b))) ∧
        ∀ x tEvent : ℝ, L_b ≤ x + tEvent →
          leftTravelingWave 1 (fun z ↦ witnessBuoyPsi (z - L_b)) x tEvent =
            bromwichHalfPlaneReal σ F (x - L_b + tEvent)) := by
  intro ψ_sh F L_b
  have hC3 : ContDiff ℝ 3 witnessBuoyPsi := contDiff_witnessBuoyPsi
  have hC2 : ContDiff ℝ 2 witnessBuoyPsi := hC3.of_le (by norm_num)
  have h0 : witnessBuoyPsi 0 = 0 := witnessBuoyPsi_of_nonpos le_rfl
  have hd0 : deriv witnessBuoyPsi 0 = 0 := by rw [deriv_witnessBuoyPsi_eq]; simp [witnessDeriv1]
  have hd20 : iteratedDeriv 2 witnessBuoyPsi 0 = 0 := by
    rw [iteratedDeriv_two_witnessBuoyPsi_eq]; simp [witnessDeriv2]
  have hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 witnessBuoyPsi τ| ≤ 96 :=
    abs_iteratedDeriv_two_witnessBuoyPsi_le
  have hF_rat : ∀ s : ℂ, 0 < s.re → F s = (24 : ℂ) / (s + 1) ^ 5 := fun s hs ↦ by
    dsimp only [F, ψ_sh]
    rw [← laplaceTransform_buoyPsi_eq_div_shorelineTransfer hσL hC2 h0 hd0 hbdd hs,
      laplaceTransform_witnessBuoyPsi hs]
  have hdecay_neg : HasHalfPlaneDecay (-1 / 2) 3 (fun s : ℂ ↦ (24 : ℂ) / (s + 1) ^ 5) :=
    hasHalfPlaneDecay_witnessLaplace
  have hdecay_F : HasHalfPlaneDecay 0 3 F := by
    rw [hasHalfPlaneDecay_iff]
    refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
    · refine ((hdecay_neg.mono_abscissa (by norm_num : (-1 / 2 : ℝ) ≤ 0)).differentiableOn).congr
        fun z (hz : 0 < z.re) ↦ hF_rat z hz
    · obtain ⟨C, hC, hb⟩ := hdecay_neg.bound (show (-1 / 2 : ℝ) < σ₁ by linarith)
      exact ⟨C, hC, fun z hz ↦ by
        rw [hF_rat z (hσ₁.trans_le hz)]
        exact hb z hz⟩
  have hbrom := bromwich_buoyPsi_eq hσL hC2 h0 hd0 hbdd hσ
  have hfour := fourier_axis_buoyPsi_eq hσL hC2 h0 hd0 hbdd (σ₀ := -1 / 2) (by norm_num)
    (hdecay_neg.mono_order (Nat.zero_le 3)) fun s hs ↦ (hF_rat s hs).symm
  have hΓ : IsBuoyCurveAt L_b (hodographPhi σ_L witnessBuoyPsi)
      (hodographPsi σ_L witnessBuoyPsi) 1 1 := by
    rw [isBuoyCurveAt_def]; dsimp only [L_b]; ring
  have hrecon := hodograph_buoy_reconstruction hσL zero_le_one (eqOn_refl _ _)
    hC2 h0 hd0 hbdd hσ hΓ
  have hG_C2 : ContDiff ℝ 2 (fun z : ℝ ↦ witnessBuoyPsi (z - L_b)) :=
    hC2.comp (contDiff_id.sub contDiff_const)
  have hstitch := stitched_linearSWE_travelingWave_recovery (L := L_b) (c := 1) (I := Ici 0)
    hσL one_ne_zero hG_C2 Subset.rfl (eqOn_refl _ _)
    (fun t _ ↦ by simp [leftTravelingWave_apply]) hC2 h0 hd0 hbdd hσ
  refine ⟨by simp, by simp,
    hC3, h0, hd0, hd20, hbdd, fun s hs ↦ laplaceTransform_witnessBuoyPsi hs, hdecay_F, hbrom, hfour,
    deriv_hodographPhi_add_deriv_hodographPsi_eq_zero hσL hσL hC3 hd20 1,
    ⟨hΓ, hrecon.2.2.1⟩, ⟨hstitch.1, fun x tEvent hmem ↦ ?_⟩⟩
  have harg : (x - L_b) / 1 + tEvent = x - L_b + tEvent := by ring
  have hmem' : (x - L_b) / 1 + tEvent ∈ Ici (0 : ℝ) := by rw [harg]; dsimp [Ici]; linarith
  simpa only [harg] using hstitch.2 x tEvent hmem'

end Papers.arxiv_2510_14177

end
