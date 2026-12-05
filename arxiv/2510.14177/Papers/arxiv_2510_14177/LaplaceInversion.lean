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

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2510_14177.CarrierGreenspan
public import Papers.arxiv_2510_14177.FourierBesselShoreline
public import Papers.arxiv_2510_14177.PiecewiseBathymetry

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace-Domain Shoreline Transfer Function and Series-Integral Interchange

This module formalizes, under standard Lean axioms, the unilateral Laplace-transform analysis of
the forward shoreline convolution equation from `arXiv:2510.14177`:

1. **Bathymetry specialization and unilateral Laplace calculus**: compatibility between
   `piecewiseSlopingDepth 1 L` and `piecewiseBathymetry L`, the unilateral Laplace transform of
   $\tau \mapsto \sin(\omega \tau)$, Laplace integrability of $\psi_b, \psi_b', \psi_b''$ on
   $(0, \infty)$, and the second-derivative identity
   $\mathcal{L}\{\psi_b''\}(s) = s^2 \mathcal{L}\{\psi_b\}(s)$ on $\{\mathrm{Re}(s) > 0\}$ under
   homogeneous initial data $\psi_b(0) = \psi_b'(0) = 0$ and bounded $\psi_b''$ on $[0, \infty)$.
2. **Modal Duhamel Laplace transform, holomorphic transfer multiplier, and improper interchange**:
   rational and sine-convolution Laplace transforms of each modal coefficient $c_{k+1}$, the
   holomorphic shoreline transfer multiplier
   $T_{\sigma_L}(s) = s^2 \sum_{k=0}^\infty \frac{b_{k+1}}{a_{k+1} + s^2} + 1$ on
   $\{\mathrm{Re}(s) > 0\}$ with Schwarz reflection symmetry, and the improper series-integral
   interchange $\mathcal{L}\{\psi_{\mathrm{sh}}\}(s) = \mathcal{L}\{\psi_b\}(s)\, T_{\sigma_L}(s)$.

All Laplace-domain statements are stated directly on the shared `LaplaceTransform.laplaceTransform`
carrier.

## Main declarations

* `Papers.arxiv_2510_14177.piecewiseSlopingDepth_one`: unit-slope bathymetry bridge.
* `Papers.arxiv_2510_14177.laplaceTransform_sin`,
  `Papers.arxiv_2510_14177.integrableOn_buoyPsi_and_derivs_cexp`,
  `Papers.arxiv_2510_14177.laplaceTransform_iteratedDeriv_two`: unilateral Laplace calculus on
  $(0, \infty)$.
* `Papers.arxiv_2510_14177.laplaceTransform_modalCoeff`,
  `Papers.arxiv_2510_14177.laplaceTransform_modalCoeff_eq_mul_sin`: modal Duhamel Laplace
  identities.
* `Papers.arxiv_2510_14177.shorelineTransfer`,
  `Papers.arxiv_2510_14177.shorelineTransfer_def`,
  `Papers.arxiv_2510_14177.summable_shorelineTransfer_series`,
  `Papers.arxiv_2510_14177.differentiableOn_shorelineTransfer`,
  `Papers.arxiv_2510_14177.shorelineTransfer_conj`: shoreline transfer multiplier and its
  holomorphy and Schwarz reflection symmetry on $\{\mathrm{Re}(s) > 0\}$.
* `Papers.arxiv_2510_14177.laplaceTransform_tsum_modalCoeff`,
  `Papers.arxiv_2510_14177.integrableOn_shorelinePsi_cexp`,
  `Papers.arxiv_2510_14177.laplaceTransform_shorelinePsi`: improper Laplace series-integral
  interchange and forward shoreline transfer equation.

## Source correspondence

* `arXiv:2510.14177`, Section 2 (`\label{eq:laplace_transform}`, `main.tex:295-310`):
  `laplaceTransform_sin`, `laplaceTransform_iteratedDeriv_two`, `laplaceTransform_modalCoeff`,
  `laplaceTransform_modalCoeff_eq_mul_sin`, `shorelineTransfer`, `laplaceTransform_shorelinePsi`.
* `arXiv:2510.14177`, Appendix A (`\label{subsec:remarks}`, `main.tex:752-765`):
  `summable_shorelineTransfer_series`, `laplaceTransform_tsum_modalCoeff`,
  `integrableOn_shorelinePsi_cexp`, `laplaceTransform_shorelinePsi`.
* `arXiv:2510.14177`, Section 3 (`\label{fig:bath_complex}`, `main.tex:545-550`):
  `piecewiseSlopingDepth_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2510_14177

/-! ### 1. Bathymetry Bridge and Unilateral Laplace Calculus on `(0, ∞)` -/

/-- Unit-slope specialization bridging `piecewiseSlopingDepth 1 L` and `piecewiseBathymetry L`. -/
@[simp, grind =]
theorem piecewiseSlopingDepth_one (L x : ℝ) :
    piecewiseSlopingDepth 1 L x = piecewiseBathymetry L x := by
  rw [piecewiseSlopingDepth_def, piecewiseBathymetry_def, one_mul, one_mul]

private lemma ofReal_add_sq_ne_zero_of_re_pos {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    (a : ℂ) + s ^ 2 ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  rw [sq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.zero_im] at him
  have hsim : s.im = 0 := by
    have hmul : (2 * s.re) * s.im = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  rw [sq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, hsim, Complex.zero_re] at hre
  nlinarith [sq_pos_of_pos hs]

private lemma norm_cexp_neg_mul_ofReal (s : ℂ) (τ : ℝ) :
    ‖Complex.exp (-s * (τ : ℂ))‖ = Real.exp (-s.re * τ) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]

private lemma hasDerivAt_cexp_neg_mul (s : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)))
      (-s * Complex.exp (-s * (τ : ℂ))) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -s * (t : ℂ)) (-s) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-s)
  exact hlin.cexp.congr_deriv (mul_comm _ _)

private lemma tendsto_pow_mul_exp_neg_const_mul (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ τ ^ n * Real.exp (-c * τ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hc)
  have hscale := h.const_mul ((c ^ n)⁻¹)
  rw [mul_zero] at hscale
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
  dsimp only [Function.comp_apply, id_eq]
  rw [mul_pow, ← neg_mul]
  field_simp [pow_ne_zero n hc.ne']

private lemma tendsto_cexp_mul_atTop_zero_of_pow_bound {g : ℝ → ℂ} {C : ℝ} {n : ℕ}
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), ‖g τ‖ ≤ C * τ ^ n) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * g τ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun τ : ℝ ↦ max C 0 * (τ ^ n * Real.exp (-s.re * τ))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_const_mul n hs).const_mul (max C 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ (hτ : 0 ≤ τ)
  rw [norm_mul, norm_cexp_neg_mul_ofReal, mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((hbdd τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hτ n)))
    (Real.exp_pos _).le

private lemma integrableOn_Ioi_real_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ n * Real.exp (-c * τ)) (Ioi 0) := by
  have hbigO : (fun τ : ℝ ↦ τ ^ n) =O[atTop] fun τ : ℝ ↦ Real.exp ((c / 2) * τ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hlim := tendsto_pow_mul_exp_neg_const_mul n (half_pos hc)
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 one_pos),
      eventually_ge_atTop (0 : ℝ)] with τ hτ hτ0
    have hτ' : |τ ^ n * Real.exp (-(c / 2) * τ)| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hτ
    rw [abs_of_nonneg (by positivity)] at hτ'
    rw [Real.norm_of_nonneg (pow_nonneg hτ0 n), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    have hmul := mul_le_mul_of_nonneg_right hτ'.le (Real.exp_pos ((c / 2) * τ)).le
    rwa [mul_assoc, ← Real.exp_add,
      show -(c / 2) * τ + c / 2 * τ = 0 by ring, Real.exp_zero, mul_one, one_mul] at hmul
  have hint := integrableOn_exp_neg_mul_of_isBigO_exp (a := c / 2) (b := c) (c := 0)
    ((continuous_pow n).continuousOn.locallyIntegrableOn measurableSet_Ici) hbigO (half_lt_self hc)
  exact (hint.mono_set Ioi_subset_Ici_self).congr_fun
    (fun τ _ ↦ by dsimp only; rw [mul_comm]) measurableSet_Ioi

private lemma integrableOn_Ioi_cexp_mul_of_pow_bound {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {C : ℝ} {n : ℕ}
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |f τ| ≤ C * τ ^ n) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ)) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hf.mono Ioi_subset_Ici_self))
      ).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_Ioi_real_pow_mul_exp_neg n hs).const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((hbdd τ hτ.le).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hτ.le n)))
    (Real.exp_pos _).le

/-- Unilateral Laplace transform of $\tau \mapsto \sin(\omega \tau)$ on $\{\mathrm{Re}(s) > 0\}$:
$\mathcal{L}\{\sin(\omega \cdot)\}(s) = \frac{\omega}{\omega^2 + s^2}$. -/
theorem laplaceTransform_sin {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    laplaceTransform (fun τ ↦ Real.sin (ω * τ)) s = (ω : ℂ) / ((ω : ℂ) ^ 2 + s ^ 2) := by
  set D : ℂ := (ω : ℂ) ^ 2 + s ^ 2
  have hD : D ≠ 0 := by
    simpa [D, Complex.ofReal_pow] using ofReal_add_sq_ne_zero_of_re_pos (sq_nonneg ω) hs
  have hint : IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (Real.sin (ω * τ) : ℂ)) (Ioi 0) :=
    integrableOn_Ioi_cexp_mul_of_pow_bound (by fun_prop) (C := 1) (n := 0)
      (fun τ _ ↦ by simpa using Real.abs_sin_le_one (ω * τ)) hs
  let P : ℝ → ℂ := fun τ ↦
    Complex.exp (-s * (τ : ℂ)) *
      (-((s * (Real.sin (ω * τ) : ℂ) + (ω : ℂ) * (Real.cos (ω * τ) : ℂ)) / D))
  have hP_deriv : ∀ τ : ℝ,
      HasDerivAt P (Complex.exp (-s * (τ : ℂ)) * (Real.sin (ω * τ) : ℂ)) τ := fun τ ↦ by
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (ω * t) : ℂ))
        (((ω * Real.cos (ω * τ) : ℝ) : ℂ)) τ :=
      (((hasDerivAt_id' τ).const_mul ω).sin.congr_deriv (by ring)).ofReal_comp
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (ω * t) : ℂ))
        (((-ω * Real.sin (ω * τ) : ℝ) : ℂ)) τ :=
      (((hasDerivAt_id' τ).const_mul ω).cos.congr_deriv (by ring)).ofReal_comp
    have hnum : HasDerivAt
        (fun t : ℝ ↦ -((s * (Real.sin (ω * t) : ℂ) + (ω : ℂ) * (Real.cos (ω * t) : ℂ)) / D))
        (-((s * (((ω * Real.cos (ω * τ) : ℝ) : ℂ)) +
          (ω : ℂ) * (((-ω * Real.sin (ω * τ) : ℝ) : ℂ))) / D)) τ :=
      (((hsin.const_mul s).add (hcos.const_mul (ω : ℂ))).div_const D).neg
    refine ((hasDerivAt_cexp_neg_mul s τ).mul hnum).congr_deriv ?_
    have hD_def : (ω : ℂ) ^ 2 + s ^ 2 = D := rfl
    push_cast
    field_simp [hD]
    linear_combination Complex.exp (-s * (τ : ℂ)) * (Real.sin (ω * τ) : ℂ) * hD_def
  have hftc : ∀ T : ℝ, 0 ≤ T →
      ∫ τ in (0 : ℝ)..T, Complex.exp (-s * (τ : ℂ)) * (Real.sin (ω * τ) : ℂ) =
        P T - P 0 := fun T _ ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hP_deriv τ)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  have hPT : Tendsto P atTop (𝓝 0) :=
    tendsto_cexp_mul_atTop_zero_of_pow_bound
      (g := fun τ ↦ -((s * (Real.sin (ω * τ) : ℂ) + (ω : ℂ) * (Real.cos (ω * τ) : ℂ)) / D))
      (C := (‖s‖ + |ω|) / ‖D‖) (n := 0) (fun τ _ ↦ by
        rw [pow_zero, mul_one, norm_neg, norm_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg D)
        calc ‖s * (Real.sin (ω * τ) : ℂ) + (ω : ℂ) * (Real.cos (ω * τ) : ℂ)‖
            ≤ ‖s * (Real.sin (ω * τ) : ℂ)‖ + ‖(ω : ℂ) * (Real.cos (ω * τ) : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖s‖ * 1 + |ω| * 1 := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg s))
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg ω))
          _ = ‖s‖ + |ω| := by ring) hs
  have hP0 : -P 0 = (ω : ℂ) / D := by
    dsimp only [P]
    simp [mul_zero, Real.sin_zero, Real.cos_zero]
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 : Tendsto (fun T : ℝ ↦ P T - P 0) atTop (𝓝 ((ω : ℂ) / D)) := by
    simpa [hP0] using hPT.sub_const (P 0)
  rw [laplaceTransform_def]
  exact tendsto_nhds_unique hlim1 (hlim2.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using (hftc T hT).symm))

private lemma abs_deriv_and_val_le_of_iteratedDeriv_two_le {ψ_b : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) :
    0 ≤ M ∧ (∀ τ ∈ Ici (0 : ℝ), |deriv ψ_b τ| ≤ M * τ) ∧
      (∀ τ ∈ Ici (0 : ℝ), |ψ_b τ| ≤ M * τ ^ 2) := by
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
  refine ⟨hM, hderiv_bd, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩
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

private lemma laplaceTransform_iteratedDeriv_two_of_growth {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    {C₀ C₁ : ℝ} {n₀ n₁ : ℕ}
    (hb0 : ∀ τ ∈ Ici (0 : ℝ), |f τ| ≤ C₀ * τ ^ n₀)
    (hb1 : ∀ τ ∈ Ici (0 : ℝ), |deriv f τ| ≤ C₁ * τ ^ n₁)
    {s : ℂ} (hs : 0 < s.re)
    (hint2 : IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ)) (Ioi 0)) :
    laplaceTransform (iteratedDeriv 2 f) s = s ^ 2 * laplaceTransform f s := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hint0 : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ)) (Ioi 0) :=
    integrableOn_Ioi_cexp_mul_of_pow_bound hf.continuous.continuousOn hb0 hs
  let G : ℝ → ℂ := fun τ ↦
    Complex.exp (-s * (τ : ℂ)) * (((deriv f τ : ℝ) : ℂ) + s * (f τ : ℂ))
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G
      (Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ) -
        s ^ 2 * (Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ))) τ := fun τ ↦ by
    have hdf' : HasDerivAt (fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ))
        (((iteratedDeriv 2 f τ : ℝ) : ℂ)) τ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd1 τ).hasDerivAt.ofReal_comp
    have hf' : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (((deriv f τ : ℝ) : ℂ)) τ :=
      (hd0 τ).hasDerivAt.ofReal_comp
    exact ((hasDerivAt_cexp_neg_mul s τ).mul (hdf'.fun_add (hf'.const_mul s))).congr_deriv (by ring)
  have hG0 : G 0 = 0 := by simp [G, hf0, hdf0]
  have hGT : Tendsto G atTop (𝓝 0) := by
    have h1 := tendsto_cexp_mul_atTop_zero_of_pow_bound (g := fun τ ↦ ((deriv f τ : ℝ) : ℂ))
      (fun τ hτ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hb1 τ hτ) hs
    have h2 := (tendsto_cexp_mul_atTop_zero_of_pow_bound (g := fun τ ↦ (f τ : ℂ))
      (fun τ hτ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hb0 τ hτ) hs).const_mul s
    have hadd := h1.add h2
    rw [mul_zero, add_zero] at hadd
    refine hadd.congr fun τ ↦ ?_
    dsimp only [G]
    ring
  have hint_diff : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ) -
        s ^ 2 * (Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ))) (Ioi 0) :=
    hint2.sub (hint0.const_mul (s ^ 2))
  have hlim_int := intervalIntegral_tendsto_integral_Ioi 0 hint_diff tendsto_id
  have hftc_ev : (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T,
      Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ) -
        s ^ 2 * (Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ))) =ᶠ[atTop] G := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    have hcont : Continuous (fun τ : ℝ ↦
        Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ) -
          s ^ 2 * (Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ))) := by
      have h1 : Continuous (fun τ : ℝ ↦ (f τ : ℂ)) :=
        Complex.continuous_ofReal.comp hf.continuous
      have h2 : Continuous (fun τ : ℝ ↦ ((iteratedDeriv 2 f τ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp hc2
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hG_deriv τ)
      (hcont.intervalIntegrable 0 T), hG0, sub_zero]
  have hzero : ∫ τ in Ioi (0 : ℝ),
      (Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 f τ : ℝ) : ℂ) -
        s ^ 2 * (Complex.exp (-s * (τ : ℂ)) * (f τ : ℂ))) = 0 :=
    tendsto_nhds_unique hlim_int (hGT.congr' hftc_ev.symm)
  rw [integral_sub hint2 (hint0.const_mul (s ^ 2)), integral_const_mul, sub_eq_zero] at hzero
  simpa only [laplaceTransform_def] using hzero

/-- Laplace integrability of $\psi_b$, $\psi_b'$, and $\psi_b''$ on $(0, \infty)$ for
$\mathrm{Re}(s) > 0$ under homogeneous initial conditions and bounded $\psi_b''$ on
$[0, \infty)$. -/
theorem integrableOn_buoyPsi_and_derivs_cexp {ψ_b : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (ψ_b τ : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * ((deriv ψ_b τ : ℝ) : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 ψ_b τ : ℝ) : ℂ))
        (Ioi 0) := by
  obtain ⟨_, hb1, hb0⟩ := abs_deriv_and_val_le_of_iteratedDeriv_two_le hψ hψ0 hdψ0 hbdd
  have hc1 : Continuous (deriv ψ_b) := by
    simpa [iteratedDeriv_one] using (hψ.differentiable_iteratedDeriv 1 (by norm_num)).continuous
  exact ⟨integrableOn_Ioi_cexp_mul_of_pow_bound hψ.continuous.continuousOn hb0 hs,
    integrableOn_Ioi_cexp_mul_of_pow_bound hc1.continuousOn (n := 1)
      (fun τ hτ ↦ by simpa only [pow_one] using hb1 τ hτ) hs,
    integrableOn_Ioi_cexp_mul_of_pow_bound (hψ.continuous_iteratedDeriv' 2).continuousOn
      (n := 0) (fun τ hτ ↦ by simpa only [pow_zero, mul_one] using hbdd τ hτ) hs⟩

/-- Second-derivative Laplace identity $\mathcal{L}\{\psi_b''\}(s) = s^2 \mathcal{L}\{\psi_b\}(s)$
for $\mathrm{Re}(s) > 0$ when $\psi_b \in C^2(\mathbb{R})$, $\psi_b(0) = \psi_b'(0) = 0$, and
$\psi_b''$ is bounded on $[0, \infty)$. -/
theorem laplaceTransform_iteratedDeriv_two {ψ_b : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (iteratedDeriv 2 ψ_b) s = s ^ 2 * laplaceTransform ψ_b s := by
  obtain ⟨_, hb1, hb0⟩ := abs_deriv_and_val_le_of_iteratedDeriv_two_le hψ hψ0 hdψ0 hbdd
  exact laplaceTransform_iteratedDeriv_two_of_growth hψ hψ0 hdψ0 hb0 (n₁ := 1)
    (fun τ hτ ↦ by simpa only [pow_one] using hb1 τ hτ) hs
    (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hs).2.2

/-! ### 2. Modal Duhamel Convolution and Shoreline Laplace Transform -/

private lemma abs_modalCoeff_and_deriv_le_on_Ici {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) (k : ℕ) :
    0 ≤ M ∧
      (∀ τ ∈ Ici (0 : ℝ), |modalCoeff σ_L ψ_b k τ| ≤
        |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * τ)) ∧
      (∀ τ ∈ Ici (0 : ℝ), |deriv (modalCoeff σ_L ψ_b k) τ| ≤ |shorelineWeight k| * (M * τ)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0 self_mem_Ici)
  refine ⟨hM, fun τ (hτ : 0 ≤ τ) ↦ ?_, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩
  · rw [modalCoeff_def, abs_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := M)
      (f := fun ξ ↦ Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ)
      fun ξ hξ ↦ by
        rw [uIoc_of_le hτ] at hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) (hbdd ξ hξ.1.le)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  · rw [deriv_modalCoeff hσ hψ, abs_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := M)
      (f := fun ξ ↦ Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ)
      fun ξ hξ ↦ by
        rw [uIoc_of_le hτ] at hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hbdd ξ hξ.1.le)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)

private lemma laplaceTransform_modalCoeff_ode_eq {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ((shorelineFreq σ_L k : ℂ) + s ^ 2) * laplaceTransform (modalCoeff σ_L ψ_b k) s =
      (shorelineWeight k : ℂ) * laplaceTransform (iteratedDeriv 2 ψ_b) s := by
  obtain ⟨_, hmc0, hmc1⟩ := abs_modalCoeff_and_deriv_le_on_Ici hσ hψ hbdd k
  have hc_cd : ContDiff ℝ 2 (modalCoeff σ_L ψ_b k) := contDiff_modalCoeff hσ hψ k
  have hmc0' : ∀ τ ∈ Ici (0 : ℝ),
      |modalCoeff σ_L ψ_b k τ| ≤
        (|shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * M) * τ ^ 1 := fun τ hτ ↦ by
    simpa only [pow_one, mul_assoc] using hmc0 τ hτ
  have hmc1' : ∀ τ ∈ Ici (0 : ℝ),
      |deriv (modalCoeff σ_L ψ_b k) τ| ≤ (|shorelineWeight k| * M) * τ ^ 1 := fun τ hτ ↦ by
    simpa only [pow_one, mul_assoc] using hmc1 τ hτ
  have hint_c : IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (modalCoeff σ_L ψ_b k τ : ℂ)) (Ioi 0) :=
    integrableOn_Ioi_cexp_mul_of_pow_bound hc_cd.continuous.continuousOn hmc0' hs
  have hint_ψ2 := (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hs).2.2
  have hode_eq : ∀ τ : ℝ,
      Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ : ℝ) : ℂ) =
        (shorelineWeight k : ℂ) *
            (Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 ψ_b τ : ℝ) : ℂ)) -
          (shorelineFreq σ_L k : ℂ) *
            (Complex.exp (-s * (τ : ℂ)) * (modalCoeff σ_L ψ_b k τ : ℂ)) := fun τ ↦ by
    have h := congrArg Complex.ofReal (modalCoeff_solves_ode_shorelineWeight hσ hψ k τ)
    push_cast at h
    linear_combination Complex.exp (-s * (τ : ℂ)) * h
  have hint_c2 : IntegrableOn
      (fun τ : ℝ ↦
        Complex.exp (-s * (τ : ℂ)) * ((iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ : ℝ) : ℂ))
      (Ioi 0) :=
    ((hint_ψ2.const_mul (shorelineWeight k : ℂ)).sub
      (hint_c.const_mul (shorelineFreq σ_L k : ℂ))).congr
      (ae_of_all _ fun τ ↦ (hode_eq τ).symm)
  have hlap_c2 : laplaceTransform (iteratedDeriv 2 (modalCoeff σ_L ψ_b k)) s =
      s ^ 2 * laplaceTransform (modalCoeff σ_L ψ_b k) s :=
    laplaceTransform_iteratedDeriv_two_of_growth hc_cd (modalCoeff_zero σ_L ψ_b k)
      (deriv_modalCoeff_zero hσ hψ k) hmc0' hmc1' hs hint_c2
  have hint_eq : laplaceTransform (iteratedDeriv 2 (modalCoeff σ_L ψ_b k)) s =
      (shorelineWeight k : ℂ) * laplaceTransform (iteratedDeriv 2 ψ_b) s -
        (shorelineFreq σ_L k : ℂ) * laplaceTransform (modalCoeff σ_L ψ_b k) s := by
    rw [laplaceTransform_def, laplaceTransform_def, laplaceTransform_def]
    simp_rw [hode_eq]
    rw [integral_sub (hint_ψ2.const_mul _) (hint_c.const_mul _),
      integral_const_mul, integral_const_mul]
  linear_combination hint_eq - hlap_c2

/-- Rational Laplace transform of the $k$-th modal amplitude $c_{k+1}(\tau)$ for
$\sigma_L > 0$ and $\mathrm{Re}(s) > 0$:
$\mathcal{L}\{c_{k+1}\}(s) = \frac{b_{k+1}}{a_{k+1} + s^2}\, s^2 \mathcal{L}\{\psi_b\}(s)$. -/
theorem laplaceTransform_modalCoeff {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (modalCoeff σ_L ψ_b k) s =
      ((shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2)) *
        (s ^ 2 * laplaceTransform ψ_b s) := by
  have hden : (shorelineFreq σ_L k : ℂ) + s ^ 2 ≠ 0 :=
    ofReal_add_sq_ne_zero_of_re_pos (shorelineFreq_pos hσ k).le hs
  have hode := laplaceTransform_modalCoeff_ode_eq hσ hψ hψ0 hdψ0 hbdd k hs
  rw [laplaceTransform_iteratedDeriv_two hψ hψ0 hdψ0 hbdd hs] at hode
  field_simp [hden]
  linear_combination hode

/-- Convolution-product form of the modal Laplace transform:
$\mathcal{L}\{c_{k+1}\}(s) = \frac{b_{k+1}}{\sqrt{a_{k+1}}}\,
\mathcal{L}\{\sin(\sqrt{a_{k+1}}\,\cdot)\}(s)\, \mathcal{L}\{\psi_b''\}(s)$. -/
theorem laplaceTransform_modalCoeff_eq_mul_sin {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (modalCoeff σ_L ψ_b k) s =
      ((shorelineWeight k / Real.sqrt (shorelineFreq σ_L k) : ℝ) : ℂ) *
        laplaceTransform (fun τ ↦ Real.sin (Real.sqrt (shorelineFreq σ_L k) * τ)) s *
        laplaceTransform (iteratedDeriv 2 ψ_b) s := by
  have hfreq := shorelineFreq_pos hσ k
  have hμ : (Real.sqrt (shorelineFreq σ_L k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfreq).ne'
  have hsq : (Real.sqrt (shorelineFreq σ_L k) : ℂ) ^ 2 = (shorelineFreq σ_L k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hfreq.le]
  have hden : (shorelineFreq σ_L k : ℂ) + s ^ 2 ≠ 0 :=
    ofReal_add_sq_ne_zero_of_re_pos hfreq.le hs
  have hode := laplaceTransform_modalCoeff_ode_eq hσ hψ hψ0 hdψ0 hbdd k hs
  rw [laplaceTransform_sin hs (Real.sqrt (shorelineFreq σ_L k)), hsq, Complex.ofReal_div]
  field_simp [hμ, hden]
  linear_combination hode

/-- Shoreline Laplace transfer multiplier
$T_{\sigma_L}(s) = s^2 \sum_{k=0}^\infty \frac{b_{k+1}}{a_{k+1} + s^2} + 1$. -/
def shorelineTransfer (σ_L : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * (∑' k : ℕ, (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2)) + 1

/-- Unfolding formula for `shorelineTransfer`. -/
theorem shorelineTransfer_def (σ_L : ℝ) (s : ℂ) :
    shorelineTransfer σ_L s =
      s ^ 2 * (∑' k : ℕ, (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2)) + 1 := by
  rfl

private lemma le_norm_ofReal_add_sq {a c R : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R)
    {s : ℂ} (hre : c ≤ s.re) (hnorm : ‖s‖ ≤ R) :
    min (1 / 2) (c / R) * a ≤ ‖(a : ℂ) + s ^ 2‖ := by
  have hx_pos : 0 < s.re := hc.trans_le hre
  have hy_le : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hnorm
  by_cases hy : s.im ^ 2 ≤ a / 2
  · have hre_ge : a / 2 ≤ ((a : ℂ) + s ^ 2).re := by
      rw [sq, Complex.add_re, Complex.ofReal_re, Complex.mul_re]
      nlinarith [sq_nonneg s.re]
    calc min (1 / 2) (c / R) * a
        ≤ (1 / 2) * a := mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le
      _ = a / 2 := by ring
      _ ≤ |((a : ℂ) + s ^ 2).re| := hre_ge.trans (le_abs_self _)
      _ ≤ ‖(a : ℂ) + s ^ 2‖ := Complex.abs_re_le_norm _
  · push Not at hy
    have hRy : a / 2 ≤ R * |s.im| := by
      have hsq : |s.im| * |s.im| = s.im ^ 2 := by rw [← sq, sq_abs]
      nlinarith [abs_nonneg s.im]
    have him_ge : (c / R) * a ≤ |((a : ℂ) + s ^ 2).im| := by
      rw [sq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        show s.re * s.im + s.im * s.re = 2 * s.re * s.im by ring,
        abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hx_pos]
      have hdiv : a / (2 * R) ≤ |s.im| := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc (c / R) * a = 2 * c * (a / (2 * R)) := by field_simp [hR.ne']
        _ ≤ 2 * s.re * |s.im| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hre zero_le_two) hdiv
              (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans
      (him_ge.trans (Complex.abs_im_le_norm _))

/-- Summability of the partial-fraction series in `shorelineTransfer` for $\sigma_L > 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem summable_shorelineTransfer_series {σ_L : ℝ} (hσ : 0 < σ_L) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦ (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2)) := by
  have hs_norm : 0 < ‖s‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hs
  set δ : ℝ := min (1 / 2) (s.re / ‖s‖)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hs hs_norm)
  refine ((summable_abs_shorelineWeight_div_freq hσ).mul_left δ⁻¹).of_norm_bounded fun k ↦ ?_
  have ha := shorelineFreq_pos hσ k
  have hden : δ * shorelineFreq σ_L k ≤ ‖(shorelineFreq σ_L k : ℂ) + s ^ 2‖ :=
    le_norm_ofReal_add_sq ha hs hs_norm le_rfl le_rfl
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div, div_div,
    mul_comm (shorelineFreq σ_L k) δ]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hδ ha) hden

/-- Complex differentiability (holomorphy) of `shorelineTransfer σ_L` on the open right half-plane
$\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$ for $\sigma_L > 0$. -/
theorem differentiableOn_shorelineTransfer {σ_L : ℝ} (hσ : 0 < σ_L) :
    DifferentiableOn ℂ (shorelineTransfer σ_L) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) ↦
        ∑ k ∈ Finset.range N, (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2))
      (fun s : ℂ ↦ ∑' k : ℕ, (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + s ^ 2))
      atTop {s : ℂ | 0 < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact tendstoUniformlyOn_empty
    obtain ⟨s₁, hs₁K, hs₁_min⟩ := hK_comp.exists_isMinOn hK_ne Complex.continuous_re.continuousOn
    obtain ⟨s₂, hs₂K, hs₂_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    set c : ℝ := s₁.re
    set R : ℝ := ‖s₂‖ + 1
    have hc : 0 < c := hK_sub hs₁K
    have hR : 0 < R := by positivity
    set δ : ℝ := min (1 / 2) (c / R)
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hc hR)
    exact tendstoUniformlyOn_tsum_nat
      ((summable_abs_shorelineWeight_div_freq hσ).mul_left δ⁻¹) fun k s hsK ↦ by
        have ha := shorelineFreq_pos hσ k
        have hden : δ * shorelineFreq σ_L k ≤ ‖(shorelineFreq σ_L k : ℂ) + s ^ 2‖ :=
          le_norm_ofReal_add_sq ha hc hR (hs₁_min hsK)
            ((hs₂_max hsK).trans (by dsimp only [R]; linarith))
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div, div_div,
          mul_comm (shorelineFreq σ_L k) δ]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hδ ha) hden
  have hser := hloc.differentiableOn
    (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun k _ ↦
      (differentiableOn_const _).div
        ((differentiableOn_const _).add (differentiableOn_id.pow 2))
        fun s hs ↦ ofReal_add_sq_ne_zero_of_re_pos (shorelineFreq_pos hσ k).le hs) hopen
  rw [funext (shorelineTransfer_def σ_L)]
  exact ((differentiableOn_id.pow 2).mul hser).add (differentiableOn_const 1)

/-- Schwarz reflection symmetry of `shorelineTransfer`:
$T_{\sigma_L}(\overline{s}) = \overline{T_{\sigma_L}(s)}$. -/
theorem shorelineTransfer_conj (σ_L : ℝ) (s : ℂ) :
    shorelineTransfer σ_L (starRingEnd ℂ s) = starRingEnd ℂ (shorelineTransfer σ_L s) := by
  rw [shorelineTransfer_def, shorelineTransfer_def, map_add, map_one, map_mul, map_pow]
  congr 2
  rw [Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_div₀, Complex.conj_ofReal, map_add, Complex.conj_ofReal, map_pow]

/-- Improper Laplace series-integral interchange on $(0, \infty)$ for the modal series
$\sum_{k=0}^\infty c_{k+1}(\tau)$ when $\sigma_L > 0$, $\mathrm{Re}(s) > 0$, and $\psi_b''$ is
bounded on $[0, \infty)$. -/
theorem laplaceTransform_tsum_modalCoeff {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
        (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ))
        (Ioi 0) ∧
      laplaceTransform (fun τ ↦ ∑' k : ℕ, modalCoeff σ_L ψ_b k τ) s =
        ∑' k : ℕ, laplaceTransform (modalCoeff σ_L ψ_b k) s := by
  have hsum_w := summable_abs_shorelineWeight_div_sqrt_freq hσ
  let bound : ℕ → ℝ → ℝ := fun k τ ↦
    |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * (τ * Real.exp (-s.re * τ)))
  have hm_le : ∀ (k : ℕ) {τ : ℝ}, 0 ≤ τ →
      |modalCoeff σ_L ψ_b k τ| ≤
        |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * τ) :=
    fun k {τ} hτ ↦ (abs_modalCoeff_and_deriv_le_on_Ici hσ hψ hbdd k).2.1 τ hτ
  have hint_tsum_bound : Integrable (fun τ : ℝ ↦ ∑' k : ℕ, bound k τ)
      (volume.restrict (Ioi 0)) := by
    have heq : (fun τ : ℝ ↦ ∑' k : ℕ, bound k τ) = fun τ : ℝ ↦
        ((∑' k : ℕ, |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|) * M) *
          (τ ^ 1 * Real.exp (-s.re * τ)) :=
      funext fun τ ↦ by dsimp only [bound]; rw [tsum_mul_right, pow_one]; ring
    rw [heq]
    exact (integrableOn_Ioi_real_pow_mul_exp_neg 1 hs).const_mul _
  have hpoint_sum : ∀ {τ : ℝ}, 0 ≤ τ → Summable (fun k : ℕ ↦ modalCoeff σ_L ψ_b k τ) :=
    fun {τ} hτ ↦ (hsum_w.mul_right (M * τ)).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs]; exact hm_le k hτ
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun (k : ℕ) (τ : ℝ) ↦ Complex.exp (-s * (τ : ℂ)) * (modalCoeff σ_L ψ_b k τ : ℂ))
    (f := fun (τ : ℝ) ↦
      Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ))
    bound
    (fun k ↦ ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ))).mul
      (Complex.continuous_ofReal.comp
        (contDiff_modalCoeff hσ hψ k).continuous)).aestronglyMeasurable)
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [bound]
      calc Real.exp (-s.re * τ) * |modalCoeff σ_L ψ_b k τ|
          ≤ Real.exp (-s.re * τ) *
              (|shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * τ)) :=
            mul_le_mul_of_nonneg_left (hm_le k hτ.le) (Real.exp_pos _).le
        _ = |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| *
              (M * (τ * Real.exp (-s.re * τ))) := by ring)
    (Eventually.of_forall fun τ ↦ hsum_w.mul_right _)
    hint_tsum_bound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      exact (Complex.ofRealCLM.hasSum (hpoint_sum hτ.le).hasSum).mul_left _)
  have hint_f : IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ))
      (Ioi 0) := by
    have hcs : Continuous (shorelinePsi σ_L ψ_b) := continuous_shorelinePsi hσ hψ
    have heq : (fun τ : ℝ ↦ ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ)) =
        fun τ : ℝ ↦ ((shorelinePsi σ_L ψ_b τ - ψ_b τ : ℝ) : ℂ) :=
      funext fun τ ↦ congrArg Complex.ofReal (by rw [shorelinePsi_eq_tsum_modalCoeff]; ring)
    have hcont : Continuous
        (fun τ : ℝ ↦
          Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ)) := by
      have hc1 : Continuous (fun τ : ℝ ↦ ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ)) :=
        heq ▸ Complex.continuous_ofReal.comp (hcs.sub hψ.continuous)
      exact (by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ))).mul hc1
    refine hint_tsum_bound.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
    have hle : ‖∑' k : ℕ, modalCoeff σ_L ψ_b k τ‖ ≤
        (∑' k : ℕ, |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|) * (M * τ) := by
      rw [← tsum_mul_right]
      exact (norm_tsum_le_tsum_norm (hpoint_sum hτ.le).norm).trans
        ((hpoint_sum hτ.le).norm.tsum_le_tsum
          (fun k ↦ by simpa [Real.norm_eq_abs] using hm_le k hτ.le) (hsum_w.mul_right (M * τ)))
    calc Real.exp (-s.re * τ) * ‖∑' k : ℕ, modalCoeff σ_L ψ_b k τ‖
        ≤ Real.exp (-s.re * τ) *
            ((∑' k : ℕ, |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|) * (M * τ)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = ∑' k : ℕ, bound k τ := by dsimp only [bound]; rw [tsum_mul_right]; ring
  exact ⟨hint_f, by simpa only [laplaceTransform_def] using hdom.tsum_eq.symm⟩

/-- Laplace integrability of `shorelinePsi σ_L ψ_b` on $(0, \infty)$ for $\sigma_L > 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem integrableOn_shorelinePsi_cexp {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (shorelinePsi σ_L ψ_b τ : ℂ))
      (Ioi 0) := by
  have h1 := (laplaceTransform_tsum_modalCoeff hσ hψ hbdd hs).1
  have h2 := (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hs).1
  refine (h1.add h2).congr (ae_of_all _ fun τ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [shorelinePsi_eq_tsum_modalCoeff, Complex.ofReal_add, mul_add]

/-- Forward shoreline Laplace-transform identity on $\{\mathrm{Re}(s) > 0\}$:
$\mathcal{L}\{\psi_{\mathrm{sh}}\}(s) = \mathcal{L}\{\psi_b\}(s)\, T_{\sigma_L}(s)$. -/
theorem laplaceTransform_shorelinePsi {σ_L M : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (shorelinePsi σ_L ψ_b) s =
      laplaceTransform ψ_b s * shorelineTransfer σ_L s := by
  obtain ⟨hint_sum, hlap_sum⟩ := laplaceTransform_tsum_modalCoeff hσ hψ hbdd hs
  have hint_ψ := (integrableOn_buoyPsi_and_derivs_cexp hψ hψ0 hdψ0 hbdd hs).1
  have hsplit : laplaceTransform (shorelinePsi σ_L ψ_b) s =
      laplaceTransform (fun τ ↦ ∑' k : ℕ, modalCoeff σ_L ψ_b k τ) s +
        laplaceTransform ψ_b s := by
    rw [laplaceTransform_def, laplaceTransform_def, laplaceTransform_def,
      ← integral_add hint_sum hint_ψ]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [shorelinePsi_eq_tsum_modalCoeff, Complex.ofReal_add, mul_add]
  rw [hsplit, hlap_sum, shorelineTransfer_def]
  simp_rw [laplaceTransform_modalCoeff hσ hψ hψ0 hdψ0 hbdd _ hs, tsum_mul_right]
  ring

end Papers.arxiv_2510_14177

end
