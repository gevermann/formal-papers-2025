module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PoissonLittlewoodPaley
public import Papers.arxiv_2501_18428.PeriodicModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Section 2.2 Periodic Entropy Dissipation, Section 6 Witnesses, and Refutation of `(H2)'`

This module formalizes:

1. **Section 2.2 periodic Parseval identity and smooth periodic entropy dissipation**:
   `periodicConv_cesaroRealKernel_eq_sum`, `periodicConv_cesaroRealKernel_inner_eq`,
   `periodicConv_cesaroRealKernel_inner_nonpos`, `hasDerivAt_smooth_periodic_entropy`, and
   `smooth_periodic_entropy_dissipation_nonpos` under standard Lean axioms.
2. **Section 6 physical initial data**: `section6InitialData`
   (`v₀(x) = (2 / π) arctan x + 1`), `section6InitialDeriv`, and
   `isInitialDataH1_section6InitialData`.
3. **Section 6 Peierls–Nabarro kernel and refutation of `(H2)'`**: `peierlsNabarroKernel`
   (`K(x) = c (x² - ζ²) / (x² + ζ²)²` for `ζ ≠ 0`), integrability, zero mean, exact Fourier
   transform `fourier_peierlsNabarroKernel` via `Fourier.fourier_poissonKernel`, `(H2)`
   verification `isKernelH2_peierlsNabarroKernel`, and refutation of `(H2)'`
   (`not_isKernelH2Prime_peierlsNabarroKernel`).
4. **Joint `(H1) ∧ (H2) ∧ (H2)'` witness**: `gaussianSecondDerivKernel`
   (`d²/dx² exp(-π x²)`), `fourier_gaussianSecondDerivKernel`,
   `isKernelH2_gaussianSecondDerivKernel`, `isKernelH2Prime_gaussianSecondDerivKernel`, and
   `exists_joint_h1_h2_h2Prime_witness`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 2.2 (`main.tex` lines 295–304): `periodicConv_cesaroRealKernel_eq_sum`,
  `periodicConv_cesaroRealKernel_inner_eq`, `periodicConv_cesaroRealKernel_inner_nonpos`,
  `hasDerivAt_smooth_periodic_entropy`, `smooth_periodic_entropy_dissipation_nonpos`.
* Section 6 (`main.tex` lines 1301–1311): `section6InitialData`, `section6InitialDeriv`,
  `isInitialDataH1_section6InitialData`, `peierlsNabarroKernel`,
  `integrable_peierlsNabarroKernel`, `integral_peierlsNabarroKernel`,
  `fourier_peierlsNabarroKernel`, `isKernelH2_peierlsNabarroKernel`,
  `not_isKernelH2Prime_peierlsNabarroKernel`.
* Joint `(H1) ∧ (H2) ∧ (H2)'` witness: `gaussianSecondDerivKernel`,
  `isKernelH2_gaussianSecondDerivKernel`, `isKernelH2Prime_gaussianSecondDerivKernel`,
  `exists_joint_h1_h2_h2Prime_witness`.

## Formalization notes

* `main.tex` line 1310 claims the Peierls–Nabarro kernel satisfies `(H2)'`; refuted by
  `not_isKernelH2Prime_peierlsNabarroKernel` since `|x K(x)| ~ |c| / |x| ∉ L¹(ℝ)`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal FourierTransform Interval NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### 1. Section 2.2 Periodic Parseval Identity and Smooth Entropy Dissipation -/

private lemma fourier_coe_sub_eq {P : ℝ} (m : ℤ) (x y : ℝ) :
    fourier m ((x - y : ℝ) : AddCircle (2 * P)) =
      fourier m (x : AddCircle (2 * P)) * fourier (-m) (y : AddCircle (2 * P)) := by
  rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma intervalIntegral_fourier_mul_ofReal {P : ℝ} [h2P : Fact (0 < 2 * P)]
    {w : ℝ → ℝ} (m : ℤ) :
    ∫ y in (-P)..P, fourier (-m) (y : AddCircle (2 * P)) * (w y : ℂ) =
      ((2 * P : ℝ) : ℂ) *
        fourierCoeff (AddCircle.liftIoc (2 * P) (-P) (fun y ↦ (w y : ℂ))) m := by
  have hP : 0 < P := by linarith [h2P.out]
  have h2Pc : ((2 * P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hc := fourierCoeff_liftIoc_eq (T := 2 * P) (a := -P) (fun y ↦ (w y : ℂ)) m
  rw [fourierCoeffOn_eq_integral, show (-P + 2 * P - (-P) : ℝ) = 2 * P by ring,
    show (-P + 2 * P : ℝ) = P by ring, one_div, Complex.real_smul, Complex.ofReal_inv] at hc
  simp only [smul_eq_mul] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ h2Pc, one_mul]

private lemma cesaroKernel_eq_sum_fourierCoeff {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} [h2P : Fact (0 < 2 * P)] (M : ℕ) (z : AddCircle (2 * P)) :
    cesaroKernel K P M z =
      ∑ m ∈ Finset.Ioo (-(M : ℤ)) M, fourierCoeff (cesaroKernel K P M) m * fourier m z := by
  rw [cesaroKernel_apply_of_pos K M z, AddCircle.circleCesaroMean_eq_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [fourierCoeff_cesaroKernel hK.integrable M m, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  simp only [smul_eq_mul]; ring

/-- Finite-mode Fourier expansion of the periodic Cesàro convolution
`(σ_M^P ∗ w)(x) = 2 P ∑_{|m| < M} c_m(σ_M^P) c_m(w) e^{i π m x / P}`. -/
theorem periodicConv_cesaroRealKernel_eq_sum {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} [h2P : Fact (0 < 2 * P)] (M : ℕ) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-P) P) (x : ℝ) :
    ((periodicConv P (cesaroRealKernel K P M) w x : ℝ) : ℂ) =
      ((2 * P : ℝ) : ℂ) * ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        fourierCoeff (cesaroKernel K P M) m *
          fourierCoeff (AddCircle.liftIoc (2 * P) (-P) (fun y ↦ (w y : ℂ))) m *
          fourier m (x : AddCircle (2 * P)) := by
  have hP : 0 < P := by linarith [h2P.out]
  rw [periodicConv_def, ← intervalIntegral.integral_ofReal]
  have hint_c : IntervalIntegrable (fun y ↦ (w y : ℂ)) volume (-P) P := ⟨hw.1.ofReal, hw.2.ofReal⟩
  have hexp : (fun y : ℝ ↦ ((cesaroRealKernel K P M (x - y) * w y : ℝ) : ℂ)) =
      fun y : ℝ ↦ ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        (fourierCoeff (cesaroKernel K P M) m * fourier m (x : AddCircle (2 * P))) *
          (fourier (-m) (y : AddCircle (2 * P)) * (w y : ℂ)) := by
    ext y
    rw [Complex.ofReal_mul, ofReal_cesaroRealKernel hK hP M (x - y),
      cesaroKernel_eq_sum_fourierCoeff hK M _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [fourier_coe_sub_eq m x y]; ring
  have hterm_int : ∀ m ∈ Finset.Ioo (-(M : ℤ)) M,
      IntervalIntegrable (fun y : ℝ ↦
        (fourierCoeff (cesaroKernel K P M) m * fourier m (x : AddCircle (2 * P))) *
          (fourier (-m) (y : AddCircle (2 * P)) * (w y : ℂ))) volume (-P) P := fun m _ ↦
    (hint_c.continuousOn_mul ((map_continuous (fourier (-m))).comp
      (AddCircle.continuous_mk' _)).continuousOn).const_mul _
  rw [hexp, intervalIntegral.integral_finsetSum hterm_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_fourier_mul_ofReal m]; ring

/-- Exact periodic Parseval identity (`main.tex` line 303):
`∫_{-P}^P w(x) (σ_M^P ∗ w)(x) dx = (2 P)² ∑_{|m| < M} Re(c_m(σ_M^P)) |c_m(w)|²`. -/
theorem periodicConv_cesaroRealKernel_inner_eq {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} [h2P : Fact (0 < 2 * P)] (M : ℕ) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-P) P) :
    ∫ x in (-P)..P, w x * periodicConv P (cesaroRealKernel K P M) w x =
      (2 * P) ^ 2 * ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        (fourierCoeff (cesaroKernel K P M) m).re *
          ‖fourierCoeff (AddCircle.liftIoc (2 * P) (-P) (fun y ↦ (w y : ℂ))) m‖ ^ 2 := by
  have hP : 0 < P := by linarith [h2P.out]
  set wC : AddCircle (2 * P) → ℂ := AddCircle.liftIoc (2 * P) (-P) (fun y ↦ (w y : ℂ))
  have hint_c : IntervalIntegrable (fun x ↦ (w x : ℂ)) volume (-P) P := ⟨hw.1.ofReal, hw.2.ofReal⟩
  have hc_eq : ((∫ x in (-P)..P, w x * periodicConv P (cesaroRealKernel K P M) w x : ℝ) : ℂ) =
      (((2 * P) ^ 2 : ℝ) : ℂ) * ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        fourierCoeff (cesaroKernel K P M) m * ((‖fourierCoeff wC m‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hfun : (fun x : ℝ ↦ ((w x * periodicConv P (cesaroRealKernel K P M) w x : ℝ) : ℂ)) =
        fun x : ℝ ↦ ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
          (((2 * P : ℝ) : ℂ) * fourierCoeff (cesaroKernel K P M) m * fourierCoeff wC m) *
            (fourier m (x : AddCircle (2 * P)) * (w x : ℂ)) := by
      ext x
      rw [Complex.ofReal_mul, periodicConv_cesaroRealKernel_eq_sum hK M hw x, ← mul_assoc,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hterm_int : ∀ m ∈ Finset.Ioo (-(M : ℤ)) M,
        IntervalIntegrable (fun x : ℝ ↦
          (((2 * P : ℝ) : ℂ) * fourierCoeff (cesaroKernel K P M) m * fourierCoeff wC m) *
            (fourier m (x : AddCircle (2 * P)) * (w x : ℂ))) volume (-P) P := fun m _ ↦
      (hint_c.continuousOn_mul ((map_continuous (fourier m)).comp
        (AddCircle.continuous_mk' _)).continuousOn).const_mul _
    rw [hfun, intervalIntegral.integral_finsetSum hterm_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hconj_int : ∫ x in (-P)..P, fourier m (x : AddCircle (2 * P)) * (w x : ℂ) =
        conj (∫ x in (-P)..P, fourier (-m) (x : AddCircle (2 * P)) * (w x : ℂ)) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith), ← integral_conj]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        rw [map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg]
    rw [hconj_int, intervalIntegral_fourier_mul_ofReal m, map_mul, Complex.conj_ofReal]
    calc (((2 * P : ℝ) : ℂ) * fourierCoeff (cesaroKernel K P M) m * fourierCoeff wC m) *
            (((2 * P : ℝ) : ℂ) * conj (fourierCoeff wC m))
        = ((2 * P : ℝ) : ℂ) ^ 2 *
            (fourierCoeff (cesaroKernel K P M) m *
              (fourierCoeff wC m * conj (fourierCoeff wC m))) := by ring
      _ = (((2 * P) ^ 2 : ℝ) : ℂ) *
            (fourierCoeff (cesaroKernel K P M) m * ((‖fourierCoeff wC m‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hre := congrArg Complex.re hc_eq
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    Complex.re_sum] using hre

/-- Periodic inner-product nonpositivity `∫_{-P}^P w (σ_M^P ∗ w) ≤ 0` under `(H2)`. -/
theorem periodicConv_cesaroRealKernel_inner_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P : ℝ} (hP : 0 < P) (M : ℕ) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-P) P) :
    ∫ x in (-P)..P, w x * periodicConv P (cesaroRealKernel K P M) w x ≤ 0 := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  rw [periodicConv_cesaroRealKernel_inner_eq hK M hw]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Finset.sum_nonpos fun m _ ↦
    mul_nonpos_of_nonpos_of_nonneg (fourierCoeff_cesaroKernel_re_nonpos hK M m) (sq_nonneg _))

private lemma deriv_fst_eq_fderiv {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x t : ℝ) :
    deriv (fun y ↦ u (y, t)) x = fderiv ℝ u (x, t) (1, 0) :=
  ((hu (x, t)).hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))).deriv

private lemma deriv_snd_eq_fderiv {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x t : ℝ) :
    deriv (fun s ↦ u (x, s)) t = fderiv ℝ u (x, t) (0, 1) :=
  ((hu (x, t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))).deriv

private lemma contDiff_ux_and_ut {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u (y, p.2)) p.1) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u (p.1, s)) p.2) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have heq1 : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u (y, p.2)) p.1) =
      ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ) ∘ fderiv ℝ u :=
    funext fun p ↦ deriv_fst_eq_fderiv hu1 p.1 p.2
  have heq2 : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u (p.1, s)) p.2) =
      ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ) ∘ fderiv ℝ u :=
    funext fun p ↦ deriv_snd_eq_fderiv hu1 p.1 p.2
  rw [heq1, heq2]
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hf1,
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp hf1⟩

private lemma hasDerivAt_snd_fderiv {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (v w : ℝ × ℝ) (x t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ u (x, s) w) (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) w) t ∧
      HasDerivAt (fun y ↦ fderiv ℝ u (y, t) v) (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) v) x := by
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, t)
      (hdf (x, t)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
  · exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, t)
      (hdf (x, t)).hasFDerivAt).comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))

private lemma deriv_fst_periodic {u : ℝ × ℝ → ℝ} {P : ℝ}
    (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t)) (x t : ℝ) :
    deriv (fun y ↦ u (y, t)) (x + 2 * P) = deriv (fun y ↦ u (y, t)) x := by
  have heq : (fun z ↦ u (z + 2 * P, t)) = fun z ↦ u (z, t) := funext fun z ↦ hu_per z t
  rw [← deriv_comp_add_const (fun y ↦ u (y, t)) (2 * P) x]; simp only [heq]

private lemma periodicConv_cesaroRealKernel_per {K : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (M : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    periodicConv P (cesaroRealKernel K P M) f (x + 2 * P) =
      periodicConv P (cesaroRealKernel K P M) f x := by
  rw [periodicConv_def, periodicConv_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show x + 2 * P - y = (x - y) + 2 * P by ring, cesaroRealKernel_per K hP M]

private lemma periodicConv_cesaroRealKernel_swap {K : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (M : ℕ) {f : ℝ → ℝ} (hf_per : ∀ z, f (z + 2 * P) = f z) (x : ℝ) :
    periodicConv P (cesaroRealKernel K P M) f x =
      ∫ z in (-P)..P, cesaroRealKernel K P M z * f (x - z) := by
  rw [periodicConv_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun z ↦ cesaroRealKernel K P M z * f (x - z)) x (a := -P) (b := P)
  simp only [sub_sub_cancel] at hsub; rw [hsub]
  have hper : Function.Periodic (fun z ↦ cesaroRealKernel K P M z * f (x - z)) (2 * P) := by
    intro z; dsimp only; rw [cesaroRealKernel_per K hP M z]
    have hshift := hf_per (x - z - 2 * P)
    rw [show x - z - 2 * P + 2 * P = x - z by ring] at hshift
    rw [show x - (z + 2 * P) = x - z - 2 * P by ring, hshift]
  have heq := hper.intervalIntegral_add_eq (x - P) (-P)
  rw [show x - P + 2 * P = x + P by ring, show -P + 2 * P = P by ring] at heq
  rw [show x - (-P) = x + P by ring, heq]

private lemma hasDerivAt_periodicConv_cesaroRealKernel {K : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (M : ℕ) {f df : ℝ → ℝ} (hf_per : ∀ x, f (x + 2 * P) = f x)
    (hf_deriv : ∀ x, HasDerivAt f (df x) x) (hdf_cont : Continuous df) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ periodicConv P (cesaroRealKernel K P M) f x)
      (periodicConv P (cesaroRealKernel K P M) df x₀) x₀ := by
  have hdf_per : ∀ x, df (x + 2 * P) = df x := fun x ↦ by
    have heq : (fun z ↦ f (z + 2 * P)) = f := funext hf_per
    have h1 := ((hf_deriv (x + 2 * P)).comp x ((hasDerivAt_id x).add_const (2 * P))).deriv
    simp only [Function.comp_def, id_eq, heq, mul_one] at h1
    rw [← h1, (hf_deriv x).deriv]
  have hswap : (fun x ↦ periodicConv P (cesaroRealKernel K P M) f x) =
      fun x ↦ ∫ z in Ioc (-P) P, cesaroRealKernel K P M z * f (x - z) := funext fun x ↦ by
    rw [periodicConv_cesaroRealKernel_swap hP M hf_per x,
      intervalIntegral.integral_of_le (by linarith)]
  have hK_cont : Continuous (cesaroRealKernel K P M) := continuous_cesaroRealKernel K P M
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_deriv x).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((hK_cont.comp continuous_snd).mul (hdf_cont.comp (continuous_fst.sub continuous_snd))
      ).continuousOn (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (-P) P))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-P) P))
    (F := fun x z ↦ cesaroRealKernel K P M z * f (x - z))
    (F' := fun x z ↦ cesaroRealKernel K P M z * df (x - z)) (bound := fun _ ↦ max B 0)
    (Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1))
    (Eventually.of_forall fun x ↦
      (hK_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hK_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    (hK_cont.mul (hdf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz x hx
      rw [Real.norm_eq_abs]
      exact (hB (x, z) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self hz⟩).trans (le_max_left B 0))
    (integrableOn_const (by simp))
    (Eventually.of_forall fun z x _ ↦
      (((hf_deriv (x - z)).comp x ((hasDerivAt_id x).sub_const z)).congr_deriv
        (by simp)).const_mul (cesaroRealKernel K P M z))
  have hgoal_val : ∫ z in Ioc (-P) P, cesaroRealKernel K P M z * df (x₀ - z) =
      periodicConv P (cesaroRealKernel K P M) df x₀ := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← periodicConv_cesaroRealKernel_swap hP M hdf_per x₀]
  have hres2 := hres.2; rw [hswap]; rwa [hgoal_val] at hres2

/-- Exact derivative of the smooth periodic entropy functional (`main.tex` lines 295–300):
`d/dt ∫_{-P}^P rawEntropyG (∂_x u(x, t) + L^P) dx = ∫_{-P}^P ∂_x u (σ_M^P ∗ ∂_x u) dx`. -/
theorem hasDerivAt_smooth_periodic_entropy {K : ℝ → ℝ}
    {P LP : ℝ} (hP : 0 < P) (M : ℕ) {u : ℝ × ℝ → ℝ}
    (hu_smooth : ContDiff ℝ 2 u)
    (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t)) {t₀ : ℝ}
    (hu_pos : ∀ x, 0 < deriv (fun y ↦ u (y, t₀)) x + LP)
    (hpde : ∀ x, deriv (fun s ↦ u (x, s)) t₀ =
      periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t₀)) x *
        (deriv (fun y ↦ u (y, t₀)) x + LP)) :
    HasDerivAt (fun t ↦ ∫ x in (-P)..P, rawEntropyG (deriv (fun y ↦ u (y, t)) x + LP))
      (∫ x in (-P)..P, deriv (fun y ↦ u (y, t₀)) x *
        periodicConv P (cesaroRealKernel K P M)
          (fun y ↦ deriv (fun z ↦ u (z, t₀)) y) x) t₀ := by
  let ux : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u (y, t)) x
  let ut : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u (x, s)) t
  have hu1 : Differentiable ℝ u := hu_smooth.differentiable (by norm_num)
  have hux_cont : Continuous (fun p : ℝ × ℝ ↦ ux p.1 p.2) :=
    (contDiff_ux_and_ut hu_smooth).1.continuous
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu_smooth.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hux_dt_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0)) :=
    (hf2_cont.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨U, _, hU_open, _, ht₀U, hIccV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc (a := -P) (b := P))
      (isOpen_lt continuous_const ((hux_cont.comp continuous_swap).add continuous_const))
      (by rintro ⟨t, x⟩ ⟨rfl, _⟩; exact hu_pos x)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU_open t₀ (ht₀U rfl)
  set δ' : ℝ := δ / 2; have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hpos_on : ∀ t ∈ Icc (t₀ - δ') (t₀ + δ'), ∀ x ∈ Icc (-P) P, 0 < ux x t + LP :=
    fun t ht x hx ↦
      hUV_sub (mk_mem_prod (hδ_sub (by
        dsimp only [δ'] at ht; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (hIccV hx))
  let F : ℝ → ℝ → ℝ := fun t x ↦ (ux x t + LP) * Real.log (ux x t + LP)
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    (Real.log (ux x t + LP) + 1) * fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)
  let Kset : Set (ℝ × ℝ) := Icc (t₀ - δ') (t₀ + δ') ×ˢ Icc (-P) P
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) Kset := by
    have hlog_on : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (ux p.2 p.1 + LP)) Kset :=
      ContinuousOn.log ((hux_cont.comp continuous_swap).add continuous_const).continuousOn
        fun p hp ↦ (hpos_on p.1 hp.1 p.2 hp.2).ne'
    exact (hlog_on.add continuousOn_const).mul (hux_dt_cont.comp continuous_swap).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have ht₀_mem : t₀ ∈ Icc (t₀ - δ') (t₀ + δ') := ⟨by linarith, by linarith⟩
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-P) P)) (F := F) (F' := F') (bound := fun _ ↦ max B 0)
    (Ioo_mem_nhds (by linarith : t₀ - δ' < t₀) (by linarith : t₀ < t₀ + δ'))
    (Eventually.of_forall fun t ↦ (Real.continuous_mul_log.comp
      ((hux_cont.comp (continuous_id.prodMk continuous_const)).add
        continuous_const)).aestronglyMeasurable)
    ((Real.continuous_mul_log.comp
      ((hux_cont.comp (continuous_id.prodMk continuous_const)).add
        continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hF'_cont.uncurry_left t₀ ht₀_mem : ContinuousOn (F' t₀) (Icc (-P) P))
      ).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      rw [Real.norm_eq_abs]
      exact (hB (t, x) ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hx⟩).trans (le_max_left B 0))
    (integrableOn_const (by simp))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      have hpos_tx : ux x t + LP ≠ 0 :=
        (hpos_on t (Ioo_subset_Icc_self ht) x (Ioc_subset_Icc_self hx)).ne'
      have hd_u : HasDerivAt (fun s ↦ ux x s + LP)
          (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t :=
        ((hasDerivAt_snd_fderiv hu_smooth (1, 0) (1, 0) x t).1.add_const LP).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only [ux]; rw [deriv_fst_eq_fderiv hu1 x s])
      exact (Real.hasDerivAt_mul_log hpos_tx).comp t hd_u)
  have hfun_eq : (fun t ↦ ∫ x in (-P)..P, rawEntropyG (deriv (fun y ↦ u (y, t)) x + LP)) =
      fun t ↦ ∫ x in Ioc (-P) P, F t x := funext fun t ↦ by
    simp_rw [rawEntropyG_apply]; exact intervalIntegral.integral_of_le (by linarith)
  have hux_cont_x : Continuous (fun x ↦ ux x t₀) :=
    hux_cont.comp (continuous_id.prodMk continuous_const)
  have hux_deriv_x : ∀ x, HasDerivAt (fun y ↦ ux y t₀)
      (fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (1, 0)) x := fun x ↦
    (hasDerivAt_snd_fderiv hu_smooth (1, 0) (1, 0) x t₀).2.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [ux]; rw [deriv_fst_eq_fderiv hu1 y t₀])
  have hut_deriv_x : ∀ x, HasDerivAt (fun y ↦ ut y t₀)
      (fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (0, 1)) x := fun x ↦
    (hasDerivAt_snd_fderiv hu_smooth (0, 1) (1, 0) x t₀).2.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [ut]; rw [deriv_snd_eq_fderiv hu1 y t₀])
  have hux_dx_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (1, 0)) :=
    ((hf2_cont.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).clm_apply
      continuous_const
  have hut_dx_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (0, 1)) :=
    ((hf2_cont.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).clm_apply
      continuous_const
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -P) (b := P)
    (fun x _ ↦ (((hux_deriv_x x).add_const LP).log (hu_pos x).ne').add_const 1)
    (fun x _ ↦ hut_deriv_x x)
    ((hux_dx_cont.div (hux_cont_x.add continuous_const)
      fun x ↦ (hu_pos x).ne').intervalIntegrable (-P) P)
    (hut_dx_cont.intervalIntegrable (-P) P)
  have hux_per : ∀ x, ux (x + 2 * P) t₀ = ux x t₀ := fun x ↦ deriv_fst_periodic hu_per x t₀
  have hbd1 : (Real.log (ux P t₀ + LP) + 1) * ut P t₀ -
      (Real.log (ux (-P) t₀ + LP) + 1) * ut (-P) t₀ = 0 := by
    have h1 := hux_per (-P)
    have h2 : ut P t₀ = ut (-P) t₀ := by
      have heq : (fun s ↦ u (P, s)) = fun s ↦ u (-P, s) :=
        funext fun s ↦ by rw [← hu_per (-P) s, show -P + 2 * P = P by ring]
      dsimp only [ut]; rw [heq]
    rw [show -P + 2 * P = P by ring] at h1; rw [h1, h2, sub_self]
  rw [hbd1, zero_sub] at hibp1
  have hsymm : ∀ x, fderiv ℝ (fderiv ℝ u) (x, t₀) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (0, 1) := fun x ↦
    ((hu_smooth.contDiffAt (x := (x, t₀))).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hu_deriv_x : ∀ x, HasDerivAt (fun y ↦ u (y, t₀)) (ux x t₀) x := fun x ↦
    ((hu1 (x, t₀)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t₀))).congr_deriv
      (deriv_fst_eq_fderiv hu1 x t₀).symm
  have hC_deriv : ∀ x, HasDerivAt (fun z ↦ periodicConv P (cesaroRealKernel K P M)
      (fun y ↦ u (y, t₀)) z) (periodicConv P (cesaroRealKernel K P M) (fun y ↦ ux y t₀) x) x :=
    fun x ↦ hasDerivAt_periodicConv_cesaroRealKernel hP M (fun y ↦ hu_per y t₀)
      hu_deriv_x hux_cont_x x
  have hC_dcont : Continuous
      (fun x ↦ periodicConv P (cesaroRealKernel K P M) (fun y ↦ ux y t₀) x) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_periodicConv_cesaroRealKernel hP M hux_per
      (fun y ↦ hux_deriv_x y) hux_dx_cont x).continuousAt
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -P) (b := P)
    (fun x _ ↦ hux_deriv_x x) (fun x _ ↦ hC_deriv x)
    (hux_dx_cont.intervalIntegrable (-P) P) (hC_dcont.intervalIntegrable (-P) P)
  have hbd2 : ux P t₀ * periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t₀)) P -
      ux (-P) t₀ * periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t₀)) (-P) = 0 := by
    have h1 := hux_per (-P)
    have h2 := periodicConv_cesaroRealKernel_per (K := K) hP M (fun y ↦ u (y, t₀)) (-P)
    rw [show -P + 2 * P = P by ring] at h1 h2; rw [h1, h2, sub_self]
  rw [hbd2, zero_sub] at hibp2
  have hstep_all : ∫ x in Ioc (-P) P, F' t₀ x =
      ∫ x in (-P)..P, ux x t₀ * periodicConv P (cesaroRealKernel K P M) (fun y ↦ ux y t₀) x := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hsymm_int : ∫ x in (-P)..P, F' t₀ x = ∫ x in (-P)..P,
        (Real.log (ux x t₀ + LP) + 1) * fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (0, 1) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [F']; rw [hsymm x]
    have hpde_int : ∫ x in (-P)..P,
          (fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (1, 0) / (ux x t₀ + LP)) * ut x t₀ =
        ∫ x in (-P)..P, fderiv ℝ (fderiv ℝ u) (x, t₀) (1, 0) (1, 0) *
          periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t₀)) x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [ux, ut]; rw [hpde x]
        have hne : deriv (fun y ↦ u (y, t₀)) x + LP ≠ 0 := (hu_pos x).ne'
        field_simp [hne]
    rw [hsymm_int, hibp1, hpde_int]; linarith [hibp2]
  rw [hfun_eq]; simpa only [hstep_all] using hparam.2

/-- Smooth periodic gradient entropy dissipation (`main.tex` lines 295–304):
`d/dt ∫_{-P}^P rawEntropyG (∂_x u(x, t) + L^P) dx ≤ 0`. -/
theorem smooth_periodic_entropy_dissipation_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K)
    {P LP : ℝ} (hP : 0 < P) (M : ℕ) {u : ℝ × ℝ → ℝ}
    (hu_smooth : ContDiff ℝ 2 u)
    (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t)) {t₀ : ℝ}
    (hu_pos : ∀ x, 0 < deriv (fun y ↦ u (y, t₀)) x + LP)
    (hpde : ∀ x, deriv (fun s ↦ u (x, s)) t₀ =
      periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t₀)) x *
        (deriv (fun y ↦ u (y, t₀)) x + LP)) :
    deriv (fun t ↦ ∫ x in (-P)..P, rawEntropyG (deriv (fun y ↦ u (y, t)) x + LP)) t₀ ≤ 0 := by
  rw [(hasDerivAt_smooth_periodic_entropy hP M hu_smooth hu_per hu_pos hpde).deriv]
  have hcont_ux : Continuous (fun y ↦ deriv (fun z ↦ u (z, t₀)) y) :=
    (contDiff_ux_and_ut hu_smooth).1.continuous.comp (continuous_id.prodMk continuous_const)
  exact periodicConv_cesaroRealKernel_inner_nonpos hK hP M (hcont_ux.intervalIntegrable (-P) P)

/-! ### 2. Section 6 Physical Initial Data -/

/-- Section 6 initial datum `v₀(x) = (2 / π) arctan(x) + 1` (`main.tex` line 1303). -/
noncomputable def section6InitialData (x : ℝ) : ℝ := (2 / Real.pi) * Real.arctan x + 1

theorem section6InitialData_def :
    section6InitialData = fun x : ℝ ↦ (2 / Real.pi) * Real.arctan x + 1 := by rfl

@[simp, grind =]
theorem section6InitialData_apply (x : ℝ) :
    section6InitialData x = (2 / Real.pi) * Real.arctan x + 1 := by rfl

/-- Spatial derivative `dv₀(x) = (2 / π) / (1 + x²)` of `section6InitialData`. -/
noncomputable def section6InitialDeriv (x : ℝ) : ℝ := (2 / Real.pi) / (1 + x ^ 2)

theorem section6InitialDeriv_def :
    section6InitialDeriv = fun x : ℝ ↦ (2 / Real.pi) / (1 + x ^ 2) := by rfl

@[simp, grind =]
theorem section6InitialDeriv_apply (x : ℝ) :
    section6InitialDeriv x = (2 / Real.pi) / (1 + x ^ 2) := by rfl

theorem hasDerivAt_section6InitialData (x : ℝ) :
    HasDerivAt section6InitialData (section6InitialDeriv x) x := by
  have hd := ((Real.hasDerivAt_arctan x).const_mul (2 / Real.pi)).add_const 1
  simpa only [section6InitialData_def, section6InitialDeriv_def, mul_one_div] using hd

private lemma integral_eq_intervalIntegral_of_supp {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, M ≤ |x| → f x = 0) :
    ∫ x, f x = ∫ x in (-M)..M, f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  refine hf x ?_
  rcases hx with hle | hgt
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Verification that `section6InitialData` and `section6InitialDeriv` satisfy `(H1)`. -/
theorem isInitialDataH1_section6InitialData :
    IsInitialDataH1 section6InitialData section6InitialDeriv := by
  have hv_cont : Continuous section6InitialData := by
    rw [section6InitialData_def]
    exact (continuous_const.mul Real.continuous_arctan).add continuous_const
  have hmem_top : MemLp section6InitialData ⊤ volume := by
    refine memLp_top_of_bound hv_cont.aestronglyMeasurable 2 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, section6InitialData_apply]
    have hlt := Real.arctan_mem_Ioo x
    have hcoeff : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
    have h1 := mul_le_mul_of_nonneg_left hlt.1.le hcoeff
    have h2 := mul_le_mul_of_nonneg_left hlt.2.le hcoeff
    have hc : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    rw [abs_le]; constructor <;> linarith
  have hmono : Monotone section6InitialData := fun x y hxy ↦ by
    simp only [section6InitialData_apply]
    linarith [mul_le_mul_of_nonneg_left (Real.arctan_mono hxy)
      (div_nonneg zero_le_two Real.pi_pos.le)]
  have hdv_l1 : Integrable section6InitialDeriv volume := by
    have heq : section6InitialDeriv = fun x : ℝ ↦ (2 / Real.pi) * (1 + x ^ 2)⁻¹ := by
      ext x; rw [section6InitialDeriv_apply, div_eq_mul_inv]
    rw [heq]; exact integrable_inv_one_add_sq.const_mul (2 / Real.pi)
  have hdv_cont : Continuous section6InitialDeriv := by
    rw [section6InitialDeriv_def]
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  have hwd : HasWeakSpatialDeriv section6InitialData section6InitialDeriv := by
    rw [hasWeakSpatialDeriv_iff]
    refine ⟨hv_cont.locallyIntegrable, hdv_cont.locallyIntegrable, fun φ hφ hsupp ↦ ?_⟩
    obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
      hsupp.isCompact.isBounded
    set M : ℝ := max (|R| + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsupp_M : ∀ x, M ≤ |x| → φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport φ := fun hmem ↦ by
        have hd := hR_sub hmem; rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hd
        linarith [le_max_left (|R| + 1) 1, le_abs_self R]
      exact ⟨image_eq_zero_of_notMem_tsupport hnot,
        image_eq_zero_of_notMem_tsupport (fun hd' ↦ hnot (tsupport_deriv_subset hd'))⟩
    have hlhs := integral_eq_intervalIntegral_of_supp
      (f := fun x ↦ section6InitialData x * deriv φ x) hM_pos.le
      fun x hx ↦ by rw [(hsupp_M x hx).2, mul_zero]
    have hrhs := integral_eq_intervalIntegral_of_supp
      (f := fun x ↦ section6InitialDeriv x * φ x) hM_pos.le
      fun x hx ↦ by rw [(hsupp_M x hx).1, mul_zero]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -M) (b := M)
      (fun x _ ↦ hasDerivAt_section6InitialData x)
      (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
      (hdv_cont.intervalIntegrable (-M) M)
      ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-M) M)
    rw [hlhs, hrhs, hibp, (hsupp_M M (by rw [abs_of_pos hM_pos])).1,
      (hsupp_M (-M) (by rw [abs_neg, abs_of_pos hM_pos])).1, mul_zero, mul_zero, sub_self,
      zero_sub]
  have hdv_llogL : MemLlogL section6InitialDeriv volume := by
    rw [memLlogL_iff_integrable_zygmund]
    refine ⟨hdv_cont.aestronglyMeasurable, ?_⟩
    have hlog_cont : Continuous (fun x : ℝ ↦ Real.log (Real.exp 1 + |section6InitialDeriv x|)) :=
      Real.continuousOn_log.comp_continuous (continuous_const.add (continuous_abs.comp hdv_cont))
        fun x ↦ (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg _)).ne'
    refine (hdv_l1.const_mul (Real.log (Real.exp 1 + 2 / Real.pi))).mono'
      ((continuous_abs.comp hdv_cont).mul hlog_cont).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hdv_nn : 0 ≤ section6InitialDeriv x := by rw [section6InitialDeriv_apply]; positivity
    have hdv_le : section6InitialDeriv x ≤ 2 / Real.pi := by
      rw [section6InitialDeriv_apply]
      exact div_le_self (div_nonneg zero_le_two Real.pi_pos.le) (by linarith [sq_nonneg x])
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + section6InitialDeriv x) := by
      have h1 := Real.log_le_log (Real.exp_pos 1)
        (by linarith : Real.exp 1 ≤ Real.exp 1 + section6InitialDeriv x)
      rw [Real.log_exp] at h1; linarith
    have hlog_le := Real.log_le_log (by linarith [Real.exp_pos 1])
      (by linarith : Real.exp 1 + section6InitialDeriv x ≤ Real.exp 1 + 2 / Real.pi)
    rw [Real.norm_eq_abs, abs_of_nonneg hdv_nn,
      abs_of_nonneg (mul_nonneg hdv_nn hlog_nn), mul_comm _ (section6InitialDeriv x)]
    exact mul_le_mul_of_nonneg_left hlog_le hdv_nn
  exact ⟨hmem_top, hmono, hwd, hdv_l1, hdv_llogL⟩

/-! ### 3. Section 6 Peierls–Nabarro Kernel and Refutation of `(H2)'` -/

/-- Section 6 Peierls–Nabarro kernel `K(x) = c (x² - ζ²) / (x² + ζ²)²` (`main.tex` line 1306). -/
noncomputable def peierlsNabarroKernel (c ζ x : ℝ) : ℝ :=
  c * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2

theorem peierlsNabarroKernel_def (c ζ : ℝ) :
    peierlsNabarroKernel c ζ = fun x : ℝ ↦ c * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem peierlsNabarroKernel_apply (c ζ x : ℝ) :
    peierlsNabarroKernel c ζ x = c * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 := by rfl

theorem peierlsNabarroKernel_neg (c ζ x : ℝ) :
    peierlsNabarroKernel c ζ (-x) = peierlsNabarroKernel c ζ x := by
  simp [peierlsNabarroKernel_apply]

private lemma continuous_peierlsNabarroKernel (c : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    Continuous (peierlsNabarroKernel c ζ) := by
  rw [peierlsNabarroKernel_def]
  exact (continuous_const.mul ((continuous_pow 2).sub continuous_const)).div
    (((continuous_pow 2).add continuous_const).pow 2) fun x ↦ by positivity

private lemma integral_eq_zero_of_hasDerivAt_tendsto {f F : ℝ → ℝ} (hf : Integrable f volume)
    (hF : ∀ x, HasDerivAt F (f x) x) (hf_cont : Continuous f)
    (htend0 : Tendsto (fun n : ℕ ↦ F (n : ℝ) - F (-(n : ℝ))) atTop (𝓝 0)) :
    ∫ x, f x = 0 :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hf
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop)
    (htend0.congr fun n ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(n : ℝ))
      (b := (n : ℝ)) (fun x _ ↦ hF x) (hf_cont.intervalIntegrable _ _)).symm)

/-- For `ζ ≠ 0`, `peierlsNabarroKernel c ζ` belongs to `L¹(ℝ)`. -/
theorem integrable_peierlsNabarroKernel {c ζ : ℝ} (hζ : ζ ≠ 0) :
    Integrable (peierlsNabarroKernel c ζ) volume := by
  refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hζ)).const_mul (|c| / ζ ^ 2)).mono'
    (continuous_peierlsNabarroKernel c hζ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, peierlsNabarroKernel_apply, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < (x ^ 2 + ζ ^ 2) ^ 2)]
  have hnum : |x ^ 2 - ζ ^ 2| ≤ x ^ 2 + ζ ^ 2 :=
    (abs_sub (x ^ 2) (ζ ^ 2)).trans_eq
      (by rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg ζ)])
  have hpos : 0 < x ^ 2 + ζ ^ 2 := by positivity
  calc |c| * |x ^ 2 - ζ ^ 2| / (x ^ 2 + ζ ^ 2) ^ 2
      ≤ |c| * (x ^ 2 + ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (abs_nonneg c)) (by positivity)
    _ = (|c| / ζ ^ 2) * (1 + (ζ⁻¹ * x) ^ 2)⁻¹ := by field_simp [hζ, hpos.ne']; ring

/-- For `ζ ≠ 0`, `∫ x, peierlsNabarroKernel c ζ x = 0`. -/
theorem integral_peierlsNabarroKernel {c ζ : ℝ} (hζ : ζ ≠ 0) :
    ∫ x, peierlsNabarroKernel c ζ x = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -c * t / (t ^ 2 + ζ ^ 2))
      (peierlsNabarroKernel c ζ x) x := fun x ↦ by
    have hpos : x ^ 2 + ζ ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ζ ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (ζ ^ 2))
    convert hnum.div hden hpos using 1; rw [peierlsNabarroKernel_apply]; field_simp [hpos]; ring
  refine integral_eq_zero_of_hasDerivAt_tendsto (integrable_peierlsNabarroKernel hζ) hderiv
    (continuous_peierlsNabarroKernel c hζ) ?_
  have htend0 : Tendsto (fun n : ℕ ↦ -2 * c * (n : ℝ) / ((n : ℝ) ^ 2 + ζ ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (a := 2 * |c|)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) hlim
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two,
      abs_of_pos hn_pos, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 + ζ ^ 2)]
    calc 2 * |c| * (n : ℝ) / ((n : ℝ) ^ 2 + ζ ^ 2)
        ≤ 2 * |c| * (n : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos)
            (le_add_of_nonneg_right (sq_nonneg ζ))
      _ = (2 * |c|) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  refine htend0.congr fun n ↦ ?_
  rw [neg_sq]; have hne : (n : ℝ) ^ 2 + ζ ^ 2 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Exact Fourier transform of the Peierls–Nabarro kernel, obtained from
`Fourier.fourier_poissonKernel` by parametric differentiation wrt `η` at `|ζ|`:
`𝓕 (peierlsNabarroKernel c ζ) ξ = -2 c π² |ξ| exp(-2 π |ζ| |ξ|)`. -/
theorem fourier_peierlsNabarroKernel {c ζ : ℝ} (hζ : ζ ≠ 0) (ξ : ℝ) :
    𝓕 (fun x ↦ (peierlsNabarroKernel c ζ x : ℂ)) ξ =
      ((-2 * c * Real.pi ^ 2 * |ξ| * Real.exp (-(2 * Real.pi * |ζ| * |ξ|)) : ℝ) : ℂ) := by
  set η₀ : ℝ := |ζ|; have hη₀ : 0 < η₀ := abs_pos.2 hζ
  let F : ℝ → ℝ → ℂ := fun η x ↦ Real.fourierChar (-(x * ξ)) • ((η / (x ^ 2 + η ^ 2) : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun η x ↦
    Real.fourierChar (-(x * ξ)) • (((x ^ 2 - η ^ 2) / (x ^ 2 + η ^ 2) ^ 2 : ℝ) : ℂ)
  have hchar : Continuous (fun x : ℝ ↦ (Real.fourierChar (-(x * ξ)) : ℂ)) :=
    continuous_induced_dom.comp (Real.continuous_fourierChar.comp
      ((continuous_id.mul continuous_const).neg))
  have hF_meas : ∀ η ∈ Ioo (η₀ / 2) (2 * η₀), AEStronglyMeasurable (F η) volume := fun η hη ↦ by
    have hη_pos : 0 < η := (half_pos hη₀).trans hη.1
    exact (hchar.mul (Complex.continuous_ofReal.comp
      (continuous_const.div ((continuous_pow 2).add continuous_const)
        fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hη_pos)).ne'))
      ).aestronglyMeasurable
  have hF_int : Integrable (F η₀) volume := by
    have heq : F η₀ = fun x ↦
        Real.fourierChar (-(x * ξ)) • ((Real.pi * Fourier.poissonKernel η₀ x : ℝ) : ℂ) := by
      ext x; dsimp only [F]; rw [Fourier.poissonKernel_def]; congr 2; field_simp [Real.pi_ne_zero]
    rw [heq]
    have hconv := (Real.fourierIntegral_convergent_iff (E := ℂ) ξ).2
      (((Fourier.integrable_poissonKernel hη₀).const_mul Real.pi).ofReal (𝕜 := ℂ))
    refine hconv.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]; rfl
  have hF'_meas : AEStronglyMeasurable (F' η₀) volume := by
    have hcont : Continuous (fun x : ℝ ↦ ((x ^ 2 - η₀ ^ 2) / (x ^ 2 + η₀ ^ 2) ^ 2 : ℝ)) :=
      ((continuous_pow 2).sub continuous_const).div
        (((continuous_pow 2).add continuous_const).pow 2)
        fun x ↦ pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hη₀)).ne'
    exact (hchar.mul (Complex.continuous_ofReal.comp hcont)).aestronglyMeasurable
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F')
    (bound := fun x ↦ ((η₀ / 2) ^ 2)⁻¹ * (1 + ((η₀ / 2)⁻¹ * x) ^ 2)⁻¹)
    (Ioo_mem_nhds (by linarith : η₀ / 2 < η₀) (by linarith : η₀ < 2 * η₀))
    (eventually_of_mem (Ioo_mem_nhds (by linarith : η₀ / 2 < η₀) (by linarith : η₀ < 2 * η₀))
      hF_meas)
    hF_int hF'_meas
    (Eventually.of_forall fun x η hη ↦ by
      have hη_pos : 0 < η := (half_pos hη₀).trans hη.1
      have hpos : 0 < x ^ 2 + η ^ 2 := by positivity
      rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (sq_pos_of_pos hpos)]
      have hnum : |x ^ 2 - η ^ 2| ≤ x ^ 2 + η ^ 2 := (abs_sub (x ^ 2) (η ^ 2)).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg η)])
      have hden : x ^ 2 + (η₀ / 2) ^ 2 ≤ x ^ 2 + η ^ 2 := by gcongr; exact hη.1.le
      calc |x ^ 2 - η ^ 2| / (x ^ 2 + η ^ 2) ^ 2
          ≤ (x ^ 2 + η ^ 2) / (x ^ 2 + η ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (x ^ 2 + η ^ 2)⁻¹ := by field_simp [hpos.ne']
        _ ≤ (x ^ 2 + (η₀ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hden
        _ = ((η₀ / 2) ^ 2)⁻¹ * (1 + ((η₀ / 2)⁻¹ * x) ^ 2)⁻¹ := by field_simp [hη₀.ne']; ring)
    ((integrable_inv_one_add_mul_sq (inv_ne_zero (half_pos hη₀).ne')).const_mul _)
    (Eventually.of_forall fun x η hη ↦ by
      have hη_pos : 0 < η := (half_pos hη₀).trans hη.1
      have hpos : x ^ 2 + η ^ 2 ≠ 0 := by positivity
      exact (((hasDerivAt_id' η).div ((hasDerivAt_pow 2 η).const_add (x ^ 2)) hpos).congr_deriv
        (by dsimp; ring)).ofReal_comp.const_smul (Real.fourierChar (-(x * ξ))))
  have hev : (fun η ↦ ((Real.pi * Real.exp (-(2 * Real.pi * η * |ξ|)) : ℝ) : ℂ)) =ᶠ[𝓝 η₀]
      fun η ↦ ∫ x : ℝ, F η x :=
    eventually_of_mem (Ioi_mem_nhds hη₀) fun η hη ↦ by
      dsimp only
      have heq : (fun x ↦ F η x) = fun x ↦
          (Real.pi : ℂ) * (Real.fourierChar (-(x * ξ)) • (Fourier.poissonKernel η x : ℂ)) := by
        ext x; dsimp only [F]
        rw [Fourier.poissonKernel_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
        push_cast; field_simp [Real.pi_ne_zero]
      rw [heq, integral_const_mul, ← Real.fourier_real_eq, Fourier.fourier_poissonKernel hη ξ]
      push_cast; ring
  have hderiv_rhs : HasDerivAt (fun η : ℝ ↦
      ((Real.pi * Real.exp (-(2 * Real.pi * η * |ξ|)) : ℝ) : ℂ))
      ((-2 * Real.pi ^ 2 * |ξ| * Real.exp (-(2 * Real.pi * η₀ * |ξ|)) : ℝ) : ℂ) η₀ := by
    have hlin : HasDerivAt (fun η : ℝ ↦ -(2 * Real.pi * η * |ξ|)) (-(2 * Real.pi * |ξ|)) η₀ :=
      (((hasDerivAt_id' η₀).const_mul (-(2 * Real.pi * |ξ|))).congr_deriv
        (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun η ↦ by dsimp; ring)
    have hexp := (hlin.exp).const_mul Real.pi
    rw [show Real.pi * (Real.exp (-(2 * Real.pi * η₀ * |ξ|)) * -(2 * Real.pi * |ξ|)) =
      -2 * Real.pi ^ 2 * |ξ| * Real.exp (-(2 * Real.pi * η₀ * |ξ|)) by ring] at hexp
    exact hexp.ofReal_comp
  have hF'_val := (hparam.2.congr_of_eventuallyEq hev).unique hderiv_rhs
  have hkernel_eq : (fun x : ℝ ↦
      Real.fourierChar (-(x * ξ)) • (peierlsNabarroKernel c ζ x : ℂ)) =
      fun x ↦ (c : ℂ) * F' η₀ x := by
    ext x; dsimp only [F', η₀]
    rw [peierlsNabarroKernel_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      sq_abs]
    push_cast; ring
  rw [Real.fourier_real_eq, hkernel_eq, integral_const_mul, hF'_val]; push_cast; ring

/-- For `c > 0` and `ζ ≠ 0`, `peierlsNabarroKernel c ζ` satisfies `(H2)`. -/
theorem isKernelH2_peierlsNabarroKernel {c ζ : ℝ} (hc : 0 < c) (hζ : ζ ≠ 0) :
    IsKernelH2 (peierlsNabarroKernel c ζ) where
  integrable := integrable_peierlsNabarroKernel hζ
  even x := peierlsNabarroKernel_neg c ζ x
  integral_zero := integral_peierlsNabarroKernel hζ
  fourier_re_nonpos ξ _ := by
    rw [fourier_peierlsNabarroKernel hζ ξ, Complex.ofReal_re]
    linarith [show 0 ≤ 2 * c * Real.pi ^ 2 * |ξ| * Real.exp (-(2 * Real.pi * |ζ| * |ξ|)) by
      positivity]

/-- Explicit refutation of `(H2)'` on the Section 6 Peierls–Nabarro kernel (`main.tex` line 1310):
for any `c ≠ 0` and `ζ ≠ 0`, `x ↦ x * peierlsNabarroKernel c ζ x ∉ L¹(ℝ)`. -/
theorem not_isKernelH2Prime_peierlsNabarroKernel {c ζ : ℝ} (hc : c ≠ 0) (hζ : ζ ≠ 0) :
    ¬ IsKernelH2Prime (peierlsNabarroKernel c ζ) := by
  intro hprime; rw [isKernelH2Prime_iff] at hprime
  set R : ℝ := 2 * |ζ|; have hR : 0 < R := mul_pos zero_lt_two (abs_pos.2 hζ)
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ici R) volume := by
    have hc_pos : 0 < |c| := abs_pos.2 hc
    refine ((hprime.integrableOn).const_mul (25 / (12 * |c|))).mono
      ((continuousOn_inv₀.mono fun x hx ↦ (hR.trans_le hx).ne').aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [mem_Ici] at hx; have hx_pos : 0 < x := hR.trans_le hx
    have hζ_le : ζ ^ 2 ≤ x ^ 2 / 4 := by
      have h1 : |ζ| ≤ x / 2 := by dsimp [R] at hx; linarith
      calc ζ ^ 2 = |ζ| ^ 2 := (sq_abs ζ).symm
        _ ≤ (x / 2) ^ 2 := by gcongr
        _ = x ^ 2 / 4 := by ring
    have hnum_ge : (3 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 - ζ ^ 2 := by linarith
    have hden_sq_le : (x ^ 2 + ζ ^ 2) ^ 2 ≤ (25 / 16 : ℝ) * x ^ 4 := by
      have h1 : x ^ 2 + ζ ^ 2 ≤ (5 / 4 : ℝ) * x ^ 2 := by linarith
      have h2 : (x ^ 2 + ζ ^ 2) ^ 2 ≤ ((5 / 4 : ℝ) * x ^ 2) ^ 2 := by gcongr
      linarith
    have hlow : (12 / 25 : ℝ) * x⁻¹ ≤ x * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 := by
      calc (12 / 25 : ℝ) * x⁻¹
          = x * ((3 / 4 : ℝ) * x ^ 2) / ((25 / 16 : ℝ) * x ^ 4) := by
              field_simp [hx_pos.ne']; ring
        _ ≤ x * ((3 / 4 : ℝ) * x ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq_le
        _ ≤ x * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum_ge hx_pos.le) (by positivity)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx_pos), Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 25 / (12 * |c|)), abs_mul, abs_of_pos hx_pos,
      peierlsNabarroKernel_apply, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < (x ^ 2 + ζ ^ 2) ^ 2),
      abs_of_nonneg (by linarith [sq_nonneg x] : 0 ≤ x ^ 2 - ζ ^ 2)]
    calc x⁻¹ = (25 / (12 * |c|)) * (|c| * ((12 / 25 : ℝ) * x⁻¹)) := by field_simp [hc_pos.ne']
      _ ≤ (25 / (12 * |c|)) * (x * (|c| * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show x * (|c| * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2) =
            |c| * (x * (x ^ 2 - ζ ^ 2) / (x ^ 2 + ζ ^ 2) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left hlow hc_pos.le
  set M : ℝ := ∫ x in Ici R, x⁻¹
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ici fun x hx ↦
    inv_nonneg.2 (hR.trans_le hx).le
  set B : ℝ := R * Real.exp (M + 1)
  have hB_gt : R < B := lt_mul_of_one_lt_right hR (Real.one_lt_exp_iff.2 (by linarith))
  have hmono_set : ∫ x in Ioc R B, x⁻¹ ≤ M :=
    setIntegral_mono_set hinv_int (eventually_of_mem (ae_restrict_mem measurableSet_Ici)
      fun x hx ↦ inv_nonneg.2 (hR.trans_le hx).le) (Eventually.of_forall fun _ hx ↦ hx.1.le)
  have hlog : ∫ x in Ioc R B, x⁻¹ = M + 1 := by
    rw [← intervalIntegral.integral_of_le hB_gt.le, integral_inv_of_pos hR (hR.trans hB_gt),
      show B / R = Real.exp (M + 1) by dsimp [B]; field_simp [hR.ne'], Real.log_exp]
  linarith

/-! ### 4. Joint `(H1) ∧ (H2) ∧ (H2)'` Witness via Second Derivative of the Gaussian -/

/-- Second derivative of the normalized Gaussian:
`K(x) = d²/dx² exp(-π x²) = (4 π² x² - 2 π) exp(-π x²)`. -/
noncomputable def gaussianSecondDerivKernel (x : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * x ^ 2 - 2 * Real.pi) * Real.exp (-Real.pi * x ^ 2)

theorem gaussianSecondDerivKernel_def :
    gaussianSecondDerivKernel = fun x : ℝ ↦
      (4 * Real.pi ^ 2 * x ^ 2 - 2 * Real.pi) * Real.exp (-Real.pi * x ^ 2) := by rfl

@[simp, grind =]
theorem gaussianSecondDerivKernel_apply (x : ℝ) :
    gaussianSecondDerivKernel x =
      (4 * Real.pi ^ 2 * x ^ 2 - 2 * Real.pi) * Real.exp (-Real.pi * x ^ 2) := by rfl

private lemma integrable_pow_mul_exp_neg_pi_sq (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-Real.pi * x ^ 2)) volume := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-Real.pi * x ^ 2)) (Ioi 0) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast]
  have hIci : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-Real.pi * x ^ 2)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hIoi
  have hIio : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-Real.pi * x ^ 2)) (Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero]
    have hcont : Continuous (fun x : ℝ ↦ (-x) ^ n * Real.exp (-Real.pi * x ^ 2)) :=
      ((continuous_pow n).comp continuous_neg).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine Integrable.mono hIoi hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union]; exact ⟨hIio, hIci⟩

private lemma integrable_gaussianSecondDerivKernel :
    Integrable gaussianSecondDerivKernel volume := by
  have heq : gaussianSecondDerivKernel = fun x : ℝ ↦
      (4 * Real.pi ^ 2) * (x ^ 2 * Real.exp (-Real.pi * x ^ 2)) -
        (2 * Real.pi) * (x ^ 0 * Real.exp (-Real.pi * x ^ 2)) := by
    ext x; rw [gaussianSecondDerivKernel_apply]; ring
  rw [heq]
  exact ((integrable_pow_mul_exp_neg_pi_sq 2).const_mul _).sub
    ((integrable_pow_mul_exp_neg_pi_sq 0).const_mul _)

private lemma hasDerivAt_gaussian_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2))
      ((-2 * Real.pi * x) * Real.exp (-Real.pi * x ^ 2)) x := by
  convert ((hasDerivAt_pow 2 x).const_mul (-Real.pi)).exp using 1; ring

private lemma hasDerivAt_gaussian_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-2 * Real.pi * t) * Real.exp (-Real.pi * t ^ 2))
      (gaussianSecondDerivKernel x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * t) (-2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * Real.pi)
  convert h1.mul (hasDerivAt_gaussian_exp x) using 1; rw [gaussianSecondDerivKernel_apply]; ring

/-- Exact Fourier transform of `gaussianSecondDerivKernel`:
`𝓕 (gaussianSecondDerivKernel) ξ = -4 π² ξ² exp(-π ξ²)`. -/
theorem fourier_gaussianSecondDerivKernel (ξ : ℝ) :
    𝓕 (fun x ↦ (gaussianSecondDerivKernel x : ℂ)) ξ =
      ((-4 * Real.pi ^ 2 * ξ ^ 2 * Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  let g' : ℝ → ℂ := fun x ↦ (((-2 * Real.pi * x) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)
  have hg_eq : g = fun x ↦ (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
    ext x; dsimp only [g]; push_cast; rfl
  have hg_int : Integrable g volume := by
    rw [hg_eq]; convert (integrable_pow_mul_exp_neg_pi_sq 0).ofReal (𝕜 := ℂ) using 2 with x; simp
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    rw [hg_eq]; exact (hasDerivAt_gaussian_exp x).ofReal_comp
  have hderiv_g : deriv g = g' := funext fun x ↦ (hg_deriv x).deriv
  have hg'_int : Integrable g' volume := by
    have heq : g' = fun x ↦ ((-2 * Real.pi : ℝ) : ℂ) *
        ((x ^ 1 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
      ext x; dsimp only [g']; push_cast; ring
    rw [heq]; exact (integrable_pow_mul_exp_neg_pi_sq 1).ofReal.const_mul _
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (gaussianSecondDerivKernel x : ℂ) x := fun x ↦
    (hasDerivAt_gaussian_deriv x).ofReal_comp
  have hderiv_g' : deriv g' = fun x ↦ (gaussianSecondDerivKernel x : ℂ) :=
    funext fun x ↦ (hg'_deriv x).deriv
  have hf1 : 𝓕 g' ξ = (2 * Real.pi * Complex.I * ξ) * 𝓕 g ξ := by
    have h := congrFun (Real.fourier_deriv hg_int (fun x ↦ (hg_deriv x).differentiableAt)
      (hderiv_g ▸ hg'_int)) ξ
    rwa [hderiv_g, smul_eq_mul] at h
  have hf2 : 𝓕 (fun x ↦ (gaussianSecondDerivKernel x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * ξ) * 𝓕 g' ξ := by
    have h := congrFun (Real.fourier_deriv hg'_int (fun x ↦ (hg'_deriv x).differentiableAt)
      (hderiv_g' ▸ integrable_gaussianSecondDerivKernel.ofReal)) ξ
    rwa [hderiv_g', smul_eq_mul] at h
  have hfg : 𝓕 g ξ = (Real.exp (-Real.pi * ξ ^ 2) : ℂ) := by
    have h := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) ξ
    have hg_one : (fun x : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2)) = g := by
      ext x; simp [g]
    rw [hg_one] at h; rw [h]; simp only [Complex.one_cpow, div_one, one_mul]; push_cast; rfl
  rw [hf2, hf1, hfg]
  have hI : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) = ((-4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by
    calc (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
        = 4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = ((-4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [← mul_assoc, hI, ← Complex.ofReal_mul]

/-- `gaussianSecondDerivKernel` satisfies `(H2)`. -/
theorem isKernelH2_gaussianSecondDerivKernel : IsKernelH2 gaussianSecondDerivKernel where
  integrable := integrable_gaussianSecondDerivKernel
  even x := by simp [gaussianSecondDerivKernel_apply]
  integral_zero := by
    have hcont : Continuous gaussianSecondDerivKernel := by
      rw [gaussianSecondDerivKernel_def]
      exact ((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine integral_eq_zero_of_hasDerivAt_tendsto integrable_gaussianSecondDerivKernel
      hasDerivAt_gaussian_deriv hcont ?_
    have htend0 : Tendsto (fun n : ℕ ↦
        -4 * Real.pi * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (a := (4 : ℝ))
      rw [mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) hlim
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hexp_le : Real.exp (-Real.pi * (n : ℝ) ^ 2) ≤ (Real.pi * (n : ℝ) ^ 2)⁻¹ := by
        rw [show -Real.pi * (n : ℝ) ^ 2 = -(Real.pi * (n : ℝ) ^ 2) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity)
          (by linarith [Real.add_one_le_exp (Real.pi * (n : ℝ) ^ 2)])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos,
        abs_of_pos hn_pos, abs_of_pos (Real.exp_pos _)]
      calc 4 * Real.pi * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2)
          ≤ 4 * Real.pi * (n : ℝ) * (Real.pi * (n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 4 * (n : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero, hn_pos.ne']
    refine htend0.congr fun n ↦ ?_; rw [neg_sq]; ring
  fourier_re_nonpos ξ _ := by
    rw [fourier_gaussianSecondDerivKernel ξ, Complex.ofReal_re]
    linarith [show 0 ≤ 4 * Real.pi ^ 2 * ξ ^ 2 * Real.exp (-Real.pi * ξ ^ 2) by positivity]

/-- `gaussianSecondDerivKernel` satisfies `(H2)'` (`x ↦ x * K x ∈ L¹(ℝ)`). -/
theorem isKernelH2Prime_gaussianSecondDerivKernel :
    IsKernelH2Prime gaussianSecondDerivKernel := by
  rw [isKernelH2Prime_iff]
  have heq : (fun x : ℝ ↦ x * gaussianSecondDerivKernel x) = fun x ↦
      (4 * Real.pi ^ 2) * (x ^ 3 * Real.exp (-Real.pi * x ^ 2)) -
        (2 * Real.pi) * (x ^ 1 * Real.exp (-Real.pi * x ^ 2)) := by
    ext x; rw [gaussianSecondDerivKernel_apply]; ring
  rw [heq]
  exact ((integrable_pow_mul_exp_neg_pi_sq 3).const_mul _).sub
    ((integrable_pow_mul_exp_neg_pi_sq 1).const_mul _)

/-- Nontrivial joint witness proving `(H1) ∧ (H2) ∧ (H2)'` is jointly satisfiable
(non-vacuity of `nonlocalConv_add_linear_ramp` and `total_dislocation_density_preserved`). -/
theorem exists_joint_h1_h2_h2Prime_witness :
    ∃ (K v₀ dv₀ : ℝ → ℝ),
      IsInitialDataH1 v₀ dv₀ ∧ IsKernelH2 K ∧ IsKernelH2Prime K :=
  ⟨gaussianSecondDerivKernel, section6InitialData, section6InitialDeriv,
    isInitialDataH1_section6InitialData, isKernelH2_gaussianSecondDerivKernel,
    isKernelH2Prime_gaussianSecondDerivKernel⟩

end Papers.arxiv_2501_18428
