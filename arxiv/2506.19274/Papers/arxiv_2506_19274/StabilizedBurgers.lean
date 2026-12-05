module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Low-Pass Stabilized Viscous Burgers–ML Coupled Systems

Fourier mode coefficients on $[0, 2\pi]$, trigonometric initial profiles, complex and real Fourier
low-pass filters $\mathcal{P}_M$, Hilbert-space orthogonal projection onto the resolved mode
subspace in $L^2(\mathbb{T}_{2\pi})$ with best-$L^2$ approximation optimality, and divergence-form
ML surrogate and low-pass stabilized evolution operators for $2\pi$-periodic viscous Burgers.
## Main declarations

* `periodicFourierCoeff`, `periodicFourierCoeff_eq_integral`, `periodicFourierCoeff_exp`,
  `periodicFourierCoeff_ofReal_neg`, `periodicFourierCoeff_deriv`,
  `periodicFourierCoeff_ofReal_deriv`.
* `trigInitialProfile`, `periodic_trigInitialProfile`, `contDiff_trigInitialProfile`,
  `periodicFourierCoeff_trigInitialProfile_zero`, `periodicFourierCoeff_trigInitialProfile_pos`,
  `periodicFourierCoeff_trigInitialProfile_neg`, `periodicFourierCoeff_trigInitialProfile_of_gt`.
* `lowPassFilter`, `lowPassFilterReal`, `lowPassFilter_ofReal_im`, `ofReal_lowPassFilterReal`,
  `periodicFourierCoeff_lowPassFilter`, `lowPassFilter_idem`, `lowPassFilterReal_idem`,
  `lowPassFilterReal_trigInitialProfile`, `deriv_lowPassFilter`, `deriv_lowPassFilterReal`,
  `integral_mul_lowPassFilterReal`.
* `resolvedModeSubspace`, `lowPassProjL2`, `lowPassProjL2_apply_eq_sum`,
  `norm_sub_sq_eq_lowPassProjL2`, `norm_sub_lowPassProjL2_le`, `norm_sub_lowPassProjL2_lt`.
* `burgersDivergenceRhs`, `mlSurrogateFlux`, `mlSurrogateRhs`, `stabilizedSurrogateFlux`,
  `stabilizedSurrogateRhs`, `integral_mlSurrogateRhs_eq_zero`,
  `integral_stabilizedSurrogateRhs_eq_zero`, `periodicFourierCoeff_stabilizedSurrogateRhs_of_gt`,
  `lowPassFilterReal_stabilizedSurrogateRhs`, `integral_convective_stabilizedSurrogate_eq_zero`,
  `integral_mul_stabilizedSurrogateRhs_deriv`, `lowPassFilterReal_sin`,
  `stabilizedSurrogateRhs_sin_one`, `stabilizedSurrogateRhs_sin`,
  `integral_sin_mul_stabilizedSurrogateRhs_sin_neg`.
## Source correspondence
- Source file: `VBSurrogate_arxiv.tex`.
- Fourier mode coefficients (line 407): `periodicFourierCoeff`,
  `periodicFourierCoeff_eq_integral`, `periodicFourierCoeff_ofReal_neg`,
  `periodicFourierCoeff_deriv`.
- Trigonometric initial profiles (`\label{ICs}`, line 167): `trigInitialProfile`,
  `periodicFourierCoeff_trigInitialProfile_zero`, `periodicFourierCoeff_trigInitialProfile_pos`,
  `periodicFourierCoeff_trigInitialProfile_neg`, `periodicFourierCoeff_trigInitialProfile_of_gt`.
- Fourier low-pass filter (`\label{LPFilter}`, line 181): `lowPassFilter`, `lowPassFilterReal`,
  `lowPassFilter_idem`, `lowPassFilterReal_idem`, `deriv_lowPassFilterReal`,
  `integral_mul_lowPassFilterReal`.
- Resolved-mode $L^2$ projection optimality (`\label{MKCorr}`, lines 487–490):
  `resolvedModeSubspace`, `lowPassProjL2`, `lowPassProjL2_apply_eq_sum`,
  `norm_sub_lowPassProjL2_le`, `norm_sub_lowPassProjL2_lt`.
- Stabilized viscous Burgers–ML system (`\label{ViscBurg}`, lines 162–198): `burgersDivergenceRhs`,
  `burgersDivergenceRhs_eq_viscousBurgersSpatialOp`, `mlSurrogateFlux`, `mlSurrogateRhs`,
  `stabilizedSurrogateFlux`, `stabilizedSurrogateRhs`, `integral_stabilizedSurrogateRhs_eq_zero`,
  `lowPassFilterReal_stabilizedSurrogateRhs`, `integral_mul_stabilizedSurrogateRhs_deriv`,
  `stabilizedSurrogateRhs_sin`, `integral_sin_mul_stabilizedSurrogateRhs_sin_neg`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2506_19274
open AddCircle MeasureTheory Set
open scoped ContDiff ENNReal Interval
/-- Scoped positivity witness $0 < 2\pi$ for `AddCircle (2 * Real.pi)` Haar measure and $L^p$. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### $2\pi$-periodic Fourier coefficients on $[0, 2\pi]$ -/
section PeriodicFourierCoeff
private lemma fourier_two_pi_sub_zero_apply (m : ℤ) (z : ℝ) :
    fourier m (z : AddCircle (2 * Real.pi - 0)) = Complex.exp (Complex.I * (m : ℂ) * (z : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring
private lemma hasDerivAt_exp_int_freq (m : ℤ) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)))
      (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (z : ℂ))) z := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (m : ℂ) * (y : ℂ)) (Complex.I * (m : ℂ)) z := by
    simpa [mul_one] using (hasDerivAt_id z).ofReal_comp.const_mul (Complex.I * (m : ℂ))
  exact hlin.cexp.congr_deriv (mul_comm _ _)
private lemma exp_int_freq_add_two_pi (m : ℤ) (z : ℝ) :
    Complex.exp (Complex.I * (m : ℂ) * ((z + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (z : ℂ)) := by
  rw [show Complex.I * (m : ℂ) * ((z + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * (z : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma intervalIntegrable_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ ∑ i ∈ s, f i z) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, f i from
    funext fun z ↦ (Finset.sum_apply z s f).symm]
  exact IntervalIntegrable.sum s hf
/-- The $k$-th complex Fourier coefficient on $[0, 2\pi]$ of $g : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def periodicFourierCoeff (g : ℝ → ℂ) (k : ℤ) : ℂ := fourierCoeffOn Real.two_pi_pos g k
theorem periodicFourierCoeff_def (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff g k = fourierCoeffOn Real.two_pi_pos g k := rfl
/-- Interval-integral formula $\widehat{g}_k = \frac{1}{2\pi}\int_0^{2\pi} e^{-ikz}g(z)\,dz$. -/
theorem periodicFourierCoeff_eq_integral (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff g k = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * z) * g z := by
  rw [periodicFourierCoeff_def, fourierCoeffOn_eq_integral, Complex.real_smul]; congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [fourier_two_pi_sub_zero_apply (-k) z, smul_eq_mul]; congr 2; push_cast; ring
@[simp] theorem periodicFourierCoeff_zero (k : ℤ) : periodicFourierCoeff (fun _ ↦ 0) k = 0 := by
  simp [periodicFourierCoeff_eq_integral]
/-- Additivity of `periodicFourierCoeff` on interval-integrable profiles over $[0, 2\pi]$. -/
theorem periodicFourierCoeff_add {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ f z + g z) k =
      periodicFourierCoeff f k + periodicFourierCoeff g k :=
  TauCeti.fourierCoeffOn_add Real.two_pi_pos hf hg k
/-- Subtractivity of `periodicFourierCoeff` on interval-integrable profiles over $[0, 2\pi]$. -/
theorem periodicFourierCoeff_sub {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ f z - g z) k =
      periodicFourierCoeff f k - periodicFourierCoeff g k :=
  TauCeti.fourierCoeffOn_sub Real.two_pi_pos hf hg k
@[simp] theorem periodicFourierCoeff_const_mul (c : ℂ) (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ c * g z) k = c * periodicFourierCoeff g k :=
  fourierCoeffOn.const_mul g c k Real.two_pi_pos
@[simp] theorem periodicFourierCoeff_neg (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ -g z) k = -periodicFourierCoeff g k := by
  simpa using periodicFourierCoeff_const_mul (-1) g k
/-- Finite-sum linearity of `periodicFourierCoeff` on interval-integrable summands. -/
theorem periodicFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ ∑ i ∈ s, f i z) k = ∑ i ∈ s, periodicFourierCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z from
      funext fun _ ↦ Finset.sum_insert ha,
      periodicFourierCoeff_add (hf a (Finset.mem_insert_self a s))
        (intervalIntegrable_finset_sum s hfs), ih hfs, Finset.sum_insert ha]
/-- Uniform bound $\|\widehat{g}_k\| \le C$ from $\|g(z)\| \le C$ on $(0, 2\pi]$. -/
theorem norm_periodicFourierCoeff_le {g : ℝ → ℂ} {C : ℝ}
    (hC : ∀ z ∈ Ioc 0 (2 * Real.pi), ‖g z‖ ≤ C) (k : ℤ) : ‖periodicFourierCoeff g k‖ ≤ C :=
  TauCeti.norm_fourierCoeffOn_le Real.two_pi_pos hC k
/-- Exact Fourier orthogonality on complex exponential modes $z \mapsto e^{i m z}$. -/
@[simp] theorem periodicFourierCoeff_exp (m k : ℤ) :
    periodicFourierCoeff (fun z ↦ Complex.exp (Complex.I * (m : ℂ) * z)) k =
      if m = k then 1 else 0 := by
  rw [periodicFourierCoeff_def, show (fun z : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * z)) =
    fun z : ℝ ↦ fourier m (z : AddCircle (2 * Real.pi - 0)) from
      funext fun z ↦ (fourier_two_pi_sub_zero_apply m z).symm,
    TauCeti.fourierCoeffOn_fourier Real.two_pi_pos m k]
  rcases eq_or_ne m k with rfl | hmk
  · simp
  · simp [hmk, hmk.symm]
@[simp] theorem periodicFourierCoeff_const (c : ℂ) (k : ℤ) :
    periodicFourierCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := by
  rw [show (fun _ : ℝ ↦ c) = fun z : ℝ ↦ c * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * z) from
    funext fun _ ↦ by simp, periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, hk.symm]
/-- Complex-conjugate relation $\widehat{\overline{g}}_k = \overline{\widehat{g}_{-k}}$. -/
theorem periodicFourierCoeff_conj (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ starRingEnd ℂ (g z)) k =
      starRingEnd ℂ (periodicFourierCoeff g (-k)) := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]; congr 2; simp
/-- Conjugate symmetry $\widehat{u}_{-k} = \overline{\widehat{u}_k}$ for real profiles $u$. -/
theorem periodicFourierCoeff_ofReal_neg (u : ℝ → ℝ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (u z : ℂ)) (-k) =
      starRingEnd ℂ (periodicFourierCoeff (fun z ↦ (u z : ℂ)) k) := by
  simpa only [Complex.conj_ofReal, neg_neg] using
    periodicFourierCoeff_conj (fun z ↦ (u z : ℂ)) (-k)
/-- Continuous $2\pi$-periodic complex profiles with equal Fourier coefficients agree on
$\mathbb{R}$. -/
theorem eq_of_periodic_of_periodicFourierCoeff_eq {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hcoeff : ∀ k : ℤ, periodicFourierCoeff f k = periodicFourierCoeff g k) : f = g := by
  have hIcc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
    hf_cont.continuousOn hg_cont.continuousOn hcoeff
  funext z
  obtain ⟨y, hy, hsub⟩ := (hf_per.sub hg_per).exists_mem_Ico₀ Real.two_pi_pos z
  have hzy : f z - g z = f y - g y := hsub
  exact sub_eq_zero.mp (hzy.trans (sub_eq_zero.mpr (hIcc (Ico_subset_Icc_self hy))))
/-- Spatial differentiation multiplies the $k$-th Fourier coefficient of a $C^1$ $2\pi$-periodic
profile $g : \mathbb{R} \to \mathbb{C}$ by $i k$. -/
theorem periodicFourierCoeff_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (deriv g) k = Complex.I * (k : ℂ) * periodicFourierCoeff g k := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral]
  have hexp_d : ∀ z ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * y))
        ((-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * z)) z := fun z _ ↦ by
    simpa [neg_mul] using hasDerivAt_exp_int_freq (-k) z
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hexp_d
    (fun z _ ↦ (hg.differentiable one_ne_zero z).hasDerivAt)
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    ((hg.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))
  have hexp_per : Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
    simpa [neg_mul] using exp_int_freq_add_two_pi (-k) 0
  rw [hexp_per, show g (2 * Real.pi) = g 0 by simpa using hper 0, sub_self, zero_sub] at hibp
  have hpull : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * x) * g x) =
      (-Complex.I * (k : ℂ)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * x) * g x := by
    simp [mul_assoc]
  rw [hibp, hpull]; ring
/-- Differentiation rule for Fourier coefficients of a $C^1$ $2\pi$-periodic real profile. -/
theorem periodicFourierCoeff_ofReal_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : Function.Periodic u (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ Complex.ofReal (deriv u z)) k =
      Complex.I * (k : ℂ) * periodicFourierCoeff (fun z ↦ (u z : ℂ)) k := by
  rw [show (fun z : ℝ ↦ Complex.ofReal (deriv u z)) = deriv (fun z : ℝ ↦ (u z : ℂ)) from
    funext fun z ↦ ((hu.differentiable one_ne_zero z).hasDerivAt.ofReal_comp).deriv.symm]
  exact periodicFourierCoeff_deriv (Complex.ofRealCLM.contDiff.comp hu)
    (fun z ↦ congr_arg Complex.ofReal (hper z)) k
end PeriodicFourierCoeff

/-! ### Trigonometric initial profiles -/
section TrigInitialProfile
private lemma exp_nat_freq_pair (l : ℕ) (z : ℝ) : Complex.exp (Complex.I * ((l : ℤ) : ℂ) * z) =
        (Real.cos ((l : ℝ) * z) : ℂ) + (Real.sin ((l : ℝ) * z) : ℂ) * Complex.I ∧
      Complex.exp (Complex.I * -((l : ℤ) : ℂ) * z) =
        (Real.cos ((l : ℝ) * z) : ℂ) - (Real.sin ((l : ℝ) * z) : ℂ) * Complex.I :=
  ⟨by rw [show Complex.I * ((l : ℤ) : ℂ) * (z : ℂ) = (((l : ℝ) * z : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I],
   by rw [show Complex.I * -((l : ℤ) : ℂ) * (z : ℂ) = (-((l : ℝ) * z) : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring⟩
private lemma periodicFourierCoeff_exp_neg (m k : ℤ) :
    periodicFourierCoeff (fun z ↦ Complex.exp (Complex.I * -(m : ℂ) * z)) k =
      if -m = k then 1 else 0 := by
  rw [show (fun z : ℝ ↦ Complex.exp (Complex.I * -(m : ℂ) * z)) =
    fun z : ℝ ↦ Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * z) from funext fun _ ↦ by push_cast; rfl,
    periodicFourierCoeff_exp]
private lemma periodicFourierCoeff_cos_nat (l : ℕ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (Real.cos ((l : ℝ) * z) : ℂ)) k =
      (1 / 2 : ℂ) * (if (l : ℤ) = k then 1 else 0) +
        (1 / 2 : ℂ) * (if -(l : ℤ) = k then 1 else 0) := by
  have heq : (fun z : ℝ ↦ (Real.cos ((l : ℝ) * z) : ℂ)) =
      fun z : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * ((l : ℤ) : ℂ) * z) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * -((l : ℤ) : ℂ) * z) := funext fun z ↦ by
    obtain ⟨hp, hn⟩ := exp_nat_freq_pair l z; rw [hp, hn]; ring
  rw [heq, periodicFourierCoeff_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), periodicFourierCoeff_const_mul,
    periodicFourierCoeff_const_mul, periodicFourierCoeff_exp, periodicFourierCoeff_exp_neg]
private lemma periodicFourierCoeff_sin_nat (l : ℕ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (Real.sin ((l : ℝ) * z) : ℂ)) k =
      (-Complex.I / 2) * (if (l : ℤ) = k then 1 else 0) +
        (Complex.I / 2) * (if -(l : ℤ) = k then 1 else 0) := by
  have heq : (fun z : ℝ ↦ (Real.sin ((l : ℝ) * z) : ℂ)) =
      fun z : ℝ ↦ (-Complex.I / 2) * Complex.exp (Complex.I * ((l : ℤ) : ℂ) * z) +
        (Complex.I / 2) * Complex.exp (Complex.I * -((l : ℤ) : ℂ) * z) := funext fun z ↦ by
    obtain ⟨hp, hn⟩ := exp_nat_freq_pair l z
    rw [hp, hn]; linear_combination (Real.sin ((l : ℝ) * z) : ℂ) * Complex.I_sq
  rw [heq, periodicFourierCoeff_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), periodicFourierCoeff_const_mul,
    periodicFourierCoeff_const_mul, periodicFourierCoeff_exp, periodicFourierCoeff_exp_neg]
/-- Finite trigonometric initial profile
$u_0(z) = \sum_{l=0}^L a_l \cos(l z) + \sum_{l=1}^L b_l \sin(l z)$ on $[0, 2\pi)$. -/
noncomputable def trigInitialProfile (L : ℕ) (a b : ℕ → ℝ) (z : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (L + 1), a l * Real.cos ((l : ℝ) * z)) +
    ∑ l ∈ Finset.Icc 1 L, b l * Real.sin ((l : ℝ) * z)
theorem trigInitialProfile_def (L : ℕ) (a b : ℕ → ℝ) (z : ℝ) :
    trigInitialProfile L a b z = (∑ l ∈ Finset.range (L + 1), a l * Real.cos ((l : ℝ) * z)) +
      ∑ l ∈ Finset.Icc 1 L, b l * Real.sin ((l : ℝ) * z) := rfl
@[simp] theorem trigInitialProfile_zero_cutoff (a b : ℕ → ℝ) (z : ℝ) :
    trigInitialProfile 0 a b z = a 0 := by simp [trigInitialProfile_def]
/-- Every trigonometric initial profile `trigInitialProfile L a b` is $2\pi$-periodic. -/
theorem periodic_trigInitialProfile (L : ℕ) (a b : ℕ → ℝ) :
    Function.Periodic (trigInitialProfile L a b) (2 * Real.pi) := fun z ↦ by
  simp only [trigInitialProfile_def]; congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show (l : ℝ) * (z + 2 * Real.pi) = (l : ℝ) * z + (l : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi]
  · exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show (l : ℝ) * (z + 2 * Real.pi) = (l : ℝ) * z + (l : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi]
/-- Every trigonometric initial profile `trigInitialProfile L a b` satisfies `ContDiff ℝ ⊤`. -/
theorem contDiff_trigInitialProfile (L : ℕ) (a b : ℕ → ℝ) :
    ContDiff ℝ ⊤ (trigInitialProfile L a b) := by
  unfold trigInitialProfile
  exact (ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (ContDiff.sum fun _ _ ↦ contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
private lemma periodicFourierCoeff_trigInitialProfile_eq_sum (L : ℕ) (a b : ℕ → ℝ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (trigInitialProfile L a b z : ℂ)) k =
      (∑ l ∈ Finset.range (L + 1), (a l : ℂ) * ((1 / 2 : ℂ) * (if (l : ℤ) = k then 1 else 0) +
          (1 / 2 : ℂ) * (if -(l : ℤ) = k then 1 else 0))) +
      ∑ l ∈ Finset.Icc 1 L, (b l : ℂ) * ((-Complex.I / 2) * (if (l : ℤ) = k then 1 else 0) +
          (Complex.I / 2) * (if -(l : ℤ) = k then 1 else 0)) := by
  have heq : (fun z : ℝ ↦ (trigInitialProfile L a b z : ℂ)) =
      fun z : ℝ ↦ (∑ l ∈ Finset.range (L + 1), (a l : ℂ) * (Real.cos ((l : ℝ) * z) : ℂ)) +
        ∑ l ∈ Finset.Icc 1 L, (b l : ℂ) * (Real.sin ((l : ℝ) * z) : ℂ) :=
    funext fun z ↦ by simp [trigInitialProfile_def]
  have hc : ∀ l ∈ Finset.range (L + 1),
      IntervalIntegrable (fun z : ℝ ↦ (a l : ℂ) * (Real.cos ((l : ℝ) * z) : ℂ))
        volume 0 (2 * Real.pi) := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hs : ∀ l ∈ Finset.Icc 1 L,
      IntervalIntegrable (fun z : ℝ ↦ (b l : ℂ) * (Real.sin ((l : ℝ) * z) : ℂ))
        volume 0 (2 * Real.pi) := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [heq, periodicFourierCoeff_add (intervalIntegrable_finset_sum _ hc)
    (intervalIntegrable_finset_sum _ hs), periodicFourierCoeff_finset_sum _ _ hc,
    periodicFourierCoeff_finset_sum _ _ hs]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_cos_nat])
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_sin_nat])
/-- Zero-frequency Fourier coefficient $\widehat{(u_0)}_0 = a_0$ of `trigInitialProfile L a b`. -/
@[simp] theorem periodicFourierCoeff_trigInitialProfile_zero (L : ℕ) (a b : ℕ → ℝ) :
    periodicFourierCoeff (fun z ↦ (trigInitialProfile L a b z : ℂ)) 0 = (a 0 : ℂ) := by
  rw [periodicFourierCoeff_trigInitialProfile_eq_sum, ← add_zero (a 0 : ℂ)]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro l _ hl0; simp [hl0, show -(l : ℤ) ≠ 0 by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ L)) hmem
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by rw [Finset.mem_Icc] at hl; omega
    simp [hl0, show -(l : ℤ) ≠ 0 by omega]
/-- Positive-frequency Fourier coefficient $\widehat{(u_0)}_k = (a_k - i b_k) / 2$ for
$1 \le k \le L$. -/
theorem periodicFourierCoeff_trigInitialProfile_pos (L : ℕ) (a b : ℕ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    periodicFourierCoeff (fun z ↦ (trigInitialProfile L a b z : ℂ)) (k : ℤ) =
      ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 := by
  rw [periodicFourierCoeff_trigInitialProfile_eq_sum,
    show ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 = (a k : ℂ) / 2 + -Complex.I * (b k : ℂ) / 2
      by ring]
  have hneg : -(k : ℤ) ≠ (k : ℤ) := by omega
  have hne : ∀ l : ℕ, l ≠ k → (l : ℤ) ≠ (k : ℤ) ∧ -(l : ℤ) ≠ (k : ℤ) := fun l hlk ↦
    ⟨by exact_mod_cast hlk, by omega⟩
  congr 1
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [(hne l hlk).1, (hne l hlk).2])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]; simp [hneg]; ring
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [(hne l hlk).1, (hne l hlk).2])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hk1, hkL⟩) hmem)]; simp [hneg]; ring
/-- Negative-frequency Fourier coefficient $\widehat{(u_0)}_{-k} = (a_k + i b_k) / 2$ for
$1 \le k \le L$. -/
theorem periodicFourierCoeff_trigInitialProfile_neg (L : ℕ) (a b : ℕ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    periodicFourierCoeff (fun z ↦ (trigInitialProfile L a b z : ℂ)) (-(k : ℤ)) =
      ((a k : ℂ) + Complex.I * (b k : ℂ)) / 2 := by
  rw [periodicFourierCoeff_ofReal_neg, periodicFourierCoeff_trigInitialProfile_pos L a b hk1 hkL,
    map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]; ring
/-- High-frequency Fourier coefficients of `trigInitialProfile L a b` vanish for $|k| > L$. -/
theorem periodicFourierCoeff_trigInitialProfile_of_gt (L : ℕ) (a b : ℕ → ℝ) {k : ℤ}
    (hk : (L : ℤ) < |k|) :
    periodicFourierCoeff (fun z ↦ (trigInitialProfile L a b z : ℂ)) k = 0 := by
  rw [periodicFourierCoeff_trigInitialProfile_eq_sum]
  have hne : ∀ l : ℕ, l ≤ L → (l : ℤ) ≠ k ∧ -(l : ℤ) ≠ k := fun l hl ↦
    ⟨fun heq ↦ by rw [← heq, abs_of_nonneg (Nat.cast_nonneg l)] at hk; omega,
     fun heq ↦ by rw [← heq, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)] at hk; omega⟩
  rw [Finset.sum_eq_zero fun l hl ↦ by
      obtain ⟨h1, h2⟩ := hne l (by rw [Finset.mem_range] at hl; omega); simp [h1, h2],
    Finset.sum_eq_zero fun l hl ↦ by
      obtain ⟨h1, h2⟩ := hne l (Finset.mem_Icc.mp hl).2; simp [h1, h2], add_zero]
end TrigInitialProfile

/-! ### Complex and real Fourier low-pass filters $\mathcal{P}_M$ -/
section LowPassFilter
private lemma mem_Icc_neg_iff_abs_le {M : ℕ} {j : ℤ} :
    j ∈ Finset.Icc (-(M : ℤ)) M ↔ |j| ≤ (M : ℤ) := by rw [Finset.mem_Icc, abs_le]
private lemma sum_Icc_neg_symm {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    (∑ j ∈ Finset.Icc (-(M : ℤ)) M, f (-j)) = ∑ j ∈ Finset.Icc (-(M : ℤ)) M, f j := by
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j) (fun _ _ ↦ rfl)
/-- Complex Fourier low-pass filter retaining modes $|j| \le M$. -/
noncomputable def lowPassFilter (M : ℕ) (g : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff g j * Complex.exp (Complex.I * (j : ℂ) * z)
theorem lowPassFilter_def (M : ℕ) (g : ℝ → ℂ) (z : ℝ) :
    lowPassFilter M g z = ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      periodicFourierCoeff g j * Complex.exp (Complex.I * (j : ℂ) * z) := rfl
/-- Real-valued Fourier low-pass filter $\mathcal{P}_M[u](z) = \mathrm{Re}(\mathcal{P}_M[u](z))$. -/
noncomputable def lowPassFilterReal (M : ℕ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (lowPassFilter M (fun y ↦ (u y : ℂ)) z).re
theorem lowPassFilterReal_def (M : ℕ) (u : ℝ → ℝ) (z : ℝ) :
    lowPassFilterReal M u z = (lowPassFilter M (fun y ↦ (u y : ℂ)) z).re := rfl
@[simp] theorem lowPassFilter_zero (M : ℕ) (z : ℝ) : lowPassFilter M (fun _ ↦ 0) z = 0 := by
  simp [lowPassFilter_def]
@[simp] theorem lowPassFilterReal_zero (M : ℕ) (z : ℝ) : lowPassFilterReal M (fun _ ↦ 0) z = 0 := by
  simp [lowPassFilterReal_def]
private lemma conj_lowPassFilter_ofReal (M : ℕ) (u : ℝ → ℝ) (z : ℝ) :
    starRingEnd ℂ (lowPassFilter M (fun y ↦ (u y : ℂ)) z) =
      lowPassFilter M (fun y ↦ (u y : ℂ)) z := by
  rw [lowPassFilter_def, map_sum]
  have hterm : ∀ j : ℤ, starRingEnd ℂ (periodicFourierCoeff (fun y ↦ (u y : ℂ)) j *
          Complex.exp (Complex.I * (j : ℂ) * z)) =
        periodicFourierCoeff (fun y ↦ (u y : ℂ)) (-j) *
          Complex.exp (Complex.I * ((-j : ℤ) : ℂ) * z) := fun j ↦ by
    rw [map_mul, ← periodicFourierCoeff_ofReal_neg, ← Complex.exp_conj]; congr 2; simp
  simp_rw [hterm]
  exact sum_Icc_neg_symm M fun k ↦
    periodicFourierCoeff (fun y ↦ (u y : ℂ)) k * Complex.exp (Complex.I * (k : ℂ) * z)
/-- For any real profile $u$, $\mathcal{P}_M[u](z)$ has zero imaginary part everywhere. -/
@[simp] theorem lowPassFilter_ofReal_im (M : ℕ) (u : ℝ → ℝ) (z : ℝ) :
    (lowPassFilter M (fun y ↦ (u y : ℂ)) z).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_lowPassFilter_ofReal M u z)
/-- Coercing `lowPassFilterReal M u z` to $\mathbb{C}$ recovers `lowPassFilter M (u ·) z`. -/
@[simp, grind =] theorem ofReal_lowPassFilterReal (M : ℕ) (u : ℝ → ℝ) (z : ℝ) :
    (lowPassFilterReal M u z : ℂ) = lowPassFilter M (fun y ↦ (u y : ℂ)) z :=
  Complex.conj_eq_iff_re.mp (conj_lowPassFilter_ofReal M u z)
/-- The complex low-pass filter `lowPassFilter M g` is $2\pi$-periodic for every $g$. -/
theorem periodic_lowPassFilter (M : ℕ) (g : ℝ → ℂ) :
    Function.Periodic (lowPassFilter M g) (2 * Real.pi) := fun z ↦ by
  simp only [lowPassFilter_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_int_freq_add_two_pi j z]
/-- The real low-pass filter `lowPassFilterReal M u` is $2\pi$-periodic for every $u$. -/
theorem periodic_lowPassFilterReal (M : ℕ) (u : ℝ → ℝ) :
    Function.Periodic (lowPassFilterReal M u) (2 * Real.pi) := fun z ↦ by
  simp only [lowPassFilterReal_def, periodic_lowPassFilter M (fun y ↦ (u y : ℂ)) z]
/-- The complex low-pass filter `lowPassFilter M g` satisfies `ContDiff ℝ ⊤` for every $g$. -/
theorem contDiff_lowPassFilter (M : ℕ) (g : ℝ → ℂ) : ContDiff ℝ ⊤ (lowPassFilter M g) := by
  unfold lowPassFilter
  exact ContDiff.sum fun _ _ ↦
    contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
/-- The real low-pass filter `lowPassFilterReal M u` satisfies `ContDiff ℝ ⊤` for every $u$. -/
theorem contDiff_lowPassFilterReal (M : ℕ) (u : ℝ → ℝ) : ContDiff ℝ ⊤ (lowPassFilterReal M u) :=
  Complex.reCLM.contDiff.comp (contDiff_lowPassFilter M (fun y ↦ (u y : ℂ)))
/-- Exact Fourier spectrum of `lowPassFilter M g`. -/
@[simp, grind =] theorem periodicFourierCoeff_lowPassFilter (M : ℕ) (g : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff (lowPassFilter M g) k =
      if |k| ≤ (M : ℤ) then periodicFourierCoeff g k else 0 := by
  have hint : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, IntervalIntegrable
        (fun z : ℝ ↦ periodicFourierCoeff g j * Complex.exp (Complex.I * (j : ℂ) * z))
        volume 0 (2 * Real.pi) := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [show lowPassFilter M g = fun z : ℝ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      periodicFourierCoeff g j * Complex.exp (Complex.I * (j : ℂ) * z) from rfl,
    periodicFourierCoeff_finset_sum _ _ hint]
  simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp, mul_ite, mul_one, mul_zero]
  by_cases hk : |k| ≤ (M : ℤ)
  · simp only [hk, ↓reduceIte]; rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hmem; exact absurd (mem_Icc_neg_iff_abs_le.mpr hk) hmem
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ k from fun h ↦ hk (h ▸ mem_Icc_neg_iff_abs_le.mp hj)]
/-- Exact Fourier spectrum of `lowPassFilterReal M u`. -/
theorem periodicFourierCoeff_lowPassFilterReal (M : ℕ) (u : ℝ → ℝ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (lowPassFilterReal M u z : ℂ)) k =
      if |k| ≤ (M : ℤ) then periodicFourierCoeff (fun z ↦ (u z : ℂ)) k else 0 := by
  rw [funext (ofReal_lowPassFilterReal M u), periodicFourierCoeff_lowPassFilter]
/-- Idempotence $\mathcal{P}_M[\mathcal{P}_M[g]] = \mathcal{P}_M[g]$ of `lowPassFilter M`. -/
@[simp, grind =] theorem lowPassFilter_idem (M : ℕ) (g : ℝ → ℂ) :
    lowPassFilter M (lowPassFilter M g) = lowPassFilter M g := by
  funext z; simp only [lowPassFilter_def, periodicFourierCoeff_lowPassFilter]
  exact Finset.sum_congr rfl fun _ hj ↦ by simp [mem_Icc_neg_iff_abs_le.mp hj]
/-- Idempotence $\mathcal{P}_M[\mathcal{P}_M[u]] = \mathcal{P}_M[u]$ of `lowPassFilterReal M`. -/
@[simp, grind =] theorem lowPassFilterReal_idem (M : ℕ) (u : ℝ → ℝ) :
    lowPassFilterReal M (lowPassFilterReal M u) = lowPassFilterReal M u := by
  funext z
  rw [lowPassFilterReal_def, funext (ofReal_lowPassFilterReal M u), lowPassFilter_idem,
    ← lowPassFilterReal_def]
/-- Exact reproduction of `trigInitialProfile L a b` by `lowPassFilterReal M` when $L \le M$. -/
theorem lowPassFilterReal_trigInitialProfile {L M : ℕ} (hLM : L ≤ M) (a b : ℕ → ℝ) :
    lowPassFilterReal M (trigInitialProfile L a b) = trigInitialProfile L a b := by
  have hC : (fun z : ℝ ↦ (lowPassFilterReal M (trigInitialProfile L a b) z : ℂ)) =
      fun z : ℝ ↦ (trigInitialProfile L a b z : ℂ) := by
    refine eq_of_periodic_of_periodicFourierCoeff_eq
      (Complex.continuous_ofReal.comp (contDiff_lowPassFilterReal M _).continuous)
      (Complex.continuous_ofReal.comp (contDiff_trigInitialProfile L a b).continuous)
      (fun z ↦ congr_arg Complex.ofReal (periodic_lowPassFilterReal M _ z))
      (fun z ↦ congr_arg Complex.ofReal (periodic_trigInitialProfile L a b z)) fun k ↦ ?_
    rw [periodicFourierCoeff_lowPassFilterReal]
    by_cases hk : |k| ≤ (M : ℤ)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact (periodicFourierCoeff_trigInitialProfile_of_gt L a b (by omega)).symm
  funext z; exact Complex.ofReal_inj.mp (congr_fun hC z)
/-- Pointwise derivative of `lowPassFilter M g` as a finite mode sum. -/
theorem hasDerivAt_lowPassFilter (M : ℕ) (g : ℝ → ℂ) (z : ℝ) :
    HasDerivAt (lowPassFilter M g) (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      Complex.I * (j : ℂ) * periodicFourierCoeff g j *
        Complex.exp (Complex.I * (j : ℂ) * z)) z := by
  unfold lowPassFilter
  exact HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_exp_int_freq j z).const_mul (periodicFourierCoeff g j)).congr_deriv (by ring)
/-- Commutation $\partial_z (\mathcal{P}_M[g])(z) = \mathcal{P}_M[\partial_z g](z)$ on $C^1$
$2\pi$-periodic complex profiles. -/
theorem deriv_lowPassFilter (M : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (z : ℝ) :
    deriv (lowPassFilter M g) z = lowPassFilter M (deriv g) z := by
  rw [(hasDerivAt_lowPassFilter M g z).deriv, lowPassFilter_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [periodicFourierCoeff_deriv hg hper j]
/-- Commutation $\partial_z (\mathcal{P}_M[u])(z) = \mathcal{P}_M[\partial_z u](z)$ on $C^1$
$2\pi$-periodic real profiles. -/
theorem deriv_lowPassFilterReal (M : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : Function.Periodic u (2 * Real.pi)) (z : ℝ) :
    deriv (lowPassFilterReal M u) z = lowPassFilterReal M (deriv u) z := by
  have hreal_d : HasDerivAt (fun y : ℝ ↦ (lowPassFilterReal M u y : ℂ))
      (Complex.ofReal (deriv (lowPassFilterReal M u) z)) z :=
    (((contDiff_lowPassFilterReal M u).of_le (by simp) :
      ContDiff ℝ 1 (lowPassFilterReal M u)).differentiable one_ne_zero z).hasDerivAt.ofReal_comp
  rw [funext (ofReal_lowPassFilterReal M u)] at hreal_d
  have hre_eq : deriv (lowPassFilterReal M u) z =
      (deriv (lowPassFilter M (fun y ↦ (u y : ℂ))) z).re := by
    simpa only [Complex.ofReal_re] using congr_arg Complex.re hreal_d.deriv.symm
  have hg : ContDiff ℝ 1 (fun y : ℝ ↦ (u y : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  rw [hre_eq, deriv_lowPassFilter M hg (fun y ↦ congr_arg Complex.ofReal (hper y)) z,
    show deriv (fun y : ℝ ↦ (u y : ℂ)) = fun y : ℝ ↦ Complex.ofReal (deriv u y) from
      funext fun y ↦ ((hu.differentiable one_ne_zero y).hasDerivAt.ofReal_comp).deriv,
    ← lowPassFilterReal_def]
private lemma integral_mul_lowPassFilter_eq_sum (M : ℕ) {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), f z * lowPassFilter M g z =
      (2 * Real.pi : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        periodicFourierCoeff f (-j) * periodicFourierCoeff g j := by
  have heq : (fun z : ℝ ↦ f z * lowPassFilter M g z) = fun z : ℝ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      periodicFourierCoeff g j * (Complex.exp (Complex.I * (j : ℂ) * z) * f z) := by
    funext z; rw [lowPassFilter_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, IntervalIntegrable
        (fun z : ℝ ↦ periodicFourierCoeff g j * (Complex.exp (Complex.I * (j : ℂ) * z) * f z))
        volume 0 (2 * Real.pi) := fun j _ ↦ by
    have hexp_c : Continuous (fun z : ℝ ↦ Complex.exp (Complex.I * (j : ℂ) * z)) := by fun_prop
    exact (hf.continuousOn_mul hexp_c.continuousOn).const_mul _
  rw [heq, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hint_eq : (∫ z in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (j : ℂ) * z) * f z) =
      (2 * Real.pi : ℂ) * periodicFourierCoeff f (-j) := by
    rw [show (fun z : ℝ ↦ Complex.exp (Complex.I * (j : ℂ) * z) * f z) =
      fun z : ℝ ↦ Complex.exp (-Complex.I * ((-j : ℤ) : ℂ) * z) * f z from
        funext fun z ↦ by congr 2; push_cast; ring,
      periodicFourierCoeff_eq_integral f (-j)]; field_simp [hpi]
  rw [hint_eq]; ring
/-- $L^2([0, 2\pi])$ self-adjointness of `lowPassFilterReal M` on interval-integrable profiles. -/
theorem integral_mul_lowPassFilterReal (M : ℕ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 (2 * Real.pi))
    (hv : IntervalIntegrable v volume 0 (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), u z * lowPassFilterReal M v z =
      ∫ z in (0 : ℝ)..(2 * Real.pi), lowPassFilterReal M u z * v z := by
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
  have huC : IntervalIntegrable (fun z : ℝ ↦ (u z : ℂ)) volume 0 (2 * Real.pi) :=
    ⟨Complex.ofRealCLM.integrable_comp hu.1, Complex.ofRealCLM.integrable_comp hu.2⟩
  have hvC : IntervalIntegrable (fun z : ℝ ↦ (v z : ℂ)) volume 0 (2 * Real.pi) :=
    ⟨Complex.ofRealCLM.integrable_comp hv.1, Complex.ofRealCLM.integrable_comp hv.2⟩
  have hlhs : (∫ z in (0 : ℝ)..(2 * Real.pi), ((u z * lowPassFilterReal M v z : ℝ) : ℂ)) =
      ∫ z in (0 : ℝ)..(2 * Real.pi), (u z : ℂ) * lowPassFilter M (fun y ↦ (v y : ℂ)) z :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [Complex.ofReal_mul, ofReal_lowPassFilterReal]
  have hrhs : (∫ z in (0 : ℝ)..(2 * Real.pi), ((lowPassFilterReal M u z * v z : ℝ) : ℂ)) =
      ∫ z in (0 : ℝ)..(2 * Real.pi), (v z : ℂ) * lowPassFilter M (fun y ↦ (u y : ℂ)) z :=
    intervalIntegral.integral_congr fun z _ ↦ by
      rw [Complex.ofReal_mul, ofReal_lowPassFilterReal, mul_comm]
  rw [hlhs, hrhs, integral_mul_lowPassFilter_eq_sum M huC, integral_mul_lowPassFilter_eq_sum M hvC]
  congr 1
  rw [← sum_Icc_neg_symm M (fun j ↦
    periodicFourierCoeff (fun z ↦ (v z : ℂ)) (-j) * periodicFourierCoeff (fun z ↦ (u z : ℂ)) j)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_neg, mul_comm]
end LowPassFilter

/-! ### Hilbert-space $L^2(\mathbb{T}_{2\pi})$ orthogonal projection and best approximation -/
section HilbertProjectionL2
/-- Finite-dimensional subspace of $L^2(\mathbb{T}_{2\pi})$ spanned by `fourierLp 2 j` for
$|j| \le M$. -/
noncomputable def resolvedModeSubspace (M : ℕ) :
    Submodule ℂ (Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :=
  Submodule.span ℂ
    ((fun j : ℤ ↦ fourierLp (T := 2 * Real.pi) 2 j) '' (Finset.Icc (-(M : ℤ)) M : Set ℤ))
theorem resolvedModeSubspace_def (M : ℕ) : resolvedModeSubspace M = Submodule.span ℂ
      ((fun j : ℤ ↦ fourierLp (T := 2 * Real.pi) 2 j) '' (Finset.Icc (-(M : ℤ)) M : Set ℤ)) := rfl
/-- Every Fourier mode `fourierLp 2 j` with $|j| \le M$ belongs to `resolvedModeSubspace M`. -/
theorem fourierLp_mem_resolvedModeSubspace {M : ℕ} {j : ℤ} (hj : |j| ≤ (M : ℤ)) :
    fourierLp (T := 2 * Real.pi) 2 j ∈ resolvedModeSubspace M :=
  Submodule.subset_span ⟨j, Finset.mem_coe.mpr (mem_Icc_neg_iff_abs_le.mpr hj), rfl⟩
/-- Finite-dimensionality of `resolvedModeSubspace M` over $\mathbb{C}$. -/
instance instFiniteDimensionalResolvedModeSubspace (M : ℕ) :
    FiniteDimensional ℂ (resolvedModeSubspace M) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.Icc (-(M : ℤ)) M).finite_toSet.image _)
/-- Existence of the Hilbert-space orthogonal projection onto `resolvedModeSubspace M`. -/
instance instHasOrthogonalProjectionResolvedModeSubspace (M : ℕ) :
    (resolvedModeSubspace M).HasOrthogonalProjection := inferInstance
/-- Orthogonal projection $\mathcal{P}_M : L^2(\mathbb{T}_{2\pi}) \to L^2(\mathbb{T}_{2\pi})$ onto
`resolvedModeSubspace M` via `Submodule.starProjection`. -/
noncomputable def lowPassProjL2 (M : ℕ) :
    Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) :=
  (resolvedModeSubspace M).starProjection
theorem lowPassProjL2_def (M : ℕ) : lowPassProjL2 M = (resolvedModeSubspace M).starProjection := rfl
@[simp] theorem lowPassProjL2_mem (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    lowPassProjL2 M u ∈ resolvedModeSubspace M :=
  Submodule.starProjection_apply_mem (resolvedModeSubspace M) u
@[simp] theorem lowPassProjL2_eq_self_iff (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    lowPassProjL2 M u = u ↔ u ∈ resolvedModeSubspace M := Submodule.starProjection_eq_self_iff
/-- Explicit mode-sum expansion $\mathcal{P}_M u = \sum_{|j| \le M} \widehat{u}_j e_j$. -/
theorem lowPassProjL2_apply_eq_sum (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    lowPassProjL2 M u =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff u j • fourierLp (T := 2 * Real.pi) 2 j := by
  set s : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) :=
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff u j • fourierLp (T := 2 * Real.pi) 2 j
  have hs_mem : s ∈ resolvedModeSubspace M := Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (fourierLp_mem_resolvedModeSubspace (mem_Icc_neg_iff_abs_le.mp hj))
  rw [lowPassProjL2_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hs_mem fun w hw ↦ ?_
  rw [resolvedModeSubspace_def] at hw
  induction hw using Submodule.span_induction with
  | mem w hw_img =>
    rcases hw_img with ⟨k, hk_set, rfl⟩
    have hk : k ∈ Finset.Icc (-(M : ℤ)) M := Finset.mem_coe.mp hk_set
    have hu_in : inner ℂ u (fourierLp (T := 2 * Real.pi) 2 k) = starRingEnd ℂ (fourierCoeff u k) :=
      by rw [← inner_conj_symm, ← fourierBasis_repr (T := 2 * Real.pi) u k,
        HilbertBasis.repr_apply_apply, coe_fourierBasis]
    have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi))
    have hs_in : inner ℂ s (fourierLp (T := 2 * Real.pi) 2 k) = starRingEnd ℂ (fourierCoeff u k) :=
      by
      simp only [s, sum_inner, inner_smul_left, horth, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hmem; exact absurd hk hmem
    rw [inner_sub_left, hu_in, hs_in, sub_self]
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
/-- Idempotence $\mathcal{P}_M(\mathcal{P}_M u) = \mathcal{P}_M u$ of `lowPassProjL2 M`. -/
@[simp, grind =] theorem lowPassProjL2_idem (M : ℕ)
    (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    lowPassProjL2 M (lowPassProjL2 M u) = lowPassProjL2 M u :=
  (lowPassProjL2_eq_self_iff M (lowPassProjL2 M u)).mpr (lowPassProjL2_mem M u)
@[simp] theorem lowPassProjL2_comp_self (M : ℕ) :
    lowPassProjL2 M ∘L lowPassProjL2 M = lowPassProjL2 M :=
  ContinuousLinearMap.ext (lowPassProjL2_idem M)
/-- Hilbert-space self-adjointness of `lowPassProjL2 M`. -/
theorem inner_lowPassProjL2_left_eq_right (M : ℕ)
    (u v : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    inner ℂ (lowPassProjL2 M u) v = inner ℂ u (lowPassProjL2 M v) :=
  Submodule.inner_starProjection_left_eq_right (resolvedModeSubspace M) u v
/-- Norm contractivity $\|\mathcal{P}_M u\|_{L^2} \le \|u\|_{L^2}$ of `lowPassProjL2 M`. -/
theorem norm_lowPassProjL2_le (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    ‖lowPassProjL2 M u‖ ≤ ‖u‖ := by
  have hpyth := (resolvedModeSubspace M).norm_sq_eq_add_norm_sq_starProjection u
  rw [← lowPassProjL2_def] at hpyth
  have hsq : ‖lowPassProjL2 M u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖(resolvedModeSubspace M)ᗮ.starProjection u‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by simpa only [sq] using hsq)
/-- **Pythagorean identity** in $L^2(\mathbb{T}_{2\pi})$ for $v$ in `resolvedModeSubspace M`. -/
theorem norm_sub_sq_eq_lowPassProjL2 (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)))
    {v : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))} (hv : v ∈ resolvedModeSubspace M) :
    ‖u - v‖ ^ 2 = ‖u - lowPassProjL2 M u‖ ^ 2 + ‖lowPassProjL2 M u - v‖ ^ 2 := by
  have horth : inner ℂ (u - lowPassProjL2 M u) (lowPassProjL2 M u - v) = 0 :=
    Submodule.starProjection_inner_eq_zero u _ (Submodule.sub_mem _ (lowPassProjL2_mem M u) hv)
  rw [(sub_add_sub_cancel u (lowPassProjL2 M u) v).symm]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
/-- **Best $L^2$ approximation theorem**: `lowPassProjL2 M u` minimizes $\|u - v\|_{L^2}$ over
`resolvedModeSubspace M`. -/
theorem norm_sub_lowPassProjL2_le (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)))
    {v : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))} (hv : v ∈ resolvedModeSubspace M) :
    ‖u - lowPassProjL2 M u‖ ≤ ‖u - v‖ := by
  have hpyth := norm_sub_sq_eq_lowPassProjL2 M u hv
  have hsq : ‖u - lowPassProjL2 M u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    linarith [sq_nonneg ‖lowPassProjL2 M u - v‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (u - v)) (by simpa only [sq] using hsq)
/-- **Strict $L^2$ optimality**: $\|u - \mathcal{P}_M u\|_{L^2} < \|u - v\|_{L^2}$ for every
$v \in \mathrm{resolvedModeSubspace}(M)$ with $v \ne \mathcal{P}_M u$. -/
theorem norm_sub_lowPassProjL2_lt (M : ℕ) (u : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)))
    {v : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))} (hv : v ∈ resolvedModeSubspace M)
    (hne : v ≠ lowPassProjL2 M u) : ‖u - lowPassProjL2 M u‖ < ‖u - v‖ := by
  have hpyth := norm_sub_sq_eq_lowPassProjL2 M u hv
  have hpos : 0 < ‖lowPassProjL2 M u - v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (u - v)) (by linarith)
end HilbertProjectionL2

/-! ### Divergence-form viscous Burgers, ML surrogate, and low-pass stabilized system -/
section StabilizedBurgersSystem
private lemma hasDerivAt_neg_half_sq {u : ℝ → ℝ} {z : ℝ} (hu : DifferentiableAt ℝ u z) :
    HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2) (-u z * deriv u z) z := by
  rw [show (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2) = fun y ↦ -(1 / 2 : ℝ) * (u y * u y) from
    funext fun _ ↦ by ring]
  exact ((hu.hasDerivAt.mul hu.hasDerivAt).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
private lemma integral_deriv_periodic_eq_zero {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), deriv F z = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun z _ ↦ hF.differentiable one_ne_zero z)
    ((hF.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi)),
    show F (2 * Real.pi) = F 0 by simpa using hper 0, sub_self]
private lemma integral_periodic_ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), u z * deriv v z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), deriv u z * v z := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ ↦ (hu.differentiable one_ne_zero z).hasDerivAt)
    (fun z _ ↦ (hv.differentiable one_ne_zero z).hasDerivAt)
    ((hu.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))
    ((hv.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))
  rw [show u (2 * Real.pi) = u 0 by simpa using hu_per 0,
    show v (2 * Real.pi) = v 0 by simpa using hv_per 0, sub_self, zero_sub] at hibp
  exact hibp
/-- Divergence-form spatial right-hand side of the one-dimensional viscous Burgers equation. -/
noncomputable def burgersDivergenceRhs (ν : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2) z + ν * deriv (deriv u) z
theorem burgersDivergenceRhs_def (ν : ℝ) (u : ℝ → ℝ) (z : ℝ) : burgersDivergenceRhs ν u z =
      deriv (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2) z + ν * deriv (deriv u) z := rfl
/-- For $u$ differentiable at $z$, `burgersDivergenceRhs ν u z = -u z * deriv u z + ν * u''(z)`. -/
theorem burgersDivergenceRhs_eq {ν : ℝ} {u : ℝ → ℝ} {z : ℝ} (hu : DifferentiableAt ℝ u z) :
    burgersDivergenceRhs ν u z = -u z * deriv u z + ν * deriv (deriv u) z := by
  rw [burgersDivergenceRhs_def, (hasDerivAt_neg_half_sq hu).deriv]
/-- Agreement of `burgersDivergenceRhs ν u z` with `TauCeti.PDE.viscousBurgersSpatialOp ν u z`. -/
theorem burgersDivergenceRhs_eq_viscousBurgersSpatialOp {ν : ℝ} {u : ℝ → ℝ} {z : ℝ}
    (hu : DifferentiableAt ℝ u z) :
    burgersDivergenceRhs ν u z = TauCeti.PDE.viscousBurgersSpatialOp ν u z := by
  rw [burgersDivergenceRhs_eq hu, TauCeti.PDE.viscousBurgersSpatialOp_apply]; ring
/-- Spatial flux $-\frac{1}{2} w(z)^2 + \nu \mathcal{N}[w](z)$ of the PDE–ML surrogate system. -/
noncomputable def mlSurrogateFlux (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (w z) ^ 2 + ν * 𝒩 w z
theorem mlSurrogateFlux_def (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (w : ℝ → ℝ) (z : ℝ) :
    mlSurrogateFlux ν 𝒩 w z = -(1 / 2 : ℝ) * (w z) ^ 2 + ν * 𝒩 w z := rfl
/-- Spatial right-hand side $\partial_z(-\frac{1}{2} w(z)^2 + \nu \mathcal{N}[w](z))$ of the
divergence-form PDE–ML surrogate system. -/
noncomputable def mlSurrogateRhs (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (mlSurrogateFlux ν 𝒩 w) z
theorem mlSurrogateRhs_def (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (w : ℝ → ℝ) (z : ℝ) :
    mlSurrogateRhs ν 𝒩 w z = deriv (mlSurrogateFlux ν 𝒩 w) z := rfl
/-- Exact recovery of `burgersDivergenceRhs` when $\mathcal{N} = \mathrm{deriv}$. -/
theorem mlSurrogateRhs_deriv_eq_burgersDivergenceRhs (ν : ℝ) {w : ℝ → ℝ} {z : ℝ}
    (hw : DifferentiableAt ℝ w z) (hw' : DifferentiableAt ℝ (deriv w) z) :
    mlSurrogateRhs ν deriv w z = burgersDivergenceRhs ν w z := by
  have hd : HasDerivAt (mlSurrogateFlux ν deriv w) (-w z * deriv w z + ν * deriv (deriv w) z) z :=
    (hasDerivAt_neg_half_sq hw).add (hw'.hasDerivAt.const_mul ν)
  rw [mlSurrogateRhs_def, hd.deriv, burgersDivergenceRhs_eq hw]
/-- Low-pass filtered spatial flux
$-\frac{1}{2} \mathcal{P}_M[\varphi^2](z) + \nu \mathcal{P}_M[\mathcal{N}[\varphi]](z)$. -/
noncomputable def stabilizedSurrogateFlux (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * lowPassFilterReal M (fun y ↦ (φ y) ^ 2) z + ν * lowPassFilterReal M (𝒩 φ) z
theorem stabilizedSurrogateFlux_def (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    stabilizedSurrogateFlux M ν 𝒩 φ z = -(1 / 2 : ℝ) * lowPassFilterReal M (fun y ↦ (φ y) ^ 2) z +
        ν * lowPassFilterReal M (𝒩 φ) z := rfl
/-- Spatial right-hand side
$\partial_z(-\frac{1}{2} \mathcal{P}_M[\varphi^2] + \nu \mathcal{P}_M[\mathcal{N}[\varphi]])(z)$
of the low-pass stabilized PDE–ML system. -/
noncomputable def stabilizedSurrogateRhs (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (z : ℝ) : ℝ := deriv (stabilizedSurrogateFlux M ν 𝒩 φ) z
theorem stabilizedSurrogateRhs_def (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    stabilizedSurrogateRhs M ν 𝒩 φ z = deriv (stabilizedSurrogateFlux M ν 𝒩 φ) z := rfl
/-- Unconditional $2\pi$-periodicity of `stabilizedSurrogateFlux M ν 𝒩 φ`. -/
theorem periodic_stabilizedSurrogateFlux (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    Function.Periodic (stabilizedSurrogateFlux M ν 𝒩 φ) (2 * Real.pi) := fun z ↦ by
  simp only [stabilizedSurrogateFlux_def, periodic_lowPassFilterReal M _ z]
/-- Unconditional smoothness (`ContDiff ℝ ⊤`) of `stabilizedSurrogateFlux M ν 𝒩 φ`. -/
theorem contDiff_stabilizedSurrogateFlux (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    ContDiff ℝ ⊤ (stabilizedSurrogateFlux M ν 𝒩 φ) :=
  (contDiff_const.mul (contDiff_lowPassFilterReal M _)).add
    (contDiff_const.mul (contDiff_lowPassFilterReal M _))
/-- Unconditional $2\pi$-periodicity of `stabilizedSurrogateRhs M ν 𝒩 φ`. -/
theorem periodic_stabilizedSurrogateRhs (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    Function.Periodic (stabilizedSurrogateRhs M ν 𝒩 φ) (2 * Real.pi) :=
  (periodic_stabilizedSurrogateFlux M ν 𝒩 φ).deriv
/-- Unconditional smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `stabilizedSurrogateRhs M ν 𝒩 φ`. -/
theorem contDiff_stabilizedSurrogateRhs (M : ℕ) (ν : ℝ) (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stabilizedSurrogateRhs M ν 𝒩 φ) :=
  ((contDiff_stabilizedSurrogateFlux M ν 𝒩 φ).of_le le_top).deriv'
/-- **Mean conservation of divergence-form ML surrogates** for any $C^1$ $2\pi$-periodic flux. -/
theorem integral_mlSurrogateRhs_eq_zero {ν : ℝ} {𝒩 : (ℝ → ℝ) → ℝ → ℝ} {w : ℝ → ℝ}
    (hflux : ContDiff ℝ 1 (mlSurrogateFlux ν 𝒩 w))
    (hper : Function.Periodic (mlSurrogateFlux ν 𝒩 w) (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), mlSurrogateRhs ν 𝒩 w z = 0 :=
  integral_deriv_periodic_eq_zero hflux hper
/-- **Unconditional mean conservation** of the low-pass stabilized PDE–ML system. -/
@[simp, grind =] theorem integral_stabilizedSurrogateRhs_eq_zero (M : ℕ) (ν : ℝ)
    (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), stabilizedSurrogateRhs M ν 𝒩 φ z = 0 :=
  integral_deriv_periodic_eq_zero ((contDiff_stabilizedSurrogateFlux M ν 𝒩 φ).of_le (by simp))
    (periodic_stabilizedSurrogateFlux M ν 𝒩 φ)
/-- **Spectral confinement**: all Fourier modes $|k| > M$ of `stabilizedSurrogateRhs M ν 𝒩 φ`
vanish identically. -/
theorem periodicFourierCoeff_stabilizedSurrogateRhs_of_gt (M : ℕ) (ν : ℝ)
    (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) {k : ℤ} (hk : (M : ℤ) < |k|) :
    periodicFourierCoeff (fun z ↦ (stabilizedSurrogateRhs M ν 𝒩 φ z : ℂ)) k = 0 := by
  have hflux1 : ContDiff ℝ 1 (stabilizedSurrogateFlux M ν 𝒩 φ) :=
    (contDiff_stabilizedSurrogateFlux M ν 𝒩 φ).of_le (by simp)
  have hint1 : IntervalIntegrable
      (fun z : ℝ ↦ -(1 / 2 : ℂ) * (lowPassFilterReal M (fun y ↦ (φ y) ^ 2) z : ℂ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (continuous_const.mul (Complex.continuous_ofReal.comp
      (contDiff_lowPassFilterReal M _).continuous)) _ _
  have hint2 : IntervalIntegrable
      (fun z : ℝ ↦ (ν : ℂ) * (lowPassFilterReal M (𝒩 φ) z : ℂ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (continuous_const.mul (Complex.continuous_ofReal.comp
      (contDiff_lowPassFilterReal M _).continuous)) _ _
  rw [show (fun z : ℝ ↦ (stabilizedSurrogateRhs M ν 𝒩 φ z : ℂ)) =
      fun z : ℝ ↦ Complex.ofReal (deriv (stabilizedSurrogateFlux M ν 𝒩 φ) z) from rfl,
    periodicFourierCoeff_ofReal_deriv hflux1 (periodic_stabilizedSurrogateFlux M ν 𝒩 φ) k,
    show (fun z : ℝ ↦ (stabilizedSurrogateFlux M ν 𝒩 φ z : ℂ)) =
      fun z : ℝ ↦ (-(1 / 2 : ℂ) * (lowPassFilterReal M (fun y ↦ (φ y) ^ 2) z : ℂ)) +
        ((ν : ℂ) * (lowPassFilterReal M (𝒩 φ) z : ℂ)) from
      funext fun z ↦ by simp [stabilizedSurrogateFlux_def],
    periodicFourierCoeff_add hint1 hint2, periodicFourierCoeff_const_mul,
    periodicFourierCoeff_const_mul, periodicFourierCoeff_lowPassFilterReal,
    periodicFourierCoeff_lowPassFilterReal]
  simp [not_le.mpr hk]
/-- Spectral fixed-point invariance of `stabilizedSurrogateRhs` under `lowPassFilterReal M`. -/
@[simp, grind =] theorem lowPassFilterReal_stabilizedSurrogateRhs (M : ℕ) (ν : ℝ)
    (𝒩 : (ℝ → ℝ) → ℝ → ℝ) (φ : ℝ → ℝ) :
    lowPassFilterReal M (stabilizedSurrogateRhs M ν 𝒩 φ) = stabilizedSurrogateRhs M ν 𝒩 φ := by
  have hC : (fun z : ℝ ↦ (lowPassFilterReal M (stabilizedSurrogateRhs M ν 𝒩 φ) z : ℂ)) =
      fun z : ℝ ↦ (stabilizedSurrogateRhs M ν 𝒩 φ z : ℂ) := by
    refine eq_of_periodic_of_periodicFourierCoeff_eq
      (Complex.continuous_ofReal.comp (contDiff_lowPassFilterReal M _).continuous)
      (Complex.continuous_ofReal.comp (contDiff_stabilizedSurrogateRhs M ν 𝒩 φ).continuous)
      (fun z ↦ congr_arg Complex.ofReal (periodic_lowPassFilterReal M _ z))
      (fun z ↦ congr_arg Complex.ofReal (periodic_stabilizedSurrogateRhs M ν 𝒩 φ z)) fun k ↦ ?_
    rw [periodicFourierCoeff_lowPassFilterReal]
    by_cases hk : |k| ≤ (M : ℤ)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact (periodicFourierCoeff_stabilizedSurrogateRhs_of_gt M ν 𝒩 φ (not_le.mp hk)).symm
  funext z; exact Complex.ofReal_inj.mp (congr_fun hC z)
private lemma bandLimited_contDiff {M : ℕ} {φ : ℝ → ℝ} (hφ : lowPassFilterReal M φ = φ) :
    ContDiff ℝ ⊤ φ := hφ ▸ contDiff_lowPassFilterReal M φ
private lemma bandLimited_periodic {M : ℕ} {φ : ℝ → ℝ} (hφ : lowPassFilterReal M φ = φ) :
    Function.Periodic φ (2 * Real.pi) := hφ ▸ periodic_lowPassFilterReal M φ
private lemma lowPassFilterReal_deriv_of_bandLimited {M : ℕ} {φ : ℝ → ℝ}
    (hφ : lowPassFilterReal M φ = φ) : lowPassFilterReal M (deriv φ) = deriv φ :=
  funext fun z ↦ by
    rw [← deriv_lowPassFilterReal M ((bandLimited_contDiff hφ).of_le (by simp))
      (bandLimited_periodic hφ) z, hφ]
/-- **Galerkin convective energy cancellation** for any $M$-band-limited profile $\varphi$. -/
theorem integral_convective_stabilizedSurrogate_eq_zero {M : ℕ} {φ : ℝ → ℝ}
    (hφ : lowPassFilterReal M φ = φ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi),
      φ z * deriv (fun y ↦ -(1 / 2 : ℝ) * lowPassFilterReal M (fun s ↦ (φ s) ^ 2) y) z = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := (bandLimited_contDiff hφ).of_le (by simp)
  have hφ_per : Function.Periodic φ (2 * Real.pi) := bandLimited_periodic hφ
  set F : ℝ → ℝ := lowPassFilterReal M (fun s ↦ (φ s) ^ 2)
  have hF1 : ContDiff ℝ 1 F := (contDiff_lowPassFilterReal M _).of_le (by simp)
  have hrew : (fun z : ℝ ↦ φ z * deriv (fun y ↦ -(1 / 2 : ℝ) * F y) z) =
      fun z : ℝ ↦ -(1 / 2 : ℝ) * (φ z * deriv F z) := funext fun z ↦ by
    rw [((hF1.differentiable one_ne_zero z).hasDerivAt.const_mul (-(1 / 2 : ℝ))).deriv]; ring
  have hsq_int : IntervalIntegrable (fun s : ℝ ↦ (φ s) ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hadj := integral_mul_lowPassFilterReal M
    ((hφ1.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi)) hsq_int
  rw [lowPassFilterReal_deriv_of_bandLimited hφ] at hadj
  have hcubic_d : ∀ z ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * (φ y) ^ 3) (deriv φ z * (φ z) ^ 2) z := fun z _ ↦ by
    have hd := (hφ1.differentiable one_ne_zero z).hasDerivAt
    rw [show (fun y : ℝ ↦ (1 / 3 : ℝ) * (φ y) ^ 3) =
      fun y ↦ (1 / 3 : ℝ) * (φ y * (φ y * φ y)) from funext fun _ ↦ by ring]
    exact ((hd.mul (hd.mul hd)).const_mul (1 / 3 : ℝ)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  have hcubic_int : (∫ z in (0 : ℝ)..(2 * Real.pi), deriv φ z * (φ z) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcubic_d
      (Continuous.intervalIntegrable
        ((hφ1.continuous_deriv le_rfl).mul (by fun_prop)) 0 (2 * Real.pi)),
      show φ (2 * Real.pi) = φ 0 by simpa using hφ_per 0, sub_self]
  rw [hrew, intervalIntegral.integral_const_mul,
    integral_periodic_ibp hφ1 hF1 hφ_per (periodic_lowPassFilterReal M _),
    show F = lowPassFilterReal M (fun s ↦ (φ s) ^ 2) from rfl, hadj, hcubic_int]; ring
/-- **Galerkin viscous Burgers $L^2$ energy dissipation**: when $\mathcal{N} = \mathrm{deriv}$,
every $M$-band-limited profile $\varphi$ satisfies
$\int_0^{2\pi} \varphi(z) \, \mathrm{stabilizedSurrogateRhs}(M, \nu, \mathrm{deriv}, \varphi)(z)\,dz
= -\nu \int_0^{2\pi} (\varphi'(z))^2\,dz$. -/
theorem integral_mul_stabilizedSurrogateRhs_deriv {M : ℕ} (ν : ℝ) {φ : ℝ → ℝ}
    (hφ : lowPassFilterReal M φ = φ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), φ z * stabilizedSurrogateRhs M ν deriv φ z =
      -ν * ∫ z in (0 : ℝ)..(2 * Real.pi), (deriv φ z) ^ 2 := by
  have hφ2 : ContDiff ℝ (1 + 1) φ := (bandLimited_contDiff hφ).of_le le_top
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by simp)
  have hφ'1 : ContDiff ℝ 1 (deriv φ) := hφ2.deriv'
  have hφ_per : Function.Periodic φ (2 * Real.pi) := bandLimited_periodic hφ
  set G : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * lowPassFilterReal M (fun s ↦ (φ s) ^ 2) y
  have hG1 : ContDiff ℝ 1 G := (contDiff_const.mul (contDiff_lowPassFilterReal M _)).of_le (by simp)
  have hflux_eq : stabilizedSurrogateFlux M ν deriv φ = fun y ↦ G y + ν * deriv φ y :=
    funext fun y ↦ by rw [stabilizedSurrogateFlux_def, lowPassFilterReal_deriv_of_bandLimited hφ]
  have hrhs_eq : ∀ z : ℝ,
      stabilizedSurrogateRhs M ν deriv φ z = deriv G z + ν * deriv (deriv φ) z := fun z ↦ by
    rw [stabilizedSurrogateRhs_def, hflux_eq]
    exact (((hG1.differentiable one_ne_zero z).hasDerivAt).add
      (((hφ'1.differentiable one_ne_zero z).hasDerivAt).const_mul ν)).deriv
  have hint_c : IntervalIntegrable (fun z ↦ φ z * deriv G z) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (hφ1.continuous.mul (hG1.continuous_deriv le_rfl)) _ _
  have hint_v :
      IntervalIntegrable (fun z ↦ ν * (φ z * deriv (deriv φ) z)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (continuous_const.mul (hφ1.continuous.mul (hφ'1.continuous_deriv le_rfl))) _ _
  rw [show (fun z : ℝ ↦ φ z * stabilizedSurrogateRhs M ν deriv φ z) =
      fun z : ℝ ↦ φ z * deriv G z + ν * (φ z * deriv (deriv φ) z) from
      funext fun z ↦ by rw [hrhs_eq z]; ring,
    intervalIntegral.integral_add hint_c hint_v,
    integral_convective_stabilizedSurrogate_eq_zero hφ, zero_add,
    intervalIntegral.integral_const_mul, integral_periodic_ibp hφ1 hφ'1 hφ_per hφ_per.deriv,
    show (fun x : ℝ ↦ deriv φ x * deriv φ x) = fun x : ℝ ↦ (deriv φ x) ^ 2 from
      funext fun x ↦ (sq (deriv φ x)).symm]; ring
/-- Nonpositivity of the Galerkin $L^2$ energy rate for $\nu \ge 0$ on $M$-band-limited profiles. -/
theorem integral_mul_stabilizedSurrogateRhs_deriv_nonpos {M : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    {φ : ℝ → ℝ} (hφ : lowPassFilterReal M φ = φ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), φ z * stabilizedSurrogateRhs M ν deriv φ z ≤ 0 := by
  rw [integral_mul_stabilizedSurrogateRhs_deriv ν hφ]
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..(2 * Real.pi), (deriv φ z) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  nlinarith

/-! ### Concrete $u_0(z) = \sin z$ benchmark witness -/
private lemma sin_sq_eq_trigInitialProfile_two : (fun y : ℝ ↦ (Real.sin y) ^ 2) =
      trigInitialProfile 2 (fun l ↦ if l = 0 then 1 / 2 else if l = 2 then -1 / 2 else 0)
        (fun _ ↦ 0) := by
  funext y
  have hc2 : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [trigInitialProfile_def]; simp [Finset.sum_range_succ]; linarith
/-- Exact reproduction $\mathcal{P}_M[\sin] = \sin$ of $u_0(z) = \sin z$ for every $M \ge 1$. -/
theorem lowPassFilterReal_sin {M : ℕ} (hM : 1 ≤ M) : lowPassFilterReal M Real.sin = Real.sin := by
  have hsin : Real.sin = trigInitialProfile 1 (fun _ ↦ 0) (fun l ↦ if l = 1 then 1 else 0) := by
    funext z; simp [trigInitialProfile_def]
  conv_lhs => rw [hsin]
  rw [lowPassFilterReal_trigInitialProfile hM, ← hsin]
/-- At cutoff $M = 1$, the second harmonic $\cos(2 z)$ of $(\sin z)^2$ is filtered out, leaving
$\mathrm{stabilizedSurrogateRhs}(1, \nu, \mathrm{deriv}, \sin)(z) = -\nu \sin z$. -/
theorem stabilizedSurrogateRhs_sin_one (ν : ℝ) (z : ℝ) :
    stabilizedSurrogateRhs 1 ν deriv Real.sin z = -ν * Real.sin z := by
  set a₂ : ℕ → ℝ := fun l ↦ if l = 0 then 1 / 2 else if l = 2 then -1 / 2 else 0
  have hcoe : (fun s : ℝ ↦ Complex.ofReal ((Real.sin s) ^ 2)) =
      fun s : ℝ ↦ (trigInitialProfile 2 a₂ (fun _ ↦ 0) s : ℂ) :=
    funext fun s ↦ congr_arg Complex.ofReal (congr_fun sin_sq_eq_trigInitialProfile_two s)
  have hfilt1 : lowPassFilterReal 1 (fun y ↦ (Real.sin y) ^ 2) = fun _ ↦ (1 / 2 : ℝ) := by
    funext y
    rw [lowPassFilterReal_def, lowPassFilter_def, hcoe,
      show Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} by decide]
    have hc_neg := periodicFourierCoeff_trigInitialProfile_neg 2 a₂ (fun _ ↦ 0)
      (k := 1) le_rfl (by omega)
    have hc_pos := periodicFourierCoeff_trigInitialProfile_pos 2 a₂ (fun _ ↦ 0)
      (k := 1) le_rfl (by omega)
    simp [a₂] at hc_neg hc_pos
    simp [hc_neg, hc_pos, a₂]
  have hflux : stabilizedSurrogateFlux 1 ν deriv Real.sin =
      fun y ↦ -(1 / 4 : ℝ) + ν * Real.cos y := funext fun y ↦ by
    rw [stabilizedSurrogateFlux_def, hfilt1,
      lowPassFilterReal_deriv_of_bandLimited (lowPassFilterReal_sin le_rfl), Real.deriv_sin]; ring
  rw [stabilizedSurrogateRhs_def, hflux]
  exact (((Real.hasDerivAt_cos z).const_mul ν).const_add (-(1 / 4 : ℝ))).deriv.trans (by ring)
/-- For $M \ge 2$, $\mathrm{stabilizedSurrogateRhs}(M, \nu, \mathrm{deriv}, \sin)(z) =
-\sin z \cos z - \nu \sin z$. -/
theorem stabilizedSurrogateRhs_sin {M : ℕ} (hM : 2 ≤ M) (ν : ℝ) (z : ℝ) :
    stabilizedSurrogateRhs M ν deriv Real.sin z = -Real.sin z * Real.cos z - ν * Real.sin z := by
  have hfilt_sq : lowPassFilterReal M (fun y ↦ (Real.sin y) ^ 2) = fun y ↦ (Real.sin y) ^ 2 := by
    conv_lhs => rw [sin_sq_eq_trigInitialProfile_two]
    rw [lowPassFilterReal_trigInitialProfile hM, ← sin_sq_eq_trigInitialProfile_two]
  have hflux : stabilizedSurrogateFlux M ν deriv Real.sin =
      fun y ↦ -(1 / 2 : ℝ) * (Real.sin y) ^ 2 + ν * Real.cos y := funext fun y ↦ by
    rw [stabilizedSurrogateFlux_def, hfilt_sq,
      lowPassFilterReal_deriv_of_bandLimited (lowPassFilterReal_sin (by omega)), Real.deriv_sin]
  have h1 := hasDerivAt_neg_half_sq Real.differentiableAt_sin (z := z)
  rw [Real.deriv_sin] at h1; rw [stabilizedSurrogateRhs_def, hflux]
  exact ((h1.add ((Real.hasDerivAt_cos z).const_mul ν)).congr_deriv (by ring)).deriv
/-- Exact $L^2([0, 2\pi])$ energy dissipation rate $-\nu \pi$ on $u_0(z) = \sin z$ for $M \ge 1$. -/
theorem integral_sin_mul_stabilizedSurrogateRhs_sin {M : ℕ} (hM : 1 ≤ M) (ν : ℝ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), Real.sin z * stabilizedSurrogateRhs M ν deriv Real.sin z =
      -ν * Real.pi := by
  rw [integral_mul_stabilizedSurrogateRhs_deriv ν (lowPassFilterReal_sin hM), Real.deriv_sin]
  have hcos_sq_d : ∀ z ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y + (1 / 4 : ℝ) * Real.sin (2 * y))
        ((Real.cos z) ^ 2) z := fun z _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    exact (hd1.add (((Real.hasDerivAt_sin (2 * z)).comp z hlin).const_mul
      (1 / 4 : ℝ))).congr_deriv (by rw [Real.cos_two_mul]; ring)
  have hint_cos_sq : (∫ z in (0 : ℝ)..(2 * Real.pi), (Real.cos z) ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcos_sq_d
      ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))]
    have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    simp [hsin4pi]
  rw [hint_cos_sq]
/-- Strict viscous $L^2([0, 2\pi])$ dissipation on $u_0(z) = \sin z$ for $M \ge 1$ and $\nu > 0$. -/
theorem integral_sin_mul_stabilizedSurrogateRhs_sin_neg {M : ℕ} (hM : 1 ≤ M) {ν : ℝ} (hν : 0 < ν) :
    ∫ z in (0 : ℝ)..(2 * Real.pi),
      Real.sin z * stabilizedSurrogateRhs M ν deriv Real.sin z < 0 := by
  rw [integral_sin_mul_stabilizedSurrogateRhs_sin hM ν]; nlinarith [Real.pi_pos]
end StabilizedBurgersSystem

end Papers.arxiv_2506_19274
