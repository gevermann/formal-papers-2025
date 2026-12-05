module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import Papers.arxiv_2506_19274.StabilizedBurgers

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Fourier Mode ODEs, Real/Imaginary Splitting, and Galilean Reduction for Viscous Burgers

Complex Fourier-mode ODE right-hand side $R_k(\theta)$ for the $2\pi$-periodic one-dimensional
viscous Burgers equation, conjugate-symmetry preservation and zero-mode stationarity, exact
spatial-to-Fourier agreement on conjugate-symmetric trigonometric polynomials, a concrete
$2\pi$-periodic zero-mean classical viscous Burgers solution constructed via the Cole–Hopf
transformation, the real/imaginary mode ODE system $(T_k(\phi, \psi), S_k(\phi, \psi))$ with
even/odd parity invariance, and the Galilean zero-mean shift reduction.

## Main declarations

* `burgersFourierRhs`, `burgersFourierRhs_zero`, `burgersFourierRhs_neg_of_conj_symm`,
  `burgersFourierRhs_Icc_neg_of_conj_symm`, `periodicFourierCoeff_burgersDivergenceRhs_trig`,
  `periodicFourierCoeff_viscousBurgersSpatialOp_trig`: complex Fourier viscous Burgers right-hand
  side, zero-mode stationarity, conjugate symmetry, and trigonometric polynomial equivalence.
* `periodicColeHopfPotential`, `periodicColeHopfBurgers`, `periodicColeHopfPotential_pos`,
  `periodicColeHopfBurgers_eq`, `periodic_periodicColeHopfBurgers`,
  `isClassicalViscousBurgersOn_periodicColeHopfBurgers`,
  `periodicColeHopfBurgers_pi_div_two_zero_ne_zero`,
  `periodicFourierCoeff_periodicColeHopfBurgers_zero`: concrete $2\pi$-periodic zero-mean
  classical viscous Burgers solution via `TauCeti.PDE.coleHopfTransform`.
* `burgersRealPhiRhs`, `burgersRealPsiRhs`, `burgersRealPhiRhs_zero`, `burgersRealPsiRhs_zero`,
  `burgersFourierRhs_eq_realPhi_add_I_realPsi`, `re_burgersFourierRhs_eq_realPhi`,
  `im_burgersFourierRhs_eq_realPsi`, `burgersRealPhiRhs_neg`, `burgersRealPsiRhs_neg`:
  real and imaginary Fourier-mode ODE right-hand sides and parity preservation.
* `zeroMeanInitProfile`, `periodicFourierCoeff_zeroMeanInitProfile_zero`,
  `periodic_zeroMeanInitProfile`, `contDiff_zeroMeanInitProfile`, `galileanZeroMeanShift`,
  `galileanZeroMeanShift_init_eq`, `periodic_galileanZeroMeanShift`,
  `periodicFourierCoeff_galileanZeroMeanShift_zero`,
  `isClassicalViscousBurgersOn_galileanZeroMeanShift`,
  `isClassicalViscousBurgersOn_galileanZeroMeanShift_init`: Galilean reduction to zero-mean
  initial data.

## Source correspondence

- Source file: `VBSurrogate_arxiv.tex`.
- Complex Fourier viscous Burgers ODEs (`\label{VBODEs}`, lines 405–407): `burgersFourierRhs`,
  `burgersFourierRhs_zero`, `burgersFourierRhs_neg_of_conj_symm`,
  `periodicFourierCoeff_burgersDivergenceRhs_trig`, `periodicColeHopfPotential`,
  `periodicColeHopfBurgers`, `isClassicalViscousBurgersOn_periodicColeHopfBurgers`,
  `periodicFourierCoeff_periodicColeHopfBurgers_zero`.
- Real/imaginary Fourier-mode ODEs (`\label{VBrealPhiODEs}`,
  lines 407–412): `burgersRealPhiRhs`, `burgersRealPsiRhs`,
  `burgersFourierRhs_eq_realPhi_add_I_realPsi`, `burgersRealPhiRhs_neg`, `burgersRealPsiRhs_neg`.
- Galilean zero-mean reduction (`\label{ViscBurgRed}`, lines 412–420): `zeroMeanInitProfile`,
  `periodicFourierCoeff_zeroMeanInitProfile_zero`, `galileanZeroMeanShift`,
  `isClassicalViscousBurgersOn_galileanZeroMeanShift`,
  `isClassicalViscousBurgersOn_galileanZeroMeanShift_init`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19274

open AddCircle MeasureTheory Set
open scoped ContDiff ENNReal Interval Real

/-! ### Complex Fourier viscous Burgers ODE right-hand side -/
section ComplexFourierModes

/-- Complex Fourier-mode right-hand side
$R_k(\theta) = -\frac{i k}{2} \sum_{p \in S} \theta_p \theta_{k - p} - \nu k^2 \theta_k$
of the $2\pi$-periodic viscous Burgers equation truncated to index set $S$. -/
noncomputable def burgersFourierRhs (ν : ℝ) (θ : ℤ → ℂ) (S : Finset ℤ) (k : ℤ) : ℂ :=
  -(Complex.I * (k : ℂ) / 2) * ∑ p ∈ S, θ p * θ (k - p) - (ν : ℂ) * ((k : ℂ) ^ 2) * θ k
/-- Definitional expansion of `burgersFourierRhs`. -/
theorem burgersFourierRhs_def (ν : ℝ) (θ : ℤ → ℂ) (S : Finset ℤ) :
    burgersFourierRhs ν θ S = fun k : ℤ ↦
      -(Complex.I * (k : ℂ) / 2) * ∑ p ∈ S, θ p * θ (k - p) - (ν : ℂ) * ((k : ℂ) ^ 2) * θ k :=
  rfl
/-- Pointwise evaluation of `burgersFourierRhs`. -/
@[simp] theorem burgersFourierRhs_apply (ν : ℝ) (θ : ℤ → ℂ) (S : Finset ℤ) (k : ℤ) :
    burgersFourierRhs ν θ S k =
      -(Complex.I * (k : ℂ) / 2) * ∑ p ∈ S, θ p * θ (k - p) - (ν : ℂ) * ((k : ℂ) ^ 2) * θ k :=
  rfl
/-- Zero-frequency stationarity $R_0(\theta) = 0$ of the Fourier viscous Burgers operator. -/
theorem burgersFourierRhs_zero (ν : ℝ) (θ : ℤ → ℂ) (S : Finset ℤ) :
    burgersFourierRhs ν θ S 0 = 0 := by
  simp [burgersFourierRhs_apply]
/-- Conjugate symmetry preservation $R_{-k}(\theta) = \overline{R_k(\theta)}$ when
$\theta_{-m} = \overline{\theta_m}$ and $S$ is negation-invariant. -/
theorem burgersFourierRhs_neg_of_conj_symm {ν : ℝ} {θ : ℤ → ℂ} {S : Finset ℤ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m))
    (hS : ∀ p : ℤ, -p ∈ S ↔ p ∈ S) (k : ℤ) :
    burgersFourierRhs ν θ S (-k) = starRingEnd ℂ (burgersFourierRhs ν θ S k) := by
  rw [burgersFourierRhs_apply, burgersFourierRhs_apply, map_sub, map_mul, map_neg, map_div₀,
    map_mul, Complex.conj_I, map_intCast, map_ofNat, map_sum, map_mul, map_mul, Complex.conj_ofReal,
    map_pow, map_intCast]
  have hsum : (∑ p ∈ S, θ p * θ (-k - p)) = ∑ p ∈ S, starRingEnd ℂ (θ p * θ (k - p)) := by
    refine Finset.sum_nbij' (fun p ↦ -p) (fun p ↦ -p)
      (fun p hp ↦ (hS p).mpr hp) (fun p hp ↦ (hS p).mpr hp)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun p _ ↦ ?_)
    rw [map_mul, show -k - p = -(k - -p) by ring, hconj (k - -p), hconj p, starRingEnd_self_apply]
  rw [hsum, hconj k]; push_cast; ring
/-- Conjugate symmetry preservation on symmetric integer intervals $[-M, M]$. -/
theorem burgersFourierRhs_Icc_neg_of_conj_symm {ν : ℝ} {θ : ℤ → ℂ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m)) (M : ℕ) (k : ℤ) :
    burgersFourierRhs ν θ (Finset.Icc (-(M : ℤ)) M) (-k) =
      starRingEnd ℂ (burgersFourierRhs ν θ (Finset.Icc (-(M : ℤ)) M) k) :=
  burgersFourierRhs_neg_of_conj_symm hconj
    (fun p ↦ by rw [Finset.mem_Icc, Finset.mem_Icc]; omega) k

private noncomputable def trigPolyComplex (N : ℕ) (θ : ℤ → ℂ) (z : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) N, θ j * Complex.exp (Complex.I * (j : ℂ) * z)
private noncomputable def trigPolyReal (N : ℕ) (θ : ℤ → ℂ) (z : ℝ) : ℝ :=
  (trigPolyComplex N θ z).re
private lemma conj_trigPolyComplex_eq_self {N : ℕ} {θ : ℤ → ℂ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m)) (z : ℝ) :
    starRingEnd ℂ (trigPolyComplex N θ z) = trigPolyComplex N θ z := by
  unfold trigPolyComplex; rw [map_sum]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun j _ ↦ ?_)
  rw [map_mul, ← hconj j, ← Complex.exp_conj]; congr 2; simp
private lemma ofReal_trigPolyReal_eq {N : ℕ} {θ : ℤ → ℂ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m)) (z : ℝ) :
    (trigPolyReal N θ z : ℂ) = trigPolyComplex N θ z :=
  Complex.conj_eq_iff_re.mp (conj_trigPolyComplex_eq_self hconj z)
private lemma periodic_trigPolyComplex (N : ℕ) (θ : ℤ → ℂ) :
    Function.Periodic (trigPolyComplex N θ) (2 * Real.pi) := fun z ↦ by
  unfold trigPolyComplex
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [show Complex.I * (j : ℂ) * ((z + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (j : ℂ) * (z : ℂ) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma periodic_trigPolyReal (N : ℕ) (θ : ℤ → ℂ) :
    Function.Periodic (trigPolyReal N θ) (2 * Real.pi) := fun z ↦ by
  simp only [trigPolyReal, periodic_trigPolyComplex N θ z]
private lemma contDiff_trigPolyComplex (N : ℕ) (θ : ℤ → ℂ) :
    ContDiff ℝ ⊤ (trigPolyComplex N θ) := by
  unfold trigPolyComplex
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
private lemma contDiff_trigPolyReal (N : ℕ) (θ : ℤ → ℂ) :
    ContDiff ℝ ⊤ (trigPolyReal N θ) :=
  Complex.reCLM.contDiff.comp (contDiff_trigPolyComplex N θ)
private lemma periodicFourierCoeff_trigPolyComplex (N : ℕ) (θ : ℤ → ℂ) (k : ℤ) :
    periodicFourierCoeff (trigPolyComplex N θ) k = if |k| ≤ (N : ℤ) then θ k else 0 := by
  unfold trigPolyComplex
  rw [periodicFourierCoeff_finset_sum _ _ fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · have htabs : |k| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htabs h), Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hmem; exact absurd hk hmem
  · have htabs : ¬ |k| ≤ (N : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htabs)]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
private lemma periodicFourierCoeff_trigPolyComplex_sq (N : ℕ) (θ : ℤ → ℂ) (k : ℤ) :
    periodicFourierCoeff (fun z ↦ (trigPolyComplex N θ z) ^ 2) k =
      ∑ p ∈ Finset.Icc (-(N : ℤ)) N,
        θ p * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0) := by
  have hsq : (fun z : ℝ ↦ (trigPolyComplex N θ z) ^ 2) =
      fun z : ℝ ↦ ∑ p ∈ Finset.Icc (-(N : ℤ)) N, ∑ q ∈ Finset.Icc (-(N : ℤ)) N,
        (θ p * θ q) * Complex.exp (Complex.I * ((p + q : ℤ) : ℂ) * z) := by
    ext z; rw [sq, trigPolyComplex, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show Complex.I * ((p + q : ℤ) : ℂ) * (z : ℂ) =
        Complex.I * (p : ℂ) * (z : ℂ) + Complex.I * (q : ℂ) * (z : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  rw [hsq, periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
  by_cases hkp : k - p ∈ Finset.Icc (-(N : ℤ)) N
  · have htabs : |k - p| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hkp)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htabs h), Finset.sum_eq_single (k - p)]
    · simp [show p + (k - p) = k by ring]
    · intro q _ hq; simp [show p + q ≠ k by omega]
    · intro hmem; exact absurd hkp hmem
  · have htabs : ¬ |k - p| ≤ (N : ℤ) := fun h ↦ hkp (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htabs), mul_zero]
    exact Finset.sum_eq_zero fun q hq ↦ by
      simp [show p + q ≠ k from fun h ↦ hkp ((show q = k - p by omega) ▸ hq)]

/-- Spatial-to-Fourier equivalence for the divergence-form viscous Burgers operator on
conjugate-symmetric trigonometric polynomials
$u(z) = \mathrm{Re}\sum_{|j| \le N} \theta_j e^{i j z}$:
$\widehat{(\partial_z(-\frac{1}{2} u^2) + \nu u_{zz})}_k = R_k(\tilde{\theta})$ where
$\tilde{\theta}_m = \theta_m \mathbf{1}_{|m| \le N}$. -/
theorem periodicFourierCoeff_burgersDivergenceRhs_trig {θ : ℤ → ℂ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m)) (N : ℕ) (ν : ℝ) (k : ℤ) :
    periodicFourierCoeff
        (fun z ↦ (burgersDivergenceRhs ν (fun y ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          θ j * Complex.exp (Complex.I * (j : ℂ) * y)).re) z : ℂ)) k =
      burgersFourierRhs ν (fun m ↦ if |m| ≤ (N : ℤ) then θ m else 0)
        (Finset.Icc (-(N : ℤ)) N) k := by
  let u : ℝ → ℝ := trigPolyReal N θ
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_trigPolyReal N θ
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_trigPolyReal N θ
  have hu_c : ∀ z : ℝ, (u z : ℂ) = trigPolyComplex N θ z := ofReal_trigPolyReal_eq hconj
  let f₁ : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2
  let f₂ : ℝ → ℝ := fun y ↦ ν * deriv (deriv u) y
  have hf₁_smooth : ContDiff ℝ 1 f₁ := contDiff_const.mul ((hu_smooth.of_le le_top).pow 2)
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun z ↦ by simp only [f₁, hu_per z]
  have hu_deriv_smooth : ContDiff ℝ 1 (deriv u) := (hu_smooth.of_le (by simp)).deriv'
  have hu_deriv_per : Function.Periodic (deriv u) (2 * Real.pi) := hu_per.deriv
  have hrhs_eq : (fun z : ℝ ↦ (burgersDivergenceRhs ν u z : ℂ)) =
      fun z : ℝ ↦ Complex.ofReal (deriv f₁ z) + (f₂ z : ℂ) := by
    ext z; rw [burgersDivergenceRhs_def]; simp [f₁, f₂]
  have hf₁_dcont : Continuous (deriv f₁) := hf₁_smooth.continuous_deriv le_rfl
  have hu_ddcont : Continuous (deriv (deriv u)) := hu_deriv_smooth.continuous_deriv le_rfl
  have hint₁ : IntervalIntegrable (fun z : ℝ ↦ Complex.ofReal (deriv f₁ z))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Complex.continuous_ofReal.comp hf₁_dcont) _ _
  have hint₂ : IntervalIntegrable (fun z : ℝ ↦ (f₂ z : ℂ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (Complex.continuous_ofReal.comp (continuous_const.mul hu_ddcont)) _ _
  change periodicFourierCoeff (fun z ↦ (burgersDivergenceRhs ν u z : ℂ)) k = _
  rw [hrhs_eq, periodicFourierCoeff_add hint₁ hint₂,
    periodicFourierCoeff_ofReal_deriv hf₁_smooth hf₁_per k,
    show (fun z : ℝ ↦ (f₁ z : ℂ)) = fun z : ℝ ↦ -(1 / 2 : ℂ) * (trigPolyComplex N θ z) ^ 2 from
      funext fun z ↦ by simp [f₁, hu_c z],
    periodicFourierCoeff_const_mul, periodicFourierCoeff_trigPolyComplex_sq,
    show (fun z : ℝ ↦ (f₂ z : ℂ)) = fun z : ℝ ↦ (ν : ℂ) * Complex.ofReal (deriv (deriv u) z) from
      funext fun z ↦ by simp [f₂],
    periodicFourierCoeff_const_mul,
    periodicFourierCoeff_ofReal_deriv hu_deriv_smooth hu_deriv_per k,
    periodicFourierCoeff_ofReal_deriv (hu_smooth.of_le (by simp)) hu_per k,
    show (fun z : ℝ ↦ (u z : ℂ)) = trigPolyComplex N θ from funext hu_c,
    periodicFourierCoeff_trigPolyComplex, burgersFourierRhs_apply]
  have hsum_eq : (∑ p ∈ Finset.Icc (-(N : ℤ)) N,
        (if |p| ≤ (N : ℤ) then θ p else 0) * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0)) =
      ∑ p ∈ Finset.Icc (-(N : ℤ)) N, θ p * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (abs_le.mpr (Finset.mem_Icc.mp hp)) h)]
  rw [hsum_eq]
  have hI2 : Complex.I * (k : ℂ) * (Complex.I * (k : ℂ)) = -((k : ℂ) ^ 2) := by
    calc
      Complex.I * (k : ℂ) * (Complex.I * (k : ℂ)) = Complex.I ^ 2 * (k : ℂ) ^ 2 := by ring
      _ = -((k : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  calc
    Complex.I * (k : ℂ) * (-(1 / 2 : ℂ) *
        ∑ p ∈ Finset.Icc (-(N : ℤ)) N, θ p * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0)) +
      (ν : ℂ) * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) *
        if |k| ≤ (N : ℤ) then θ k else 0))
      = -(Complex.I * (k : ℂ) / 2) *
          (∑ p ∈ Finset.Icc (-(N : ℤ)) N, θ p * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0)) +
        (ν : ℂ) * ((Complex.I * (k : ℂ) * (Complex.I * (k : ℂ))) *
          if |k| ≤ (N : ℤ) then θ k else 0) := by ring
    _ = -(Complex.I * (k : ℂ) / 2) *
          (∑ p ∈ Finset.Icc (-(N : ℤ)) N, θ p * (if |k - p| ≤ (N : ℤ) then θ (k - p) else 0)) -
        (ν : ℂ) * ((k : ℂ) ^ 2) * (if |k| ≤ (N : ℤ) then θ k else 0) := by rw [hI2]; ring

/-- Spatial-to-Fourier equivalence for `TauCeti.PDE.viscousBurgersSpatialOp` on
conjugate-symmetric trigonometric polynomials. -/
theorem periodicFourierCoeff_viscousBurgersSpatialOp_trig {θ : ℤ → ℂ}
    (hconj : ∀ m : ℤ, θ (-m) = starRingEnd ℂ (θ m)) (N : ℕ) (ν : ℝ) (k : ℤ) :
    periodicFourierCoeff
        (fun z ↦ (TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          θ j * Complex.exp (Complex.I * (j : ℂ) * y)).re) z : ℂ)) k =
      burgersFourierRhs ν (fun m ↦ if |m| ≤ (N : ℤ) then θ m else 0)
        (Finset.Icc (-(N : ℤ)) N) k := by
  have heq : (fun z : ℝ ↦ (TauCeti.PDE.viscousBurgersSpatialOp ν
      (fun y ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        θ j * Complex.exp (Complex.I * (j : ℂ) * y)).re) z : ℂ)) =
      fun z : ℝ ↦ (burgersDivergenceRhs ν (fun y ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        θ j * Complex.exp (Complex.I * (j : ℂ) * y)).re) z : ℂ) := by
    ext z; congr 1
    exact (burgersDivergenceRhs_eq_viscousBurgersSpatialOp
      ((contDiff_trigPolyReal N θ).differentiable (by simp) z)).symm
  rw [heq]
  exact periodicFourierCoeff_burgersDivergenceRhs_trig hconj N ν k

end ComplexFourierModes

/-! ### $2\pi$-periodic zero-mean classical viscous Burgers solution via Cole–Hopf -/
section PeriodicColeHopfWitness

/-- $2\pi$-periodic heat-equation potential
$\varphi_{\alpha, \nu}(z, t) = \alpha + e^{-\nu t} \cos z$, strictly positive on
$\mathbb{R} \times [0, \infty)$ for $\alpha > 1$ and $\nu \ge 0$. -/
noncomputable def periodicColeHopfPotential (α ν z t : ℝ) : ℝ :=
  α + Real.exp (-ν * t) * Real.cos z
/-- Definitional expansion of `periodicColeHopfPotential`. -/
theorem periodicColeHopfPotential_def (α ν : ℝ) :
    periodicColeHopfPotential α ν = fun z t ↦ α + Real.exp (-ν * t) * Real.cos z := rfl
/-- Pointwise evaluation of `periodicColeHopfPotential`. -/
@[simp] theorem periodicColeHopfPotential_apply (α ν z t : ℝ) :
    periodicColeHopfPotential α ν z t = α + Real.exp (-ν * t) * Real.cos z := rfl
/-- Exact $2\pi$-periodic zero-mean classical viscous Burgers solution induced by
`TauCeti.PDE.coleHopfTransform` applied to `periodicColeHopfPotential`. -/
noncomputable def periodicColeHopfBurgers (α ν z t : ℝ) : ℝ :=
  TauCeti.PDE.coleHopfTransform ν (periodicColeHopfPotential α ν) z t
/-- Definitional expansion of `periodicColeHopfBurgers`. -/
theorem periodicColeHopfBurgers_def (α ν : ℝ) :
    periodicColeHopfBurgers α ν =
      fun z t ↦ TauCeti.PDE.coleHopfTransform ν (periodicColeHopfPotential α ν) z t := rfl
/-- Pointwise evaluation of `periodicColeHopfBurgers`. -/
@[simp] theorem periodicColeHopfBurgers_apply (α ν z t : ℝ) :
    periodicColeHopfBurgers α ν z t =
      TauCeti.PDE.coleHopfTransform ν (periodicColeHopfPotential α ν) z t := rfl
/-- Uniform lower bound $\alpha - 1 \le \varphi_{\alpha, \nu}(z, t)$ for $\nu \ge 0$ and
$t \ge 0$. -/
theorem sub_one_le_periodicColeHopfPotential {α ν z t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    α - 1 ≤ periodicColeHopfPotential α ν z t := by
  rw [periodicColeHopfPotential_apply]
  have hexp_pos : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-ν * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hcos : -1 ≤ Real.cos z := Real.neg_one_le_cos z
  nlinarith
/-- Strict positivity of `periodicColeHopfPotential` for $\alpha > 1$, $\nu \ge 0$, and
$t \ge 0$. -/
theorem periodicColeHopfPotential_pos {α ν z t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 < periodicColeHopfPotential α ν z t :=
  lt_of_lt_of_le (sub_pos.mpr hα) (sub_one_le_periodicColeHopfPotential hν ht)
/-- Nonvanishing of `periodicColeHopfPotential` for $\alpha > 1$, $\nu \ge 0$, and
$t \ge 0$. -/
theorem periodicColeHopfPotential_ne_zero {α ν z t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    periodicColeHopfPotential α ν z t ≠ 0 :=
  (periodicColeHopfPotential_pos hα hν ht).ne'

private lemma hasDerivAt_periodicColeHopfPotential_space (α ν z t : ℝ) :
    HasDerivAt (fun y ↦ periodicColeHopfPotential α ν y t) (-Real.exp (-ν * t) * Real.sin z) z :=
  (((Real.hasDerivAt_cos z).const_mul (Real.exp (-ν * t))).const_add α).congr_deriv (by ring)
private lemma hasDerivAt_deriv_periodicColeHopfPotential_space (α ν z t : ℝ) :
    HasDerivAt (deriv (fun y ↦ periodicColeHopfPotential α ν y t))
      (-Real.exp (-ν * t) * Real.cos z) z := by
  rw [show deriv (fun y ↦ periodicColeHopfPotential α ν y t) =
      fun y ↦ -Real.exp (-ν * t) * Real.sin y from
    funext fun y ↦ (hasDerivAt_periodicColeHopfPotential_space α ν y t).deriv]
  exact ((Real.hasDerivAt_sin z).const_mul (-Real.exp (-ν * t))).congr_deriv (by ring)
private lemma hasDerivAt_deriv_deriv_periodicColeHopfPotential_space (α ν z t : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ periodicColeHopfPotential α ν y t)))
      (Real.exp (-ν * t) * Real.sin z) z := by
  rw [show deriv (deriv (fun y ↦ periodicColeHopfPotential α ν y t)) =
      fun y ↦ -Real.exp (-ν * t) * Real.cos y from
    funext fun y ↦ (hasDerivAt_deriv_periodicColeHopfPotential_space α ν y t).deriv]
  exact ((Real.hasDerivAt_cos z).const_mul (-Real.exp (-ν * t))).congr_deriv (by ring)
private lemma hasDerivAt_exp_neg_mul (ν t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s)) (-ν * Real.exp (-ν * t)) t :=
  ((Real.hasDerivAt_exp (-ν * t)).comp t ((hasDerivAt_id t).const_mul (-ν))).congr_deriv (by ring)
private lemma hasDerivAt_periodicColeHopfPotential_time (α ν z t : ℝ) :
    HasDerivAt (fun s ↦ periodicColeHopfPotential α ν z s)
      (-ν * Real.exp (-ν * t) * Real.cos z) t :=
  (((hasDerivAt_exp_neg_mul ν t).mul_const (Real.cos z)).const_add α).congr_deriv (by ring)
private lemma periodicColeHopfPotential_heat_eq (α ν z t : ℝ) :
    deriv (fun s ↦ periodicColeHopfPotential α ν z s) t =
      ν * deriv (deriv (fun y ↦ periodicColeHopfPotential α ν y t)) z := by
  rw [(hasDerivAt_periodicColeHopfPotential_time α ν z t).deriv,
    (hasDerivAt_deriv_periodicColeHopfPotential_space α ν z t).deriv]; ring
private lemma hasDerivAt_deriv_space_periodicColeHopfPotential_time (α ν z t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ periodicColeHopfPotential α ν y s) z)
      (ν * Real.exp (-ν * t) * Real.sin z) t := by
  rw [show (fun s ↦ deriv (fun y ↦ periodicColeHopfPotential α ν y s) z) =
      fun s ↦ -Real.exp (-ν * s) * Real.sin z from
    funext fun s ↦ (hasDerivAt_periodicColeHopfPotential_space α ν z s).deriv]
  exact (((hasDerivAt_exp_neg_mul ν t).neg).mul_const (Real.sin z)).congr_deriv (by ring)
private lemma periodicColeHopfPotential_mixed_deriv_eq (α ν z t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ periodicColeHopfPotential α ν y s) z) t =
      deriv (fun y ↦ deriv (fun s ↦ periodicColeHopfPotential α ν y s) t) z := by
  rw [(hasDerivAt_deriv_space_periodicColeHopfPotential_time α ν z t).deriv]
  have hdiff := (hasDerivAt_deriv_deriv_periodicColeHopfPotential_space α ν z t).differentiableAt
  rw [show (fun y ↦ deriv (fun s ↦ periodicColeHopfPotential α ν y s) t) =
      fun y ↦ ν * deriv (deriv (fun x ↦ periodicColeHopfPotential α ν x t)) y from
    funext fun y ↦ periodicColeHopfPotential_heat_eq α ν y t,
    deriv_const_mul ν hdiff,
    (hasDerivAt_deriv_deriv_periodicColeHopfPotential_space α ν z t).deriv]; ring

/-- Explicit closed-form formula
$u_{\alpha, \nu}(z, t) = \frac{2 \nu e^{-\nu t} \sin z}{\alpha + e^{-\nu t} \cos z}$. -/
theorem periodicColeHopfBurgers_eq (α ν z t : ℝ) :
    periodicColeHopfBurgers α ν z t =
      2 * ν * Real.exp (-ν * t) * Real.sin z / periodicColeHopfPotential α ν z t := by
  rw [periodicColeHopfBurgers_apply, TauCeti.PDE.coleHopfTransform_apply,
    (hasDerivAt_periodicColeHopfPotential_space α ν z t).deriv]; ring
/-- Spatial $2\pi$-periodicity of `periodicColeHopfBurgers α ν · t`. -/
theorem periodic_periodicColeHopfBurgers (α ν t : ℝ) :
    Function.Periodic (fun z ↦ periodicColeHopfBurgers α ν z t) (2 * Real.pi) := fun z ↦ by
  simp only [periodicColeHopfBurgers_eq, periodicColeHopfPotential_apply,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
/-- Spatial oddness $u_{\alpha, \nu}(-z, t) = -u_{\alpha, \nu}(z, t)$ of
`periodicColeHopfBurgers`. -/
theorem periodicColeHopfBurgers_neg (α ν z t : ℝ) :
    periodicColeHopfBurgers α ν (-z) t = -periodicColeHopfBurgers α ν z t := by
  simp only [periodicColeHopfBurgers_eq, periodicColeHopfPotential_apply,
    Real.sin_neg, Real.cos_neg]; ring
/-- `periodicColeHopfBurgers α ν` is a classical solution of the one-dimensional viscous Burgers
equation on $\mathbb{R} \times I$ for every $I \subseteq [0, \infty)$ when $\alpha > 1$ and
$\nu > 0$. -/
theorem isClassicalViscousBurgersOn_periodicColeHopfBurgers {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν)
    {I : Set ℝ} (hI : I ⊆ Set.Ici 0) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν (periodicColeHopfBurgers α ν) Set.univ I :=
  TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform hν isOpen_univ
    (fun _ _ _ ht ↦ periodicColeHopfPotential_ne_zero hα hν.le (hI ht))
    (fun z _ t _ ↦ (hasDerivAt_periodicColeHopfPotential_space α ν z t).differentiableAt)
    (fun z _ t _ ↦ (hasDerivAt_deriv_periodicColeHopfPotential_space α ν z t).differentiableAt)
    (fun z _ t _ ↦
      (hasDerivAt_deriv_deriv_periodicColeHopfPotential_space α ν z t).differentiableAt)
    (fun z _ t _ ↦ (hasDerivAt_periodicColeHopfPotential_time α ν z t).differentiableAt)
    (fun z _ t _ ↦
      (hasDerivAt_deriv_space_periodicColeHopfPotential_time α ν z t).differentiableAt)
    (fun z _ t _ ↦ periodicColeHopfPotential_heat_eq α ν z t)
    (fun z _ t _ ↦ periodicColeHopfPotential_mixed_deriv_eq α ν z t)
/-- Exact initial value $u_{\alpha, \nu}(\pi / 2, 0) = 2 \nu / \alpha$. -/
theorem periodicColeHopfBurgers_pi_div_two_zero (α ν : ℝ) :
    periodicColeHopfBurgers α ν (Real.pi / 2) 0 = 2 * ν / α := by
  rw [periodicColeHopfBurgers_eq, periodicColeHopfPotential_apply,
    Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
/-- Non-vacuity witness: `periodicColeHopfBurgers α ν (π / 2) 0 ≠ 0` when $\alpha > 1$ and
$\nu > 0$. -/
theorem periodicColeHopfBurgers_pi_div_two_zero_ne_zero {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν) :
    periodicColeHopfBurgers α ν (Real.pi / 2) 0 ≠ 0 := by
  rw [periodicColeHopfBurgers_pi_div_two_zero]
  have hpos : 0 < 2 * ν / α := by positivity
  exact hpos.ne'
/-- Zero-mean property: the $0$-th Fourier coefficient of `periodicColeHopfBurgers α ν · t` on
$[0, 2\pi]$ vanishes identically at every time $t$. -/
theorem periodicFourierCoeff_periodicColeHopfBurgers_zero (α ν t : ℝ) :
    periodicFourierCoeff (fun z ↦ (periodicColeHopfBurgers α ν z t : ℂ)) 0 = 0 := by
  rw [periodicFourierCoeff_eq_integral]
  have hint_real : ∫ z in (0 : ℝ)..(2 * Real.pi), periodicColeHopfBurgers α ν z t = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun z ↦ periodicColeHopfBurgers α ν z t) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at hrefl
    have hper := periodic_periodicColeHopfBurgers α ν t
    have hneg_per : (fun z ↦ periodicColeHopfBurgers α ν (2 * Real.pi - z) t) =
        fun z ↦ -periodicColeHopfBurgers α ν z t := by
      ext z
      have hshift : 2 * Real.pi - z = -z + 2 * Real.pi := by ring
      have hperz : periodicColeHopfBurgers α ν (-z + 2 * Real.pi) t =
          periodicColeHopfBurgers α ν (-z) t := hper (-z)
      rw [hshift, hperz, periodicColeHopfBurgers_neg]
    rw [hneg_per, intervalIntegral.integral_neg] at hrefl; linarith
  have hint_cplx : (∫ z in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * z) *
        (periodicColeHopfBurgers α ν z t : ℂ)) = 0 := by
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      intervalIntegral.integral_ofReal, hint_real, Complex.ofReal_zero]
  rw [hint_cplx, mul_zero]

end PeriodicColeHopfWitness

/-! ### Real and imaginary Fourier-mode ODE system -/
section RealImaginaryODEs

/-- Real-part Fourier-mode right-hand side
$T_k(\phi, \psi) = k \sum_{p \in S} \phi_p \psi_{k - p} - \nu k^2 \phi_k$. -/
def burgersRealPhiRhs (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ) : ℝ :=
  (k : ℝ) * ∑ p ∈ S, φ p * ψ (k - p) - ν * ((k : ℝ) ^ 2) * φ k
/-- Definitional expansion of `burgersRealPhiRhs`. -/
theorem burgersRealPhiRhs_def (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) :
    burgersRealPhiRhs ν φ ψ S = fun k : ℤ ↦
      (k : ℝ) * ∑ p ∈ S, φ p * ψ (k - p) - ν * ((k : ℝ) ^ 2) * φ k := rfl
/-- Pointwise evaluation of `burgersRealPhiRhs`. -/
@[simp] theorem burgersRealPhiRhs_apply (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ) :
    burgersRealPhiRhs ν φ ψ S k =
      (k : ℝ) * ∑ p ∈ S, φ p * ψ (k - p) - ν * ((k : ℝ) ^ 2) * φ k := rfl
/-- Imaginary-part Fourier-mode right-hand side
$S_k(\phi, \psi) = -\frac{k}{2} \sum_{p \in S} (\phi_p \phi_{k - p} - \psi_p \psi_{k - p})
- \nu k^2 \psi_k$. -/
noncomputable def burgersRealPsiRhs (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ) : ℝ :=
  -((k : ℝ) / 2) * ∑ p ∈ S, (φ p * φ (k - p) - ψ p * ψ (k - p)) - ν * ((k : ℝ) ^ 2) * ψ k
/-- Definitional expansion of `burgersRealPsiRhs`. -/
theorem burgersRealPsiRhs_def (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) :
    burgersRealPsiRhs ν φ ψ S = fun k : ℤ ↦
      -((k : ℝ) / 2) * ∑ p ∈ S, (φ p * φ (k - p) - ψ p * ψ (k - p)) - ν * ((k : ℝ) ^ 2) * ψ k :=
  rfl
/-- Pointwise evaluation of `burgersRealPsiRhs`. -/
@[simp] theorem burgersRealPsiRhs_apply (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ) :
    burgersRealPsiRhs ν φ ψ S k =
      -((k : ℝ) / 2) * ∑ p ∈ S, (φ p * φ (k - p) - ψ p * ψ (k - p)) - ν * ((k : ℝ) ^ 2) * ψ k :=
  rfl
/-- Zero-frequency stationarity $T_0(\phi, \psi) = 0$. -/
theorem burgersRealPhiRhs_zero (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) :
    burgersRealPhiRhs ν φ ψ S 0 = 0 := by
  simp [burgersRealPhiRhs_apply]
/-- Zero-frequency stationarity $S_0(\phi, \psi) = 0$. -/
theorem burgersRealPsiRhs_zero (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) :
    burgersRealPsiRhs ν φ ψ S 0 = 0 := by
  simp [burgersRealPsiRhs_apply]
/-- Complex decomposition $R_k(\phi + i \psi) = T_k(\phi, \psi) + i S_k(\phi, \psi)$ when $S$ is
closed under $p \mapsto k - p$. -/
theorem burgersFourierRhs_eq_realPhi_add_I_realPsi (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ)
    (hS : ∀ p : ℤ, k - p ∈ S ↔ p ∈ S) :
    burgersFourierRhs ν (fun m ↦ (φ m : ℂ) + Complex.I * (ψ m : ℂ)) S k =
      (burgersRealPhiRhs ν φ ψ S k : ℂ) + Complex.I * (burgersRealPsiRhs ν φ ψ S k : ℂ) := by
  have hswap : (∑ p ∈ S, (ψ p : ℂ) * (φ (k - p) : ℂ)) =
      ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ) := by
    refine Finset.sum_nbij' (fun p ↦ k - p) (fun p ↦ k - p)
      (fun p hp ↦ (hS p).mpr hp) (fun p hp ↦ (hS p).mpr hp)
      (fun _ _ ↦ sub_sub_cancel k _) (fun _ _ ↦ sub_sub_cancel k _) (fun p _ ↦ ?_)
    rw [sub_sub_cancel, mul_comm]
  have hconv : (∑ p ∈ S, ((φ p : ℂ) + Complex.I * (ψ p : ℂ)) *
        ((φ (k - p) : ℂ) + Complex.I * (ψ (k - p) : ℂ))) =
      (∑ p ∈ S, ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ))) +
        2 * Complex.I * ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ) := by
    have hterm : ∀ p : ℤ, ((φ p : ℂ) + Complex.I * (ψ p : ℂ)) *
          ((φ (k - p) : ℂ) + Complex.I * (ψ (k - p) : ℂ)) =
        ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ)) +
          Complex.I * ((φ p : ℂ) * (ψ (k - p) : ℂ) + (ψ p : ℂ) * (φ (k - p) : ℂ)) := fun p ↦ by
      calc
        ((φ p : ℂ) + Complex.I * (ψ p : ℂ)) * ((φ (k - p) : ℂ) + Complex.I * (ψ (k - p) : ℂ))
          = (φ p : ℂ) * (φ (k - p) : ℂ) + Complex.I ^ 2 * ((ψ p : ℂ) * (ψ (k - p) : ℂ)) +
              Complex.I * ((φ p : ℂ) * (ψ (k - p) : ℂ) + (ψ p : ℂ) * (φ (k - p) : ℂ)) := by ring
        _ = ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ)) +
              Complex.I * ((φ p : ℂ) * (ψ (k - p) : ℂ) + (ψ p : ℂ) * (φ (k - p) : ℂ)) := by
            rw [Complex.I_sq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap' : (∑ i ∈ S, ((φ i : ℂ) * (ψ (k - i) : ℂ) + (ψ i : ℂ) * (φ (k - i) : ℂ))) =
        2 * ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ) := by
      rw [Finset.sum_add_distrib, hswap, two_mul]
    rw [hswap']; ring
  rw [burgersFourierRhs_apply, hconv, burgersRealPhiRhs_apply, burgersRealPsiRhs_apply]
  push_cast
  calc
    -(Complex.I * (k : ℂ) / 2) *
          ((∑ p ∈ S, ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ))) +
            2 * Complex.I * ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ)) -
        (ν : ℂ) * (k : ℂ) ^ 2 * ((φ k : ℂ) + Complex.I * (ψ k : ℂ))
      = -Complex.I ^ 2 * (k : ℂ) * ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ) -
          (ν : ℂ) * (k : ℂ) ^ 2 * (φ k : ℂ) +
        Complex.I * (-((k : ℂ) / 2) *
          ∑ p ∈ S, ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ)) -
          (ν : ℂ) * (k : ℂ) ^ 2 * (ψ k : ℂ)) := by ring
    _ = ((k : ℂ) * ∑ p ∈ S, (φ p : ℂ) * (ψ (k - p) : ℂ) - (ν : ℂ) * (k : ℂ) ^ 2 * (φ k : ℂ)) +
        Complex.I * (-((k : ℂ) / 2) *
          ∑ p ∈ S, ((φ p : ℂ) * (φ (k - p) : ℂ) - (ψ p : ℂ) * (ψ (k - p) : ℂ)) -
          (ν : ℂ) * (k : ℂ) ^ 2 * (ψ k : ℂ)) := by rw [Complex.I_sq]; ring
/-- Real-part projection $\mathrm{Re}\,R_k(\phi + i \psi) = T_k(\phi, \psi)$. -/
theorem re_burgersFourierRhs_eq_realPhi (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ)
    (hS : ∀ p : ℤ, k - p ∈ S ↔ p ∈ S) :
    (burgersFourierRhs ν (fun m ↦ (φ m : ℂ) + Complex.I * (ψ m : ℂ)) S k).re =
      burgersRealPhiRhs ν φ ψ S k := by
  rw [burgersFourierRhs_eq_realPhi_add_I_realPsi ν φ ψ S k hS]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
/-- Imaginary-part projection $\mathrm{Im}\,R_k(\phi + i \psi) = S_k(\phi, \psi)$. -/
theorem im_burgersFourierRhs_eq_realPsi (ν : ℝ) (φ ψ : ℤ → ℝ) (S : Finset ℤ) (k : ℤ)
    (hS : ∀ p : ℤ, k - p ∈ S ↔ p ∈ S) :
    (burgersFourierRhs ν (fun m ↦ (φ m : ℂ) + Complex.I * (ψ m : ℂ)) S k).im =
      burgersRealPsiRhs ν φ ψ S k := by
  rw [burgersFourierRhs_eq_realPhi_add_I_realPsi ν φ ψ S k hS]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]
/-- Even parity preservation $T_{-k}(\phi, \psi) = T_k(\phi, \psi)$ when $\phi$ is even,
$\psi$ is odd, and $S$ is negation-invariant. -/
theorem burgersRealPhiRhs_neg {ν : ℝ} {φ ψ : ℤ → ℝ} {S : Finset ℤ}
    (hφ : ∀ m : ℤ, φ (-m) = φ m) (hψ : ∀ m : ℤ, ψ (-m) = -ψ m)
    (hS : ∀ p : ℤ, -p ∈ S ↔ p ∈ S) (k : ℤ) :
    burgersRealPhiRhs ν φ ψ S (-k) = burgersRealPhiRhs ν φ ψ S k := by
  rw [burgersRealPhiRhs_apply, burgersRealPhiRhs_apply]
  have hsum : (∑ p ∈ S, φ p * ψ (-k - p)) = -∑ p ∈ S, φ p * ψ (k - p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun p ↦ -p) (fun p ↦ -p)
      (fun p hp ↦ (hS p).mpr hp) (fun p hp ↦ (hS p).mpr hp)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun p _ ↦ ?_)
    rw [show -k - p = -(k - -p) by ring, hψ (k - -p), hφ p]; ring
  rw [hsum, hφ k]; push_cast; ring
/-- Odd parity preservation $S_{-k}(\phi, \psi) = -S_k(\phi, \psi)$ when $\phi$ is even,
$\psi$ is odd, and $S$ is negation-invariant. -/
theorem burgersRealPsiRhs_neg {ν : ℝ} {φ ψ : ℤ → ℝ} {S : Finset ℤ}
    (hφ : ∀ m : ℤ, φ (-m) = φ m) (hψ : ∀ m : ℤ, ψ (-m) = -ψ m)
    (hS : ∀ p : ℤ, -p ∈ S ↔ p ∈ S) (k : ℤ) :
    burgersRealPsiRhs ν φ ψ S (-k) = -burgersRealPsiRhs ν φ ψ S k := by
  rw [burgersRealPsiRhs_apply, burgersRealPsiRhs_apply]
  have hsum : (∑ p ∈ S, (φ p * φ (-k - p) - ψ p * ψ (-k - p))) =
      ∑ p ∈ S, (φ p * φ (k - p) - ψ p * ψ (k - p)) := by
    refine Finset.sum_nbij' (fun p ↦ -p) (fun p ↦ -p)
      (fun p hp ↦ (hS p).mpr hp) (fun p hp ↦ (hS p).mpr hp)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun p _ ↦ ?_)
    rw [show -k - p = -(k - -p) by ring, hφ (k - -p), hφ p, hψ (k - -p), hψ p]; ring
  rw [hsum, hψ k]; push_cast; ring

end RealImaginaryODEs

/-! ### Galilean zero-mean reduction -/
section GalileanReduction

private lemma intervalIntegrable_ofReal {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun z : ℝ ↦ (g z : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

/-- Zero-mean shifted initial profile $w_0(z) = u_0(z) - \mathrm{Re}\,\widehat{(u_0)}_0$. -/
noncomputable def zeroMeanInitProfile (u₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  u₀ z - (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re
/-- Definitional expansion of `zeroMeanInitProfile`. -/
theorem zeroMeanInitProfile_def (u₀ : ℝ → ℝ) :
    zeroMeanInitProfile u₀ = fun z ↦ u₀ z - (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re :=
  rfl
/-- Pointwise evaluation of `zeroMeanInitProfile`. -/
@[simp] theorem zeroMeanInitProfile_apply (u₀ : ℝ → ℝ) (z : ℝ) :
    zeroMeanInitProfile u₀ z = u₀ z - (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re :=
  rfl
/-- Zero constant mode $\widehat{(w_0)}_0 = 0$ for any interval-integrable initial profile $u_0$. -/
theorem periodicFourierCoeff_zeroMeanInitProfile_zero {u₀ : ℝ → ℝ}
    (hu₀ : IntervalIntegrable u₀ volume 0 (2 * Real.pi)) :
    periodicFourierCoeff (fun z ↦ (zeroMeanInitProfile u₀ z : ℂ)) 0 = 0 := by
  let c : ℂ := periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0
  have hc_conj : starRingEnd ℂ c = c := by
    simpa [c] using (periodicFourierCoeff_ofReal_neg u₀ 0).symm
  have hc_re : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp hc_conj
  have heq : (fun z : ℝ ↦ (zeroMeanInitProfile u₀ z : ℂ)) =
      fun z : ℝ ↦ (u₀ z : ℂ) - ((c.re : ℝ) : ℂ) := by
    ext z; simp [zeroMeanInitProfile_apply, c]
  rw [heq, periodicFourierCoeff_sub (intervalIntegrable_ofReal hu₀) intervalIntegrable_const,
    periodicFourierCoeff_const]; simp [c, hc_re]
/-- Preservation of $2\pi$-periodicity under `zeroMeanInitProfile`. -/
theorem periodic_zeroMeanInitProfile {u₀ : ℝ → ℝ} (hu₀ : Function.Periodic u₀ (2 * Real.pi)) :
    Function.Periodic (zeroMeanInitProfile u₀) (2 * Real.pi) := fun z ↦ by
  simp only [zeroMeanInitProfile_apply, hu₀ z]
/-- Preservation of $C^n$ regularity under `zeroMeanInitProfile`. -/
theorem contDiff_zeroMeanInitProfile {u₀ : ℝ → ℝ} {n : WithTop ℕ∞} (hu₀ : ContDiff ℝ n u₀) :
    ContDiff ℝ n (zeroMeanInitProfile u₀) :=
  hu₀.sub contDiff_const
/-- Galilean transformation $u(z, t) = c + w(z - c t, t)$ restoring a constant mean velocity $c$
to a space-time field $w$. -/
def galileanZeroMeanShift (c : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  c + w (z - c * t) t
/-- Definitional expansion of `galileanZeroMeanShift`. -/
theorem galileanZeroMeanShift_def (c : ℝ) (w : ℝ → ℝ → ℝ) :
    galileanZeroMeanShift c w = fun z t ↦ c + w (z - c * t) t := rfl
/-- Pointwise evaluation of `galileanZeroMeanShift`. -/
@[simp] theorem galileanZeroMeanShift_apply (c : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    galileanZeroMeanShift c w z t = c + w (z - c * t) t := rfl
/-- Evaluation at $t = 0$ of `galileanZeroMeanShift`. -/
theorem galileanZeroMeanShift_zero (c : ℝ) (w : ℝ → ℝ → ℝ) (z : ℝ) :
    galileanZeroMeanShift c w z 0 = c + w z 0 := by
  simp [galileanZeroMeanShift_apply]
/-- Initial condition recovery $u(z, 0) = u_0(z)$ when $w(z, 0) = w_0(z)$ and
$c = \mathrm{Re}\,\widehat{(u_0)}_0$. -/
theorem galileanZeroMeanShift_init_eq {u₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw0 : ∀ z : ℝ, w z 0 = zeroMeanInitProfile u₀ z) (z : ℝ) :
    galileanZeroMeanShift (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re w z 0 = u₀ z := by
  simp [hw0 z, zeroMeanInitProfile_apply]
/-- Preservation of spatial $2\pi$-periodicity under `galileanZeroMeanShift`. -/
theorem periodic_galileanZeroMeanShift (c : ℝ) {w : ℝ → ℝ → ℝ} {t : ℝ}
    (hw : Function.Periodic (fun z ↦ w z t) (2 * Real.pi)) :
    Function.Periodic (fun z ↦ galileanZeroMeanShift c w z t) (2 * Real.pi) := fun z ↦ by
  simp only [galileanZeroMeanShift_apply]
  have hshift : z + 2 * Real.pi - c * t = (z - c * t) + 2 * Real.pi := by ring
  have hwz : w (z - c * t + 2 * Real.pi) t = w (z - c * t) t := hw (z - c * t)
  rw [hshift, hwz]
/-- Zero-th Fourier coefficient of `galileanZeroMeanShift c w · t` when $w(\cdot, t)$ is
$2\pi$-periodic with zero mean on $[0, 2\pi]$. -/
theorem periodicFourierCoeff_galileanZeroMeanShift_zero (c : ℝ) {w : ℝ → ℝ → ℝ} {t : ℝ}
    (hw_per : Function.Periodic (fun z ↦ w z t) (2 * Real.pi))
    (hw_int : IntervalIntegrable (fun z ↦ w z t) volume 0 (2 * Real.pi))
    (hw_mean : periodicFourierCoeff (fun z ↦ (w z t : ℂ)) 0 = 0) :
    periodicFourierCoeff (fun z ↦ (galileanZeroMeanShift c w z t : ℂ)) 0 = (c : ℂ) := by
  have heq : (fun z : ℝ ↦ (galileanZeroMeanShift c w z t : ℂ)) =
      fun z : ℝ ↦ (c : ℂ) + (w (z - c * t) t : ℂ) := by
    ext z; simp [galileanZeroMeanShift_apply]
  have hw_c_int : IntervalIntegrable (fun z : ℝ ↦ (w z t : ℂ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_ofReal hw_int
  have hw_c_per : Function.Periodic (fun z : ℝ ↦ (w z t : ℂ)) (2 * Real.pi) :=
    fun z ↦ congr_arg Complex.ofReal (hw_per z)
  have hshift_int :
      IntervalIntegrable (fun z : ℝ ↦ (w (z - c * t) t : ℂ)) volume 0 (2 * Real.pi) := by
    have hw_c_int0 :
        IntervalIntegrable (fun z : ℝ ↦ (w z t : ℂ)) volume 0 (0 + 2 * Real.pi) := by
      rwa [zero_add]
    have h := (hw_c_per.intervalIntegrable Real.two_pi_pos.ne' hw_c_int0
      (-c * t) (2 * Real.pi - c * t)).comp_sub_right (c * t)
    rwa [show -c * t + c * t = 0 by ring, show 2 * Real.pi - c * t + c * t = 2 * Real.pi by ring]
      at h
  have hshift_zero : periodicFourierCoeff (fun z : ℝ ↦ (w (z - c * t) t : ℂ)) 0 = 0 := by
    rw [periodicFourierCoeff_eq_integral]
    have hsub := intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ (w z t : ℂ)) (c * t)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have hbounds : (∫ x in (0 - c * t)..(2 * Real.pi - c * t), (w x t : ℂ)) =
        ∫ x in (-c * t)..((-c * t) + 2 * Real.pi), (w x t : ℂ) := by congr 1 <;> ring
    rw [hsub, hbounds, hw_c_per.intervalIntegral_add_eq (-c * t) 0, zero_add]
    have hmean0 := hw_mean
    rw [periodicFourierCoeff_eq_integral] at hmean0
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at hmean0
    exact hmean0
  rw [heq, periodicFourierCoeff_add intervalIntegrable_const hshift_int,
    periodicFourierCoeff_const, hshift_zero]; simp

private lemma hasDerivAt_galileanZeroMeanShift_space (c : ℝ) {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw_x : DifferentiableAt ℝ (fun y ↦ w y t) (z - c * t)) :
    HasDerivAt (fun y ↦ galileanZeroMeanShift c w y t)
      (deriv (fun ξ ↦ w ξ t) (z - c * t)) z := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 z := by
    simpa using (hasDerivAt_id z).sub_const (c * t)
  have hcomp : HasDerivAt ((fun y ↦ w y t) ∘ fun y : ℝ ↦ y - c * t)
      (deriv (fun ξ ↦ w ξ t) (z - c * t) * 1) z := hw_x.hasDerivAt.comp z hlin
  rw [mul_one] at hcomp; exact hcomp.const_add c
private lemma hasDerivAt_deriv_galileanZeroMeanShift_space (c : ℝ) {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw_x : ∀ y : ℝ, DifferentiableAt ℝ (fun ξ ↦ w ξ t) y)
    (hw_xx : DifferentiableAt ℝ (deriv (fun ξ ↦ w ξ t)) (z - c * t)) :
    HasDerivAt (deriv (fun y ↦ galileanZeroMeanShift c w y t))
      (deriv (deriv (fun ξ ↦ w ξ t)) (z - c * t)) z := by
  rw [show deriv (fun y ↦ galileanZeroMeanShift c w y t) =
      fun y ↦ deriv (fun ξ ↦ w ξ t) (y - c * t) from
    funext fun y ↦ (hasDerivAt_galileanZeroMeanShift_space c (hw_x (y - c * t))).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 z := by
    simpa using (hasDerivAt_id z).sub_const (c * t)
  have hcomp : HasDerivAt ((deriv (fun ξ ↦ w ξ t)) ∘ fun y : ℝ ↦ y - c * t)
      (deriv (deriv (fun ξ ↦ w ξ t)) (z - c * t) * 1) z := hw_xx.hasDerivAt.comp z hlin
  rwa [mul_one] at hcomp
private lemma hasDerivAt_galileanZeroMeanShift_time (c : ℝ) {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw_diff : DifferentiableAt ℝ (Function.uncurry w) (z - c * t, t)) :
    HasDerivAt (fun s ↦ galileanZeroMeanShift c w z s)
      (-c * deriv (fun y ↦ w y t) (z - c * t) + deriv (fun s ↦ w (z - c * t) s) t) t := by
  let x₀ : ℝ := z - c * t
  obtain ⟨f', hf'⟩ := hw_diff
  have hγ : HasDerivAt (fun s : ℝ ↦ (z - c * s, s)) (-c, (1 : ℝ)) t :=
    (by simpa using ((hasDerivAt_id t).const_mul c).const_sub z :
      HasDerivAt (fun s : ℝ ↦ z - c * s) (-c) t).prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt ((Function.uncurry w) ∘ fun s : ℝ ↦ (z - c * s, s))
      (f' (-c, (1 : ℝ))) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (z - c * s, s)) t hf' hγ
  have hγ₁ : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x₀ :=
    (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)
  have hdx : deriv (fun y ↦ w y t) x₀ = f' ((1 : ℝ), (0 : ℝ)) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (y, t)) x₀ hf' hγ₁).deriv
  have hγ₂ : HasDerivAt (fun s : ℝ ↦ (x₀, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)
  have hdt : deriv (fun s ↦ w x₀ s) t = f' ((0 : ℝ), (1 : ℝ)) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x₀, s)) t hf' hγ₂).deriv
  have hlin : f' (-c, (1 : ℝ)) = -c * f' ((1 : ℝ), (0 : ℝ)) + f' ((0 : ℝ), (1 : ℝ)) := by
    have hvec : (-c, (1 : ℝ)) = (-c) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul]
  rw [hlin, ← hdx, ← hdt] at hcomp; exact hcomp.const_add c

/-- Galilean invariance of the classical viscous Burgers equation: if $w$ solves
$w_t - \nu w_{zz} + w w_z = 0$ classically on $\mathbb{R} \times I$ and is jointly differentiable
in $(z, t)$, then $u(z, t) = c + w(z - c t, t)$ solves $u_t - \nu u_{zz} + u u_z = 0$
classically on $\mathbb{R} \times I$. -/
theorem isClassicalViscousBurgersOn_galileanZeroMeanShift (c : ℝ) {ν : ℝ} {w : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hw : TauCeti.PDE.IsClassicalViscousBurgersOn ν w Set.univ I)
    (hw_diff : ∀ x : ℝ, ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry w) (x, t)) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν (galileanZeroMeanShift c w) Set.univ I := by
  refine ⟨hw.1, fun z _ t ht ↦ ?_⟩
  set x₀ : ℝ := z - c * t
  have hw_x_all : ∀ y : ℝ, DifferentiableAt ℝ (fun ξ ↦ w ξ t) y :=
    fun y ↦ (hw.2 y trivial t ht).1
  have hu_x := hasDerivAt_galileanZeroMeanShift_space c (hw_x_all x₀)
  have hu_xx := hasDerivAt_deriv_galileanZeroMeanShift_space c hw_x_all (hw.2 x₀ trivial t ht).2.1
  have hu_t := hasDerivAt_galileanZeroMeanShift_time c (hw_diff x₀ t ht)
  have hw_res := (hw.2 x₀ trivial t ht).2.2.2
  refine ⟨hu_x.differentiableAt, hu_xx.differentiableAt, hu_t.differentiableAt, ?_⟩
  rw [TauCeti.PDE.viscousBurgersResidual_apply, hu_t.deriv, hu_xx.deriv, hu_x.deriv,
    galileanZeroMeanShift_apply]
  rw [TauCeti.PDE.viscousBurgersResidual_apply] at hw_res
  linarith

/-- Complete Galilean reduction to zero-mean initial data: if $w$ is a jointly differentiable
classical viscous Burgers solution on $\mathbb{R} \times I$ with initial profile
$w(\cdot, 0) = u_0 - \mathrm{Re}\,\widehat{(u_0)}_0$, then
$u(z, t) = c + w(z - c t, t)$ ($c = \mathrm{Re}\,\widehat{(u_0)}_0$) solves the viscous Burgers
equation classically on $\mathbb{R} \times I$ with initial condition $u(\cdot, 0) = u_0$. -/
theorem isClassicalViscousBurgersOn_galileanZeroMeanShift_init {ν : ℝ} {u₀ : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hw : TauCeti.PDE.IsClassicalViscousBurgersOn ν w Set.univ I)
    (hw_diff : ∀ x : ℝ, ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry w) (x, t))
    (hw0 : ∀ z : ℝ, w z 0 = zeroMeanInitProfile u₀ z) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
        (galileanZeroMeanShift (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re w)
        Set.univ I ∧
      ∀ z : ℝ, galileanZeroMeanShift
        (periodicFourierCoeff (fun y ↦ (u₀ y : ℂ)) 0).re w z 0 = u₀ z :=
  ⟨isClassicalViscousBurgersOn_galileanZeroMeanShift _ hw hw_diff,
   galileanZeroMeanShift_init_eq hw0⟩

end GalileanReduction

end Papers.arxiv_2506_19274
