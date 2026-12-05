module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07155.BandlimitedNFFT
public import Papers.arxiv_2502_07155.SampleFourierSeries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Comparison to the Classical NFFT, Benchmark Error Metrics, and Example 5.1

This module formalizes Section 5 of Kircheis and Potts
(`arXiv:2502.07155`), together with joint intended-domain non-vacuity theorems witnessing that
the main theorems across all modules hold simultaneously on concrete non-degenerate bandlimited
functions and spatial window functions:

* the direct equispaced quadrature approximation of the inverse Fourier transform via trigonometric
  polynomial evaluation (`quadratureInvFourier`),
* the exponential approximation kernels `nfftExpApprox` (`\eqref{eq:approx_exp_nfft}`) and
  `bandlimitedExpApprox` (`\eqref{eq:approx_exp_nfft_like}`), their matrix-entry identities, and
  reduction to non-periodic window evaluations on the truncated cube $[-1/2 + m/L, 1/2 - m/L)^d$,
* the modulated kernel $g_{\boldsymbol{k}}(\boldsymbol{x}) =
  \hat{\psi}(\boldsymbol{x})\,e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$, proof
  that $\hat{g}_{\boldsymbol{k}}(\boldsymbol{v}) = \psi(\boldsymbol{k} - \boldsymbol{v})$ and
  $g_{\boldsymbol{k}} \in \mathcal{B}_{M/2}(\mathbb{R}^d)$ for
  $\boldsymbol{k} \in [-M/2 + m/L, M/2 - m/L]^d$, and evaluation of
  $R_{\varphi,m} g_{\boldsymbol{k}}$,
* the maximum exponential approximation error $e(v)$ (`\eqref{eq:maxerr_comparison_nfft}`) and
  frequency test grid $v_s = -M/2 - m + s/S$
  (`\eqref{eq:maxerr_comparison_nfft_evaluation_points}`),
* Example 5.1: the normalized squared-$\mathrm{sinc}$ function
  $f(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$, proof that $\max_{x \in \mathbb{R}} f(x) = f(0) = 1$,
  $f \in \mathcal{B}_{M/2}(\mathbb{R}) \cap L_1(\mathbb{R})$, exact Fourier transform identity
  $\hat{f}(v) = \frac{2}{M}(1 - |2v/M|)\,\mathbf{1}_{[-M/2, M/2]}(v)$, scaled Chebyshev nodes
  $x_j = \cos(\frac{(j-1)\pi}{N})(\frac{1}{2} - \frac{m}{L}) \in [-1/2 + m/L, 1/2 - m/L]$, and
  maximum node approximation error (`\eqref{eq:err_NFFT_like}`), and
* joint intended-domain non-vacuity theorems in 1D (`joint_nonvacuity_example5_1`) and arbitrary
  dimension $d \ge 1$ (`joint_nonvacuity_multivariate`).

## Main declarations

* `Papers.arxiv_2502_07155.quadratureInvFourier`,
  `Papers.arxiv_2502_07155.quadratureInvFourier_eq_trigPolyEval`: equispaced quadrature
  approximation of the inverse Fourier transform and equivalence to `trigPolyEval`.
* `Papers.arxiv_2502_07155.nfftExpApprox`,
  `Papers.arxiv_2502_07155.nfftExpApprox_eq_nfftMatrixBFD`,
  `Papers.arxiv_2502_07155.nfftExpApprox_toTorus_eq_nonperiodic`,
  `Papers.arxiv_2502_07155.bandlimitedExpApprox`,
  `Papers.arxiv_2502_07155.bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi` and
  `bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi_of_isWindowFunction`:
  exponential approximation formulas of the classical NFFT and the bandlimited NFFT procedure.
* `Papers.arxiv_2502_07155.modulatedRegSincFourier`,
  `Papers.arxiv_2502_07155.fourier_toLp_modulatedRegSincFourier_ae_eq`,
  `Papers.arxiv_2502_07155.isBandlimited_modulatedRegSincFourier`,
  `Papers.arxiv_2502_07155.regShannonApprox_modulatedRegSincFourier_eq_sum_freqIndexSet`:
  bandlimitedness and regularized Shannon expansion of the modulated kernel
  $\hat{\psi}(\boldsymbol{x})\,e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$.
* `Papers.arxiv_2502_07155.maxExpApproxError`,
  `Papers.arxiv_2502_07155.comparisonFreqPoint`,
  `Papers.arxiv_2502_07155.comparisonFreqPoint_mem_Icc`: Section 5 maximum exponential error and
  evaluation frequency grid.
* `Papers.arxiv_2502_07155.sincSqBandlimited`, `Papers.arxiv_2502_07155.tentSpectrum`,
  `Papers.arxiv_2502_07155.sincSqBandlimitedC`,
  `Papers.arxiv_2502_07155.isBandlimited_sincSqBandlimitedC`,
  `Papers.arxiv_2502_07155.fourier_sincSqBandlimitedC_eq`,
  `Papers.arxiv_2502_07155.scaledChebyshevNode`,
  `Papers.arxiv_2502_07155.scaledChebyshevNode_mem_closedCube`,
  `Papers.arxiv_2502_07155.maxNodeApproxError`: Example 5.1 bandlimited test function,
  triangular spectrum, Chebyshev evaluation nodes, and error metric.
* `Papers.arxiv_2502_07155.joint_nonvacuity_example5_1`,
  `Papers.arxiv_2502_07155.joint_nonvacuity_multivariate`: joint non-vacuity certificates on
  genuine intended-domain bandlimited functions and window functions.

## Source correspondence

* Section 5 (`\label{sec:comparisonNFFT}`, `doc.tex` lines 850--1028):
  - Lines 852--860: `quadratureInvFourier`, `quadratureInvFourier_eq_trigPolyEval`.
  - Lines 866--881 and Equation `(5.1)` (`\eqref{eq:approx_exp_nfft}`, line 872):
    `nfftExpApprox`, `nfftExpApprox_eq_nfftMatrixBFD`, `nfftExpApprox_toTorus_eq_nonperiodic`.
  - Lines 884--907: `modulatedRegSincFourier`, `fourier_toLp_modulatedRegSincFourier_ae_eq`,
    `isBandlimited_modulatedRegSincFourier`,
    `regShannonApprox_modulatedRegSincFourier_eq_sum_freqIndexSet`.
  - Lines 909--920 and Equation `(5.2)` (`\eqref{eq:approx_exp_nfft_like}`, line 912):
    `bandlimitedExpApprox`, `bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi`,
    `bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi_of_isWindowFunction`.
  - Equations `(5.3)`--`(5.4)` (`\eqref{eq:maxerr_comparison_nfft}`,
    `\eqref{eq:maxerr_comparison_nfft_evaluation_points}`, lines 926--940):
    `maxExpApproxError`, `comparisonFreqPoint`, `comparisonFreqPoint_mem_Icc`.
  - Example 5.1 (`\label{ex:nfft_generalized}`, lines 976--1028), Equations `(5.5)`--`(5.6)`
    (`\eqref{eq:err_NFFT_like}`, `\eqref{eq:points_cheb_scaled}`, lines 983, 1005):
    `sincSqBandlimited`, `tentSpectrum`, `sincSqBandlimited_zero`, `sincSqBandlimited_le_one`,
    `fourierInv_tentSpectrum_eq`, `sincSqBandlimitedC`, `isBandlimited_sincSqBandlimitedC`,
    `fourier_sincSqBandlimitedC_eq`, `scaledChebyshevNode`, `scaledChebyshevNode_mem_closedCube`,
    `maxNodeApproxError`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2502_07155

/-! ### 1. Quadrature Approximation and Exponential Approximation Kernels -/

/-- Direct equispaced quadrature approximation
$\sum_{\boldsymbol{k} \in \mathcal{I}_{\boldsymbol{M}}} \hat{f}(\boldsymbol{k})\,
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$ of the inverse Fourier integral. -/
def quadratureInvFourier {d : ℕ} (M : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ freqIndexSet d M,
    𝓕 f (intVec k) * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, x⟫_ℝ : ℂ))

theorem quadratureInvFourier_def {d : ℕ} (M : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadratureInvFourier M f x = ∑ k ∈ freqIndexSet d M,
      𝓕 f (intVec k) * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, x⟫_ℝ : ℂ)) := by rfl

/-- The equispaced quadrature sum equals the trigonometric polynomial evaluation `trigPolyEval`
at the torus projection `toTorus x`. -/
theorem quadratureInvFourier_eq_trigPolyEval {d : ℕ} (M : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadratureInvFourier M f x = trigPolyEval (M := M) (fun k ↦ 𝓕 f (intVec k)) (toTorus x) := by
  rw [quadratureInvFourier_def, trigPolyEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mFourier_toTorus]

/-- Classical NFFT exponential approximation kernel (`\eqref{eq:approx_exp_nfft}`):
$(|\mathcal{I}_{\boldsymbol{L}}| \cdot \hat{\varphi}(\boldsymbol{k}))^{-1}
\sum_{\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}}
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{\ell}/L\rangle}\,
\tilde{\varphi}_m(\boldsymbol{x} - \boldsymbol{\ell}/L)$. -/
def nfftExpApprox {d : ℕ} (L : ℕ) (φhat : (Fin d → ℤ) → ℂ)
    (φ_m : EuclideanSpace ℝ (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ℂ :=
  (((freqIndexSet d L).card : ℂ) * φhat k)⁻¹ *
    ∑ ℓ ∈ freqIndexSet d L,
      Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) *
        (periodizeReal φ_m (x - torusGridPoint L ℓ) : ℂ)

theorem nfftExpApprox_def {d : ℕ} (L : ℕ) (φhat : (Fin d → ℤ) → ℂ)
    (φ_m : EuclideanSpace ℝ (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    nfftExpApprox L φhat φ_m x k = (((freqIndexSet d L).card : ℂ) * φhat k)⁻¹ *
      ∑ ℓ ∈ freqIndexSet d L,
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) *
          (periodizeReal φ_m (x - torusGridPoint L ℓ) : ℂ) := by rfl

/-- `nfftExpApprox` at `x j` and `k ∈ freqIndexSet d M` equals the `(j, k)`-entry of the
classical NFFT matrix product $\boldsymbol{B}\boldsymbol{F}\boldsymbol{D}$. -/
theorem nfftExpApprox_eq_nfftMatrixBFD {d N L M : ℕ} (φhat : (Fin d → ℤ) → ℂ)
    (φ_m : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → UnitAddTorus (Fin d)) (j : Fin N)
    (k : freqIndexSet d M) :
    nfftExpApprox L φhat φ_m (x j) k.1 =
      (((nfftMatrixB L φ_m x).map Complex.ofReal * nfftMatrixF d L M *
          nfftMatrixD d L M φhat) j k) :=
  (nfftMatrixBFD_apply_sum_freqIndexSet φhat φ_m x j k).symm

/-- On the truncated cube $[-1/2 + m/L, 1/2 - m/L)^d$, the classical NFFT exponential
approximation reduces to the non-periodic window sum without boundary wrap-around. -/
theorem nfftExpApprox_toTorus_eq_nonperiodic {d L m : ℕ} (hL : 0 < L)
    (φhat : (Fin d → ℤ) → ℂ) {φ_m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support φ_m ⊆ closedCube d ((m : ℝ) / (L : ℝ)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    (k : Fin d → ℤ) :
    nfftExpApprox L φhat φ_m (toTorus x) k =
      (((freqIndexSet d L).card : ℂ) * φhat k)⁻¹ *
        ∑ ℓ ∈ freqIndexSet d L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) *
            (φ_m (x - gridPoint L ℓ) : ℂ) := by
  rw [nfftExpApprox_def]; congr 1; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [periodizeReal_toTorus_sub_eq hL hsupp hx hℓ]

/-- Exponential approximation kernel (`\eqref{eq:approx_exp_nfft_like}`) of the bandlimited NFFT
procedure: $\sum_{\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}}
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{\ell}/L\rangle}\,
\psi(\boldsymbol{x} - \boldsymbol{\ell}/L)$. -/
def bandlimitedExpApprox {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ ℓ ∈ (freqIndexSet d L : Finset (Fin d → ℤ)),
    Complex.exp (2 * Real.pi * Complex.I * (⟪k, gridPoint L ℓ⟫_ℝ : ℂ)) *
      (regSinc L φ (x - gridPoint L ℓ) : ℂ)

theorem bandlimitedExpApprox_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (x k : EuclideanSpace ℝ (Fin d)) :
    bandlimitedExpApprox L φ x k = ∑ ℓ ∈ (freqIndexSet d L : Finset (Fin d → ℤ)),
      Complex.exp (2 * Real.pi * Complex.I * (⟪k, gridPoint L ℓ⟫_ℝ : ℂ)) *
        (regSinc L φ (x - gridPoint L ℓ) : ℂ) := by rfl

/-- Relation between `bandlimitedExpApprox` and the `(j, k)`-entry of the sparse factorization
$\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}$ whenever the deconvolution
denominator $|\mathcal{I}_{\boldsymbol{L}}| \cdot \hat{\psi}(\boldsymbol{k})$ is nonzero. -/
theorem bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi {d N L M : ℕ} (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (k : freqIndexSet d M)
    (hden : (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1)) ≠ 0) :
    bandlimitedExpApprox L φ (x j) (intVec k.1) =
      (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1)) *
        (((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
            bandlimitedMatrixDpsi d L M φ) j k) := by
  rw [bandlimitedMatrixPsiFDpsi_apply, ← mul_assoc, mul_inv_cancel₀ hden, one_mul,
    bandlimitedExpApprox_def]

/-- Automatic form of `bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi` for any spatial
window $\varphi \in \Phi_{m,L}$ with $0 < L$ and $M \le L$. -/
theorem bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi_of_isWindowFunction
    {d N L M m : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L) (hML : M ≤ L)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (k : freqIndexSet d M) :
    bandlimitedExpApprox L φ (x j) (intVec k.1) =
      (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1)) *
        (((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
            bandlimitedMatrixDpsi d L M φ) j k) := by
  refine bandlimitedExpApprox_eq_mul_bandlimitedMatrixPsiFDpsi φ x j k ?_
  refine mul_ne_zero ?_ (regSincFourier_intVec_ne_zero hφ hL hML k.2)
  rw [card_freqIndexSet, Nat.cast_pow]
  exact pow_ne_zero d (Nat.cast_ne_zero.mpr hL.ne')

/-! ### 2. Modulated Kernel
$g_{\boldsymbol{k}}(\boldsymbol{x}) = \hat{\psi}(\boldsymbol{x})\,
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$ -/

/-- Modulated kernel $g_{\boldsymbol{k}}(\boldsymbol{x}) =
\hat{\psi}(\boldsymbol{x})\,e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$ used in
Section 5 to derive the exponential approximation of the bandlimited NFFT procedure. -/
def modulatedRegSincFourier {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (k x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  regSincFourier L φ x * Complex.exp (2 * Real.pi * Complex.I * (⟪k, x⟫_ℝ : ℂ))

theorem modulatedRegSincFourier_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (k x : EuclideanSpace ℝ (Fin d)) :
    modulatedRegSincFourier L φ k x =
      regSincFourier L φ x * Complex.exp (2 * Real.pi * Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by rfl

/-- For $\varphi \in \Phi_{m,L}$, `modulatedRegSincFourier L φ k` is continuous on
$\mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_modulatedRegSincFourier {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (k : EuclideanSpace ℝ (Fin d)) : Continuous (modulatedRegSincFourier L φ k) := by
  have heq : modulatedRegSincFourier L φ k = fun x ↦
      𝓕 (regSincComplex L φ) x * Complex.exp (2 * Real.pi * Complex.I * (⟪k, x⟫_ℝ : ℂ)) :=
    funext fun x ↦ by rw [modulatedRegSincFourier_def, regSincFourier_def]
  rw [heq]
  refine (integrable_regSincComplex (d := d) hφ).continuous_fourier.mul ?_
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

private lemma memLp_two_of_integrable_norm_le_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℂ} (hf1 : Integrable f μ) (hbnd : ∀ x : E, ‖f x‖ ≤ 1) :
    MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (μ := μ) hf1.aestronglyMeasurable).mpr ?_
  refine hf1.norm.mono' (hf1.norm.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (hbnd x)

private lemma memLp_regSincComplex {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) :
    MemLp (regSincComplex (d := d) L φ) 2 volume :=
  memLp_two_of_integrable_norm_le_one (integrable_regSincComplex (d := d) hφ) fun x ↦ by
    rw [regSincComplex_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_regSinc_le_one hφ x

/-- Square-integrability of `modulatedRegSincFourier L φ k` on $\mathbb{R}^d$ for
$\varphi \in \Phi_{m,L}$. -/
theorem memLp_modulatedRegSincFourier {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (k : EuclideanSpace ℝ (Fin d)) : MemLp (modulatedRegSincFourier L φ k) 2 volume := by
  have hψ2 := memLp_regSincComplex (d := d) hφ
  have hψ1 := integrable_regSincComplex (d := d) hφ
  have hF2 : MemLp (regSincFourier (d := d) L φ) 2 volume :=
    (Lp.memLp (𝓕 (hψ2.toLp _))).ae_eq
      ((Integrable.coeFn_fourier_toLp hψ1 hψ2).trans
        (.of_forall fun x ↦ congr_fun (regSincFourier_def L φ).symm x))
  have hcont : AEStronglyMeasurable (modulatedRegSincFourier L φ k) volume :=
    (continuous_modulatedRegSincFourier hφ k).aestronglyMeasurable
  refine hF2.mono hcont (.of_forall fun x ↦ ?_)
  rw [modulatedRegSincFourier_def, norm_mul,
    show 2 * Real.pi * Complex.I * (⟪k, x⟫_ℝ : ℂ) =
      ((2 * Real.pi * ⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma measurePreserving_sub_left_vol {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ k - y) volume volume := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ k - y) =
      (fun z ↦ k + z) ∘ (fun y ↦ -y) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume k).comp (Measure.measurePreserving_neg volume)

/-- Inverse Fourier transform of $\boldsymbol{y} \mapsto \psi(\boldsymbol{k} - \boldsymbol{y})$
equals the modulated kernel $g_{\boldsymbol{k}}(\boldsymbol{x})$. -/
theorem fourierInv_shifted_regSinc_eq {d : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (k x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun y : EuclideanSpace ℝ (Fin d) ↦ regSincComplex L φ (k - y)) x =
      modulatedRegSincFourier L φ k x := by
  have hint := (measurePreserving_sub_left_vol k).integral_comp
    (Homeomorph.subLeft k).measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin d) ↦ 𝐞 ⟪k - z, x⟫_ℝ • regSincComplex L φ z)
  simp_rw [sub_sub_cancel] at hint
  rw [Real.fourierInv_eq, hint,
    modulatedRegSincFourier_def, regSincFourier_def, Real.fourier_eq, mul_comm,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _) (regSincComplex L φ z), ← Complex.exp_add]
  congr 2
  rw [inner_sub_left]
  push_cast; ring

/-- Almost-everywhere $L_2$ Fourier transform identity $\hat{g}_{\boldsymbol{k}}(\boldsymbol{v}) =
\psi(\boldsymbol{k} - \boldsymbol{v})$ for $\varphi \in \Phi_{m,L}$. -/
theorem fourier_toLp_modulatedRegSincFourier_ae_eq {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (k : EuclideanSpace ℝ (Fin d)) :
    ⇑(𝓕 ((memLp_modulatedRegSincFourier hφ k).toLp (modulatedRegSincFourier L φ k)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
      fun v : EuclideanSpace ℝ (Fin d) ↦ regSincComplex L φ (k - v) := by
  let u : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ regSincComplex L φ (k - y)
  have hu1 : Integrable u volume :=
    ((measurePreserving_sub_left_vol k).integrable_comp_emb
      (Homeomorph.subLeft k).measurableEmbedding).mpr
      (integrable_regSincComplex (d := d) hφ)
  have hu2 : MemLp u 2 volume :=
    (memLp_regSincComplex (d := d) hφ).comp_measurePreserving
      (measurePreserving_sub_left_vol k)
  have hFinv_ae :
      ⇑(𝓕⁻ (hu2.toLp u) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
        modulatedRegSincFourier L φ k := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      (continuous_modulatedRegSincFourier hφ k).locallyIntegrable fun η ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    refine (Lp.fourierInv_toTemperedDistribution_apply _ hu1 hu2.coeFn_toLp η).trans ?_
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [fourierInv_shifted_regSinc_eq L φ k x]
  have hlp_eq :
      (memLp_modulatedRegSincFourier hφ k).toLp (modulatedRegSincFourier L φ k) =
        𝓕⁻ (hu2.toLp u) :=
    Lp.ext ((memLp_modulatedRegSincFourier hφ k).coeFn_toLp.trans hFinv_ae.symm)
  rw [hlp_eq, FourierTransform.fourier_fourierInv_eq]
  exact hu2.coeFn_toLp

/-- **Bandlimitedness of the modulated kernel $g_{\boldsymbol{k}}$**: for $\varphi \in \Phi_{m,L}$,
$0 < L$, $M \le L$, and $\boldsymbol{k} \in [-M/2 + m/L, M/2 - m/L]^d$, the function
$g_{\boldsymbol{k}}(\boldsymbol{x}) =
\hat{\psi}(\boldsymbol{x})\,e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$ belongs to
$\mathcal{B}_{M/2}(\mathbb{R}^d)$. -/
theorem isBandlimited_modulatedRegSincFourier {d m L M : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ∈ closedCube d ((M : ℝ) / 2 - (m : ℝ) / (L : ℝ))) :
    IsBandlimited d M (modulatedRegSincFourier L φ k) := by
  refine (isBandlimited_iff_of_memLp (memLp_modulatedRegSincFourier hφ k)).mpr
    ⟨continuous_modulatedRegSincFourier hφ k, ?_⟩
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [fourier_toLp_modulatedRegSincFourier_ae_eq hφ k] with v hv
  intro hnot
  rw [hv, regSincComplex_apply, Complex.ofReal_eq_zero]
  rw [mem_closedCube_iff, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  have hki := mem_closedCube_iff.mp hk i
  have hmL_nonneg : 0 ≤ (m : ℝ) / (L : ℝ) := by positivity
  have hki1 : -((M : ℝ) / 2) + (m : ℝ) / (L : ℝ) ≤ k i := by linarith [hki.1]
  have hki2 : k i ≤ (M : ℝ) / 2 - (m : ℝ) / (L : ℝ) := hki.2
  have hneg_half : -((M : ℝ) / 2) = -(M : ℝ) / 2 := by ring
  refine regSinc_eq_zero_of_abs_gt hφ (i := i) ?_
  rw [PiLp.sub_apply]
  rw [not_and_or] at hi
  rcases hi with hlo | hhi
  · push Not at hlo
    have hpos : 0 < k i - v i := by linarith
    rw [abs_of_pos hpos]; linarith
  · push Not at hhi
    have hneg : k i - v i < 0 := by linarith
    rw [abs_of_neg hneg]; linarith

/-- Evaluation of the regularized Shannon sampling formula $R_{\varphi,m} g_{\boldsymbol{k}}$ on
$[-1/2 + m/L, 1/2 - m/L]^d$, yielding the finite expansion over $\mathcal{I}_{\boldsymbol{L}}$
in Section 5 (`doc.tex` line 905). -/
theorem regShannonApprox_modulatedRegSincFourier_eq_sum_freqIndexSet {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (k : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    regShannonApprox L φ (modulatedRegSincFourier L φ k) x =
      ∑ ℓ ∈ freqIndexSet d L,
        regSincFourier L φ (gridPoint L ℓ) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪k, gridPoint L ℓ⟫_ℝ : ℂ)) *
          (regSinc L φ (x - gridPoint L ℓ) : ℂ) :=
  regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube hφ hL (modulatedRegSincFourier L φ k) hx

/-! ### 3. Maximum Approximation Error and Evaluation Frequency Grid -/

/-- Maximum exponential approximation error (`\eqref{eq:maxerr_comparison_nfft}`):
$e(v) = \max_{p=1,\dots,P} |e^{2\pi i v x_p} - h(x_p)|$ on a nonempty grid of $P > 0$ points. -/
def maxExpApproxError {P : ℕ} (hP : 0 < P) (x : Fin P → ℝ) (h : ℝ → ℂ) (v : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ fun p : Fin P ↦
    ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x p : ℂ)) - h (x p)‖

theorem maxExpApproxError_nonneg {P : ℕ} (hP : 0 < P) (x : Fin P → ℝ) (h : ℝ → ℂ) (v : ℝ) :
    0 ≤ maxExpApproxError hP x h v :=
  (norm_nonneg _).trans (Finset.le_sup'
    (f := fun p : Fin P ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x p : ℂ)) - h (x p)‖)
    (Finset.mem_univ ⟨0, hP⟩))

theorem norm_sub_le_maxExpApproxError {P : ℕ} (hP : 0 < P) (x : Fin P → ℝ) (h : ℝ → ℂ) (v : ℝ)
    (p : Fin P) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x p : ℂ)) - h (x p)‖ ≤
      maxExpApproxError hP x h v :=
  Finset.le_sup'
    (f := fun q : Fin P ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x q : ℂ)) - h (x q)‖)
    (Finset.mem_univ p)

/-- Evaluation frequency point (`\eqref{eq:maxerr_comparison_nfft_evaluation_points}`):
$v_s = -M/2 - m + s / S$. -/
def comparisonFreqPoint (M m S s : ℕ) : ℝ :=
  -(M : ℝ) / 2 - (m : ℝ) + (s : ℝ) / (S : ℝ)

theorem comparisonFreqPoint_def (M m S s : ℕ) :
    comparisonFreqPoint M m S s = -(M : ℝ) / 2 - (m : ℝ) + (s : ℝ) / (S : ℝ) := by rfl

/-- For `0 < S` and `s ≤ S * (M + 2 * m)`, `comparisonFreqPoint M m S s` lies in
`[-M/2 - m, M/2 + m]`. -/
theorem comparisonFreqPoint_mem_Icc {M m S s : ℕ} (hS : 0 < S) (hs : s ≤ S * (M + 2 * m)) :
    comparisonFreqPoint M m S s ∈ Set.Icc (-(M : ℝ) / 2 - (m : ℝ)) ((M : ℝ) / 2 + (m : ℝ)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rw [comparisonFreqPoint_def, Set.mem_Icc]
  refine ⟨by linarith [show (0 : ℝ) ≤ (s : ℝ) / (S : ℝ) by positivity], ?_⟩
  have hs_le : (s : ℝ) ≤ (S : ℝ) * ((M : ℝ) + 2 * (m : ℝ)) := by exact_mod_cast hs
  have hdiv : (s : ℝ) / (S : ℝ) ≤ (M : ℝ) + 2 * (m : ℝ) := (div_le_iff₀ hSpos).mpr (by linarith)
  linarith

/-! ### 4. Example 5.1: Normalized Squared-Sinc Function and Scaled Chebyshev Nodes -/

/-- Univariate bandlimited test function $f(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$ from
Example 5.1. -/
def sincSqBandlimited (M : ℕ) (x : ℝ) : ℝ :=
  (Real.sinc ((M : ℝ) / 2 * Real.pi * x)) ^ 2

theorem sincSqBandlimited_def (M : ℕ) (x : ℝ) :
    sincSqBandlimited M x = (Real.sinc ((M : ℝ) / 2 * Real.pi * x)) ^ 2 := by rfl

@[fun_prop]
theorem continuous_sincSqBandlimited (M : ℕ) : Continuous (sincSqBandlimited M) := by
  unfold sincSqBandlimited; fun_prop

@[simp]
theorem sincSqBandlimited_zero (M : ℕ) : sincSqBandlimited M 0 = 1 := by
  simp [sincSqBandlimited_def]

theorem sincSqBandlimited_nonneg (M : ℕ) (x : ℝ) : 0 ≤ sincSqBandlimited M x :=
  sq_nonneg _

theorem sincSqBandlimited_le_one (M : ℕ) (x : ℝ) : sincSqBandlimited M x ≤ 1 := by
  rw [sincSqBandlimited_def, ← sq_abs]
  exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (Real.abs_sinc_le_one _)

/-- Triangular Fourier spectrum $\hat{f}(v) = \frac{2}{M}(1 - |2v/M|)\,\mathbf{1}_{[-M/2, M/2]}(v)$
of `sincSqBandlimited M` in Example 5.1. -/
def tentSpectrum (M : ℕ) (v : ℝ) : ℝ :=
  if |v| ≤ (M : ℝ) / 2 then (2 / (M : ℝ)) * (1 - |2 * v / (M : ℝ)|) else 0

theorem tentSpectrum_def (M : ℕ) (v : ℝ) :
    tentSpectrum M v =
      if |v| ≤ (M : ℝ) / 2 then (2 / (M : ℝ)) * (1 - |2 * v / (M : ℝ)|) else 0 := by rfl

theorem tentSpectrum_eq_zero_of_gt {M : ℕ} {v : ℝ} (hv : (M : ℝ) / 2 < |v|) :
    tentSpectrum M v = 0 := by
  rw [tentSpectrum_def, ite_eq_right_iff]
  intro hle
  linarith

theorem tentSpectrum_nonneg {M : ℕ} (hM : 0 < M) (v : ℝ) : 0 ≤ tentSpectrum M v := by
  rw [tentSpectrum_def]; split_ifs with hv
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have habs : |2 * v / (M : ℝ)| ≤ 1 := by
      rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_ofNat, div_le_one hMpos]
      linarith
    exact mul_nonneg (by positivity) (by linarith)
  · exact le_rfl

theorem continuous_tentSpectrum {M : ℕ} (hM : 0 < M) : Continuous (tentSpectrum M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have heq : tentSpectrum M = fun v : ℝ ↦
      max 0 ((2 / (M : ℝ)) * (1 - |2 * v / (M : ℝ)|)) := by
    ext v; rw [tentSpectrum_def]
    split_ifs with hv
    · rw [max_eq_right]
      have : 0 ≤ tentSpectrum M v := tentSpectrum_nonneg hM v
      rwa [tentSpectrum_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hv hnot] at this
    · rw [max_eq_left]
      push Not at hv
      have habs : 1 ≤ |2 * v / (M : ℝ)| := by
        rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_ofNat, one_le_div hMpos]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [heq]; fun_prop

theorem integrable_tentSpectrum (M : ℕ) : Integrable (tentSpectrum M) volume := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hz : tentSpectrum 0 = 0 := by
      ext v; rw [tentSpectrum_def]; split_ifs with hv
      · simp at hv; simp [hv]
      · rfl
    rw [hz]; exact integrable_zero ℝ ℝ volume
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    refine ((continuous_tentSpectrum (Nat.pos_of_ne_zero hM)).integrableOn_Icc (a := -(M : ℝ) / 2)
      (b := (M : ℝ) / 2)).integrable_of_forall_notMem_eq_zero fun v hv ↦ ?_
    rw [Set.mem_Icc, not_and_or] at hv
    refine tentSpectrum_eq_zero_of_gt ?_
    rcases hv with hlo | hhi
    · push Not at hlo
      have hvneg : v < 0 := by linarith [hMpos]
      rw [abs_of_neg hvneg]; linarith
    · push Not at hhi
      have hvpos : 0 < v := by linarith [hMpos]
      rw [abs_of_pos hvpos]; linarith

private lemma integral_tent_half_right {a : ℝ} (ha : 0 < a) (α : ℂ) (hα : α ≠ 0) :
    (∫ v in (0 : ℝ)..a, (1 - (v : ℂ) / (a : ℂ)) * Complex.exp (α * (v : ℂ))) =
      -(1 / α) + (Complex.exp (α * (a : ℂ)) - 1) / ((a : ℂ) * α ^ 2) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let u : ℝ → ℂ := fun v ↦ 1 - (v : ℂ) / (a : ℂ)
  let u' : ℝ → ℂ := fun _ ↦ -((1 : ℂ) / (a : ℂ))
  let w : ℝ → ℂ := fun v ↦ Complex.exp (α * (v : ℂ)) / α
  let w' : ℝ → ℂ := fun v ↦ Complex.exp (α * (v : ℂ))
  have hu : ∀ v ∈ Set.uIcc (0 : ℝ) a, HasDerivAt u (u' v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    convert (hasDerivAt_const v (1 : ℂ)).sub (h1.div_const (a : ℂ)) using 1
    simp [u']
  have hw : ∀ v ∈ Set.uIcc (0 : ℝ) a, HasDerivAt w (w' v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul α
    simpa [w, w', mul_div_cancel_right₀ _ hα] using (h1.cexp).div_const α
  have hint : (∫ v in (0 : ℝ)..a, u' v * w v) =
      -((Complex.exp (α * (a : ℂ)) - 1) / ((a : ℂ) * α ^ 2)) := by
    have heq : (fun v : ℝ ↦ u' v * w v) =
        fun v : ℝ ↦ (-((1 : ℂ) / ((a : ℂ) * α))) * Complex.exp (α * (v : ℂ)) := by
      ext v; simp only [u', w]; field_simp [hac, hα]
    rw [heq, intervalIntegral.integral_const_mul, integral_exp_mul_complex hα]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hac, hα]
  have hu_int : IntervalIntegrable u' volume 0 a :=
    (by fun_prop : Continuous u').intervalIntegrable 0 a
  have hw_int : IntervalIntegrable w' volume 0 a :=
    (by fun_prop : Continuous w').intervalIntegrable 0 a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu_int hw_int
  dsimp only [u, w, w'] at hibp
  rw [hibp, hint]
  simp only [Complex.ofReal_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero, one_mul,
    div_self hac, sub_self, zero_mul, zero_sub]
  ring

private lemma integral_tent_half_left {a : ℝ} (ha : 0 < a) (α : ℂ) (hα : α ≠ 0) :
    (∫ v in (-a)..(0 : ℝ), (1 + (v : ℂ) / (a : ℂ)) * Complex.exp (α * (v : ℂ))) =
      (1 / α) + (Complex.exp (-(α * (a : ℂ))) - 1) / ((a : ℂ) * α ^ 2) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let u : ℝ → ℂ := fun v ↦ 1 + (v : ℂ) / (a : ℂ)
  let u' : ℝ → ℂ := fun _ ↦ (1 : ℂ) / (a : ℂ)
  let w : ℝ → ℂ := fun v ↦ Complex.exp (α * (v : ℂ)) / α
  let w' : ℝ → ℂ := fun v ↦ Complex.exp (α * (v : ℂ))
  have hu : ∀ v ∈ Set.uIcc (-a) (0 : ℝ), HasDerivAt u (u' v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    convert (hasDerivAt_const v (1 : ℂ)).add (h1.div_const (a : ℂ)) using 1
    simp [u']
  have hw : ∀ v ∈ Set.uIcc (-a) (0 : ℝ), HasDerivAt w (w' v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul α
    simpa [w, w', mul_div_cancel_right₀ _ hα] using (h1.cexp).div_const α
  have hint : (∫ v in (-a)..(0 : ℝ), u' v * w v) =
      (1 - Complex.exp (-(α * (a : ℂ)))) / ((a : ℂ) * α ^ 2) := by
    have heq : (fun v : ℝ ↦ u' v * w v) =
        fun v : ℝ ↦ ((1 : ℂ) / ((a : ℂ) * α)) * Complex.exp (α * (v : ℂ)) := by
      ext v; simp only [u', w]; field_simp [hac, hα]
    rw [heq, intervalIntegral.integral_const_mul, integral_exp_mul_complex hα]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg]
    have hneg : α * -(a : ℂ) = -(α * (a : ℂ)) := by ring
    rw [hneg]
    field_simp [hac, hα]
  have hu_int : IntervalIntegrable u' volume (-a) 0 :=
    (by fun_prop : Continuous u').intervalIntegrable (-a) 0
  have hw_int : IntervalIntegrable w' volume (-a) 0 :=
    (by fun_prop : Continuous w').intervalIntegrable (-a) 0
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu_int hw_int
  dsimp only [u, w, w'] at hibp
  rw [hibp, hint]
  simp only [Complex.ofReal_zero, zero_div, add_zero, mul_zero, Complex.exp_zero, one_mul,
    Complex.ofReal_neg, neg_div, div_self hac, add_neg_cancel, zero_mul, sub_zero]
  field_simp [hac, hα]; ring

/-- **Exact 1D inverse Fourier transform of the triangular spectrum** in Example 5.1:
$\mathcal{F}^{-1}(\hat{f})(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$ for all $M > 0$ and
$x \in \mathbb{R}$. -/
theorem fourierInv_tentSpectrum_eq {M : ℕ} (hM : 0 < M) (x : ℝ) :
    𝓕⁻ (fun v : ℝ ↦ (tentSpectrum M v : ℂ)) x = (sincSqBandlimited M x : ℂ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let a : ℝ := (M : ℝ) / 2
  have ha : 0 < a := half_pos hMpos
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Real.fourierInv_eq]
  have hind : (fun v : ℝ ↦ 𝐞 ⟪v, x⟫_ℝ • (tentSpectrum M v : ℂ)) =
      (Set.Icc (-a) a).indicator (fun v : ℝ ↦
        ((1 : ℂ) / (a : ℂ)) * ((1 - ((|v| : ℝ) : ℂ) / (a : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)))) := by
    ext v; by_cases hv : v ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hv, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply, tentSpectrum_def, ite_eq_left_iff.mpr fun hnot ↦
          absurd (abs_le.mpr hv) hnot]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (2 / (M : ℝ) : ℝ) = 1 / a by dsimp [a]; field_simp [hMpos.ne'],
        show (2 * v / (M : ℝ) : ℝ) = v / a by dsimp [a]; field_simp [hMpos.ne'],
        abs_div, abs_of_pos ha]
      push_cast; field_simp [hMpos.ne']
    · rw [Set.indicator_of_notMem hv, tentSpectrum_def, ite_eq_right_iff.mpr fun hle ↦
        absurd (abs_le.mp hle) hv, Complex.ofReal_zero, smul_zero]
  rw [hind, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hleft_congr : (∫ v in (-a)..(0 : ℝ), ((1 : ℂ) / (a : ℂ)) *
      ((1 - ((|v| : ℝ) : ℂ) / (a : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)))) =
      ((1 : ℂ) / (a : ℂ)) * ∫ v in (-a)..(0 : ℝ), (1 + (v : ℂ) / (a : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    rw [abs_of_nonpos hv.2, Complex.ofReal_neg, neg_div, sub_neg_eq_add]
  have hright_congr : (∫ v in (0 : ℝ)..a, ((1 : ℂ) / (a : ℂ)) *
      ((1 - ((|v| : ℝ) : ℂ) / (a : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)))) =
      ((1 : ℂ) / (a : ℂ)) * ∫ v in (0 : ℝ)..a, (1 - (v : ℂ) / (a : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le ha.le] at hv
    rw [abs_of_nonneg hv.1]
  rw [hleft_congr, hright_congr]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      sincSqBandlimited_zero, Complex.ofReal_one]
    have hl : (∫ v in (-a)..(0 : ℝ), (1 + (v : ℂ) / (a : ℂ))) = (a : ℂ) / 2 := by
      have heq : (fun v : ℝ ↦ (1 + (v : ℂ) / (a : ℂ))) =
          fun v : ℝ ↦ ((1 + v / a : ℝ) : ℂ) := by ext v; push_cast; rfl
      rw [heq, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      simp only [smul_eq_mul, zero_sub, zero_pow two_ne_zero, even_two.neg_pow]
      push_cast; field_simp [hac]; ring
    have hr : (∫ v in (0 : ℝ)..a, (1 - (v : ℂ) / (a : ℂ))) = (a : ℂ) / 2 := by
      have heq : (fun v : ℝ ↦ (1 - (v : ℂ) / (a : ℂ))) =
          fun v : ℝ ↦ ((1 - v / a : ℝ) : ℂ) := by ext v; push_cast; rfl
      rw [heq, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      simp only [smul_eq_mul, sub_zero, zero_pow two_ne_zero]
      push_cast; field_simp [hac]; ring
    rw [hl, hr]; field_simp [hac]; ring
  · let α : ℂ := 2 * Real.pi * Complex.I * (x : ℂ)
    have hα : α ≠ 0 := by simp [α, Real.pi_ne_zero, Complex.I_ne_zero, hx0]
    rw [integral_tent_half_left ha α hα, integral_tent_half_right ha α hα, ← mul_add]
    have hθ : α * (a : ℂ) = ((2 * (a * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
      dsimp [α]; push_cast; ring
    have hnegθ : -(α * (a : ℂ)) = ((-(2 * (a * Real.pi * x)) : ℝ) : ℂ) * Complex.I := by
      rw [hθ]; push_cast; ring
    have hnum : Complex.exp (-(α * (a : ℂ))) + Complex.exp (α * (a : ℂ)) - 2 =
        ((-4 * (Real.sin (a * Real.pi * x)) ^ 2 : ℝ) : ℂ) := by
      rw [hnegθ, hθ, add_comm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, Real.cos_two_mul]
      push_cast
      linear_combination 4 * Complex.sin_sq_add_cos_sq ((a : ℂ) * (Real.pi : ℂ) * (x : ℂ))
    have hden : ((a : ℂ) ^ 2 * α ^ 2) = ((-4 * (a * Real.pi * x) ^ 2 : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have harg_ne : a * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' Real.pi_ne_zero) hx0
    rw [sincSqBandlimited_def, Real.sinc_of_ne_zero harg_ne]
    calc ((1 : ℂ) / (a : ℂ)) * ((1 / α + (Complex.exp (-(α * (a : ℂ))) - 1) / ((a : ℂ) * α ^ 2)) +
          (-(1 / α) + (Complex.exp (α * (a : ℂ)) - 1) / ((a : ℂ) * α ^ 2)))
        = (Complex.exp (-(α * (a : ℂ))) + Complex.exp (α * (a : ℂ)) - 2) /
            ((a : ℂ) ^ 2 * α ^ 2) := by field_simp [hac, hα]; ring
      _ = ((-4 * (Real.sin (a * Real.pi * x)) ^ 2 : ℝ) : ℂ) /
            ((-4 * (a * Real.pi * x) ^ 2 : ℝ) : ℂ) := by rw [hnum, hden]
      _ = ((Real.sin (a * Real.pi * x) / (a * Real.pi * x)) ^ 2 : ℝ) := by
          push_cast; field_simp [harg_ne]

/-- Complex-valued 1D Example 5.1 function on `EuclideanSpace ℝ (Fin 1)`. -/
def sincSqBandlimitedC (M : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (sincSqBandlimited M (x 0) : ℂ)

theorem sincSqBandlimitedC_def (M : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    sincSqBandlimitedC M x = (sincSqBandlimited M (x 0) : ℂ) := by rfl

@[fun_prop]
theorem continuous_sincSqBandlimitedC (M : ℕ) : Continuous (sincSqBandlimitedC M) := by
  unfold sincSqBandlimitedC; fun_prop

private lemma integrable_sincSqBandlimited_real {M : ℕ} (hM : 0 < M) :
    Integrable (sincSqBandlimited M) volume := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let c : ℝ := (M : ℝ) / 2 * Real.pi
  have hc : 0 < c := mul_pos (half_pos hMpos) Real.pi_pos
  have hdom : ∀ t : ℝ, ‖sincSqBandlimited M t‖ ≤ (1 + (c * t) ^ 2)⁻¹ * 2 := fun t ↦ by
    rw [Real.norm_of_nonneg (sincSqBandlimited_nonneg M t), sincSqBandlimited_def]
    by_cases ht : |c * t| ≤ 1
    · have h1 : (Real.sinc (c * t)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (Real.abs_sinc_le_one _)
      have hsq : (c * t) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (sq_le_one_iff₀ (abs_nonneg _)).mpr ht
      have hpos1 : (0 : ℝ) < 1 + (c * t) ^ 2 := by positivity
      calc (Real.sinc (c * t)) ^ 2 ≤ 1 := h1
        _ ≤ (1 + (c * t) ^ 2)⁻¹ * 2 := by
            rw [inv_mul_eq_div, le_div_iff₀ hpos1]; linarith
    · push Not at ht
      have hct_ne : c * t ≠ 0 := abs_pos.mp (zero_lt_one.trans ht)
      rw [Real.sinc_of_ne_zero hct_ne, div_pow, inv_mul_eq_div,
        div_le_div_iff₀ (sq_pos_iff.mpr hct_ne) (by positivity)]
      have hsin : (Real.sin (c * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hct2 : 1 ≤ (c * t) ^ 2 := by nlinarith [sq_abs (c * t)]
      nlinarith
  have hdom_int : Integrable (fun t : ℝ ↦ (1 + (c * t) ^ 2)⁻¹ * 2) volume :=
    (integrable_inv_one_add_sq.comp_mul_left' hc.ne').mul_const (2 : ℝ)
  exact hdom_int.mono' (continuous_sincSqBandlimited M).aestronglyMeasurable (.of_forall hdom)

private lemma integrable_sincSqBandlimited_complex_1d {M : ℕ} (hM : 0 < M) :
    Integrable (fun t : ℝ ↦ (sincSqBandlimited M t : ℂ)) volume :=
  (integrable_sincSqBandlimited_real hM).ofReal

/-- `sincSqBandlimitedC M` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 1)` for `0 < M`. -/
theorem integrable_sincSqBandlimitedC {M : ℕ} (hM : 0 < M) :
    Integrable (sincSqBandlimitedC M) volume := by
  have hpi : Integrable (fun u : Fin 1 → ℝ ↦ (sincSqBandlimited M (u 0) : ℂ)) volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding |>.mpr
      (integrable_sincSqBandlimited_complex_1d hM)
  exact ((PiLp.volume_preserving_ofLp (Fin 1)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding).mpr hpi

private lemma memLp_sincSqBandlimitedC {M : ℕ} (hM : 0 < M) :
    MemLp (sincSqBandlimitedC M) 2 volume :=
  memLp_two_of_integrable_norm_le_one (integrable_sincSqBandlimitedC hM) fun x ↦ by
    rw [sincSqBandlimitedC_def, Complex.norm_real,
      Real.norm_of_nonneg (sincSqBandlimited_nonneg M _)]
    exact sincSqBandlimited_le_one M _

/-- **Exact Fourier transform of `sincSqBandlimitedC M`** in Example 5.1:
$\mathcal{F}(\mathrm{sincSqBandlimitedC}\ M)(v) = \hat{f}_{\mathrm{tent}}(v_0)$ for all
$v \in \mathbb{R}^1$ and $M > 0$. -/
theorem fourier_sincSqBandlimitedC_eq {M : ℕ} (hM : 0 < M) (v : EuclideanSpace ℝ (Fin 1)) :
    𝓕 (sincSqBandlimitedC M) v = (tentSpectrum M (v 0) : ℂ) := by
  let g1 : ℝ → ℂ := fun t ↦ (tentSpectrum M t : ℂ)
  have hg1_int : Integrable g1 volume := (integrable_tentSpectrum M).ofReal
  have hg1_F_int : Integrable (𝓕 g1) volume := by
    have heq : 𝓕 g1 = fun x : ℝ ↦ (sincSqBandlimited M (-x) : ℂ) := by
      ext x
      rw [← neg_neg x, ← Real.fourierInv_eq_fourier_neg, fourierInv_tentSpectrum_eq hM (-x)]
      simp only [neg_neg]
    rw [heq]
    exact (integrable_sincSqBandlimited_complex_1d hM).comp_neg
  have h1d : 𝓕 (fun x : ℝ ↦ (sincSqBandlimited M x : ℂ)) (v 0) = (tentSpectrum M (v 0) : ℂ) := by
    have hfun : (fun x : ℝ ↦ (sincSqBandlimited M x : ℂ)) = 𝓕⁻ g1 :=
      funext fun x ↦ (fourierInv_tentSpectrum_eq hM x).symm
    have hg1_cont : Continuous g1 := Complex.continuous_ofReal.comp (continuous_tentSpectrum hM)
    rw [hfun]
    exact congr_fun (hg1_cont.fourier_fourierInv_eq hg1_int hg1_F_int) (v 0)
  have hvol1 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t : ℝ ↦ 𝐞 (-⟪t, v 0⟫_ℝ) • (sincSqBandlimited M t : ℂ))
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] at hvol1
  have hvol2 := (PiLp.volume_preserving_ofLp (Fin 1)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
    (fun u : Fin 1 → ℝ ↦ 𝐞 (-⟪u 0, v 0⟫_ℝ) • (sincSqBandlimited M (u 0) : ℂ))
  rw [← h1d, Real.fourier_eq, Real.fourier_eq, ← hvol1]
  refine (integral_congr_ae (.of_forall fun x : EuclideanSpace ℝ (Fin 1) ↦ ?_)).trans hvol2
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    sincSqBandlimitedC_def, RCLike.inner_apply, conj_trivial]
  congr 2
  have hinner : ⟪x, v⟫_ℝ = x.ofLp 0 * v.ofLp 0 := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  rw [hinner]; push_cast; ring

/-- **Bandlimitedness of `sincSqBandlimitedC M`** in Example 5.1:
$f(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$ belongs to $\mathcal{B}_{M/2}(\mathbb{R})$ for all
$M > 0$. -/
theorem isBandlimited_sincSqBandlimitedC {M : ℕ} (hM : 0 < M) :
    IsBandlimited 1 M (sincSqBandlimitedC M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine (isBandlimited_iff_of_memLp (memLp_sincSqBandlimitedC hM)).mpr
    ⟨continuous_sincSqBandlimitedC M, ?_⟩
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [(integrable_sincSqBandlimitedC hM).coeFn_fourier_toLp
    (memLp_sincSqBandlimitedC hM)] with v hv
  intro hnot
  rw [hv, fourier_sincSqBandlimitedC_eq hM v, tentSpectrum_eq_zero_of_gt, Complex.ofReal_zero]
  rw [mem_closedCube_iff, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, not_and_or] at hi
  rcases hi with hlo | hhi
  · push Not at hlo
    have hvneg : v 0 < 0 := by linarith [hMpos]
    rw [abs_of_neg hvneg]; linarith
  · push Not at hhi
    have hvpos : 0 < v 0 := by linarith [hMpos]
    rw [abs_of_pos hvpos]; linarith

/-- Scaled Chebyshev node (`\eqref{eq:points_cheb_scaled}`):
$x_j = \cos\left(\frac{j\pi}{N}\right)\cdot\left(\frac{1}{2} - \frac{m}{L}\right)$ for
$j \in \mathrm{Fin}\ N$ (corresponding to $j - 1$ for $1$-based $j = 1, \dots, N$). -/
def scaledChebyshevNode (m L N : ℕ) (j : Fin N) : ℝ :=
  Real.cos (((j.1 : ℝ) * Real.pi) / (N : ℝ)) * (1 / 2 - (m : ℝ) / (L : ℝ))

theorem scaledChebyshevNode_def (m L N : ℕ) (j : Fin N) :
    scaledChebyshevNode m L N j =
      Real.cos (((j.1 : ℝ) * Real.pi) / (N : ℝ)) * (1 / 2 - (m : ℝ) / (L : ℝ)) := by rfl

/-- When `2 * m ≤ L`, every scaled Chebyshev node lies in the closed truncated interval
`[-1/2 + m/L, 1/2 - m/L]`. -/
theorem scaledChebyshevNode_mem_closedCube {m L N : ℕ} (hL : 0 < L) (hmL : 2 * m ≤ L) (j : Fin N) :
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ scaledChebyshevNode m L N j) : EuclideanSpace ℝ (Fin 1)) ∈
      closedCube 1 (1 / 2 - (m : ℝ) / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hrad : 0 ≤ 1 / 2 - (m : ℝ) / (L : ℝ) := by
    have : 2 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
    have hdiv : (m : ℝ) / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hLpos]; linarith
    linarith
  rw [mem_closedCube_iff]; intro i; fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, ← abs_le, scaledChebyshevNode_def, abs_mul,
    abs_of_nonneg hrad]
  exact mul_le_of_le_one_left hrad (Real.abs_cos_le_one _)

/-- Maximum node approximation error (`\eqref{eq:err_NFFT_like}`):
$\max_{j=1,\dots,N} |f_j - f(x_j)|$ for $N > 0$. -/
def maxNodeApproxError {N : ℕ} (hN : 0 < N) (f_approx f_exact : Fin N → ℂ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j : Fin N ↦ ‖f_approx j - f_exact j‖

theorem maxNodeApproxError_nonneg {N : ℕ} (hN : 0 < N) (f_approx f_exact : Fin N → ℂ) :
    0 ≤ maxNodeApproxError hN f_approx f_exact :=
  (norm_nonneg _).trans (Finset.le_sup'
    (f := fun j : Fin N ↦ ‖f_approx j - f_exact j‖) (Finset.mem_univ ⟨0, hN⟩))

/-! ### 5. Joint Intended-Domain Non-Vacuity Certificates -/

/-- **Joint intended-domain non-vacuity for Example 5.1**: for $M = 20$, oversampling
$\lambda = 1$ ($L = M(1 + \lambda) = 40$), truncation $m = 5$, $N = M/2 = 10$, $\beta = 1$,
$\varphi = \varphi_{\sinh}$, $f(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$, and scaled Chebyshev nodes
$x_j$, all hypotheses of the paper's theorems hold simultaneously: $f \in \mathcal{B}_{M/2}(\R)
\cap L_1(\R)$ is nonzero, $(f(\ell/L)) \in \ell_1(\Z)$, $\varphi \in \Phi_{m,L}$,
$\hat{\psi}(k) \ne 0$ for all $k \in \mathcal{I}_M$, the algorithm output equals
$(\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}})\hat{\boldsymbol{f}}$, and
$\widehat{R_{\varphi,m} f} = \hat{\nu} \cdot \hat{\psi}$. -/
theorem joint_nonvacuity_example5_1 :
    let M : ℕ := 20
    let L : ℕ := 40
    let m : ℕ := 5
    let N : ℕ := 10
    let φ : ℝ → ℝ := sinhWindow m L 1
    let f : EuclideanSpace ℝ (Fin 1) → ℂ := sincSqBandlimitedC M
    let x : Fin N → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ scaledChebyshevNode m L N j
    Even M ∧ 0 < L ∧ M ≤ L ∧ 2 * m < L ∧
    IsWindowFunction m L φ ∧
    IsBandlimited 1 M f ∧
    Integrable f volume ∧
    f 0 = 1 ∧
    Summable (fun ℓ : Fin 1 → ℤ ↦ ‖f (gridPoint L ℓ)‖) ∧
    (∀ k ∈ freqIndexSet 1 M, regSincFourier L φ (intVec k) ≠ 0) ∧
    (∀ j : Fin N, x j ∈ closedCube 1 (1 / 2 - (m : ℝ) / (L : ℝ))) ∧
    (bandlimitedNFFTApprox L M m φ x (fun k ↦ 𝓕 f (intVec k)) =
      ((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF 1 L M *
        bandlimitedMatrixDpsi 1 L M φ) *ᵥ
        fun k : freqIndexSet 1 M ↦ 𝓕 f (intVec k.1)) ∧
    (∀ v : EuclideanSpace ℝ (Fin 1),
      𝓕 (regShannonApprox L φ f) v = sampleSeries L f v * regSincFourier L φ v) := by
  intro M L m N φ f x
  have hM : 0 < M := by decide
  have hL : 0 < L := by decide
  have hML : M ≤ L := by decide
  have hφ : IsWindowFunction m L φ :=
    isWindowFunction_sinhWindow (by decide) (by decide) zero_lt_one
  have hf : IsBandlimited 1 M f := isBandlimited_sincSqBandlimitedC hM
  have hf₁ : Integrable f volume := integrable_sincSqBandlimitedC hM
  have hsum : Summable (fun ℓ : Fin 1 → ℤ ↦ ‖f (gridPoint L ℓ)‖) :=
    summable_norm_samples_of_integrable hf hf₁ hL
  have hx : ∀ j : Fin N, x j ∈ closedCube 1 (1 / 2 - (m : ℝ) / (L : ℝ)) :=
    fun j ↦ scaledChebyshevNode_mem_closedCube hL (by decide) j
  refine ⟨⟨10, rfl⟩, hL, hML, by decide, hφ, hf, hf₁, ?_, hsum,
    fun k hk ↦ regSincFourier_intVec_ne_zero hφ hL hML hk, hx,
    bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube hφ hL hML hx _,
    fun v ↦ fourier_regShannonApprox_eq hφ hL hsum v⟩
  simp [f, sincSqBandlimitedC_def]

/-- **Multivariate intended-domain non-vacuity** in arbitrary dimension $d \ge 1$: for every
$d \ge 1$, $M = 20$, $L = 40$, $m = 5$, and $\varphi = \varphi_{\mathrm{cKB}}$ with $\beta = 1$,
there exists a nonzero $f \in \mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$ with
$\ell_1(\mathbb{Z}^d)$-summable samples, nonvanishing denominators $\hat{\psi}(\boldsymbol{k})$
on $\mathcal{I}_{\boldsymbol{M}}$, exact sparse matrix factorization
$\boldsymbol{f} = \boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}\hat{\boldsymbol{f}}$,
and Fubini–Tonelli spectral factorization
$\widehat{R_{\varphi,m} f} = \hat{\nu} \cdot \hat{\psi}$. -/
theorem joint_nonvacuity_multivariate (d : ℕ) :
    let M : ℕ := 20
    let L : ℕ := 40
    let m : ℕ := 5
    let φ : ℝ → ℝ := cKBWindow m L 1
    ∃ f : EuclideanSpace ℝ (Fin d) → ℂ,
      f ≠ 0 ∧
      IsWindowFunction m L φ ∧
      IsBandlimited d M f ∧
      Integrable f volume ∧
      Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖) ∧
      (∀ k ∈ freqIndexSet d M, regSincFourier L φ (intVec k) ≠ 0) ∧
      (∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin N, x j ∈ closedCube d (1 / 2 - (m : ℝ) / (L : ℝ))) →
        bandlimitedNFFTApprox L M m φ x (fun k ↦ 𝓕 f (intVec k)) =
          ((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
            bandlimitedMatrixDpsi d L M φ) *ᵥ
            fun k : freqIndexSet d M ↦ 𝓕 f (intVec k.1)) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        𝓕 (regShannonApprox L φ f) v = sampleSeries L f v * regSincFourier L φ v) := by
  intro M L m φ
  have hM : 0 < M := by decide
  have hL : 0 < L := by decide
  have hML : M ≤ L := by decide
  have hφ : IsWindowFunction m L φ :=
    isWindowFunction_cKBWindow (by decide) (by decide) zero_lt_one
  obtain ⟨f, hf, hf₁, _, hf_ne⟩ := exists_ne_zero_isBandlimited_integrable d hM
  have hsum := summable_norm_samples_of_integrable hf hf₁ hL
  exact ⟨f, hf_ne, hφ, hf, hf₁, hsum,
    fun k hk ↦ regSincFourier_intVec_ne_zero hφ hL hML hk,
    fun _ _ hx ↦ bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube hφ hL hML hx _,
    fun v ↦ fourier_regShannonApprox_eq hφ hL hsum v⟩

end Papers.arxiv_2502_07155
