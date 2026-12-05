module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagmur Kati, Ralf Toenjes, Benjamin
   Lindner, "Effects of inertia on the asynchronous state of a disordered Kuramoto model",
   arXiv:2503.08572 (v1), https://arxiv.org/abs/2503.08572. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08572.Dynamics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.Integration

/-!
# Power Spectra, IMF Self-Consistency, Correlation Times, and Rescaling

Formalization under standard Lean axioms of the spectral observables, iterative mean-field (IMF)
network noise autocorrelation and self-consistency equations, Wiener--Khinchin Fourier relations,
signed vs. absolute autocorrelation times, and exact time/frequency rescaling laws from Yagmur
Kati, Ralf Toenjes, and Benjamin Lindner, *Effects of inertia on the asynchronous state of a
disordered Kuramoto model* (`arXiv:2503.08572v1`).

## Main declarations

- `Papers.«arxiv-2503.08572».phasePointer`: unit-modulus phase pointer $x(t) = e^{i\theta(t)}$.
- `Papers.«arxiv-2503.08572».finiteTimeFourierTransform` and `finiteTimePowerSpectrum`: finite-time
  Fourier transform and power spectrum $T^{-1} \mathbb{E}[|\tilde{x}(\omega, T)|^2]$.
- `Papers.«arxiv-2503.08572».populationMeanSpectrum` and `empiricalMeanSpectrum`: ensemble-averaged
  and empirical finite-time mean power spectra across $N$ oscillators.
- `Papers.«arxiv-2503.08572».conj_complexLocalMeanField_mul_complexLocalMeanField` and
  `expectation_conj_complexLocalMeanField_mul_of_indep`: network noise autocorrelation
  $\langle \overline{\zeta_\ell(t)} \zeta_\ell(t') \rangle = (k^2 + K^2 / N) C_0(t' - t)$.
- `Papers.«arxiv-2503.08572».IsIMFSelfConsistentSpectrum`, `IsEffectiveIMFOscillatorSolution`, and
  `expectation_surrogateFourierNoise_normSq_div`: IMF self-consistency relation, effective single
  oscillator equation of motion, and Gaussian Fourier noise variance identity.
- `Papers.«arxiv-2503.08572».IsSpectralWidthAtRatio`, `signedCorrelationTime`, and
  `absCorrelationTime`: spectral width at relative height $\alpha$, signed correlation time
  $\hat{\tau}_C$, absolute correlation time $\tau_C$, and their comparison inequalities.
- `Papers.«arxiv-2503.08572».absCorrelationTime_rescale`, `signedCorrelationTime_rescale`, and
  `isSpectralWidthAtRatio_rescale_iff`: exact rescaling of correlation times and spectral widths
  under $\tau_0 = \gamma / k > 0$.

## Source correspondence

- `Kuramoto_Model_Inertia.tex`, Section 2.2 (Eqs. (5)--(7),
  lines 101--117), Section 3 (Eqs. (10)--(15), lines 135--163), Section 4.2 (Eqs. (16)--(20),
  lines 197--253), and Appendix A (`app:rescaling`, Eqs. (A3)--(A5), lines 377--391). See
  `README.md` (`## Formalization Notes`) for conjugation, Fourier normalization, and rescaling
  remarks.
-/

public section

namespace Papers.arxiv_2503_08572

open MeasureTheory ProbabilityTheory

section PowerSpectra

/-- Complex unit-modulus phase pointer $x(t) = e^{i \theta(t)}$ of an oscillator trajectory
$\theta : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def phasePointer (θ : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ t : ℂ))

/-- Unfolding lemma for `phasePointer`. -/
theorem phasePointer_def (θ : ℝ → ℝ) (t : ℝ) :
    phasePointer θ t = Complex.exp (Complex.I * (θ t : ℂ)) := by
  unfold phasePointer
  rfl

/-- Every phase pointer $x(t) = e^{i \theta(t)}$ has unit modulus. -/
@[simp]
theorem norm_phasePointer (θ : ℝ → ℝ) (t : ℝ) : ‖phasePointer θ t‖ = 1 := by
  rw [phasePointer_def]
  exact Complex.norm_exp_I_mul_ofReal (θ t)

/-- Unit-variance / unit-modulus product identity $x(t) \overline{x(t)} = 1$ for a phase pointer. -/
@[simp]
theorem phasePointer_mul_conj (θ : ℝ → ℝ) (t : ℝ) :
    phasePointer θ t * starRingEnd ℂ (phasePointer θ t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phasePointer]
  norm_num

/-- Finite-time Fourier transform $\tilde{x}(\omega, T) = \int_0^T e^{i \omega t} x(t)\,dt$ of a
complex signal $x : \mathbb{R} \to \mathbb{C}$ over $[0, T]$. -/
noncomputable def finiteTimeFourierTransform (x : ℝ → ℂ) (ω T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * x t

/-- Unfolding lemma for `finiteTimeFourierTransform`. -/
theorem finiteTimeFourierTransform_def (x : ℝ → ℂ) (ω T : ℝ) :
    finiteTimeFourierTransform x ω T =
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * x t := by
  unfold finiteTimeFourierTransform
  rfl

/-- Zero-frequency finite-time Fourier transform of a constant signal $x(t) \equiv c$ over
$[0, T]$. -/
@[simp]
theorem finiteTimeFourierTransform_const_zero (c : ℂ) (T : ℝ) :
    finiteTimeFourierTransform (fun _ ↦ c) 0 T = (T : ℂ) * c := by
  rw [finiteTimeFourierTransform_def]
  simp [intervalIntegral.integral_const]

/-- Time-dilation scaling of `finiteTimeFourierTransform`: rescaling $t \mapsto t / \tau$ with
$\tau \ne 0$ multiplies the transform by $\tau$ and evaluates at frequency $\tau \omega$ and
horizon $T / \tau$. -/
theorem finiteTimeFourierTransform_comp_div (x : ℝ → ℂ) (ω T : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    finiteTimeFourierTransform (fun t ↦ x (t / τ)) ω T =
      (τ : ℂ) * finiteTimeFourierTransform x (τ * ω) (T / τ) := by
  rw [finiteTimeFourierTransform_def, finiteTimeFourierTransform_def]
  let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((τ * ω : ℝ) : ℂ) * (u : ℂ)) * x u
  have hfn :
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * x (t / τ)) =
        fun t : ℝ ↦ g (t / τ) := by
    ext t
    simp only [g]
    congr 2
    push_cast
    field_simp [hτ]
  rw [hfn, intervalIntegral.integral_comp_div (f := g) hτ, zero_div, Complex.real_smul]

/-- Finite-time power spectrum $S_x(\omega; T) = T^{-1} \mathbb{E}[|\tilde{x}(\omega, T)|^2]$
averaged over realizations in a measure space $\Omega$. -/
noncomputable def finiteTimePowerSpectrum {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω T : ℝ) : ℝ :=
  T⁻¹ * ∫ sample : Ω, ‖finiteTimeFourierTransform (x sample) ω T‖ ^ 2

/-- Unfolding lemma for `finiteTimePowerSpectrum`. -/
theorem finiteTimePowerSpectrum_def {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω T : ℝ) :
    finiteTimePowerSpectrum x ω T =
      T⁻¹ * ∫ sample : Ω, ‖finiteTimeFourierTransform (x sample) ω T‖ ^ 2 := by
  unfold finiteTimePowerSpectrum
  rfl

/-- Nonnegativity of `finiteTimePowerSpectrum` for any horizon $T \ge 0$. -/
theorem finiteTimePowerSpectrum_nonneg {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω T : ℝ) (hT : 0 ≤ T) :
    0 ≤ finiteTimePowerSpectrum x ω T := by
  rw [finiteTimePowerSpectrum_def]
  exact mul_nonneg (inv_nonneg.mpr hT) (integral_nonneg fun _ : Ω ↦ sq_nonneg _)

/-- Unit-time linear growth of `finiteTimePowerSpectrum` at $\omega = 0$ for a deterministic
constant signal $x(t) \equiv c$ on a probability space: $S_x(0; T) = T \|c\|^2$. -/
theorem finiteTimePowerSpectrum_const_zero {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c : ℂ) (T : ℝ) :
    finiteTimePowerSpectrum (fun (_ : Ω) (_ : ℝ) ↦ c) 0 T = T * ‖c‖ ^ 2 := by
  rw [finiteTimePowerSpectrum_def]
  simp only [finiteTimeFourierTransform_const_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, integral_const, probReal_univ, one_smul]
  by_cases hT : T = 0
  · simp [hT]
  · field_simp [hT]

/-- Time-dilation scaling of `finiteTimePowerSpectrum` for $\tau > 0$: rescaling
$t \mapsto t / \tau$ yields $S_{x(\cdot / \tau)}(\omega; T) = \tau S_x(\tau \omega; T / \tau)$. -/
theorem finiteTimePowerSpectrum_comp_div {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω T : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    finiteTimePowerSpectrum (fun sample t ↦ x sample (t / τ)) ω T =
      τ * finiteTimePowerSpectrum x (τ * ω) (T / τ) := by
  have hτne : τ ≠ 0 := ne_of_gt hτ
  rw [finiteTimePowerSpectrum_def, finiteTimePowerSpectrum_def]
  have hsq : ∀ sample : Ω,
      ‖finiteTimeFourierTransform (fun t ↦ x sample (t / τ)) ω T‖ ^ 2 =
        τ ^ 2 * ‖finiteTimeFourierTransform (x sample) (τ * ω) (T / τ)‖ ^ 2 := by
    intro sample
    rw [finiteTimeFourierTransform_comp_div (x sample) ω T hτne, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ), mul_pow]
  simp_rw [hsq, integral_const_mul]
  field_simp [hτne]

/-- Asymptotic power spectral density $S_x(\omega) = \lim_{T \to \infty} T^{-1}
\mathbb{E}[|\tilde{x}(\omega, T)|^2]$ (Section 2.2, Eq. (5)). -/
noncomputable def powerSpectrum {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun T : ℝ ↦ finiteTimePowerSpectrum x ω T)

/-- Unfolding lemma for `powerSpectrum`. -/
theorem powerSpectrum_def {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω : ℝ) :
    powerSpectrum x ω =
      Filter.limUnder Filter.atTop (fun T : ℝ ↦ finiteTimePowerSpectrum x ω T) := by
  unfold powerSpectrum
  rfl

/-- Time-dilation scaling of `powerSpectrum` for $\tau > 0$: if $S_x(\tau \omega; U)$ converges
to $S_0$ as $U \to \infty$, then $S_{x(\cdot / \tau)}(\omega) = \tau S_0$. -/
theorem powerSpectrum_comp_div_of_tendsto {Ω : Type*} [MeasureSpace Ω]
    (x : Ω → ℝ → ℂ) (ω S₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (htend : Filter.Tendsto (fun U : ℝ ↦ finiteTimePowerSpectrum x (τ * ω) U)
      Filter.atTop (nhds S₀)) :
    powerSpectrum (fun sample t ↦ x sample (t / τ)) ω = τ * S₀ := by
  rw [powerSpectrum_def]
  have hcomp : Filter.Tendsto (fun T : ℝ ↦ T / τ) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const (inv_pos.mpr hτ) Filter.tendsto_id
  have hfn :
      (fun T : ℝ ↦ finiteTimePowerSpectrum (fun sample t ↦ x sample (t / τ)) ω T) =
        fun T : ℝ ↦ τ * finiteTimePowerSpectrum x (τ * ω) (T / τ) := by
    ext T
    exact finiteTimePowerSpectrum_comp_div x ω T hτ
  rw [hfn]
  exact ((htend.comp hcomp).const_mul τ).limUnder_eq

/-- Population-averaged power spectrum
$S_z(\omega) = \frac{1}{N} \sum_{\ell=1}^N S_{x_\ell}(\omega)$ (Section 2.2, Eq. (6)). -/
noncomputable def populationMeanSpectrum {N : ℕ} (S : Fin N → ℝ → ℝ) (ω : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ ℓ : Fin N, S ℓ ω

/-- Unfolding lemma for `populationMeanSpectrum`. -/
theorem populationMeanSpectrum_def {N : ℕ} (S : Fin N → ℝ → ℝ) (ω : ℝ) :
    populationMeanSpectrum S ω = (N : ℝ)⁻¹ * ∑ ℓ : Fin N, S ℓ ω := by
  unfold populationMeanSpectrum
  rfl

/-- Single-realization empirical mean squared Fourier amplitude
$\frac{1}{N} \sum_{\ell=1}^N |\tilde{x}_\ell(\omega, T)|^2$ (Section 2.2, Eq. (7)). -/
noncomputable def empiricalMeanSpectrum {N : ℕ} (x : Fin N → ℝ → ℂ) (ω T : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖finiteTimeFourierTransform (x ℓ) ω T‖ ^ 2

/-- Unfolding lemma for `empiricalMeanSpectrum`. -/
theorem empiricalMeanSpectrum_def {N : ℕ} (x : Fin N → ℝ → ℂ) (ω T : ℝ) :
    empiricalMeanSpectrum x ω T =
      (N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖finiteTimeFourierTransform (x ℓ) ω T‖ ^ 2 := by
  unfold empiricalMeanSpectrum
  rfl

/-- Exact factor-$T^{-1}$ normalization relating `empiricalMeanSpectrum` (Eq. (7)) to the
population mean of single-oscillator finite-time spectral densities $T^{-1} |\tilde{x}_\ell|^2$. -/
theorem inv_mul_empiricalMeanSpectrum {N : ℕ} (x : Fin N → ℝ → ℂ) (ω T : ℝ) :
    T⁻¹ * empiricalMeanSpectrum x ω T =
      (N : ℝ)⁻¹ * ∑ ℓ : Fin N, T⁻¹ * ‖finiteTimeFourierTransform (x ℓ) ω T‖ ^ 2 := by
  rw [empiricalMeanSpectrum_def, mul_left_comm, Finset.mul_sum]

/-- Concrete witness ($N = 1$, $T = 2$, $\omega = 0$, $\theta_0(t) = 0$) demonstrating that
`empiricalMeanSpectrum` (Eq. (7), which omits $T^{-1}$) equals $4 \ne 2$, whereas multiplying by
$T^{-1} = 1/2$ recovers the normalized single-oscillator spectral density $2$ of Eq. (5). -/
theorem empiricalMeanSpectrum_missing_inv_T_counterexample :
    let x : Fin 1 → ℝ → ℂ := fun _ ↦ phasePointer (fun _ ↦ 0)
    empiricalMeanSpectrum x 0 2 = 4 ∧
      (2 : ℝ)⁻¹ * empiricalMeanSpectrum x 0 2 = 2 ∧
      empiricalMeanSpectrum x 0 2 ≠
        (1 : ℝ)⁻¹ * ∑ ℓ : Fin 1, (2 : ℝ)⁻¹ * ‖finiteTimeFourierTransform (x ℓ) 0 2‖ ^ 2 := by
  dsimp only
  have hptr : phasePointer (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (1 : ℂ) := by
    ext t
    simp [phasePointer_def]
  have hft : finiteTimeFourierTransform (phasePointer (fun _ : ℝ ↦ (0 : ℝ))) 0 2 = (2 : ℂ) := by
    rw [hptr, finiteTimeFourierTransform_const_zero]
    norm_num
  have hnorm : ‖finiteTimeFourierTransform (phasePointer (fun _ : ℝ ↦ (0 : ℝ))) 0 2‖ ^ 2 = 4 := by
    rw [hft, Complex.norm_ofNat]
    norm_num
  have hemp : empiricalMeanSpectrum (fun _ : Fin 1 ↦ phasePointer (fun _ ↦ 0)) 0 2 = 4 := by
    rw [empiricalMeanSpectrum_def]
    simp [hnorm]
  rw [hemp]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm]
  norm_num

end PowerSpectra

section IMFNoise

private lemma conj_exp_I_mul_ofReal_mul_exp_I_mul_ofReal (a b : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (a : ℂ))) *
      Complex.exp (Complex.I * (b : ℂ)) =
    Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pointwise product expansion of the conjugated local mean field (Section 3, Eq. (10)):
$$\overline{\zeta_\ell(t)} \zeta_\ell(t') =
  \sum_{m,n=1}^N K_{\ell m} K_{\ell n} e^{i(\theta_n(t') - \theta_m(t))}.$$ -/
theorem conj_complexLocalMeanField_mul_complexLocalMeanField {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) (ℓ : Fin N) (t t' : ℝ) :
    starRingEnd ℂ (complexLocalMeanField K (θ t) ℓ) * complexLocalMeanField K (θ t') ℓ =
      ∑ m : Fin N, ∑ n : Fin N,
        ((K ℓ m * K ℓ n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ t' n - θ t m : ℝ) : ℂ)) := by
  rw [complexLocalMeanField_def, complexLocalMeanField_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  calc
    (K ℓ m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * (θ t m : ℂ))) *
        ((K ℓ n : ℂ) * Complex.exp (Complex.I * (θ t' n : ℂ))) =
      ((K ℓ m : ℂ) * (K ℓ n : ℂ)) *
        (starRingEnd ℂ (Complex.exp (Complex.I * (θ t m : ℂ))) *
          Complex.exp (Complex.I * (θ t' n : ℂ))) := by ring
    _ = ((K ℓ m : ℂ) * (K ℓ n : ℂ)) *
          Complex.exp (Complex.I * ((θ t' n - θ t m : ℝ) : ℂ)) := by
        rw [conj_exp_I_mul_ofReal_mul_exp_I_mul_ofReal]

/-- Purely algebraic contraction of the coupling second moment with uncorrelated identical
oscillator autocorrelations (Section 3, Eqs. (10)--(12)):
$$\sum_{m,n=1}^N \left(\frac{k^2}{N}\delta_{mn} + \frac{K_0^2}{N^2}\right) (\delta_{mn} C_0) =
  \left(k^2 + \frac{K_0^2}{N}\right) C_0.$$ -/
theorem sum_couplingSecondMoment_mul_uncorrelatedPhase {N : ℕ} (hN : 0 < N)
    (K₀ k : ℝ) (C₀ : ℂ) :
    (∑ m : Fin N, ∑ n : Fin N,
      (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) *
        (if m = n then C₀ else 0)) =
      ((k ^ 2 + K₀ ^ 2 / (N : ℝ) : ℝ) : ℂ) * C₀ := by
  have hinner : ∀ m : Fin N,
      (∑ n : Fin N,
        (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) *
          (if m = n then C₀ else 0)) =
      (((k ^ 2 / (N : ℝ) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) * C₀) := by
    intro m
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      simp [hnm.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ m))
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [hNne, hNneC]

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasureSpace Ω]
    {s : Finset ι} {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ sample, ∑ i ∈ s, f i sample = ∑ i ∈ s, ∫ sample, f i sample := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun sample ↦ ∑ i ∈ s, f i sample) := by
      clear ha ih ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    rw [integral_add (f := f a) (g := fun sample ↦ ∑ i ∈ s, f i sample) ha_int hsum_int,
      ih hs_int]

/-- Counterexample demonstrating that omitting conjugation on the first factor $\zeta_\ell(t)$ in
Section 3 (Eq. (10), line 136) violates the phase-difference expansion: for $N = 1$, $K = [[1]]$,
and $\theta_0(t) = \pi/2$, $\theta_0(t') = \pi/2$, we have $\zeta_0(t) \zeta_0(t') = i^2 = -1$
whereas $\sum K K e^{i(\theta(t') - \theta(t))} = 1 \ne -1$. -/
theorem unconjugated_localMeanField_mul_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let θ : ℝ → Fin 1 → ℝ := fun _ _ ↦ Real.pi / 2
    complexLocalMeanField K (θ 0) 0 * complexLocalMeanField K (θ 0) 0 ≠
      ∑ m : Fin 1, ∑ n : Fin 1,
        ((K 0 m * K 0 n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ 0 n - θ 0 m : ℝ) : ℂ)) := by
  dsimp only
  simp only [complexLocalMeanField_def, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Complex.ofReal_one, one_mul, mul_one, sub_self, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im] at hre
  norm_num [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre

/-- Network noise autocorrelation identity (Section 3, Eqs. (10)--(12), `eq:zeta1`): when the
coupling row $G_{\ell \cdot}$ has independent zero-mean unit-variance entries, is independent of
the phase pointers $(e^{i(\theta_n(t') - \theta_m(t))})$, and distinct oscillators $m \ne n$ have
uncorrelated zero-mean phase pointers with identical diagonal autocorrelation $C_0$, we have
$$\mathbb{E}\left[\overline{\zeta_\ell(t)} \zeta_\ell(t')\right] =
  \left(k^2 + \frac{K_0^2}{N}\right) C_0.$$ -/
theorem expectation_conj_complexLocalMeanField_mul_of_indep {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ} (hN : 0 < N) (K₀ k : ℝ)
    (G : Ω → Matrix (Fin N) (Fin N) ℝ) (θ : Ω → ℝ → Fin N → ℝ) (ℓ : Fin N) (t t' : ℝ) (C₀ : ℂ)
    (hmeasG : ∀ j : Fin N, Measurable (fun sample : Ω ↦ G sample ℓ j))
    (hintG1 : ∀ j : Fin N, Integrable (fun sample : Ω ↦ G sample ℓ j))
    (hintG2 : ∀ j : Fin N, Integrable (fun sample : Ω ↦ G sample ℓ j ^ 2))
    (hindepG : Pairwise fun j₁ j₂ ↦
      (fun sample : Ω ↦ G sample ℓ j₁) ⟂ᵢ[(volume : Measure Ω)] (fun sample : Ω ↦ G sample ℓ j₂))
    (hmeanG : ∀ j : Fin N, ∫ sample : Ω, G sample ℓ j = 0)
    (hvarG : ∀ j : Fin N, ∫ sample : Ω, G sample ℓ j ^ 2 = 1)
    (hmeasθ : ∀ s : ℝ, ∀ j : Fin N,
      Measurable (fun sample : Ω ↦ Complex.exp (Complex.I * (θ sample s j : ℂ))))
    (hindepGθ : ∀ m n : Fin N,
      (fun sample : Ω ↦
        ((randomCouplingMatrix K₀ k (G sample) ℓ m *
          randomCouplingMatrix K₀ k (G sample) ℓ n : ℝ) : ℂ))
        ⟂ᵢ[(volume : Measure Ω)]
      (fun sample : Ω ↦ Complex.exp (Complex.I * ((θ sample t' n - θ sample t m : ℝ) : ℂ))))
    (hindepθ : ∀ m n : Fin N, m ≠ n →
      (fun sample : Ω ↦ Complex.exp (Complex.I * (θ sample t' n : ℂ)))
        ⟂ᵢ[(volume : Measure Ω)]
      (fun sample : Ω ↦ starRingEnd ℂ (Complex.exp (Complex.I * (θ sample t m : ℂ)))))
    (hmeanθ : ∀ m : Fin N,
      ∫ sample : Ω, Complex.exp (Complex.I * (θ sample t' m : ℂ)) = 0)
    (hdiag : ∀ m : Fin N,
      ∫ sample : Ω, Complex.exp (Complex.I * ((θ sample t' m - θ sample t m : ℝ) : ℂ)) = C₀) :
    (∫ sample : Ω,
      starRingEnd ℂ (complexLocalMeanField (randomCouplingMatrix K₀ k (G sample)) (θ sample t) ℓ) *
        complexLocalMeanField (randomCouplingMatrix K₀ k (G sample)) (θ sample t') ℓ) =
      ((k ^ 2 + K₀ ^ 2 / (N : ℝ) : ℝ) : ℂ) * C₀ := by
  let couplingFactor : Fin N → Fin N → Ω → ℂ := fun m n sample ↦
    ((randomCouplingMatrix K₀ k (G sample) ℓ m *
      randomCouplingMatrix K₀ k (G sample) ℓ n : ℝ) : ℂ)
  let phaseFactor : Fin N → Fin N → Ω → ℂ := fun m n sample ↦
    Complex.exp (Complex.I * ((θ sample t' n - θ sample t m : ℝ) : ℂ))
  have hK_int_real : ∀ m n : Fin N, Integrable (fun sample : Ω ↦
      randomCouplingMatrix K₀ k (G sample) ℓ m * randomCouplingMatrix K₀ k (G sample) ℓ n) := by
    intro m n
    let a : ℝ := K₀ / (N : ℝ)
    let b : ℝ := k / Real.sqrt (N : ℝ)
    have hexpK : ∀ sample : Ω,
        randomCouplingMatrix K₀ k (G sample) ℓ m * randomCouplingMatrix K₀ k (G sample) ℓ n =
          (a ^ 2 + a * b * G sample ℓ m) +
            (a * b * G sample ℓ n + b ^ 2 * (G sample ℓ m * G sample ℓ n)) := by
      intro sample
      simp only [randomCouplingMatrix_apply, a, b]
      ring
    have hprod_int : Integrable (fun sample : Ω ↦ G sample ℓ m * G sample ℓ n) := by
      by_cases hmn : m = n
      · subst hmn
        simpa [sq] using hintG2 m
      · exact (hindepG hmn).integrable_mul (hintG1 m) (hintG1 n)
    refine Integrable.congr ?_ (Filter.Eventually.of_forall fun sample ↦ (hexpK sample).symm)
    exact ((integrable_const _).add ((hintG1 m).const_mul _)).add
      (((hintG1 n).const_mul _).add (hprod_int.const_mul _))
  have hK_intC : ∀ m n : Fin N, Integrable (couplingFactor m n) :=
    fun m n ↦ Complex.ofRealCLM.integrable_comp (hK_int_real m n)
  have hphase_eq : ∀ m n : Fin N, phaseFactor m n = fun sample : Ω ↦
      Complex.exp (Complex.I * (θ sample t' n : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (θ sample t m : ℂ))) := by
    intro m n
    ext sample
    dsimp only [phaseFactor]
    rw [mul_comm (Complex.exp (Complex.I * (θ sample t' n : ℂ))),
      conj_exp_I_mul_ofReal_mul_exp_I_mul_ofReal]
  have hphase_meas : ∀ m n : Fin N, Measurable (phaseFactor m n) := by
    intro m n
    rw [hphase_eq m n]
    exact (hmeasθ t' n).mul (Complex.continuous_conj.measurable.comp (hmeasθ t m))
  have hphase_int : ∀ m n : Fin N, Integrable (phaseFactor m n) := by
    intro m n
    refine Integrable.of_bound (hphase_meas m n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun sample ↦ ?_)
    dsimp only [phaseFactor]
    rw [Complex.norm_exp_I_mul_ofReal]
  have hint_prod : ∀ m n : Fin N,
      Integrable (fun sample : Ω ↦ couplingFactor m n sample * phaseFactor m n sample) :=
    fun m n ↦ (hindepGθ m n).integrable_mul (hK_intC m n) (hphase_int m n)
  have hexp : ∀ sample : Ω,
      starRingEnd ℂ (complexLocalMeanField (randomCouplingMatrix K₀ k (G sample)) (θ sample t) ℓ) *
        complexLocalMeanField (randomCouplingMatrix K₀ k (G sample)) (θ sample t') ℓ =
      ∑ m : Fin N, ∑ n : Fin N, couplingFactor m n sample * phaseFactor m n sample :=
    fun sample ↦
      conj_complexLocalMeanField_mul_complexLocalMeanField
        (randomCouplingMatrix K₀ k (G sample)) (θ sample) ℓ t t'
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finset_sum_complex fun m _ ↦ by
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      exact (hint_prod m n).add ih]
  have hfact : ∀ m n : Fin N,
      ∫ sample : Ω, couplingFactor m n sample * phaseFactor m n sample =
        (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) *
          (if m = n then C₀ else 0) := by
    intro m n
    have hsplit :
        ∫ sample : Ω, couplingFactor m n sample * phaseFactor m n sample =
          (∫ sample : Ω, couplingFactor m n sample) * ∫ sample : Ω, phaseFactor m n sample :=
      (hindepGθ m n).integral_mul_eq_mul_integral
        (hK_intC m n).aestronglyMeasurable (hphase_meas m n).aestronglyMeasurable
    have hKval :
        ∫ sample : Ω, couplingFactor m n sample =
          (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hK_int_real m n)
      have hKreal := expectation_randomCouplingMatrix_mul K₀ k G ℓ m n
        hmeasG hintG1 hintG2 hindepG hmeanG hvarG
      dsimp only [couplingFactor]
      calc
        (∫ sample : Ω,
          ((randomCouplingMatrix K₀ k (G sample) ℓ m *
            randomCouplingMatrix K₀ k (G sample) ℓ n : ℝ) : ℂ)) =
          (∫ sample : Ω, Complex.ofRealCLM
            (randomCouplingMatrix K₀ k (G sample) ℓ m *
              randomCouplingMatrix K₀ k (G sample) ℓ n)) := rfl
        _ = ((∫ sample : Ω,
              randomCouplingMatrix K₀ k (G sample) ℓ m *
                randomCouplingMatrix K₀ k (G sample) ℓ n : ℝ) : ℂ) := hcomm
        _ = (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
          rw [hKreal]
    have hθval : ∫ sample : Ω, phaseFactor m n sample = if m = n then C₀ else 0 := by
      split_ifs with hmn
      · subst hmn
        exact hdiag m
      · rw [hphase_eq m n]
        have hind :=
          (hindepθ m n hmn).integral_mul_eq_mul_integral
            (hmeasθ t' n).aestronglyMeasurable
            (Complex.continuous_conj.measurable.comp (hmeasθ t m)).aestronglyMeasurable
        change ∫ sample : Ω,
            ((fun s ↦ Complex.exp (Complex.I * (θ s t' n : ℂ))) *
              (fun s ↦ starRingEnd ℂ (Complex.exp (Complex.I * (θ s t m : ℂ))))) sample = 0
        rw [hind, hmeanθ n, zero_mul]
    rw [hsplit, hKval, hθval]
  have hdouble :
      (∑ m : Fin N, ∫ sample : Ω, ∑ n : Fin N,
        couplingFactor m n sample * phaseFactor m n sample) =
      ∑ m : Fin N, ∑ n : Fin N,
        (((if m = n then k ^ 2 / (N : ℝ) else 0) + K₀ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) *
          (if m = n then C₀ else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finset_sum_complex fun n _ ↦ hint_prod m n]
    refine Finset.sum_congr rfl fun n _ ↦ hfact m n
  rw [hdouble, sum_couplingSecondMoment_mul_uncorrelatedPhase hN K₀ k C₀]

/-- IMF spectral self-consistency condition (Section 3, Eq. (13), `eq:spec_zeta`):
$$S_\zeta(\omega) = \left(k^2 + \frac{K_0^2}{N}\right) S_z(\omega).$$ -/
def IsIMFSelfConsistentSpectrum (N : ℕ) (K₀ k : ℝ) (S_ζ S_z : ℝ → ℝ) : Prop :=
  ∀ ω : ℝ, S_ζ ω = (k ^ 2 + K₀ ^ 2 / (N : ℝ)) * S_z ω

/-- Unfolding lemma for `IsIMFSelfConsistentSpectrum`. -/
theorem isIMFSelfConsistentSpectrum_def (N : ℕ) (K₀ k : ℝ) (S_ζ S_z : ℝ → ℝ) :
    IsIMFSelfConsistentSpectrum N K₀ k S_ζ S_z ↔
      ∀ ω : ℝ, S_ζ ω = (k ^ 2 + K₀ ^ 2 / (N : ℝ)) * S_z ω := by
  unfold IsIMFSelfConsistentSpectrum
  rfl

/-- At vanishing mean-field coupling $K_0 = 0$, the IMF self-consistency relation reduces to
$S_\zeta(\omega) = k^2 S_z(\omega)$. -/
theorem isIMFSelfConsistentSpectrum_zero_meanField (N : ℕ) (k : ℝ) (S_ζ S_z : ℝ → ℝ) :
    IsIMFSelfConsistentSpectrum N 0 k S_ζ S_z ↔ ∀ ω : ℝ, S_ζ ω = k ^ 2 * S_z ω := by
  rw [isIMFSelfConsistentSpectrum_def]
  simp

/-- Effective single-oscillator stochastic differential equation in the IMF method
(Section 3, Eq. (14), `eq:eomIMF`):
$$m \ddot{\theta}(t) + \dot{\theta}(t) = \sigma_\omega \xi_\omega +
  \mathrm{Im}\left(e^{-i\theta(t)} \zeta(t)\right).$$ -/
def IsEffectiveIMFOscillatorSolution (m σ_ω ξ_ω : ℝ) (ζ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    DifferentiableAt ℝ θ t ∧
    DifferentiableAt ℝ (deriv θ) t ∧
    m * deriv (deriv θ) t + deriv θ t =
      σ_ω * ξ_ω + (Complex.exp (-(Complex.I * (θ t : ℂ))) * ζ t).im

/-- Unfolding lemma for `IsEffectiveIMFOscillatorSolution`. -/
theorem isEffectiveIMFOscillatorSolution_def (m σ_ω ξ_ω : ℝ) (ζ : ℝ → ℂ) (θ : ℝ → ℝ) :
    IsEffectiveIMFOscillatorSolution m σ_ω ξ_ω ζ θ ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ θ t ∧
        DifferentiableAt ℝ (deriv θ) t ∧
        m * deriv (deriv θ) t + deriv θ t =
          σ_ω * ξ_ω + (Complex.exp (-(Complex.I * (θ t : ℂ))) * ζ t).im := by
  unfold IsEffectiveIMFOscillatorSolution
  rfl

/-- Every oscillator trajectory $\theta_\ell$ of a unit-damping ($\gamma = 1$) inertial Kuramoto
network with natural frequencies $\omega_\ell = \sigma_\omega \xi_\ell$ satisfies the effective
single-oscillator IMF equation driven by $\zeta_\ell(t) = \mathrm{complexLocalMeanField}\,K\,
(\theta(t))\,\ell$. -/
theorem isInertialKuramotoSolution_unitDamping_implies_effectiveIMF {N : ℕ}
    (m σ_ω : ℝ) (ξ : Fin N → ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ)
    (hsol : IsInertialKuramotoSolution m 1 (fun ℓ ↦ σ_ω * ξ ℓ) K θ) (ℓ : Fin N) :
    IsEffectiveIMFOscillatorSolution m σ_ω (ξ ℓ)
      (fun t ↦ complexLocalMeanField K (θ t) ℓ) (fun t ↦ θ t ℓ) := by
  have hlmf :=
    (isInertialKuramotoSolution_unitDamping_iff_localMeanField
      m (fun j ↦ σ_ω * ξ j) K θ).mp hsol
  intro t
  exact hlmf t ℓ

/-- Surrogate Gaussian Fourier mode $\tilde{\zeta}(\omega) = (\mathcal{G}_r(\omega) +
i \mathcal{G}_i(\omega)) \sqrt{S_\zeta(\omega) T / 2}$ generated in the IMF algorithm
(Section 3, Eq. (15), `eq:tildezeta`). -/
noncomputable def surrogateFourierNoise (S_ζ T g_r g_i : ℝ) : ℂ :=
  ((g_r : ℂ) + Complex.I * (g_i : ℂ)) * (Real.sqrt (S_ζ * T / 2) : ℂ)

/-- Unfolding lemma for `surrogateFourierNoise`. -/
theorem surrogateFourierNoise_def (S_ζ T g_r g_i : ℝ) :
    surrogateFourierNoise S_ζ T g_r g_i =
      ((g_r : ℂ) + Complex.I * (g_i : ℂ)) * (Real.sqrt (S_ζ * T / 2) : ℂ) := by
  unfold surrogateFourierNoise
  rfl

/-- Pointwise squared modulus identity for `surrogateFourierNoise`:
$|\tilde{\zeta}|^2 = (g_r^2 + g_i^2) \left(\sqrt{S_\zeta T / 2}\right)^2$. -/
theorem normSq_surrogateFourierNoise (S_ζ T g_r g_i : ℝ) :
    ‖surrogateFourierNoise S_ζ T g_r g_i‖ ^ 2 =
      (g_r ^ 2 + g_i ^ 2) * (Real.sqrt (S_ζ * T / 2)) ^ 2 := by
  rw [surrogateFourierNoise_def, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add]
  ring

/-- Spectral consistency of the IMF Fourier surrogate (Section 3, Eq. (15)): for $S_\zeta \ge 0$,
$T > 0$, and unit-variance components $g_r, g_i$, the normalized expected squared modulus equals
$T^{-1} \mathbb{E}[|\tilde{\zeta}(\omega)|^2] = S_\zeta(\omega)$. -/
theorem expectation_surrogateFourierNoise_normSq_div {Ω : Type*} [MeasureSpace Ω]
    {S_ζ T : ℝ} (hS : 0 ≤ S_ζ) (hT : 0 < T) (g_r g_i : Ω → ℝ)
    (hint_r : Integrable (fun sample : Ω ↦ g_r sample ^ 2))
    (hint_i : Integrable (fun sample : Ω ↦ g_i sample ^ 2))
    (hvar_r : ∫ sample : Ω, g_r sample ^ 2 = 1)
    (hvar_i : ∫ sample : Ω, g_i sample ^ 2 = 1) :
    T⁻¹ * ∫ sample : Ω, ‖surrogateFourierNoise S_ζ T (g_r sample) (g_i sample)‖ ^ 2 = S_ζ := by
  have hsq : ∀ sample : Ω,
      ‖surrogateFourierNoise S_ζ T (g_r sample) (g_i sample)‖ ^ 2 =
        (g_r sample ^ 2 + g_i sample ^ 2) * (S_ζ * T / 2) := by
    intro sample
    rw [normSq_surrogateFourierNoise, Real.sq_sqrt (by positivity)]
  simp_rw [hsq]
  rw [integral_mul_const, integral_add hint_r hint_i, hvar_r, hvar_i]
  have hTne : T ≠ 0 := ne_of_gt hT
  field_simp [hTne]
  ring

end IMFNoise

section SpectralWidthAndCorrelationTime

/-- Spectral bandwidth predicate at relative height $\alpha$ (Section 4.2, Eq. (16), where
$\alpha = 4/5 = 0.8$): $\omega_L \le \omega_R$, $S(\omega_L) = S(\omega_R) =
\alpha S(\omega_{\max})$, and $\Delta\omega = \omega_R - \omega_L$. -/
def IsSpectralWidthAtRatio (S : ℝ → ℝ) (α ω_max ω_L ω_R Δω : ℝ) : Prop :=
  ω_L ≤ ω_R ∧ S ω_L = α * S ω_max ∧ S ω_R = α * S ω_max ∧ Δω = ω_R - ω_L

/-- Unfolding lemma for `IsSpectralWidthAtRatio`. -/
theorem isSpectralWidthAtRatio_def (S : ℝ → ℝ) (α ω_max ω_L ω_R Δω : ℝ) :
    IsSpectralWidthAtRatio S α ω_max ω_L ω_R Δω ↔
      ω_L ≤ ω_R ∧ S ω_L = α * S ω_max ∧ S ω_R = α * S ω_max ∧ Δω = ω_R - ω_L := by
  unfold IsSpectralWidthAtRatio
  rfl

/-- Nonnegativity of the spectral bandwidth $\Delta\omega = \omega_R - \omega_L \ge 0$. -/
theorem isSpectralWidthAtRatio_nonneg {S : ℝ → ℝ} {α ω_max ω_L ω_R Δω : ℝ}
    (h : IsSpectralWidthAtRatio S α ω_max ω_L ω_R Δω) : 0 ≤ Δω := by
  rcases h with ⟨hle, _, _, rfl⟩
  linarith

/-- Signed autocorrelation time $\hat{\tau}_C = \int_0^\infty \frac{C(\tau)}{C(0)}\,d\tau$
(Section 4.2, Eq. (17), `eq:tauc`). -/
noncomputable def signedCorrelationTime (C : ℝ → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), C τ / C 0

/-- Unfolding lemma for `signedCorrelationTime`. -/
theorem signedCorrelationTime_def (C : ℝ → ℝ) :
    signedCorrelationTime C = ∫ τ in Set.Ioi (0 : ℝ), C τ / C 0 := by
  unfold signedCorrelationTime
  rfl

/-- Absolute autocorrelation time $\tau_C = \int_0^\infty \left|\frac{C(\tau)}{C(0)}\right|\,d\tau$
(Section 4.2, Eq. (19), `eq:tauc_absval`). -/
noncomputable def absCorrelationTime (C : ℝ → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), |C τ / C 0|

/-- Unfolding lemma for `absCorrelationTime`. -/
theorem absCorrelationTime_def (C : ℝ → ℝ) :
    absCorrelationTime C = ∫ τ in Set.Ioi (0 : ℝ), |C τ / C 0| := by
  unfold absCorrelationTime
  rfl

/-- Forward Wiener--Khinchin power spectral density
$S(\omega) = \mathrm{Re} \int_{-\infty}^\infty e^{i\omega\tau} C(\tau)\,d\tau$. -/
noncomputable def wienerKhinchinSpectrum (C : ℝ → ℝ) (ω : ℝ) : ℝ :=
  (∫ τ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (C τ : ℂ)).re

/-- Unfolding lemma for `wienerKhinchinSpectrum`. -/
theorem wienerKhinchinSpectrum_def (C : ℝ → ℝ) (ω : ℝ) :
    wienerKhinchinSpectrum C ω =
      (∫ τ : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (C τ : ℂ)).re := by
  unfold wienerKhinchinSpectrum
  rfl

/-- Inverse Wiener--Khinchin transform with the canonical $(2\pi)^{-1}$ Fourier measure factor:
$C(\tau) = \frac{1}{2\pi} \mathrm{Re} \int_{-\infty}^\infty S(\omega) e^{-i\omega\tau}\,d\omega$. -/
noncomputable def wienerKhinchinInverse (S : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ ω : ℝ, (S ω : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ)))).re

/-- Unfolding lemma for `wienerKhinchinInverse`. -/
theorem wienerKhinchinInverse_def (S : ℝ → ℝ) (τ : ℝ) :
    wienerKhinchinInverse S τ =
      (2 * Real.pi)⁻¹ *
        (∫ ω : ℝ, (S ω : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ)))).re := by
  unfold wienerKhinchinInverse
  rfl

/-- Zero-frequency power spectrum identity for an even unit-variance autocorrelation function
($C(0) = 1$, $C(-\tau) = C(\tau)$): $S(0) = 2 \hat{\tau}_C$ (Section 4.2, line 212). -/
theorem wienerKhinchinSpectrum_zero_eq_two_mul_signedCorrelationTime (C : ℝ → ℝ)
    (hC0 : C 0 = 1) (heven : ∀ τ : ℝ, C (-τ) = C τ)
    (hint : IntegrableOn C (Set.Ioi (0 : ℝ))) :
    wienerKhinchinSpectrum C 0 = 2 * signedCorrelationTime C := by
  rw [wienerKhinchinSpectrum_def, signedCorrelationTime_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, hC0, div_one]
  have habs : C = fun τ : ℝ ↦ C |τ| := by
    ext τ
    rcases le_total 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ]
    · rw [abs_of_nonpos hτ, heven τ]
  have hCint : Integrable C := by
    have hint_neg : IntegrableOn C (Set.Iio (0 : ℝ)) := by
      have hcongr : IntegrableOn (fun τ : ℝ ↦ C (-τ)) (Set.Iio (0 : ℝ)) := by
        have hcomp := hint.comp_neg
        simpa using hcomp
      exact hcongr.congr_fun (fun τ _ ↦ heven τ) measurableSet_Iio
    have hint_zero : IntegrableOn C {(0 : ℝ)} := by simp
    have huni : Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} ∪ Set.Ioi (0 : ℝ) = Set.univ := by
      ext τ
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      exact or_assoc.mpr (lt_trichotomy τ 0)
    rw [← integrableOn_univ, ← huni]
    exact (hint_neg.union hint_zero).union hint
  have hCintC : Integrable (fun τ : ℝ ↦ (C τ : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hCint
  have hre : (∫ τ : ℝ, (C τ : ℂ)).re = ∫ τ : ℝ, C τ := by
    simpa using (Complex.reCLM.integral_comp_comm hCintC).symm
  rw [hre]
  conv_lhs => rw [habs]
  exact integral_comp_abs

/-- Corollary expressing the signed correlation time as half the zero-frequency power spectrum:
$\hat{\tau}_C = S(0) / 2$ (Section 4.2, line 212). -/
theorem signedCorrelationTime_eq_wienerKhinchinSpectrum_zero_div_two (C : ℝ → ℝ)
    (hC0 : C 0 = 1) (heven : ∀ τ : ℝ, C (-τ) = C τ)
    (hint : IntegrableOn C (Set.Ioi (0 : ℝ))) :
    signedCorrelationTime C = wienerKhinchinSpectrum C 0 / 2 := by
  rw [wienerKhinchinSpectrum_zero_eq_two_mul_signedCorrelationTime C hC0 heven hint]
  ring

private lemma wienerKhinchinSpectrum_exp_neg_abs (ω : ℝ) :
    wienerKhinchinSpectrum (fun τ : ℝ ↦ Real.exp (-|τ|)) ω = 2 * (1 + ω ^ 2)⁻¹ := by
  rw [wienerKhinchinSpectrum_def]
  let a₁ : ℂ := Complex.I * (ω : ℂ) - 1
  let a₂ : ℂ := Complex.I * (ω : ℂ) + 1
  have ha₁_re : a₁.re < 0 := by simp [a₁]
  have ha₂_re : 0 < a₂.re := by simp [a₂]
  have hint_Ioi :
      IntegrableOn
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ))
        (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_complex_Ioi ha₁_re 0).congr_fun (fun τ hτ ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos hτ, Complex.ofReal_exp, ← Complex.exp_add]
    simp only [a₁, Complex.ofReal_neg]
    ring_nf
  have hint_Iic :
      IntegrableOn
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ))
        (Set.Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_complex_Iic ha₂_re 0).congr_fun (fun τ hτ ↦ ?_)
      measurableSet_Iic
    rw [abs_of_nonpos hτ, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
    simp only [a₂]
    ring_nf
  have hint_univ :
      Integrable
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_univ
  rw [Set.compl_Iic] at hsplit
  rw [← hsplit]
  have hval_Iic :
      (∫ τ : ℝ in Set.Iic (0 : ℝ),
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ)) = 1 / a₂ := by
    have hcongr :
        (∫ τ : ℝ in Set.Iic (0 : ℝ),
          Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ)) =
        ∫ τ : ℝ in Set.Iic (0 : ℝ), Complex.exp (a₂ * (τ : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ ?_
      rw [abs_of_nonpos hτ, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [a₂]
      ring
    rw [hcongr, integral_exp_mul_complex_Iic ha₂_re 0]
    simp
  have hval_Ioi :
      (∫ τ : ℝ in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ)) = -1 / a₁ := by
    have hcongr :
        (∫ τ : ℝ in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (Real.exp (-|τ|) : ℂ)) =
        ∫ τ : ℝ in Set.Ioi (0 : ℝ), Complex.exp (a₁ * (τ : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [abs_of_pos hτ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [a₁, Complex.ofReal_neg]
      ring
    rw [hcongr, integral_exp_mul_complex_Ioi ha₁_re 0]
    simp
  rw [hval_Iic, hval_Ioi]
  have ha₁_ne : a₁ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [a₁] at hre
  have ha₂_ne : a₂ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [a₂] at hre
  have hden : (1 + (ω : ℂ) ^ 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [sq] at hre
    nlinarith
  have hsum : 1 / a₂ + -1 / a₁ = ((2 * (1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [div_add_div _ _ ha₂_ne ha₁_ne]
    have hnum : 1 * a₁ + a₂ * -1 = -2 := by
      simp only [a₁, a₂]
      ring
    have hprod : a₂ * a₁ = -(1 + (ω : ℂ) ^ 2) := by
      calc
        a₂ * a₁ = Complex.I ^ 2 * (ω : ℂ) ^ 2 - 1 := by
          simp only [a₁, a₂]
          ring
        _ = (-1) * (ω : ℂ) ^ 2 - 1 := by rw [Complex.I_sq]
        _ = -(1 + (ω : ℂ) ^ 2) := by ring
    rw [hnum, hprod, neg_div_neg_eq, div_eq_mul_inv]
    push_cast
    rfl
  rw [hsum, Complex.ofReal_re]

/-- Counterexample showing the necessity of the $(2\pi)^{-1}$ prefactor in the inverse
Wiener--Khinchin relation (Section 4.2, Eq. (18)): for $C(\tau) = e^{-|\tau|}$ with $C(0) = 1$,
the forward spectrum is $S(\omega) = \frac{2}{1 + \omega^2}$, `wienerKhinchinInverse S 0 = 1`,
whereas omitting $(2\pi)^{-1}$ yields $\int_{-\infty}^\infty S(\omega)\,d\omega = 2\pi \ne 1$. -/
theorem wienerKhinchin_twoPi_normalization_counterexample :
    let C : ℝ → ℝ := fun τ ↦ Real.exp (-|τ|)
    let S : ℝ → ℝ := wienerKhinchinSpectrum C
    wienerKhinchinInverse S 0 = C 0 ∧
      (∫ ω : ℝ, (S ω : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (0 : ℂ)))).re ≠ C 0 := by
  dsimp only
  have hS : ∀ ω : ℝ, wienerKhinchinSpectrum (fun τ : ℝ ↦ Real.exp (-|τ|)) ω = 2 * (1 + ω ^ 2)⁻¹ :=
    wienerKhinchinSpectrum_exp_neg_abs
  have hint_real : Integrable (fun ω : ℝ ↦ 2 * (1 + ω ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul 2
  have hint :
      (∫ ω : ℝ, (wienerKhinchinSpectrum (fun τ : ℝ ↦ Real.exp (-|τ|)) ω : ℂ) *
        Complex.exp (-(Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ)))).re = 2 * Real.pi := by
    simp_rw [hS]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    have hre :
        (∫ ω : ℝ, ((2 * (1 + ω ^ 2)⁻¹ : ℝ) : ℂ)).re = ∫ ω : ℝ, 2 * (1 + ω ^ 2)⁻¹ := by
      have hcomm := (Complex.reCLM.integral_comp_comm
        (Complex.ofRealCLM.integrable_comp hint_real)).symm
      exact hcomm
    rw [hre, integral_const_mul, integral_univ_inv_one_add_sq]
  refine ⟨?_, ?_⟩
  · rw [wienerKhinchinInverse_def, hint]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp only [abs_zero, neg_zero, Real.exp_zero]
    field_simp [hpi]
  · exact hint.trans_ne (by
      simp only [abs_zero, neg_zero, Real.exp_zero]
      linarith [Real.two_le_pi])

/-- General ordering $\hat{\tau}_C \le \tau_C$ between signed and absolute correlation times
(Section 4.2, line 219). -/
theorem signedCorrelationTime_le_absCorrelationTime (C : ℝ → ℝ)
    (hint : IntegrableOn C (Set.Ioi (0 : ℝ))) :
    signedCorrelationTime C ≤ absCorrelationTime C := by
  rw [signedCorrelationTime_def, absCorrelationTime_def]
  exact integral_mono (hint.div_const (C 0)) (hint.div_const (C 0)).abs fun τ ↦ le_abs_self _

/-- Equality $\tau_C = \hat{\tau}_C$ when the normalized autocorrelation function is nonnegative
on $(0, \infty)$ (Section 4.2, line 219). -/
theorem absCorrelationTime_eq_signedCorrelationTime_of_nonneg (C : ℝ → ℝ)
    (hnonneg : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ C τ / C 0) :
    absCorrelationTime C = signedCorrelationTime C := by
  rw [absCorrelationTime_def, signedCorrelationTime_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ abs_of_nonneg (hnonneg τ hτ)

/-- Strict separation $\hat{\tau}_C < \tau_C$ whenever a continuous autocorrelation function with
$C(0) > 0$ takes a negative value at some $\tau_0 > 0$ (Section 4.2, line 219). -/
theorem signedCorrelationTime_lt_absCorrelationTime_of_neg (C : ℝ → ℝ)
    (hcont : ContinuousOn C (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn C (Set.Ioi (0 : ℝ)))
    (hC0 : 0 < C 0) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioi (0 : ℝ)) (hneg : C τ₀ < 0) :
    signedCorrelationTime C < absCorrelationTime C := by
  let g : ℝ → ℝ := fun τ ↦ |C τ / C 0| - C τ / C 0
  have hg_nonneg : ∀ τ : ℝ, 0 ≤ g τ := fun τ ↦ sub_nonneg.mpr (le_abs_self _)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (hint.div_const (C 0)).abs.sub (hint.div_const (C 0))
  have hdiff : absCorrelationTime C - signedCorrelationTime C = ∫ τ in Set.Ioi (0 : ℝ), g τ := by
    rw [absCorrelationTime_def, signedCorrelationTime_def]
    exact (integral_sub (hint.div_const (C 0)).abs (hint.div_const (C 0))).symm
  have hg_cont : ContinuousAt g τ₀ := by
    have hC_contAt : ContinuousAt C τ₀ :=
      hcont.continuousAt (Ici_mem_nhds hτ₀)
    fun_prop
  have hg_pos0 : 0 < g τ₀ := by
    have hdiv_neg : C τ₀ / C 0 < 0 := div_neg_of_neg_of_pos hneg hC0
    simp only [g, abs_of_neg hdiv_neg]
    linarith
  have hev : ∀ᶠ τ in nhds τ₀, τ ∈ Set.Ioi (0 : ℝ) ∧ 0 < g τ :=
    (isOpen_Ioi.eventually_mem hτ₀).and (hg_cont.eventually (lt_mem_nhds hg_pos0))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδpos, hball⟩
  set a : ℝ := τ₀ - δ / 2
  set b : ℝ := τ₀ + δ / 2
  have hab : a < b := by simp only [a, b]; linarith
  have hsub_Ioi : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro τ hτ
    have hdist : dist τ τ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : a < τ := hτ.1
      have h2 : τ ≤ b := hτ.2
      simp only [a, b] at h1 h2
      constructor <;> linarith
    exact (hball hdist).1
  have hpos_on : ∀ τ ∈ Set.Ioo a b, 0 < g τ := by
    intro τ hτ
    have hdist : dist τ τ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : a < τ := hτ.1
      have h2 : τ < b := hτ.2
      simp only [a, b] at h1 h2
      constructor <;> linarith
    exact (hball hdist).2
  have hint_ab : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab)]
    exact hg_int.mono_set hsub_Ioi
  have hpos_int : 0 < ∫ τ in Set.Ioc a b, g τ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt hab)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hint_ab hpos_on hab
  have hle_int : ∫ τ in Set.Ioc a b, g τ ≤ ∫ τ in Set.Ioi (0 : ℝ), g τ :=
    setIntegral_mono_set hg_int (Filter.Eventually.of_forall hg_nonneg)
      (Filter.Eventually.of_forall fun τ hτ ↦ hsub_Ioi hτ)
  linarith

end SpectralWidthAndCorrelationTime

section ObservableRescaling

/-- Exact time-rescaling law for the absolute autocorrelation time under $\bar{t} = t / \tau_0$
with $\tau_0 = \gamma / k > 0$ (Section 4.2, Eq. (20) & Appendix A, Eq. (A3)):
$$\tau_C = \frac{\gamma}{k} \bar{\tau}_C.$$ -/
theorem absCorrelationTime_rescale (CBar : ℝ → ℝ) {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    absCorrelationTime (fun t ↦ CBar (t / (γ / k))) = (γ / k) * absCorrelationTime CBar := by
  set τ₀ : ℝ := γ / k
  have hτ₀ : 0 < τ₀ := div_pos hγ hk
  have hinv_pos : 0 < τ₀⁻¹ := inv_pos.mpr hτ₀
  rw [absCorrelationTime_def, absCorrelationTime_def]
  simp only [zero_div]
  have hfn :
      (fun t : ℝ ↦ |CBar (t / τ₀) / CBar 0|) =
        fun t : ℝ ↦ |CBar (τ₀⁻¹ * t) / CBar 0| := by
    ext t
    rw [show t / τ₀ = τ₀⁻¹ * t by ring]
  rw [hfn, MeasureTheory.integral_comp_mul_left_Ioi (fun y ↦ |CBar y / CBar 0|) 0 hinv_pos,
    mul_zero, inv_inv, smul_eq_mul]

/-- Exact time-rescaling law for the signed autocorrelation time under $\bar{t} = t / \tau_0$
with $\tau_0 = \gamma / k > 0$: $\hat{\tau}_C = \frac{\gamma}{k} \hat{\bar{\tau}}_C$. -/
theorem signedCorrelationTime_rescale (CBar : ℝ → ℝ) {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    signedCorrelationTime (fun t ↦ CBar (t / (γ / k))) = (γ / k) * signedCorrelationTime CBar := by
  set τ₀ : ℝ := γ / k
  have hτ₀ : 0 < τ₀ := div_pos hγ hk
  have hinv_pos : 0 < τ₀⁻¹ := inv_pos.mpr hτ₀
  rw [signedCorrelationTime_def, signedCorrelationTime_def]
  simp only [zero_div]
  have hfn :
      (fun t : ℝ ↦ CBar (t / τ₀) / CBar 0) =
        fun t : ℝ ↦ CBar (τ₀⁻¹ * t) / CBar 0 := by
    ext t
    rw [show t / τ₀ = τ₀⁻¹ * t by ring]
  rw [hfn, MeasureTheory.integral_comp_mul_left_Ioi (fun y ↦ CBar y / CBar 0) 0 hinv_pos,
    mul_zero, inv_inv, smul_eq_mul]

/-- Exact frequency-rescaling equivalence for the spectral width under $S(\omega) =
\tau_0 \bar{S}(\tau_0 \omega)$ with $\tau_0 = \gamma / k > 0$ (Section 4.2, Eq. (20) &
Appendix A, Eq. (A4)): $\Delta\omega = \frac{k}{\gamma} \Delta\bar{\omega}$. -/
theorem isSpectralWidthAtRatio_rescale_iff (SBar : ℝ → ℝ) (α ω_max ω_L ω_R ΔωBar : ℝ)
    {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    IsSpectralWidthAtRatio (fun ω ↦ (γ / k) * SBar ((γ / k) * ω)) α
        (ω_max / (γ / k)) (ω_L / (γ / k)) (ω_R / (γ / k)) ((k / γ) * ΔωBar) ↔
      IsSpectralWidthAtRatio SBar α ω_max ω_L ω_R ΔωBar := by
  set τ₀ : ℝ := γ / k
  have hτ₀_pos : 0 < τ₀ := div_pos hγ hk
  have hτ₀_ne : τ₀ ≠ 0 := ne_of_gt hτ₀_pos
  have hinv_ne : (k / γ) ≠ 0 := ne_of_gt (div_pos hk hγ)
  rw [isSpectralWidthAtRatio_def, isSpectralWidthAtRatio_def]
  simp only [mul_div_cancel₀ _ hτ₀_ne]
  constructor
  · rintro ⟨hle, hL, hR, hΔ⟩
    refine ⟨(div_le_div_iff_of_pos_right hτ₀_pos).mp hle,
      mul_left_cancel₀ hτ₀_ne (by linarith),
      mul_left_cancel₀ hτ₀_ne (by linarith), ?_⟩
    apply mul_left_cancel₀ hinv_ne
    rw [hΔ]
    simp only [τ₀]
    field_simp [ne_of_gt hγ, ne_of_gt hk]
  · rintro ⟨hle, hL, hR, hΔ⟩
    refine ⟨(div_le_div_iff_of_pos_right hτ₀_pos).mpr hle, ?_, ?_, ?_⟩
    · rw [hL]; ring
    · rw [hR]; ring
    · rw [hΔ]
      simp only [τ₀]
      field_simp [ne_of_gt hγ, ne_of_gt hk]

/-- Dimensional invariance of the bandwidth--correlation time product $\Delta\omega \cdot \tau_C$
under rescaling by $\tau_0 = \gamma / k$. -/
theorem spectralWidth_mul_absCorrelationTime_invariant (ΔωBar τBar : ℝ)
    {γ k : ℝ} (hγ : γ ≠ 0) (hk : k ≠ 0) :
    ((k / γ) * ΔωBar) * ((γ / k) * τBar) = ΔωBar * τBar := by
  field_simp [hγ, hk]

/-- Concrete witness ($\bar{C}(\bar{t}) = e^{-\bar{t}}$, $\bar{S}(\bar{\omega}) =
\frac{2}{1 + \bar{\omega}^2}$, $\gamma = 2$, $k = 1$) proving that the inverted prefactors
$k / \gamma$ for $\tau_C$ and $\gamma / k$ for $\Delta\omega$ written in Section 4.2 (Eq. (20))
and Appendix A (Eqs. (A3)--(A4)) fail whenever $\gamma \ne k$. -/
theorem rescaling_prefactor_counterexample :
    let CBar : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let SBar : ℝ → ℝ := fun ω ↦ 2 * (1 + ω ^ 2)⁻¹
    absCorrelationTime (fun t ↦ CBar (t / (2 / 1 : ℝ))) ≠ (1 / 2 : ℝ) * absCorrelationTime CBar ∧
    ¬ IsSpectralWidthAtRatio (fun ω ↦ (2 / 1 : ℝ) * SBar ((2 / 1 : ℝ) * ω)) (4 / 5)
        0 (-1 / 2) (1 / 2) ((2 / 1 : ℝ) * 1) := by
  dsimp only
  have hCBar : absCorrelationTime (fun t : ℝ ↦ Real.exp (-t)) = 1 := by
    rw [absCorrelationTime_def]
    simp only [neg_zero, Real.exp_zero, div_one]
    have habs :
        (∫ τ : ℝ in Set.Ioi (0 : ℝ), |Real.exp (-τ)|) =
          ∫ τ : ℝ in Set.Ioi (0 : ℝ), Real.exp (-τ) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ abs_of_pos (Real.exp_pos _)
    rw [habs, integral_exp_neg_Ioi_zero]
  refine ⟨?_, ?_⟩
  · rw [absCorrelationTime_rescale (fun t : ℝ ↦ Real.exp (-t)) (by norm_num) (by norm_num), hCBar]
    norm_num
  · intro h
    rcases h with ⟨_, _, _, hΔ⟩
    norm_num at hΔ

end ObservableRescaling

section NonVacuity

/-- Nontrivial Lorentzian/exponential non-vacuity witness for `SpectralCorrelation`:
for $C(\tau) = e^{-|\tau|}$ and $S(\omega) = \mathrm{wienerKhinchinSpectrum}\,C\,\omega =
2 (1 + \omega^2)^{-1}$, we have `signedCorrelationTime C = 1`, `absCorrelationTime C = 1`,
`wienerKhinchinSpectrum C 0 = 2`, `wienerKhinchinInverse S 0 = 1`, and exact `80%` spectral
width $\Delta\omega = 1$ at $\omega_{\max} = 0$, $\omega_L = -1/2$, $\omega_R = 1/2$. -/
theorem exists_nontrivial_spectral_correlation_witness :
    let C : ℝ → ℝ := fun τ ↦ Real.exp (-|τ|)
    let S : ℝ → ℝ := wienerKhinchinSpectrum C
    signedCorrelationTime C = 1 ∧
      absCorrelationTime C = 1 ∧
      S 0 = 2 ∧
      wienerKhinchinInverse S 0 = 1 ∧
      IsSpectralWidthAtRatio S (4 / 5) 0 (-1 / 2) (1 / 2) 1 := by
  dsimp only
  have hC0 : Real.exp (-|(0 : ℝ)|) = 1 := by simp
  have heven : ∀ τ : ℝ, Real.exp (-|-τ|) = Real.exp (-|τ|) := fun τ ↦ by simp [abs_neg]
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-|τ|)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun τ hτ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hτ, neg_one_mul]
  have hS : ∀ ω : ℝ, wienerKhinchinSpectrum (fun τ : ℝ ↦ Real.exp (-|τ|)) ω = 2 * (1 + ω ^ 2)⁻¹ :=
    wienerKhinchinSpectrum_exp_neg_abs
  have hS0 : wienerKhinchinSpectrum (fun τ : ℝ ↦ Real.exp (-|τ|)) 0 = 2 := by
    rw [hS]
    norm_num
  have hsigned : signedCorrelationTime (fun τ : ℝ ↦ Real.exp (-|τ|)) = 1 := by
    rw [signedCorrelationTime_eq_wienerKhinchinSpectrum_zero_div_two _ hC0 heven hint, hS0]
    norm_num
  have habs : absCorrelationTime (fun τ : ℝ ↦ Real.exp (-|τ|)) = 1 := by
    rw [absCorrelationTime_eq_signedCorrelationTime_of_nonneg _ (fun τ _ ↦ by positivity), hsigned]
  refine ⟨hsigned, habs, hS0, ?_, ?_⟩
  · simpa [hC0] using wienerKhinchin_twoPi_normalization_counterexample.1
  · rw [isSpectralWidthAtRatio_def]
    refine ⟨by norm_num, ?_, ?_, by norm_num⟩
    · rw [hS, hS0]; norm_num
    · rw [hS, hS0]; norm_num

end NonVacuity

end Papers.arxiv_2503_08572
