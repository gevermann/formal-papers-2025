module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Quantized Orbital Angular
   Momentum from Discrete Chaotic Phase Surfaces", arXiv:2507.10229 (v1),
   https://arxiv.org/abs/2507.10229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Azimuthal OAM Decomposition and Fundamental Selection Rule

This module formalizes the azimuthal Fourier decomposition of optical phase surfaces and the
fundamental selection rule for ensemble-averaged orbital angular momentum (OAM) amplitudes.

## Main declarations

- `Papers.arxiv_2507_10229.oamAmplitude`: azimuthal Fourier amplitude $a_\ell(r)$ of a phase
  surface $\phi(r, \theta)$ at OAM mode $\ell \in \mathbb{Z}$.
- `Papers.arxiv_2507_10229.ensemblePhaseFactor` and
  `Papers.arxiv_2507_10229.norm_ensemblePhaseFactor_le_one`: ensemble-averaged complex phase
  factor $\langle e^{i\phi(r, \theta)} \rangle$ under a probability measure $P$ and its unit-disk
  bound $\lVert \langle e^{i\phi(r, \theta)} \rangle \rVert \le 1$.
- `Papers.arxiv_2507_10229.ensembleOamAmplitude`: ensemble-averaged OAM amplitude
  $\langle a_\ell(r) \rangle$.
- `Papers.arxiv_2507_10229.phaseFourierCoeff`: $n$-th azimuthal Fourier coefficient $C_n(r)$ of
  $\theta \mapsto \langle e^{i\phi(r, \theta)} \rangle$.
- `Papers.arxiv_2507_10229.coherentOamPower` and
  `Papers.arxiv_2507_10229.incoherentOamPower`: coherent ensemble power
  $\lVert \langle a_\ell(r) \rangle \rVert^2$ and ensemble-averaged incoherent power
  $\langle \lVert a_\ell(r) \rVert^2 \rangle$.
- `Papers.arxiv_2507_10229.integral_cexp_int_sub_mul_I`: orthogonality of complex azimuthal
  harmonics on $[0, 2\pi]$.
- `Papers.arxiv_2507_10229.oamSelectionRule`: the fundamental OAM selection rule stating that
  for $E_0 \ne 0$, $\langle a_\ell(r) \rangle \ne 0$ if and only if $C_\ell(r) \ne 0$.

## Source correspondence

Formalizes Section 2 (`sec:The Orthogonality Constraint and Selection Rules`, equations
`eq:oam_amplitude`, `eq:ensemble_average`, `eq:fourier_expansion`, `eq:fourier_coefficients`,
`eq:final_result`, and `theorem:OAM_Selection_Rule`) of `arXiv:2507.10229v1`
(`CT_11.tex`).

## Standing assumptions

In `theorem:OAM_Selection_Rule` (`CT_11.tex`), non-vanishing of the incident plane-wave amplitude
$E_0 \ne 0$ is a standing physical assumption made explicit in `oamSelectionRule`.
-/

public section

open MeasureTheory Set

open scoped Real

namespace Papers.arxiv_2507_10229

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma fourier_two_pi_coe_apply (k : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Azimuthal orbital angular momentum (OAM) amplitude $a_\ell(r)$ of a deterministic phase surface
$\phi(r, \theta)$ acted upon by a plane wave of complex amplitude $E_0$, defined as the $\ell$-th
azimuthal Fourier mode on $[0, 2\pi]$. -/
@[expose] noncomputable def oamAmplitude (E₀ : ℂ) (φ : ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) : ℂ :=
  (E₀ / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (Complex.I * (φ r θ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))

/-- Defining equation for `oamAmplitude`. -/
lemma oamAmplitude_def (E₀ : ℂ) (φ : ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    oamAmplitude E₀ φ l r =
      (E₀ / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (Complex.I * (φ r θ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) :=
  rfl

/-- Ensemble-averaged complex phase factor $\langle e^{i\phi(r, \theta)} \rangle$ under a
probability measure $P$. -/
@[expose] noncomputable def ensemblePhaseFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → ℝ → ℝ → ℝ) (r θ : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (φ ω r θ : ℂ)) ∂P

/-- Defining equation for `ensemblePhaseFactor`. -/
lemma ensemblePhaseFactor_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → ℝ → ℝ → ℝ) (r θ : ℝ) :
    ensemblePhaseFactor P φ r θ = ∫ ω, Complex.exp (Complex.I * (φ ω r θ : ℂ)) ∂P :=
  rfl

/-- Ensemble-averaged OAM amplitude $\langle a_\ell(r) \rangle$ obtained from the azimuthal
Fourier transform of the ensemble-averaged phase factor $\langle e^{i\phi(r, \theta)} \rangle$. -/
@[expose] noncomputable def ensembleOamAmplitude {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) : ℂ :=
  (E₀ / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ensemblePhaseFactor P φ r θ * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))

/-- Defining equation for `ensembleOamAmplitude`. -/
lemma ensembleOamAmplitude_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    ensembleOamAmplitude P E₀ φ l r =
      (E₀ / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ensemblePhaseFactor P φ r θ * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) :=
  rfl

/-- The $n$-th azimuthal Fourier coefficient $C_n(r)$ of $\theta \mapsto
\langle e^{i\phi(r, \theta)} \rangle$ on $[0, 2\pi]$, defined via Mathlib's `fourierCoeffOn`. -/
@[expose] noncomputable def phaseFourierCoeff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → ℝ → ℝ → ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
    (fun θ ↦ ensemblePhaseFactor P φ r θ) n

/-- Coherent ensemble OAM power $\langle P(\ell, r) \rangle = \lVert \langle a_\ell(r) \rangle
\rVert^2$. -/
@[expose] noncomputable def coherentOamPower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) : ℝ :=
  ‖ensembleOamAmplitude P E₀ φ l r‖ ^ 2

/-- Defining equation for `coherentOamPower`. -/
lemma coherentOamPower_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    coherentOamPower P E₀ φ l r = ‖ensembleOamAmplitude P E₀ φ l r‖ ^ 2 :=
  rfl

/-- Ensemble-averaged total (incoherent) OAM power $\langle \lVert a_\ell(r) \rVert^2 \rangle$. -/
@[expose] noncomputable def incoherentOamPower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) : ℝ :=
  ∫ ω, ‖oamAmplitude E₀ (φ ω) l r‖ ^ 2 ∂P

/-- Defining equation for `incoherentOamPower`. -/
lemma incoherentOamPower_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    incoherentOamPower P E₀ φ l r = ∫ ω, ‖oamAmplitude E₀ (φ ω) l r‖ ^ 2 ∂P :=
  rfl

/-- Pointwise bound $\lVert \langle e^{i\phi(r, \theta)} \rangle \rVert \le 1$ on any probability
space. -/
theorem norm_ensemblePhaseFactor_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : Ω → ℝ → ℝ → ℝ) (r θ : ℝ) :
    ‖ensemblePhaseFactor P φ r θ‖ ≤ 1 := by
  rw [ensemblePhaseFactor_def]
  refine (norm_integral_le_of_norm_le_const
    (ae_of_all P fun ω ↦ (Complex.norm_exp_I_mul_ofReal (φ ω r θ)).le)).trans_eq ?_
  rw [probReal_univ, one_mul]

/-- Integral representation of `phaseFourierCoeff` matching
$C_n(r) = \frac{1}{2\pi} \int_0^{2\pi} \langle e^{i\phi(r, \theta)} \rangle e^{-in\theta}\,
d\theta$. -/
theorem phaseFourierCoeff_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → ℝ → ℝ → ℝ) (n : ℤ) (r : ℝ) :
    phaseFourierCoeff P φ n r =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ensemblePhaseFactor P φ r θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [phaseFourierCoeff, fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [sub_zero]
  push_cast
  field_simp [hpi]

/-- Azimuthal orthogonality of complex exponentials:
$\int_0^{2\pi} e^{i(n - \ell)\theta}\, d\theta = 2\pi \delta_{n, \ell}$. -/
theorem integral_cexp_int_sub_mul_I (n l : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((n : ℂ) - (l : ℂ)) * (θ : ℂ)) =
      if n = l then (2 * Real.pi : ℂ) else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  have hconst := congr_fun (fourierCoeff_const (T := 2 * Real.pi) (1 : ℂ)) (-(n - l))
  rw [fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) _ _ 0, zero_add] at hconst
  simp only [Pi.single_apply, neg_eq_zero, sub_eq_zero, smul_eq_mul, mul_one] at hconst
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hint :
      (∫ θ in (0 : ℝ)..2 * Real.pi, @fourier (2 * Real.pi) (-(-(n - l))) θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((n : ℂ) - (l : ℂ)) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_neg, fourier_two_pi_coe_apply]
    push_cast
    rfl
  rw [hint, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hconst
  calc
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((n : ℂ) - (l : ℂ)) * (θ : ℂ))
      = (2 * Real.pi : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              Complex.exp (Complex.I * ((n : ℂ) - (l : ℂ)) * (θ : ℂ))) := by
        field_simp [hpi]
    _ = (2 * Real.pi : ℂ) * if n = l then 1 else 0 := by rw [hconst]
    _ = if n = l then (2 * Real.pi : ℂ) else 0 := by split_ifs <;> ring

/-- Exact proportionality $\langle a_\ell(r) \rangle = E_0 C_\ell(r)$ between the ensemble-averaged
OAM amplitude and the $\ell$-th azimuthal Fourier coefficient of the ensemble-averaged phase
factor. -/
theorem ensembleOamAmplitude_eq_mul_phaseFourierCoeff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    ensembleOamAmplitude P E₀ φ l r = E₀ * phaseFourierCoeff P φ l r := by
  rw [ensembleOamAmplitude_def, phaseFourierCoeff_eq_integral]
  ring

/-- **Fundamental OAM Selection Rule**: for a non-zero incident plane-wave amplitude $E_0 \ne 0$,
the ensemble-averaged OAM amplitude $\langle a_\ell(r) \rangle$ is non-zero if and only if the
$\ell$-th azimuthal Fourier coefficient $C_\ell(r)$ of $\langle e^{i\phi(r, \theta)} \rangle$
is non-zero. -/
theorem oamSelectionRule {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E₀ : ℂ} (hE₀ : E₀ ≠ 0) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    ensembleOamAmplitude P E₀ φ l r ≠ 0 ↔ phaseFourierCoeff P φ l r ≠ 0 := by
  rw [ensembleOamAmplitude_eq_mul_phaseFourierCoeff, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE₀, h⟩⟩

/-- Fubini interchange showing that the ensemble average of pathwise OAM amplitudes
$\int_\Omega a_\ell(\omega, r)\, dP(\omega)$ equals `ensembleOamAmplitude P E₀ φ l r` whenever
$(\omega, \theta) \mapsto \phi(\omega, r, \theta)$ is jointly measurable on a probability space. -/
theorem ensembleOamAmplitude_eq_integral_oamAmplitude {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ)
    (hφ : Measurable (fun p : Ω × ℝ ↦ φ p.1 r p.2)) :
    ensembleOamAmplitude P E₀ φ l r = ∫ ω, oamAmplitude E₀ (φ ω) l r ∂P := by
  rw [ensembleOamAmplitude_def]
  simp_rw [oamAmplitude_def, integral_const_mul]
  congr 1
  simp_rw [ensemblePhaseFactor_def, ← integral_mul_const]
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
  let g : Ω × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (φ p.1 r p.2 : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (p.2 : ℂ))
  have hg_meas : StronglyMeasurable g := by
    have hm : Measurable g := by
      unfold g
      fun_prop
    exact hm.stronglyMeasurable
  have hg_int : Integrable g (P.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal,
      show -Complex.I * (l : ℂ) * (p.2 : ℂ) = Complex.I * ((-(l : ℝ) * p.2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  exact (integral_integral_swap hg_int).symm

/-- Fourier series representation of a continuous, azimuthally $2\pi$-periodic ensemble phase
factor $\langle e^{i\phi(r, \theta)} \rangle = \sum_{n \in \mathbb{Z}} C_n(r) e^{in\theta}$ when
its Fourier coefficients are summable. -/
theorem ensemblePhaseFactor_eq_tsum_fourier {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → ℝ → ℝ → ℝ) (r : ℝ)
    (hcont : Continuous fun θ : ℝ ↦ ensemblePhaseFactor P φ r θ)
    (hper : Function.Periodic (fun θ : ℝ ↦ ensemblePhaseFactor P φ r θ) (2 * Real.pi))
    (hsum : Summable fun n : ℤ ↦ phaseFourierCoeff P φ n r) (θ : ℝ) :
    ensemblePhaseFactor P φ r θ =
      ∑' n : ℤ, phaseFourierCoeff P φ n r * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff F n = phaseFourierCoeff P φ n r := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) (E := ℂ) F n 0, zero_add,
      phaseFourierCoeff, fourierCoeffOn_eq_integral]
    simp [F]
  have hsumF : Summable (fourierCoeff F) := (funext hcoeff).symm ▸ hsum
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumF (θ : AddCircle (2 * Real.pi))
  have hpt_eq : ensemblePhaseFactor P φ r θ =
      ∑' n : ℤ, fourierCoeff F n • @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) :=
    hpt.tsum_eq.symm
  rw [hpt_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hcoeff n, smul_eq_mul, fourier_two_pi_coe_apply]

end Papers.arxiv_2507_10229
