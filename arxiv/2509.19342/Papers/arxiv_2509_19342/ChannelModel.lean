module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang,
   Bingsheng Peng, Tsung-Hui Chang, "A Measurement Report Data-Driven Framework for Localized
   Statistical Channel Modeling", arXiv:2509.19342 (v1), https://arxiv.org/abs/2509.19342v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Independence.Map

/-!
# Uniform Planar Array Channel Model and Statistical RSRP Relation

This module formalizes Section III-A of Qin et al. (`arXiv:2509.19342v1`): the uniform planar
array (UPA) downlink channel coefficient model, unit-modulus directional reference-beam precoding,
beam-wise reference signal received power (RSRP), and the statistical linear measurement relation
`y = E[r] = A x` between expected multi-beam RSRP and the channel angular power spectrum (APS)
under independent circularly symmetric path phase errors, together with continuous `[0, 2π]`
zero-mean phase verification and concrete probability-space verifications on a multi-antenna,
multi-beam, multi-path UPA system.

## Main declarations

- `Papers.arxiv_2509_19342.upaChannelCoeff`: downlink channel coefficient `h_{x,y}` at the
  `(x, y)`-th UPA antenna element.
- `Papers.arxiv_2509_19342.beamPrecoder`, `Papers.arxiv_2509_19342.beamRsrp`: unit-modulus
  beam precoding matrix `W^{(m)}` and `m`-th beam RSRP `P ‖∑_{x,y} h_{x,y} W^{(m)}_{x,y}‖^2`.
- `Papers.arxiv_2509_19342.upaMeasurementMatrix`,
  `Papers.arxiv_2509_19342.upaFlatMeasurementMatrix`: expected beamforming gain matrix `A`
  indexed over `Fin N_V × Fin N_H` and flattened over `Fin (N_V * N_H)`.
- `Papers.arxiv_2509_19342.expected_beamRsrp_eq_mulVec`,
  `Papers.arxiv_2509_19342.expected_beamRsrp_eq_toEuclideanLin`: derivation of `y = E[r] = A x`
  under nonnegative path powers and uncorrelated angle phase errors.
- `Papers.arxiv_2509_19342.uncorr_angle_phases_of_pairwise_indep`,
  `Papers.arxiv_2509_19342.expected_beamRsrp_of_indep_zero_mean_phases`,
  `Papers.arxiv_2509_19342.integral_cexp_neg_I_Ioc_two_pi`: derivation of phase orthogonality and
  `y = E[r] = A x` directly from pairwise independent zero-mean circular angle phase errors, plus
  zero-mean verification of `exp(-i θ)` over `(0, 2π]`.
- `Papers.arxiv_2509_19342.twoPathSampleMeasure`,
  `Papers.arxiv_2509_19342.twoPath_expected_beamRsrp_eq`,
  `Papers.arxiv_2509_19342.coinSampleMeasure`, `Papers.arxiv_2509_19342.fourCoinSampleMeasure`,
  `Papers.arxiv_2509_19342.fourCoin_expected_beamRsrp_of_indep_zero_mean_eq`: concrete 2-beam,
  2-antenna, 2-path random-phase and random-power UPA verifications jointly inhabiting all
  hypotheses of `expected_beamRsrp_eq_mulVec` and `expected_beamRsrp_of_indep_zero_mean_phases`.

## Source correspondence

- `main.tex` (`arXiv:2509.19342v1`):
  - Section III-A (`\label{System:LSCM}`, lines 134–154): `upaChannelCoeff` (lines 137–140),
    `beamPrecoder` and `beamRsrp` (lines 143–147), `upaMeasurementMatrix`,
    `upaFlatMeasurementMatrix`, `expected_beamRsrp_eq_mulVec`,
    `expected_beamRsrp_eq_toEuclideanLin`, and `expected_beamRsrp_of_indep_zero_mean_phases`
    (`\label{eq:y=Ax}`, lines 149–153).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19342

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal

/-! ### Uniform Planar Array Channel Coefficients and Beam RSRP -/

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma sqrt_mul_sqrt_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
  have h0 : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  linarith

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hIntS : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) hIntS,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Downlink channel coefficient `h_{x,y}` at the 1-indexed `(x + 1, y + 1)`-th element of an
`N_X × N_Y` uniform planar array over `N_V × N_H` discretized departure angles `(θ_i, φ_j)`, with
path powers `α`, element gains `g`, carrier wavelength `wavelength`, inter-element spacings
`d_x, d_y`, angle phase errors `ωAngle`, and antenna phase errors `ωAnt`. -/
noncomputable def upaChannelCoeff {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (α : Fin N_V × Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (ωAngle : Fin N_V × Fin N_H → ℝ) (ωAnt : Fin N_X × Fin N_Y → ℝ)
    (x : Fin N_X) (y : Fin N_Y) : ℂ :=
  ∑ p : Fin N_V × Fin N_H,
    (Real.sqrt (α p) : ℂ) * g p *
      Complex.exp
        (-Complex.I *
          ((2 * Real.pi * (d_x * ((x : ℕ) + 1 : ℝ) / wavelength) *
              Real.cos (θ p.1) * Real.sin (φ p.2) : ℝ) : ℂ)) *
      Complex.exp
        (-Complex.I *
          ((2 * Real.pi * (d_y * ((y : ℕ) + 1 : ℝ) / wavelength) *
              Real.sin (θ p.1) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((ωAngle p : ℝ) : ℂ) - Complex.I * ((ωAnt (x, y) : ℝ) : ℂ))

lemma upaChannelCoeff_def {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (α : Fin N_V × Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (ωAngle : Fin N_V × Fin N_H → ℝ) (ωAnt : Fin N_X × Fin N_Y → ℝ)
    (x : Fin N_X) (y : Fin N_Y) :
    upaChannelCoeff d_x d_y wavelength θ φ α g ωAngle ωAnt x y =
      ∑ p : Fin N_V × Fin N_H,
        (Real.sqrt (α p) : ℂ) * g p *
          Complex.exp
            (-Complex.I *
              ((2 * Real.pi * (d_x * ((x : ℕ) + 1 : ℝ) / wavelength) *
                  Real.cos (θ p.1) * Real.sin (φ p.2) : ℝ) : ℂ)) *
          Complex.exp
            (-Complex.I *
              ((2 * Real.pi * (d_y * ((y : ℕ) + 1 : ℝ) / wavelength) *
                  Real.sin (θ p.1) : ℝ) : ℂ)) *
          Complex.exp
            (-Complex.I * ((ωAngle p : ℝ) : ℂ) - Complex.I * ((ωAnt (x, y) : ℝ) : ℂ)) := by
  rfl

/-- Unit-modulus precoding matrix `W^{(m)} ∈ ℂ^{N_X × N_Y}` of the `m`-th directional reference
beam with phase offsets `ϕ m x y`, so `W^{(m)}_{x,y} = exp(i ϕ^{(m)}_{x,y})`. -/
noncomputable def beamPrecoder {M N_X N_Y : ℕ}
    (ϕ : Fin M → Fin N_X → Fin N_Y → ℝ) (m : Fin M) : Matrix (Fin N_X) (Fin N_Y) ℂ :=
  Matrix.of fun x y ↦ Complex.exp (Complex.I * ((ϕ m x y : ℝ) : ℂ))

lemma beamPrecoder_def {M N_X N_Y : ℕ}
    (ϕ : Fin M → Fin N_X → Fin N_Y → ℝ) (m : Fin M) :
    beamPrecoder ϕ m =
      Matrix.of fun x y ↦ Complex.exp (Complex.I * ((ϕ m x y : ℝ) : ℂ)) := by
  rfl

@[simp]
lemma beamPrecoder_apply {M N_X N_Y : ℕ}
    (ϕ : Fin M → Fin N_X → Fin N_Y → ℝ) (m : Fin M) (x : Fin N_X) (y : Fin N_Y) :
    beamPrecoder ϕ m x y = Complex.exp (Complex.I * ((ϕ m x y : ℝ) : ℂ)) := by
  rfl

/-- Every entry of `beamPrecoder` has unit complex modulus. -/
theorem norm_beamPrecoder_apply {M N_X N_Y : ℕ}
    (ϕ : Fin M → Fin N_X → Fin N_Y → ℝ) (m : Fin M) (x : Fin N_X) (y : Fin N_Y) :
    ‖beamPrecoder ϕ m x y‖ = 1 := by
  rw [beamPrecoder_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (ϕ m x y)

/-- Reference signal received power `rsrp_m = P ‖∑_{x,y} h_{x,y} W_{x,y}‖^2` of a beam with
precoding matrix `W` and BS transmit power `P`. -/
noncomputable def beamRsrp {N_X N_Y : ℕ}
    (P : ℝ) (h : Fin N_X → Fin N_Y → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ) : ℝ :=
  P * ‖∑ x : Fin N_X, ∑ y : Fin N_Y, h x y * W x y‖ ^ 2

lemma beamRsrp_def {N_X N_Y : ℕ}
    (P : ℝ) (h : Fin N_X → Fin N_Y → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ) :
    beamRsrp P h W = P * ‖∑ x : Fin N_X, ∑ y : Fin N_Y, h x y * W x y‖ ^ 2 := by
  rfl

/-- Under nonnegative transmit power `0 ≤ P`, the beam RSRP is nonnegative. -/
theorem beamRsrp_nonneg {N_X N_Y : ℕ}
    {P : ℝ} (hP : 0 ≤ P) (h : Fin N_X → Fin N_Y → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ) :
    0 ≤ beamRsrp P h W := by
  rw [beamRsrp_def]
  exact mul_nonneg hP (sq_nonneg _)

/-- Complex array response factor of departure path `p = (i, j)` under precoder `W` and antenna
phase errors `ωAnt`, factoring out `√(α_p)` and the angle phase `exp(-i ω_{i,j})`. -/
noncomputable def upaPathBeamResponse {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ)
    (ωAnt : Fin N_X × Fin N_Y → ℝ) (p : Fin N_V × Fin N_H) : ℂ :=
  g p * ∑ x : Fin N_X, ∑ y : Fin N_Y,
    Complex.exp
      (-Complex.I *
        ((2 * Real.pi * (d_x * ((x : ℕ) + 1 : ℝ) / wavelength) *
            Real.cos (θ p.1) * Real.sin (φ p.2) : ℝ) : ℂ)) *
    Complex.exp
      (-Complex.I *
        ((2 * Real.pi * (d_y * ((y : ℕ) + 1 : ℝ) / wavelength) *
            Real.sin (θ p.1) : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((ωAnt (x, y) : ℝ) : ℂ)) * W x y

lemma upaPathBeamResponse_def {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ)
    (ωAnt : Fin N_X × Fin N_Y → ℝ) (p : Fin N_V × Fin N_H) :
    upaPathBeamResponse d_x d_y wavelength θ φ g W ωAnt p =
      g p * ∑ x : Fin N_X, ∑ y : Fin N_Y,
        Complex.exp
          (-Complex.I *
            ((2 * Real.pi * (d_x * ((x : ℕ) + 1 : ℝ) / wavelength) *
                Real.cos (θ p.1) * Real.sin (φ p.2) : ℝ) : ℂ)) *
        Complex.exp
          (-Complex.I *
            ((2 * Real.pi * (d_y * ((y : ℕ) + 1 : ℝ) / wavelength) *
                Real.sin (θ p.1) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((ωAnt (x, y) : ℝ) : ℂ)) * W x y := by
  rfl

private lemma sum_upaChannelCoeff_mul_eq {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (α : Fin N_V × Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (ωAngle : Fin N_V × Fin N_H → ℝ) (ωAnt : Fin N_X × Fin N_Y → ℝ)
    (W : Matrix (Fin N_X) (Fin N_Y) ℂ) :
    (∑ x : Fin N_X, ∑ y : Fin N_Y,
        upaChannelCoeff d_x d_y wavelength θ φ α g ωAngle ωAnt x y * W x y) =
      ∑ p : Fin N_V × Fin N_H,
        (Real.sqrt (α p) : ℂ) * upaPathBeamResponse d_x d_y wavelength θ φ g W ωAnt p *
          Complex.exp (-Complex.I * ((ωAngle p : ℝ) : ℂ)) := by
  simp_rw [upaChannelCoeff_def, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [upaPathBeamResponse_def, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hexp :
      -Complex.I * ((ωAngle p : ℝ) : ℂ) - Complex.I * ((ωAnt (x, y) : ℝ) : ℂ) =
        -Complex.I * ((ωAngle p : ℝ) : ℂ) + (-Complex.I * ((ωAnt (x, y) : ℝ) : ℂ)) := by
    ring
  rw [hexp, Complex.exp_add]
  ring

private lemma norm_upaPathBeamResponse_le {N_X N_Y N_V N_H : ℕ}
    (d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Matrix (Fin N_X) (Fin N_Y) ℂ)
    (ωAnt : Fin N_X × Fin N_Y → ℝ) (p : Fin N_V × Fin N_H) :
    ‖upaPathBeamResponse d_x d_y wavelength θ φ g W ωAnt p‖ ≤
      ‖g p‖ * ∑ x : Fin N_X, ∑ y : Fin N_Y, ‖W x y‖ := by
  rw [upaPathBeamResponse_def, norm_mul]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul,
    norm_cexp_neg_I_mul_ofReal, norm_cexp_neg_I_mul_ofReal, norm_cexp_neg_I_mul_ofReal]
  linarith

/-! ### Statistical Linear Relation `y = E[r] = A x` -/

/-- Measurement matrix `A ∈ ℝ^{M × (N_V × N_H)}` representing the expected beamforming gain of each
beam `m` along each discretized departure angle pair `p = (i, j)` with respect to the antenna phase
error distribution under probability measure `μ`. -/
noncomputable def upaMeasurementMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N_X N_Y N_V N_H : ℕ} (P d_x d_y wavelength : ℝ)
    (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ) (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ) :
    Matrix (Fin M) (Fin N_V × Fin N_H) ℝ :=
  Matrix.of fun m p ↦
    P * ∫ ω, ‖upaPathBeamResponse d_x d_y wavelength θ φ g (W m) (ωAnt ω) p‖ ^ 2 ∂μ

lemma upaMeasurementMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N_X N_Y N_V N_H : ℕ} (P d_x d_y wavelength : ℝ)
    (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ) (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ) :
    upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt =
      Matrix.of fun m p ↦
        P * ∫ ω, ‖upaPathBeamResponse d_x d_y wavelength θ φ g (W m) (ωAnt ω) p‖ ^ 2 ∂μ := by
  rfl

@[simp]
lemma upaMeasurementMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N_X N_Y N_V N_H : ℕ} (P d_x d_y wavelength : ℝ)
    (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ) (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ)
    (m : Fin M) (p : Fin N_V × Fin N_H) :
    upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt m p =
      P * ∫ ω, ‖upaPathBeamResponse d_x d_y wavelength θ φ g (W m) (ωAnt ω) p‖ ^ 2 ∂μ := by
  rfl

/-- Flattened `M × (N_V * N_H)` measurement matrix indexed by `Fin (N_V * N_H)` via
`finProdFinEquiv`, matching `A ∈ ℝ^{M × N_A}` with `N_A = N_V * N_H`. -/
noncomputable def upaFlatMeasurementMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N_X N_Y N_V N_H : ℕ} (P d_x d_y wavelength : ℝ)
    (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ) (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ) :
    Matrix (Fin M) (Fin (N_V * N_H)) ℝ :=
  Matrix.of fun m idx ↦
    upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt m (finProdFinEquiv.symm idx)

@[simp]
lemma upaFlatMeasurementMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N_X N_Y N_V N_H : ℕ} (P d_x d_y wavelength : ℝ)
    (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ) (g : Fin N_V × Fin N_H → ℂ)
    (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ) (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ)
    (m : Fin M) (idx : Fin (N_V * N_H)) :
    upaFlatMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt m idx =
      upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt m (finProdFinEquiv.symm idx) := by
  rfl

private lemma norm_sq_sum_eq_sum_re {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖∑ p : ι, z p‖ ^ 2 = ∑ p : ι, ∑ q : ι, (z p * star (z q)).re := by
  have hre : ‖∑ p : ι, z p‖ ^ 2 = ((∑ p : ι, z p) * star (∑ p : ι, z p)).re := by
    change ‖∑ p : ι, z p‖ ^ 2 = ((∑ p : ι, z p) * (starRingEnd ℂ) (∑ p : ι, z p)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma integral_cross_re_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Z : Ω → α} {U : Ω → β} (fX : α → ℂ) (fY : β → ℂ)
    (hZ : Measurable Z) (hU : Measurable U)
    (hfX : Measurable fX) (hfY : Measurable fY)
    (hIndep : Z ⟂ᵢ[μ] U)
    (hX_int : Integrable (fun ω ↦ fX (Z ω)) μ)
    (hY_bdd : ∀ ω, ‖fY (U ω)‖ ≤ 1)
    (hY_zero : ∫ ω, fY (U ω) ∂μ = 0) :
    (∫ ω, (fX (Z ω) * fY (U ω)).re ∂μ) = 0 := by
  have hXY_indep : (fun ω ↦ fX (Z ω)) ⟂ᵢ[μ] (fun ω ↦ fY (U ω)) := hIndep.comp hfX hfY
  have hY_int : Integrable (fun ω ↦ fY (U ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hfY.comp hU).aestronglyMeasurable (ae_of_all μ hY_bdd)
  have hY_re : ∫ ω, (fY (U ω)).re ∂μ = 0 := by
    have := Complex.reCLM.integral_comp_comm hY_int
    simpa [hY_zero] using this
  have hY_im : ∫ ω, (fY (U ω)).im ∂μ = 0 := by
    have := Complex.imCLM.integral_comp_comm hY_int
    simpa [hY_zero] using this
  have hre_int : Integrable (fun ω ↦ (fX (Z ω)).re * (fY (U ω)).re) μ := by
    refine hX_int.norm.mono'
      ((Complex.continuous_re.measurable.comp (hfX.comp hZ)).mul
        (Complex.continuous_re.measurable.comp (hfY.comp hU))).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |(fX (Z ω)).re| * |(fY (U ω)).re|
          ≤ ‖fX (Z ω)‖ * 1 :=
            mul_le_mul (Complex.abs_re_le_norm _)
              ((Complex.abs_re_le_norm _).trans (hY_bdd ω)) (abs_nonneg _) (norm_nonneg _)
      _ = ‖fX (Z ω)‖ := mul_one _
  have him_int : Integrable (fun ω ↦ (fX (Z ω)).im * (fY (U ω)).im) μ := by
    refine hX_int.norm.mono'
      ((Complex.continuous_im.measurable.comp (hfX.comp hZ)).mul
        (Complex.continuous_im.measurable.comp (hfY.comp hU))).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |(fX (Z ω)).im| * |(fY (U ω)).im|
          ≤ ‖fX (Z ω)‖ * 1 :=
            mul_le_mul (Complex.abs_im_le_norm _)
              ((Complex.abs_im_le_norm _).trans (hY_bdd ω)) (abs_nonneg _) (norm_nonneg _)
      _ = ‖fX (Z ω)‖ := mul_one _
  simp_rw [Complex.mul_re]
  rw [integral_sub hre_int him_int]
  have hind_re :=
    (hXY_indep.comp Complex.continuous_re.measurable
      Complex.continuous_re.measurable).integral_fun_mul_eq_mul_integral
      (Complex.continuous_re.measurable.comp (hfX.comp hZ)).aestronglyMeasurable
      (Complex.continuous_re.measurable.comp (hfY.comp hU)).aestronglyMeasurable
  have hind_im :=
    (hXY_indep.comp Complex.continuous_im.measurable
      Complex.continuous_im.measurable).integral_fun_mul_eq_mul_integral
      (Complex.continuous_im.measurable.comp (hfX.comp hZ)).aestronglyMeasurable
      (Complex.continuous_im.measurable.comp (hfY.comp hU)).aestronglyMeasurable
  dsimp [Function.comp] at hind_re hind_im
  rw [hind_re, hind_im, hY_re, hY_im, mul_zero, mul_zero, sub_self]

/-- Statistical relationship `y = E[r] = A x`: when the path powers `α` are
nonnegative, integrable, and independent of the antenna phase errors `ωAnt`, and the angle phase
errors `ωAngle` are independent of `(α, ωAnt)` and pairwise uncorrelated on the unit circle
(`E[exp(-i ω_p) conj(exp(-i ω_q))] = 0` for `p ≠ q`), the expected `m`-th beam RSRP equals the
matrix-vector product `(A x)_m` where `x_p = E[α_p]` is the channel APS. -/
theorem expected_beamRsrp_eq_mulVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M N_X N_Y N_V N_H : ℕ}
    (P d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ)
    (α : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAngle : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ)
    (hα_nonneg : ∀ ω p, 0 ≤ α ω p)
    (hα_int : ∀ p, Integrable (fun ω ↦ α ω p) μ)
    (hα_meas : Measurable α)
    (hAnt_meas : Measurable ωAnt)
    (hAngle_meas : Measurable ωAngle)
    (hIndep_α_ant : α ⟂ᵢ[μ] ωAnt)
    (hIndep_angle : (fun ω ↦ (α ω, ωAnt ω)) ⟂ᵢ[μ] ωAngle)
    (hUncorr : ∀ p q : Fin N_V × Fin N_H, p ≠ q →
      ∫ ω, Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ)) *
        star (Complex.exp (-Complex.I * ((ωAngle ω q : ℝ) : ℂ))) ∂μ = 0)
    (m : Fin M) :
    (∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
        (W m) ∂μ) =
      (upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt).mulVec
        (fun p ↦ ∫ ω, α ω p ∂μ) m := by
  let resp : Ω → Fin N_V × Fin N_H → ℂ := fun ω p ↦
    upaPathBeamResponse d_x d_y wavelength θ φ g (W m) (ωAnt ω) p
  let ph : Ω → Fin N_V × Fin N_H → ℂ := fun ω p ↦
    Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ))
  let B : Fin N_V × Fin N_H → ℝ := fun p ↦
    ‖g p‖ * ∑ x : Fin N_X, ∑ y : Fin N_Y, ‖W m x y‖
  have hresp_meas : ∀ p, Measurable (fun ω ↦ resp ω p) := fun p ↦ by
    dsimp [resp, upaPathBeamResponse]
    fun_prop
  have hph_meas : ∀ p, Measurable (fun ω ↦ ph ω p) := fun p ↦ by
    dsimp [ph]
    fun_prop
  have hresp_bdd : ∀ ω p, ‖resp ω p‖ ≤ B p := fun ω p ↦
    norm_upaPathBeamResponse_le d_x d_y wavelength θ φ g (W m) (ωAnt ω) p
  have hph_norm : ∀ ω p, ‖ph ω p‖ = 1 := fun ω p ↦ norm_cexp_neg_I_mul_ofReal (ωAngle ω p)
  have hX_dom : ∀ p q : Fin N_V × Fin N_H, ∀ ω,
      Real.sqrt (α ω p) * ‖resp ω p‖ * (Real.sqrt (α ω q) * ‖resp ω q‖) ≤
        B p * B q * ((α ω p + α ω q) / 2) := by
    intro p q ω
    have hBp : 0 ≤ B p := le_trans (norm_nonneg _) (hresp_bdd ω p)
    calc
      Real.sqrt (α ω p) * ‖resp ω p‖ * (Real.sqrt (α ω q) * ‖resp ω q‖)
          = (Real.sqrt (α ω p) * Real.sqrt (α ω q)) * (‖resp ω p‖ * ‖resp ω q‖) := by ring
      _ ≤ ((α ω p + α ω q) / 2) * (B p * B q) :=
          mul_le_mul (sqrt_mul_sqrt_le_avg (hα_nonneg ω p) (hα_nonneg ω q))
            (mul_le_mul (hresp_bdd ω p) (hresp_bdd ω q) (norm_nonneg _) hBp)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (div_nonneg (add_nonneg (hα_nonneg ω p) (hα_nonneg ω q)) (by norm_num))
      _ = B p * B q * ((α ω p + α ω q) / 2) := by ring
  have hterm_int : ∀ p q : Fin N_V × Fin N_H,
      Integrable (fun ω ↦
        (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          star ((Real.sqrt (α ω q) : ℂ) * resp ω q * ph ω q)).re) μ := by
    intro p q
    have hmeas : Measurable (fun ω ↦
        (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          star ((Real.sqrt (α ω q) : ℂ) * resp ω q * ph ω q)).re) := by
      have hp : Measurable (fun ω ↦ α ω p) := (measurable_pi_apply p).comp hα_meas
      have hq : Measurable (fun ω ↦ α ω q) := (measurable_pi_apply q).comp hα_meas
      have h1 := hresp_meas p; have h2 := hresp_meas q
      have h3 := hph_meas p; have h4 := hph_meas q
      fun_prop
    refine ((((hα_int p).add (hα_int q)).div_const 2).const_mul (B p * B q)).mono'
      hmeas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star, norm_mul, norm_mul, norm_mul, norm_mul,
      hph_norm, hph_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hX_dom p q ω
  have hpointwise : ∀ ω,
      beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω)) (W m) =
        P * ∑ p : Fin N_V × Fin N_H, ∑ q : Fin N_V × Fin N_H,
          (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
            star ((Real.sqrt (α ω q) : ℂ) * resp ω q * ph ω q)).re := by
    intro ω
    rw [beamRsrp_def, sum_upaChannelCoeff_mul_eq, norm_sq_sum_eq_sum_re]
  simp_rw [hpointwise]
  rw [integral_const_mul, integral_sum_finset _ fun p _ ↦
    integrable_sum_finset _ fun q _ ↦ hterm_int p q]
  simp_rw [integral_sum_finset _ fun q _ ↦ hterm_int _ q]
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · have hdiag : ∀ ω,
        (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          star ((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p)).re =
          ‖resp ω p‖ ^ 2 * α ω p := by
      intro ω
      have hns :
          (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
            star ((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p)).re =
            ‖(Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p‖ ^ 2 := by
        change (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          (starRingEnd ℂ) ((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p)).re = _
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hns, norm_mul, norm_mul, hph_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hα_nonneg ω p), mul_comm]
    simp_rw [hdiag]
    have hf : Measurable (fun f : Fin N_X × Fin N_Y → ℝ ↦
        ‖upaPathBeamResponse d_x d_y wavelength θ φ g (W m) f p‖ ^ 2) := by
      dsimp [upaPathBeamResponse]
      fun_prop
    have hind_p :=
      (hIndep_α_ant.symm.comp hf (measurable_pi_apply p)).integral_fun_mul_eq_mul_integral
        ((hresp_meas p).norm.pow_const 2).aestronglyMeasurable
        ((measurable_pi_apply p).comp hα_meas).aestronglyMeasurable
    dsimp [Function.comp, resp] at hind_p ⊢
    rw [hind_p, upaMeasurementMatrix_apply, mul_assoc]
  · intro q _ hqp
    let fX : (Fin N_V × Fin N_H → ℝ) × (Fin N_X × Fin N_Y → ℝ) → ℂ := fun pair ↦
      (Real.sqrt (pair.1 p) : ℂ) *
        upaPathBeamResponse d_x d_y wavelength θ φ g (W m) pair.2 p *
        star ((Real.sqrt (pair.1 q) : ℂ) *
          upaPathBeamResponse d_x d_y wavelength θ φ g (W m) pair.2 q)
    let fY : (Fin N_V × Fin N_H → ℝ) → ℂ := fun ang ↦
      Complex.exp (-Complex.I * ((ang p : ℝ) : ℂ)) *
        star (Complex.exp (-Complex.I * ((ang q : ℝ) : ℂ)))
    have hfX : Measurable fX := by
      have hp1 : Measurable (fun pair : (Fin N_V × Fin N_H → ℝ) × (Fin N_X × Fin N_Y → ℝ) ↦
          pair.1 p) := (measurable_pi_apply p).comp measurable_fst
      have hq1 : Measurable (fun pair : (Fin N_V × Fin N_H → ℝ) × (Fin N_X × Fin N_Y → ℝ) ↦
          pair.1 q) := (measurable_pi_apply q).comp measurable_fst
      have hant : ∀ x y, Measurable
          (fun pair : (Fin N_V × Fin N_H → ℝ) × (Fin N_X × Fin N_Y → ℝ) ↦ pair.2 (x, y)) :=
        fun x y ↦ (measurable_pi_apply (x, y)).comp measurable_snd
      dsimp [fX, upaPathBeamResponse]
      fun_prop
    have hfY : Measurable fY := by
      have hp2 : Measurable (fun ang : Fin N_V × Fin N_H → ℝ ↦ ang p) := measurable_pi_apply p
      have hq2 : Measurable (fun ang : Fin N_V × Fin N_H → ℝ ↦ ang q) := measurable_pi_apply q
      dsimp [fY]
      fun_prop
    have hX_int : Integrable (fun ω ↦ fX (α ω, ωAnt ω)) μ := by
      refine ((((hα_int p).add (hα_int q)).div_const 2).const_mul (B p * B q)).mono'
        (hfX.comp (hα_meas.prodMk hAnt_meas)).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
      change ‖(Real.sqrt (α ω p) : ℂ) * resp ω p *
          star ((Real.sqrt (α ω q) : ℂ) * resp ω q)‖ ≤
        B p * B q * ((α ω p + α ω q) / 2)
      rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hX_dom p q ω
    have hrew : ∀ ω,
        (((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          star ((Real.sqrt (α ω q) : ℂ) * resp ω q * ph ω q)).re =
          (fX (α ω, ωAnt ω) * fY (ωAngle ω)).re := by
      intro ω
      congr 1
      change ((Real.sqrt (α ω p) : ℂ) * resp ω p * ph ω p) *
          star ((Real.sqrt (α ω q) : ℂ) * resp ω q * ph ω q) =
        ((Real.sqrt (α ω p) : ℂ) * resp ω p * star ((Real.sqrt (α ω q) : ℂ) * resp ω q)) *
          (ph ω p * star (ph ω q))
      rw [star_mul]
      ring
    simp_rw [hrew]
    exact integral_cross_re_eq_zero μ fX fY (hα_meas.prodMk hAnt_meas) hAngle_meas hfX hfY
      hIndep_angle hX_int (fun ω ↦ by
        change ‖ph ω p * star (ph ω q)‖ ≤ 1
        rw [norm_mul, norm_star, hph_norm, hph_norm, mul_one])
      (hUncorr p q (Ne.symm hqp))
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Euclidean-space vector form of `y = E[r] = A x` on `Fin M` and flattened
angle space `Fin (N_V * N_H)`. -/
theorem expected_beamRsrp_eq_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M N_X N_Y N_V N_H : ℕ}
    (P d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ)
    (α : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAngle : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ)
    (hα_nonneg : ∀ ω p, 0 ≤ α ω p)
    (hα_int : ∀ p, Integrable (fun ω ↦ α ω p) μ)
    (hα_meas : Measurable α)
    (hAnt_meas : Measurable ωAnt)
    (hAngle_meas : Measurable ωAngle)
    (hIndep_α_ant : α ⟂ᵢ[μ] ωAnt)
    (hIndep_angle : (fun ω ↦ (α ω, ωAnt ω)) ⟂ᵢ[μ] ωAngle)
    (hUncorr : ∀ p q : Fin N_V × Fin N_H, p ≠ q →
      ∫ ω, Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ)) *
        star (Complex.exp (-Complex.I * ((ωAngle ω q : ℝ) : ℂ))) ∂μ = 0) :
    (WithLp.toLp 2 fun m : Fin M ↦
      ∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
        (W m) ∂μ) =
      (upaFlatMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt).toEuclideanLin
        (WithLp.toLp 2 fun idx : Fin (N_V * N_H) ↦
          ∫ ω, α ω (finProdFinEquiv.symm idx) ∂μ) := by
  ext m
  change (∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
      (W m) ∂μ) =
    (upaFlatMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt).mulVec
      (fun idx : Fin (N_V * N_H) ↦ ∫ ω, α ω (finProdFinEquiv.symm idx) ∂μ) m
  rw [expected_beamRsrp_eq_mulVec μ P d_x d_y wavelength θ φ g W α ωAngle ωAnt
    hα_nonneg hα_int hα_meas hAnt_meas hAngle_meas hIndep_α_ant hIndep_angle hUncorr m]
  simp only [Matrix.mulVec, dotProduct, upaFlatMeasurementMatrix_apply]
  exact (Equiv.sum_comp finProdFinEquiv.symm fun p ↦
    upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt m p * ∫ ω, α ω p ∂μ).symm

/-- Pairwise independent angle phase errors with circularly zero-mean unit phasors
`∫ ω, exp(-i ω_p) ∂μ = 0` are automatically pairwise orthogonal on the unit circle. -/
theorem uncorr_angle_phases_of_pairwise_indep {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ωAngle : Ω → ι → ℝ} (hAngle_meas : ∀ p, Measurable (fun ω ↦ ωAngle ω p))
    (hPairwise : Pairwise fun p q ↦ (fun ω ↦ ωAngle ω p) ⟂ᵢ[μ] (fun ω ↦ ωAngle ω q))
    (hZeroMean : ∀ p, ∫ ω, Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ)) ∂μ = 0)
    {p q : ι} (hpq : p ≠ q) :
    ∫ ω, Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ)) *
      star (Complex.exp (-Complex.I * ((ωAngle ω q : ℝ) : ℂ))) ∂μ = 0 := by
  let f₁ : ℝ → ℂ := fun r ↦ Complex.exp (-Complex.I * (r : ℂ))
  let f₂ : ℝ → ℂ := fun r ↦ star (Complex.exp (-Complex.I * (r : ℂ)))
  have hf₁ : Measurable f₁ := by dsimp [f₁]; fun_prop
  have hf₂ : Measurable f₂ := by dsimp [f₂]; fun_prop
  have hind :=
    ((hPairwise hpq).comp hf₁ hf₂).integral_fun_mul_eq_mul_integral
      (hf₁.comp (hAngle_meas p)).aestronglyMeasurable
      (hf₂.comp (hAngle_meas q)).aestronglyMeasurable
  exact hind.trans (by dsimp [f₁]; rw [hZeroMean p, zero_mul])

/-- Statistical relationship `y = E[r] = A x` derived directly from pairwise
independent, circularly zero-mean angle phase errors (`∫ ω, exp(-i ω_p) ∂μ = 0`) without assuming
orthogonality a priori. -/
theorem expected_beamRsrp_of_indep_zero_mean_phases {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M N_X N_Y N_V N_H : ℕ}
    (P d_x d_y wavelength : ℝ) (θ : Fin N_V → ℝ) (φ : Fin N_H → ℝ)
    (g : Fin N_V × Fin N_H → ℂ) (W : Fin M → Matrix (Fin N_X) (Fin N_Y) ℂ)
    (α : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAngle : Ω → Fin N_V × Fin N_H → ℝ)
    (ωAnt : Ω → Fin N_X × Fin N_Y → ℝ)
    (hα_nonneg : ∀ ω p, 0 ≤ α ω p)
    (hα_int : ∀ p, Integrable (fun ω ↦ α ω p) μ)
    (hα_meas : Measurable α)
    (hAnt_meas : Measurable ωAnt)
    (hAngle_meas : Measurable ωAngle)
    (hIndep_α_ant : α ⟂ᵢ[μ] ωAnt)
    (hIndep_angle : (fun ω ↦ (α ω, ωAnt ω)) ⟂ᵢ[μ] ωAngle)
    (hPairwise : Pairwise fun p q ↦ (fun ω ↦ ωAngle ω p) ⟂ᵢ[μ] (fun ω ↦ ωAngle ω q))
    (hZeroMean : ∀ p, ∫ ω, Complex.exp (-Complex.I * ((ωAngle ω p : ℝ) : ℂ)) ∂μ = 0)
    (m : Fin M) :
    (∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
        (W m) ∂μ) =
      (upaMeasurementMatrix μ P d_x d_y wavelength θ φ g W ωAnt).mulVec
        (fun p ↦ ∫ ω, α ω p ∂μ) m :=
  expected_beamRsrp_eq_mulVec μ P d_x d_y wavelength θ φ g W α ωAngle ωAnt
    hα_nonneg hα_int hα_meas hAnt_meas hAngle_meas hIndep_α_ant hIndep_angle
    (fun _ _ hpq ↦ uncorr_angle_phases_of_pairwise_indep μ
      (fun r ↦ (measurable_pi_apply r).comp hAngle_meas) hPairwise hZeroMean hpq) m

/-- Over a full `[0, 2π]` uniform phase period, the unit phasor `θ ↦ exp(-i θ)` integrates to `0`,
witnessing the circular zero-mean property for continuous uniform random phases. -/
theorem integral_cexp_neg_I_Ioc_two_pi :
    ∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi), Complex.exp (-Complex.I * (θ : ℂ)) = 0 := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le hle,
    integral_exp_mul_complex (neg_ne_zero.mpr Complex.I_ne_zero)]
  have h2pi : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h2pi, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  simp

/-! ### Concrete Multi-Beam Multi-Path Random-Phase Verification -/

/-- Uniform probability measure on `Bool × Bool` (4 equiprobable binary phase realizations `{0, π}`
across two distinct departure paths). -/
noncomputable def twoPathSampleMeasure : Measure (Bool × Bool) :=
  ((4 : ℝ≥0∞)⁻¹) • Measure.count

/-- `twoPathSampleMeasure` is a genuine probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureTwoPath : IsProbabilityMeasure twoPathSampleMeasure where
  measure_univ := by
    rw [twoPathSampleMeasure, smul_apply, Measure.count_univ, smul_eq_mul]
    have hcard : ENat.card (Bool × Bool) = 4 := by simp
    rw [hcard]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Concrete non-vacuity verification of `expected_beamRsrp_eq_mulVec` on a 2-beam, `2 × 1` UPA,
2-path channel with distinct positive path powers `(2, 3)` and independent `{0, π}` path phases. -/
theorem twoPath_expected_beamRsrp_eq (m : Fin 2) :
    let P : ℝ := 1
    let d_x : ℝ := 1 / 2
    let d_y : ℝ := 1 / 2
    let wavelength : ℝ := 1
    let θ : Fin 2 → ℝ := ![0, Real.pi / 6]
    let φ : Fin 1 → ℝ := ![Real.pi / 4]
    let g : Fin 2 × Fin 1 → ℂ := fun _ ↦ 1
    let W : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
      beamPrecoder (fun b x _ ↦ ((b : ℕ) * (x : ℕ) : ℝ) * (Real.pi / 2))
    let α : Bool × Bool → Fin 2 × Fin 1 → ℝ := fun _ p ↦ if p.1 = 0 then 2 else 3
    let ωAngle : Bool × Bool → Fin 2 × Fin 1 → ℝ := fun ω p ↦
      if (if p.1 = 0 then ω.1 else ω.2) then Real.pi else 0
    let ωAnt : Bool × Bool → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 0
    (∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
        (W m) ∂twoPathSampleMeasure) =
      (upaMeasurementMatrix twoPathSampleMeasure P d_x d_y wavelength θ φ g W ωAnt).mulVec
        (fun p ↦ ∫ ω, α ω p ∂twoPathSampleMeasure) m := by
  intro P d_x d_y wavelength θ φ g W α ωAngle ωAnt
  refine expected_beamRsrp_eq_mulVec twoPathSampleMeasure P d_x d_y wavelength θ φ g W
    α ωAngle ωAnt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m
  · intro _ p
    dsimp [α]
    split_ifs <;> norm_num
  · intro _
    exact Integrable.of_finite
  · exact measurable_of_finite _
  · exact measurable_of_finite _
  · exact measurable_of_finite _
  · exact indepFun_const_right α _
  · exact indepFun_const_left
      ((fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (2 : ℝ) else 3),
        (fun _ : Fin 2 × Fin 1 ↦ (0 : ℝ))) ωAngle
  · intro p q hpq
    rw [twoPathSampleMeasure, integral_smul_measure, integral_fintype Integrable.of_finite]
    have hexp_pi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · dsimp [ωAngle]
      simp [Fintype.sum_prod_type, Measure.real, hexp_pi]
    · dsimp [ωAngle]
      simp [Fintype.sum_prod_type, Measure.real, hexp_pi]
    · exact absurd rfl hpq

/-- Uniform Bernoulli probability measure `(1 / 2) • count` on `Bool`. -/
noncomputable def coinSampleMeasure : Measure Bool :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.count

/-- `coinSampleMeasure` is a genuine probability measure on `Bool`. -/
instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coinSampleMeasure where
  measure_univ := by
    rw [coinSampleMeasure, smul_apply, Measure.count_univ, smul_eq_mul]
    have hcard : ENat.card Bool = 2 := by simp
    rw [hcard]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Four-coin product probability measure on `(Bool × Bool) × (Bool × Bool)` driving independent
random path powers `α`, random antenna phase errors `ωAnt`, and pairwise-independent zero-mean
angle phase errors `ωAngle`. -/
noncomputable def fourCoinSampleMeasure : Measure ((Bool × Bool) × (Bool × Bool)) :=
  (coinSampleMeasure.prod coinSampleMeasure).prod (coinSampleMeasure.prod coinSampleMeasure)

/-- `fourCoinSampleMeasure` is a genuine probability measure on `(Bool × Bool) × (Bool × Bool)`. -/
instance instIsProbabilityMeasureFourCoin : IsProbabilityMeasure fourCoinSampleMeasure := by
  rw [fourCoinSampleMeasure]
  infer_instance

/-- Concrete non-vacuity verification of `expected_beamRsrp_of_indep_zero_mean_phases` with
non-constant random path powers `α`, non-constant random antenna phase errors `ωAnt`, and
pairwise-independent zero-mean `{0, π}` angle phase errors `ωAngle`. -/
theorem fourCoin_expected_beamRsrp_of_indep_zero_mean_eq (m : Fin 2) :
    let P : ℝ := 1
    let d_x : ℝ := 1 / 2
    let d_y : ℝ := 1 / 2
    let wavelength : ℝ := 1
    let θ : Fin 2 → ℝ := ![0, Real.pi / 6]
    let φ : Fin 1 → ℝ := ![Real.pi / 4]
    let g : Fin 2 × Fin 1 → ℂ := fun _ ↦ 1
    let W : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
      beamPrecoder (fun b x _ ↦ ((b : ℕ) * (x : ℕ) : ℝ) * (Real.pi / 2))
    let α : (Bool × Bool) × (Bool × Bool) → Fin 2 × Fin 1 → ℝ := fun ω p ↦
      if ω.1.1 then (if p.1 = 0 then 2 else 3) else (if p.1 = 0 then 4 else 5)
    let ωAngle : (Bool × Bool) × (Bool × Bool) → Fin 2 × Fin 1 → ℝ := fun ω p ↦
      if (if p.1 = 0 then ω.2.1 else ω.2.2) then Real.pi else 0
    let ωAnt : (Bool × Bool) × (Bool × Bool) → Fin 2 × Fin 1 → ℝ := fun ω _ ↦
      if ω.1.2 then Real.pi / 2 else 0
    (∫ ω, beamRsrp P (upaChannelCoeff d_x d_y wavelength θ φ (α ω) g (ωAngle ω) (ωAnt ω))
        (W m) ∂fourCoinSampleMeasure) =
      (upaMeasurementMatrix fourCoinSampleMeasure P d_x d_y wavelength θ φ g W ωAnt).mulVec
        (fun p ↦ ∫ ω, α ω p ∂fourCoinSampleMeasure) m := by
  intro P d_x d_y wavelength θ φ g W α ωAngle ωAnt
  have hfst : fourCoinSampleMeasure.map Prod.fst = coinSampleMeasure.prod coinSampleMeasure := by
    rw [fourCoinSampleMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : fourCoinSampleMeasure.map Prod.snd = coinSampleMeasure.prod coinSampleMeasure := by
    rw [fourCoinSampleMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  refine expected_beamRsrp_of_indep_zero_mean_phases fourCoinSampleMeasure P d_x d_y wavelength
    θ φ g W α ωAngle ωAnt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m
  · intro ω p
    dsimp [α]
    split_ifs <;> norm_num
  · intro _
    exact Integrable.of_finite
  · exact measurable_of_finite _
  · exact measurable_of_finite _
  · exact measurable_of_finite _
  · let fα : Bool → Fin 2 × Fin 1 → ℝ := fun b p ↦
      if b then (if p.1 = 0 then 2 else 3) else (if p.1 = 0 then 4 else 5)
    let fant : Bool → Fin 2 × Fin 1 → ℝ := fun b _ ↦ if b then Real.pi / 2 else 0
    have hind₀ : (fun u : Bool × Bool ↦ fα u.1) ⟂ᵢ[coinSampleMeasure.prod coinSampleMeasure]
        (fun u : Bool × Bool ↦ fant u.2) :=
      indepFun_prod (measurable_of_finite fα) (measurable_of_finite fant)
    exact (indepFun_map_iff_comp measurable_fst.aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).mp
      (hfst ▸ hind₀)
  · let fleft : Bool × Bool → (Fin 2 × Fin 1 → ℝ) × (Fin 2 × Fin 1 → ℝ) := fun u ↦
      ((fun p ↦ if u.1 then (if p.1 = 0 then 2 else 3) else (if p.1 = 0 then 4 else 5)),
        (fun _ ↦ if u.2 then Real.pi / 2 else 0))
    let fright : Bool × Bool → Fin 2 × Fin 1 → ℝ := fun v p ↦
      if (if p.1 = 0 then v.1 else v.2) then Real.pi else 0
    rw [fourCoinSampleMeasure]
    exact indepFun_prod (measurable_of_finite fleft) (measurable_of_finite fright)
  · intro p q hpq
    let fang : Bool → ℝ := fun b ↦ if b then Real.pi else 0
    have hang_base : (fun u : Bool × Bool ↦ fang u.1) ⟂ᵢ[coinSampleMeasure.prod coinSampleMeasure]
        (fun u : Bool × Bool ↦ fang u.2) :=
      indepFun_prod (measurable_of_finite fang) (measurable_of_finite fang)
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · dsimp [ωAngle]
      exact (indepFun_map_iff_comp measurable_snd.aemeasurable
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).mp
        (hsnd ▸ hang_base)
    · dsimp [ωAngle]
      exact ((indepFun_map_iff_comp measurable_snd.aemeasurable
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).mp
        (hsnd ▸ hang_base)).symm
    · exact absurd rfl hpq
  · intro p
    let ψ : Bool → ℂ := fun b ↦
      Complex.exp (-Complex.I * (((if b then Real.pi else 0 : ℝ)) : ℂ))
    have hψ_zero : ∫ b, ψ b ∂coinSampleMeasure = 0 := by
      rw [coinSampleMeasure, integral_smul_measure, integral_fintype Integrable.of_finite]
      have hexp_pi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
        rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
      simp [ψ, Measure.real, hexp_pi]
    fin_cases p
    · have hmap21 : fourCoinSampleMeasure.map (fun ω ↦ ω.2.1) = coinSampleMeasure := by
        have hcomp : (fun ω : (Bool × Bool) × (Bool × Bool) ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, hsnd,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hint : ∫ ω, ψ ω.2.1 ∂fourCoinSampleMeasure = ∫ b, ψ b ∂coinSampleMeasure := by
        rw [← hmap21]
        exact (integral_map (φ := fun ω : (Bool × Bool) × (Bool × Bool) ↦ ω.2.1)
          (measurable_of_finite _).aemeasurable Integrable.of_finite.aestronglyMeasurable).symm
      simpa [ψ, ωAngle] using hint.trans hψ_zero
    · have hmap22 : fourCoinSampleMeasure.map (fun ω ↦ ω.2.2) = coinSampleMeasure := by
        have hcomp : (fun ω : (Bool × Bool) × (Bool × Bool) ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, hsnd,
          Measure.map_snd_prod, measure_univ, one_smul]
      have hint : ∫ ω, ψ ω.2.2 ∂fourCoinSampleMeasure = ∫ b, ψ b ∂coinSampleMeasure := by
        rw [← hmap22]
        exact (integral_map (φ := fun ω : (Bool × Bool) × (Bool × Bool) ↦ ω.2.2)
          (measurable_of_finite _).aemeasurable Integrable.of_finite.aestronglyMeasurable).symm
      simpa [ψ, ωAngle] using hint.trans hψ_zero

end Papers.arxiv_2509_19342
