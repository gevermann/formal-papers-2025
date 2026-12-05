module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import PaperLib.InformationTheory.Coding.SicOrder.Basic
public import PaperLib.Probability.Distributions.ComplexWishart.GramEnsemble
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.ComplexGaussianSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# System Model and Physical Channel Models for IRS-Aided MIMO

This file formalizes under standard Lean axioms the intelligent reflecting surface (IRS)-aided
multiple-input multiple-output (MIMO) communication system model, spectral efficiency maximization
formulation, Rician fading channel model, uniform linear array (ULA) steering vectors, and
imperfect channel state information (CSI) model from Sections II and IV of Li, Wang, Lian, and
Chen (arXiv:2510.26279v1).

## Main declarations

* `irsReflectionMatrix`, `IsUnitModulusPhase`, `isUnitModulusPhase_iff_exists_angle`,
  `mem_unitaryGroup_irsReflectionMatrix`, `isUnimodularDiag_irsReflectionMatrix_iff`,
  `irsReflectionMatrix_eq_phaseShiftDiag`: diagonal IRS phase-shift reflection matrix,
  unit-modulus phase characterization via angles in `[0, 2\pi]`, unitarity in `U(M_i)`, and
  bridges to canonical `InformationTheory.IsUnimodularDiag` and `InformationTheory.phaseShiftDiag`.
* `effectiveChannel`, `receivedSignal`, `snrFactor`, `effectiveCovariance`,
  `receivedCovariance`: equivalent BS-IRS-user plus direct channel `H(\theta)`, received baseband
  signal vector, SNR scaling factor, normalized and unnormalized covariance matrices, positive
  definiteness, determinant lower bound `1 \le \det(I + C H G G^H H^H)`, Weinstein--Aronszajn
  stream-space determinant identity, and circularly symmetric complex Gaussian received signal law
  `hasLaw_receivedSignal`.
* `spectralEfficiency`, `IsTransmitPowerFeasible`, `IsSpectralEfficiencyMax`,
  `spectralEfficiency_nonneg`, `spectralEfficiency_eq_stream`,
  `spectralEfficiency_zero_precoder`, `spectralEfficiency_eq_zero_iff`,
  `exists_isSpectralEfficiencyMax`: achievable spectral efficiency in bps/Hz, Frobenius transmit
  power constraint, global optimality predicate, nonnegativity, zero-rate characterization, and
  global existence of optimal beamforming and IRS phase shifts.
* `ulaSteeringVec`, `norm_sq_ulaSteeringVec_eq_one`, `ulaSteeringVec_eq_smul_steeringVector`,
  `ulaSteeringVec_halfWavelength_eq`, `pathLossGain`, `pathLossGain_eq_largeScalePathLoss`,
  `ricianChannel`, `ricianChannel_eq_ricianChannel`, `frobenius_norm_sq_losComponent_eq_one`,
  `hasLaw_ricianChannel_entry_nlos`, `hasLaw_ricianChannel`, `imperfectChannelEstimate`,
  `channelErrorVariance`, `hasLaw_imperfectChannelEstimate`: unit-norm ULA array response vectors
  and bridges to `InformationTheory.steeringVector`, large-scale path loss bridged to
  `InformationTheory.largeScalePathLoss`, Rician LoS/NLoS fading channels bridged to
  `InformationTheory.ricianChannel` with entrywise and full matrix proper complex Gaussian laws
  (`ProbabilityTheory.complexGaussianMatrixMeasure`), and additive channel estimation error
  variance and Gaussian law.
* `sampleH1`, `sampleHm`, `sampleH2`, `sampleTheta`, `sampleG`,
  `spectralEfficiency_sample_pos`, `exists_isSpectralEfficiencyMax_sample`: concrete non-degenerate
  multi-antenna IRS-MIMO witness with `M_t = 4, M_r = 2, M_i = 4, M_s = 2` achieving strictly
  positive spectral efficiency and admitting a strictly positive optimal solution.

## Source correspondence

* `SE.tex`, Section II:
  IRS-aided MIMO architecture with `M_t` transmit antennas, `M_r` receive antennas, `M_i`
  passive reflecting elements, and `M_s` data streams; reflection matrix
  `\Phi = \mathrm{diag}(\theta)` and equivalent channel `H(\theta) = H_1 \Phi H_m + H_2`.
* `SE.tex`, Eq. (1): `receivedSignal`.
* `SE.tex`, Eq. (2): `spectralEfficiency`,
  `IsTransmitPowerFeasible`, `IsUnitModulusPhase`, and `IsSpectralEfficiencyMax`.
* `SE.tex`, Section IV, Eqs. (17)--(18): `ricianChannel` (bridged to
  `InformationTheory.ricianChannel`),
  `hasLaw_ricianChannel_entry_nlos`, `hasLaw_ricianChannel`, `pathLossGain` (bridged to
  `InformationTheory.largeScalePathLoss`), and `ulaSteeringVec`.
* `SE.tex`, Section IV, Eq. (19):
  `imperfectChannelEstimate`, `channelErrorVariance`, and `hasLaw_imperfectChannelEstimate`.

## Source notes

None in the formalized mathematical statements. In the prose immediately following Eq. (1)
(`SE.tex`), the additive noise vector `n \in \mathbb{C}^{M_r}` has covariance
`\sigma_n^2 I_{M_r}` (written `\sigma_n^2 I_{M_s}` in prose, matching `M_r` in Eqs. (1)--(2)).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix PaperLib
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### IRS Reflection Matrix and Unit-Modulus Phase Constraint -/

/-- Diagonal passive reflection matrix `\Phi = \mathrm{diag}(\theta)` of an `M_i`-element IRS
with complex reflection coefficients `\theta : \mathrm{Fin}\, M_i \to \mathbb{C}`. -/
def irsReflectionMatrix {Mi : ℕ} (θ : Fin Mi → ℂ) : Matrix (Fin Mi) (Fin Mi) ℂ :=
  Matrix.diagonal θ

/-- Definitional equation for `irsReflectionMatrix`. -/
theorem irsReflectionMatrix_def {Mi : ℕ} (θ : Fin Mi → ℂ) :
    irsReflectionMatrix θ = Matrix.diagonal θ :=
  rfl

/-- Entrywise evaluation of `irsReflectionMatrix`. -/
@[simp, grind =]
theorem irsReflectionMatrix_apply {Mi : ℕ} (θ : Fin Mi → ℂ) (i j : Fin Mi) :
    irsReflectionMatrix θ i j = if i = j then θ i else 0 :=
  Matrix.diagonal_apply θ i j

/-- Conjugate transpose of the diagonal IRS reflection matrix. -/
theorem irsReflectionMatrix_conjTranspose {Mi : ℕ} (θ : Fin Mi → ℂ) :
    (irsReflectionMatrix θ)ᴴ = irsReflectionMatrix (star θ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [irsReflectionMatrix_apply]
  · simp [irsReflectionMatrix_apply, hij, Ne.symm hij]

/-- Unit-modulus constraint `|\theta_n| = 1` on each reflecting element `n` of an IRS phase
vector `\theta : \mathrm{Fin}\, M_i \to \mathbb{C}`. -/
def IsUnitModulusPhase {Mi : ℕ} (θ : Fin Mi → ℂ) : Prop :=
  ∀ n : Fin Mi, ‖θ n‖ = 1

/-- Definitional characterization of `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_def {Mi : ℕ} (θ : Fin Mi → ℂ) :
    IsUnitModulusPhase θ ↔ ∀ n : Fin Mi, ‖θ n‖ = 1 :=
  Iff.rfl

/-- An IRS phase vector satisfies the unit-modulus constraint if and only if each entry has the
polar form `e^{j \varphi_n}` with `\varphi_n \in [0, 2\pi]`. -/
theorem isUnitModulusPhase_iff_exists_angle {Mi : ℕ} (θ : Fin Mi → ℂ) :
    IsUnitModulusPhase θ ↔
      ∀ n : Fin Mi, ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        θ n = Complex.exp (Complex.I * (φ : ℂ)) := by
  constructor
  · intro hθ n
    have hn : ‖θ n‖ = 1 := hθ n
    by_cases harg : 0 ≤ (θ n).arg
    · refine ⟨(θ n).arg, ⟨harg, (Complex.arg_le_pi (θ n)).trans ?_⟩, ?_⟩
      · linarith [Real.pi_pos]
      · have hmul := Complex.norm_mul_exp_arg_mul_I (θ n)
        rw [hn, Complex.ofReal_one, one_mul, mul_comm] at hmul
        exact hmul.symm
    · push Not at harg
      refine ⟨(θ n).arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
      · linarith [Complex.neg_pi_lt_arg (θ n), Real.pi_pos]
      · linarith
      · have hmul := Complex.norm_mul_exp_arg_mul_I (θ n)
        rw [hn, Complex.ofReal_one, one_mul] at hmul
        push_cast
        rw [mul_add, mul_comm Complex.I ((θ n).arg : ℂ), Complex.exp_add,
          mul_comm Complex.I (2 * (Real.pi : ℂ)), Complex.exp_two_pi_mul_I, mul_one]
        exact hmul.symm
  · intro hφ n
    obtain ⟨φ, -, hθn⟩ := hφ n
    rw [hθn, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I φ

/-- Under the unit-modulus phase constraint, `\Phi(\theta) = \mathrm{diag}(\theta)` belongs to
the unitary group `U(M_i)`. -/
theorem mem_unitaryGroup_irsReflectionMatrix {Mi : ℕ} {θ : Fin Mi → ℂ}
    (hθ : IsUnitModulusPhase θ) :
    irsReflectionMatrix θ ∈ Matrix.unitaryGroup (Fin Mi) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, irsReflectionMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [RCLike.star_def, Complex.mul_conj', hθ i]
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
      simp [hik, hjk]
    · simp [hik]

/-- The diagonal IRS reflection matrix `\Phi(\theta)` is unimodular diagonal
(`InformationTheory.IsUnimodularDiag`) if and only if `\theta` satisfies `IsUnitModulusPhase`. -/
theorem isUnimodularDiag_irsReflectionMatrix_iff {Mi : ℕ} (θ : Fin Mi → ℂ) :
    InformationTheory.IsUnimodularDiag (irsReflectionMatrix θ) ↔ IsUnitModulusPhase θ := by
  rw [InformationTheory.isUnimodularDiag_iff, isUnitModulusPhase_def]
  constructor
  · rintro ⟨hdiag, -⟩ n
    have hn := hdiag n
    rwa [irsReflectionMatrix_def, Matrix.diagonal_apply_eq] at hn
  · intro hθ
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [irsReflectionMatrix_def, Matrix.diagonal_apply_eq]
      exact hθ n
    · rw [irsReflectionMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- For real phase angles `\varphi : \mathrm{Fin}\, M_i \to \mathbb{R}`, the IRS reflection
matrix agrees with the canonical phase-shift diagonal matrix `InformationTheory.phaseShiftDiag`. -/
theorem irsReflectionMatrix_eq_phaseShiftDiag {Mi : ℕ} (φ : Fin Mi → ℝ) :
    irsReflectionMatrix (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) =
      InformationTheory.phaseShiftDiag φ := by
  rw [irsReflectionMatrix_def, InformationTheory.phaseShiftDiag_def]

/-! ### Equivalent Channel, Received Signal, and Covariance Matrices -/

/-- Equivalent BS-to-user MIMO channel `H(\theta) = H_1 \Phi(\theta) H_m + H_2` combining the
IRS-assisted link `H_1 \Phi(\theta) H_m` and the direct link `H_2`. -/
def effectiveChannel {Mr Mi Mt : ℕ} (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ : Fin Mi → ℂ) : Matrix (Fin Mr) (Fin Mt) ℂ :=
  H1 * irsReflectionMatrix θ * Hm + H2

/-- Definitional equation for `effectiveChannel`. -/
theorem effectiveChannel_def {Mr Mi Mt : ℕ} (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ : Fin Mi → ℂ) :
    effectiveChannel H1 Hm H2 θ = H1 * irsReflectionMatrix θ * Hm + H2 :=
  rfl

/-- Received baseband signal vector
`y = \sqrt{P / M_s} (H_1 \Phi(\theta) H_m + H_2) G d + n`. -/
def receivedSignal {Mr Mi Mt Ms : ℕ} (P : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ : Fin Mi → ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (d : Fin Ms → ℂ) (n : Fin Mr → ℂ) : Fin Mr → ℂ :=
  (Real.sqrt (P / (Ms : ℝ)) : ℂ) • ((effectiveChannel H1 Hm H2 θ * G) *ᵥ d) + n

/-- Definitional equation for `receivedSignal`. -/
theorem receivedSignal_def {Mr Mi Mt Ms : ℕ} (P : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ : Fin Mi → ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (d : Fin Ms → ℂ) (n : Fin Mr → ℂ) :
    receivedSignal P H1 Hm H2 θ G d n =
      (Real.sqrt (P / (Ms : ℝ)) : ℂ) • ((effectiveChannel H1 Hm H2 θ * G) *ᵥ d) + n :=
  rfl

/-- Entrywise evaluation of `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply {Mr Mi Mt Ms : ℕ} (P : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ : Fin Mi → ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (d : Fin Ms → ℂ) (n : Fin Mr → ℂ) (i : Fin Mr) :
    receivedSignal P H1 Hm H2 θ G d n i =
      (Real.sqrt (P / (Ms : ℝ)) : ℂ) * ((effectiveChannel H1 Hm H2 θ * G) *ᵥ d) i + n i :=
  rfl

/-- Per-stream signal-to-noise ratio scaling factor `C = P / (\sigma_n^2 M_s)`. -/
def snrFactor (P σnSq : ℝ) (Ms : ℕ) : ℝ :=
  P / (σnSq * (Ms : ℝ))

/-- Definitional equation for `snrFactor`. -/
theorem snrFactor_def (P σnSq : ℝ) (Ms : ℕ) :
    snrFactor P σnSq Ms = P / (σnSq * (Ms : ℝ)) :=
  rfl

/-- Nonnegativity of `snrFactor` for nonnegative transmit power and noise variance. -/
theorem snrFactor_nonneg {P σnSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σnSq) (Ms : ℕ) :
    0 ≤ snrFactor P σnSq Ms :=
  div_nonneg hP (mul_nonneg hσ (Nat.cast_nonneg Ms))

/-- Positivity of `snrFactor` for strictly positive transmit power, noise variance, and stream
count. -/
theorem snrFactor_pos {P σnSq : ℝ} (hP : 0 < P) (hσ : 0 < σnSq) {Ms : ℕ} (hMs : 0 < Ms) :
    0 < snrFactor P σnSq Ms :=
  div_pos hP (mul_pos hσ (Nat.cast_pos.mpr hMs))

/-- Normalized effective covariance matrix `I_{M_r} + C H G G^H H^H`. -/
def effectiveCovariance {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) : Matrix (Fin Mr) (Fin Mr) ℂ :=
  1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ)

/-- Definitional equation for `effectiveCovariance`. -/
theorem effectiveCovariance_def {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    effectiveCovariance C H G = 1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) :=
  rfl

private lemma mul_mul_conjTranspose_eq {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    H * G * Gᴴ * Hᴴ = (H * G) * (H * G)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The normalized effective covariance matrix `I_{M_r} + C H G G^H H^H` is Hermitian for any
real scaling factor `C`. -/
theorem isHermitian_effectiveCovariance {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (effectiveCovariance C H G).IsHermitian := by
  rw [effectiveCovariance_def, mul_mul_conjTranspose_eq]
  refine Matrix.isHermitian_one.add ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (Matrix.isHermitian_mul_conjTranspose_self (H * G)).apply i j

/-- For `0 \le C`, the normalized effective covariance matrix `I_{M_r} + C H G G^H H^H` is
positive semidefinite. -/
theorem posSemidef_effectiveCovariance {Mr Mt Ms : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (effectiveCovariance C H G).PosSemidef := by
  rw [effectiveCovariance_def, mul_mul_conjTranspose_eq]
  exact Matrix.PosSemidef.one.add
    ((Matrix.posSemidef_self_mul_conjTranspose (H * G)).smul (RCLike.ofReal_nonneg.mpr hC))

/-- For `0 \le C`, the normalized effective covariance matrix `I_{M_r} + C H G G^H H^H` is
positive definite. -/
theorem posDef_effectiveCovariance {Mr Mt Ms : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (effectiveCovariance C H G).PosDef := by
  rw [effectiveCovariance_def, mul_mul_conjTranspose_eq]
  exact Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_self_mul_conjTranspose (H * G)).smul (RCLike.ofReal_nonneg.mpr hC))

/-- The determinant of `effectiveCovariance C H G` has zero imaginary part. -/
theorem det_effectiveCovariance_im {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (effectiveCovariance C H G).det.im = 0 := by
  have hHerm := isHermitian_effectiveCovariance C H G
  rw [hHerm.det_eq_prod_eigenvalues]
  have hprod : (∏ i : Fin Mr, (RCLike.ofReal (hHerm.eigenvalues i) : ℂ)) =
      ((∏ i : Fin Mr, hHerm.eigenvalues i : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod]
  rw [hprod, Complex.ofReal_im]

/-- For `0 \le C`, the determinant of `I_{M_r} + C H G G^H H^H` is real and satisfies
`1 \le \det(I_{M_r} + C H G G^H H^H)`. -/
theorem one_le_det_effectiveCovariance_re {Mr Mt Ms : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    1 ≤ (effectiveCovariance C H G).det.re := by
  have hpsd : ((C : ℂ) • (H * G * Gᴴ * Hᴴ)).PosSemidef := by
    rw [mul_mul_conjTranspose_eq]
    exact (Matrix.posSemidef_self_mul_conjTranspose (H * G)).smul (RCLike.ofReal_nonneg.mpr hC)
  have hle : (1 : ℂ) ≤ (effectiveCovariance C H G).det :=
    Matrix.PosSemidef.one_le_det_one_add hpsd
  exact (Complex.le_def.mp hle).1

/-- For `0 \le C`, the real part of `\det(I_{M_r} + C H G G^H H^H)` is strictly positive. -/
theorem det_effectiveCovariance_pos {Mr Mt Ms : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    0 < (effectiveCovariance C H G).det.re :=
  zero_lt_one.trans_le (one_le_det_effectiveCovariance_re hC H G)

/-- Weinstein--Aronszajn determinant identity relating the `M_r \times M_r` receive covariance
matrix and the `M_s \times M_s` stream covariance matrix:
`\det(I_{M_r} + C H G G^H H^H) = \det(I_{M_s} + C G^H H^H H G)`. -/
theorem det_effectiveCovariance_eq_stream {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (effectiveCovariance C H G).det =
      (1 + (C : ℂ) • (Gᴴ * Hᴴ * H * G)).det := by
  rw [effectiveCovariance_def]
  have h1 : (C : ℂ) • (H * G * Gᴴ * Hᴴ) = ((C : ℂ) • (H * G)) * (Gᴴ * Hᴴ) := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : (C : ℂ) • (Gᴴ * Hᴴ * H * G) = (Gᴴ * Hᴴ) * ((C : ℂ) • (H * G)) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.det_one_add_mul_comm]

/-- Received signal covariance matrix
`R_y = \sigma_n^2 I_{M_r} + (P / M_s) H G G^H H^H`. -/
def receivedCovariance {Mr Mt : ℕ} (P σnSq : ℝ) (Ms : ℕ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    Matrix (Fin Mr) (Fin Mr) ℂ :=
  (σnSq : ℂ) • (1 : Matrix (Fin Mr) (Fin Mr) ℂ) +
    ((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ)

/-- Definitional equation for `receivedCovariance`. -/
theorem receivedCovariance_def {Mr Mt : ℕ} (P σnSq : ℝ) (Ms : ℕ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    receivedCovariance P σnSq Ms H G =
      (σnSq : ℂ) • (1 : Matrix (Fin Mr) (Fin Mr) ℂ) +
        ((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ) :=
  rfl

/-- For `0 \le P` and `0 < \sigma_n^2`, the received signal covariance matrix is positive
definite. -/
theorem posDef_receivedCovariance {Mr Mt : ℕ} {P σnSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σnSq)
    (Ms : ℕ) (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    (receivedCovariance P σnSq Ms H G).PosDef := by
  rw [receivedCovariance_def, mul_mul_conjTranspose_eq]
  have h1 : ((σnSq : ℂ) • (1 : Matrix (Fin Mr) (Fin Mr) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)
  have h2 : (((P / (Ms : ℝ) : ℝ) : ℂ) • ((H * G) * (H * G)ᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose (H * G)).smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg hP (Nat.cast_nonneg Ms)))
  exact h1.add_posSemidef h2

/-- Factorization `R_y = \sigma_n^2 (I_{M_r} + C H G G^H H^H)` for `\sigma_n^2 \ne 0`. -/
theorem receivedCovariance_eq_smul_effectiveCovariance {Mr Mt : ℕ} (P : ℝ)
    {σnSq : ℝ} (hσ : σnSq ≠ 0) (Ms : ℕ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    receivedCovariance P σnSq Ms H G =
      (σnSq : ℂ) • effectiveCovariance (snrFactor P σnSq Ms) H G := by
  rw [receivedCovariance_def, effectiveCovariance_def, snrFactor_def, smul_add, smul_smul]
  congr 2
  rw [← Complex.ofReal_mul]
  congr 1
  by_cases hMs : (Ms : ℝ) = 0
  · simp [hMs]
  · field_simp

/-- Probabilistic baseband received signal law for Eq. (1): if `d \sim \mathcal{CN}(0, I_{M_s})`
and `n \sim \mathcal{CN}(0, \sigma_n^2 I_{M_r})` are independent circularly symmetric complex
Gaussian vectors with `0 \le P` and `0 \le \sigma_n^2`, then
`y = \sqrt{P / M_s} H(\theta) G d + n \sim \mathcal{CN}(0, R_y)` where
`R_y = \sigma_n^2 I_{M_r} + (P / M_s) H(\theta) G G^H H(\theta)^H`. -/
theorem hasLaw_receivedSignal {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σnSq)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {d : Ω → Fin Ms → ℂ} {n : Ω → Fin Mr → ℂ}
    (hdn : ProbabilityTheory.IndepFun d n μ)
    (hd : ProbabilityTheory.HasLaw d
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ)
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σnSq : ℂ) • 1)) μ) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ receivedSignal P H1 Hm H2 θ G (d ω) (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (receivedCovariance P σnSq Ms (effectiveChannel H1 Hm H2 θ) G)) μ := by
  set H := effectiveChannel H1 Hm H2 θ
  set A : Matrix (Fin Mr) (Fin Ms) ℂ := (Real.sqrt (P / (Ms : ℝ)) : ℂ) • (H * G)
  have hcov_sig :
      A * (1 : Matrix (Fin Ms) (Fin Ms) ℂ) * Aᴴ =
        ((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ) := by
    rw [Matrix.mul_one]
    simp only [A, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hP (Nat.cast_nonneg Ms)),
      mul_mul_conjTranspose_eq]
  have hAd :
      ProbabilityTheory.HasLaw (fun ω ↦ A *ᵥ d ω)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ))) μ := by
    have haff := hd.affine_properComplexGaussianMeasure Matrix.PosSemidef.one A 0
    simpa only [Matrix.mulVec_zero, add_zero, hcov_sig] using haff
  have hA_meas : Measurable (fun z : Fin Ms → ℂ ↦ A *ᵥ z) := by
    refine Continuous.measurable (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec_apply]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  have hAd_indep : ProbabilityTheory.IndepFun (fun ω ↦ A *ᵥ d ω) n μ :=
    hdn.comp hA_meas measurable_id
  have hC1 : (((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ)).PosSemidef := by
    rw [mul_mul_conjTranspose_eq]
    exact (Matrix.posSemidef_self_mul_conjTranspose (H * G)).smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg hP (Nat.cast_nonneg Ms)))
  have hC2 : ((σnSq : ℂ) • (1 : Matrix (Fin Mr) (Fin Mr) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hσ)
  have hsum := hAd_indep.hasLaw_add_properComplexGaussianMeasure_zero hAd hn hC1 hC2
  have hfun : (fun ω ↦ A *ᵥ d ω) + n =
      fun ω ↦ receivedSignal P H1 Hm H2 θ G (d ω) (n ω) := by
    ext ω i
    simp only [Pi.add_apply, receivedSignal_apply, A, H, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
  have hcov : ((P / (Ms : ℝ) : ℝ) : ℂ) • (H * G * Gᴴ * Hᴴ) + (σnSq : ℂ) • 1 =
      receivedCovariance P σnSq Ms H G := by
    rw [add_comm, ← receivedCovariance_def]
  rwa [hfun, hcov] at hsum

/-! ### Spectral Efficiency Maximization Problem -/

/-- Achievable spectral efficiency (in bps/Hz) for transmit power `P`, noise variance `\sigma_n^2`,
number of data streams `M_s`, channel matrices `H_1, H_m, H_2`, IRS phase vector `\theta`, and
transmit precoder `G`:
`R = \log_2 \det\left(I_{M_r} + \frac{P}{\sigma_n^2 M_s} H(\theta) G G^H H(\theta)^H\right)`. -/
def spectralEfficiency {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) : ℝ :=
  Real.logb 2 (effectiveCovariance (snrFactor P σnSq Ms)
    (effectiveChannel H1 Hm H2 θ) G).det.re

/-- Definitional equation for `spectralEfficiency`. -/
theorem spectralEfficiency_def {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    spectralEfficiency P σnSq H1 Hm H2 θ G =
      Real.logb 2 (effectiveCovariance (snrFactor P σnSq Ms)
        (effectiveChannel H1 Hm H2 θ) G).det.re :=
  rfl

/-- Transmit precoder Frobenius norm constraint `\|G\|_F^2 = M_s`. -/
def IsTransmitPowerFeasible {Mt Ms : ℕ} (G : Matrix (Fin Mt) (Fin Ms) ℂ) : Prop :=
  ‖G‖ ^ 2 = (Ms : ℝ)

/-- Definitional characterization of `IsTransmitPowerFeasible`. -/
theorem isTransmitPowerFeasible_def {Mt Ms : ℕ} (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    IsTransmitPowerFeasible G ↔ ‖G‖ ^ 2 = (Ms : ℝ) :=
  Iff.rfl

/-- Entrywise norm-squared characterization of `IsTransmitPowerFeasible`. -/
theorem isTransmitPowerFeasible_iff_sum_normSq {Mt Ms : ℕ} (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    IsTransmitPowerFeasible G ↔ ∑ i : Fin Mt, ∑ j : Fin Ms, Complex.normSq (G i j) = (Ms : ℝ) := by
  rw [isTransmitPowerFeasible_def, Matrix.frobenius_norm_sq_eq_sum_normSq]

/-- Global optimality predicate for the spectral efficiency maximization problem:
`(G, \theta)` satisfies `\|G\|_F^2 = M_s` and `|\theta_n| = 1`, and achieves at least as large
spectral efficiency as any other feasible pair `(G', \theta')`. -/
def IsSpectralEfficiencyMax {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) : Prop :=
  IsTransmitPowerFeasible G ∧ IsUnitModulusPhase θ ∧
    ∀ (G' : Matrix (Fin Mt) (Fin Ms) ℂ) (θ' : Fin Mi → ℂ),
      IsTransmitPowerFeasible G' → IsUnitModulusPhase θ' →
      spectralEfficiency P σnSq H1 Hm H2 θ' G' ≤
        spectralEfficiency P σnSq H1 Hm H2 θ G

/-- Definitional characterization of `IsSpectralEfficiencyMax`. -/
theorem isSpectralEfficiencyMax_def {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) :
    IsSpectralEfficiencyMax P σnSq H1 Hm H2 G θ ↔
      IsTransmitPowerFeasible G ∧ IsUnitModulusPhase θ ∧
        ∀ (G' : Matrix (Fin Mt) (Fin Ms) ℂ) (θ' : Fin Mi → ℂ),
          IsTransmitPowerFeasible G' → IsUnitModulusPhase θ' →
          spectralEfficiency P σnSq H1 Hm H2 θ' G' ≤
            spectralEfficiency P σnSq H1 Hm H2 θ G :=
  Iff.rfl

/-- Nonnegativity of achievable spectral efficiency for nonnegative transmit power and noise
variance. -/
theorem spectralEfficiency_nonneg {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 ≤ σnSq)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    0 ≤ spectralEfficiency P σnSq H1 Hm H2 θ G := by
  rw [spectralEfficiency_def]
  exact Real.logb_nonneg one_lt_two
    (one_le_det_effectiveCovariance_re (snrFactor_nonneg hP hσ Ms)
      (effectiveChannel H1 Hm H2 θ) G)

/-- Stream-space determinant formula for achievable spectral efficiency via the
Weinstein--Aronszajn identity. -/
theorem spectralEfficiency_eq_stream {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    spectralEfficiency P σnSq H1 Hm H2 θ G =
      Real.logb 2 (1 + (snrFactor P σnSq Ms : ℂ) •
        (Gᴴ * (effectiveChannel H1 Hm H2 θ)ᴴ *
          effectiveChannel H1 Hm H2 θ * G)).det.re := by
  rw [spectralEfficiency_def, det_effectiveCovariance_eq_stream]

/-- Zero transmit precoder yields zero spectral efficiency. -/
theorem spectralEfficiency_zero_precoder {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ) :
    spectralEfficiency P σnSq H1 Hm H2 θ (0 : Matrix (Fin Mt) (Fin Ms) ℂ) = 0 := by
  simp [spectralEfficiency_def, effectiveCovariance_def]

/-- For positive transmit power, noise variance, and stream count, the achievable spectral
efficiency is zero if and only if the effective precoded channel `H(\theta) G` vanishes. -/
theorem spectralEfficiency_eq_zero_iff {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σnSq) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    spectralEfficiency P σnSq H1 Hm H2 θ G = 0 ↔
      effectiveChannel H1 Hm H2 θ * G = 0 := by
  set H := effectiveChannel H1 Hm H2 θ
  set A := H * G
  set C := snrFactor P σnSq Ms
  have hC_pos : 0 < C := snrFactor_pos hP hσ hMs
  have hC_nonneg : 0 ≤ C := hC_pos.le
  constructor
  · intro hrate
    rw [spectralEfficiency_def] at hrate
    have hd_pos : 0 < (effectiveCovariance C H G).det.re :=
      det_effectiveCovariance_pos hC_nonneg H G
    have hd_one : (effectiveCovariance C H G).det.re = 1 :=
      Real.eq_one_of_pos_of_logb_eq_zero one_lt_two hd_pos hrate
    set B : Matrix (Fin Mr) (Fin Mr) ℂ := (C : ℂ) • (A * Aᴴ)
    have hB_psd : B.PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose A).smul (RCLike.ofReal_nonneg.mpr hC_nonneg)
    have hB_herm : B.IsHermitian := hB_psd.isHermitian
    have hcov_eq : effectiveCovariance C H G = 1 - (-1 : ℂ) • B := by
      rw [effectiveCovariance_def, mul_mul_conjTranspose_eq, neg_smul, one_smul, sub_neg_eq_add]
    have hdet_prod : (effectiveCovariance C H G).det.re =
        ∏ i : Fin Mr, (1 + hB_herm.eigenvalues i) := by
      rw [hcov_eq, hB_herm.det_one_sub_smul (-1)]
      have hterm : (∏ i : Fin Mr, ((1 : ℂ) - (-1 : ℂ) * (hB_herm.eigenvalues i : ℂ))) =
          ((∏ i : Fin Mr, (1 + hB_herm.eigenvalues i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        ring
      exact (congrArg Complex.re hterm).trans (Complex.ofReal_re _)
    have hprod_one : ∏ i : Fin Mr, (1 + hB_herm.eigenvalues i) = 1 := by
      rw [← hdet_prod, hd_one]
    have heig_nonneg : ∀ i : Fin Mr, 0 ≤ hB_herm.eigenvalues i :=
      hB_psd.eigenvalues_nonneg
    have heig_pt : ∀ j : Fin Mr, hB_herm.eigenvalues j = 0 := by
      intro j
      have hge1 : ∀ i ∈ (Finset.univ : Finset (Fin Mr)), 1 ≤ 1 + hB_herm.eigenvalues i :=
        fun i _ => le_add_of_nonneg_right (heig_nonneg i)
      have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase j, (1 + hB_herm.eigenvalues i) :=
        Finset.one_le_prod₀ fun i hi => hge1 i (Finset.mem_of_mem_erase hi)
      have hle1 : 1 + hB_herm.eigenvalues j ≤ 1 := by
        calc
          1 + hB_herm.eigenvalues j
              ≤ (1 + hB_herm.eigenvalues j) *
                  ∏ i ∈ Finset.univ.erase j, (1 + hB_herm.eigenvalues i) :=
                le_mul_of_one_le_right (by linarith [heig_nonneg j]) hrest
          _ = ∏ i ∈ Finset.univ, (1 + hB_herm.eigenvalues i) :=
                Finset.mul_prod_erase Finset.univ
                  (fun i => 1 + hB_herm.eigenvalues i) (Finset.mem_univ j)
          _ = 1 := hprod_one
      linarith [heig_nonneg j]
    have heig_zero : hB_herm.eigenvalues = 0 := funext heig_pt
    have hB_zero : B = 0 := hB_herm.eigenvalues_eq_zero_iff.mp heig_zero
    have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
    have hAAH : A * Aᴴ = 0 := (smul_eq_zero.mp hB_zero).resolve_left hC_ne
    ext i j
    have hdiag : (A * Aᴴ) i i = 0 := by rw [hAAH, Matrix.zero_apply]
    have hsum_c : ∑ k : Fin Ms, ((‖A i k‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using hdiag
    have hsum_r : ∑ k : Fin Ms, ‖A i k‖ ^ 2 = 0 := by
      exact_mod_cast hsum_c
    have hnsq : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖A i k‖).mp hsum_r j
        (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  · intro hA
    have hAAH : H * G * Gᴴ * Hᴴ = 0 := by
      rw [mul_mul_conjTranspose_eq]
      change A * Aᴴ = 0
      rw [hA, Matrix.zero_mul]
    rw [spectralEfficiency_def, effectiveCovariance_def, hAAH, smul_zero, add_zero,
      Matrix.det_one, Complex.one_re, Real.logb_one]

private def eucToMatrix {Mt Ms : ℕ}
    (x : EuclideanSpace ℂ (Fin Mt × Fin Ms)) : Matrix (Fin Mt) (Fin Ms) ℂ :=
  fun i j ↦ x.ofLp (i, j)

private lemma norm_sq_eucToMatrix {Mt Ms : ℕ}
    (x : EuclideanSpace ℂ (Fin Mt × Fin Ms)) :
    ‖eucToMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_norm_sq (x.ofLp (i, j))

private lemma isTransmitPowerFeasible_eucToMatrix {Mt Ms : ℕ}
    (x : EuclideanSpace ℂ (Fin Mt × Fin Ms)) :
    IsTransmitPowerFeasible (eucToMatrix x) ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (Real.sqrt (Ms : ℝ)) := by
  rw [isTransmitPowerFeasible_def, norm_sq_eucToMatrix, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq (norm_nonneg x)]
  · intro h
    rw [h, Real.sq_sqrt (Nat.cast_nonneg Ms)]

private lemma exists_isTransmitPowerFeasible {Mt Ms : ℕ} (hMt : 0 < Mt) (hMs : 0 < Ms) :
    ∃ G : Matrix (Fin Mt) (Fin Ms) ℂ, IsTransmitPowerFeasible G := by
  set i0 : Fin Mt := ⟨0, hMt⟩
  set j0 : Fin Ms := ⟨0, hMs⟩
  set G0 : Matrix (Fin Mt) (Fin Ms) ℂ :=
    ((Real.sqrt (Ms : ℝ) : ℝ) : ℂ) • Matrix.single i0 j0 (1 : ℂ)
  refine ⟨G0, ?_⟩
  rw [isTransmitPowerFeasible_iff_sum_normSq]
  have hdiag : Complex.normSq (G0 i0 j0) = (Ms : ℝ) := by
    have hval : G0 i0 j0 = ((Real.sqrt (Ms : ℝ) : ℝ) : ℂ) := by
      simp [G0]
    rw [hval, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg Ms)]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j0]
    · exact hdiag
    · intro j _ hj
      have hval : G0 i0 j = 0 := by
        simp [G0, hj.symm]
      rw [hval, Complex.normSq_zero]
    · intro hj
      exact absurd (Finset.mem_univ j0) hj
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : G0 i j = 0 := by
      simp [G0, hi.symm]
    rw [hval, Complex.normSq_zero]
  · intro hi
    exact absurd (Finset.mem_univ i0) hi

private lemma continuous_spectralEfficiency_euc {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 ≤ σnSq)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
      spectralEfficiency P σnSq H1 Hm H2 p.2 (eucToMatrix p.1)) := by
  have hentry : ∀ a b : Fin Mr,
      Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
        effectiveCovariance (snrFactor P σnSq Ms)
          (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1) a b) := by
    intro a b
    simp only [effectiveCovariance_def, effectiveChannel_def, irsReflectionMatrix_def,
      eucToMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    have hx : ∀ i j, Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
        p.1.ofLp (i, j)) := fun i j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin Mt × Fin Ms ↦ ℂ) (i, j)).comp continuous_fst
    have hθ : ∀ k, Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
        p.2 k) := fun k ↦ (continuous_apply k).comp continuous_snd
    fun_prop
  have hdet : Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
      (effectiveCovariance (snrFactor P σnSq Ms)
        (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1)).det) := by
    have hsum : (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
        (effectiveCovariance (snrFactor P σnSq Ms)
          (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1)).det) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin Mr), (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin Mr, effectiveCovariance (snrFactor P σnSq Ms)
            (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1) (σ i) i := by
      ext p
      simp [Matrix.det_apply']
    rw [hsum]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ continuous_const.mul ?_
    exact continuous_finsetProd Finset.univ fun i _ ↦ hentry (σ i) i
  have hre : Continuous (fun p : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
      (effectiveCovariance (snrFactor P σnSq Ms)
        (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1)).det.re) :=
    Complex.continuous_re.comp hdet
  rw [continuous_iff_continuousAt]
  intro p
  have hpos : 0 < (effectiveCovariance (snrFactor P σnSq Ms)
      (effectiveChannel H1 Hm H2 p.2) (eucToMatrix p.1)).det.re :=
    det_effectiveCovariance_pos (snrFactor_nonneg hP hσ Ms) _ _
  exact ContinuousAt.comp
    (f := fun q : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) ↦
      (effectiveCovariance (snrFactor P σnSq Ms)
        (effectiveChannel H1 Hm H2 q.2) (eucToMatrix q.1)).det.re)
    (Real.continuousAt_logb hpos.ne') (hre.continuousAt (x := p))

private lemma exists_euc_of_isTransmitPowerFeasible {Mt Ms : ℕ}
    {G : Matrix (Fin Mt) (Fin Ms) ℂ} (hG : IsTransmitPowerFeasible G) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (Real.sqrt (Ms : ℝ)),
      eucToMatrix x = G :=
  ⟨WithLp.toLp 2 (fun k : Fin Mt × Fin Ms ↦ G k.1 k.2),
    (isTransmitPowerFeasible_eucToMatrix _).mp hG, rfl⟩

private lemma exists_isMaxOn_euc {Mt Ms Mi : ℕ} (hMt : 0 < Mt) (hMs : 0 < Ms)
    {f : EuclideanSpace ℂ (Fin Mt × Fin Ms) × (Fin Mi → ℂ) → ℝ}
    (hf : Continuous f) :
    ∃ (x : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (θ : Fin Mi → ℂ),
      x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (Real.sqrt (Ms : ℝ)) ∧
      (∀ n, ‖θ n‖ = 1) ∧
      ∀ (x' : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (θ' : Fin Mi → ℂ),
        x' ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (Real.sqrt (Ms : ℝ)) →
        (∀ n, ‖θ' n‖ = 1) →
        f (x', θ') ≤ f (x, θ) := by
  let S1 : Set (EuclideanSpace ℂ (Fin Mt × Fin Ms)) :=
    Metric.sphere (0 : EuclideanSpace ℂ (Fin Mt × Fin Ms)) (Real.sqrt (Ms : ℝ))
  let S2 : Set (Fin Mi → ℂ) := Set.univ.pi (fun _ : Fin Mi ↦ Metric.sphere (0 : ℂ) 1)
  have hS_compact : IsCompact (S1 ×ˢ S2) :=
    (isCompact_sphere 0 (Real.sqrt (Ms : ℝ))).prod
      (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1)
  obtain ⟨G0, hG0⟩ := exists_isTransmitPowerFeasible hMt hMs
  obtain ⟨x0, hx0, -⟩ := exists_euc_of_isTransmitPowerFeasible hG0
  have hθ0 : (fun _ : Fin Mi ↦ (1 : ℂ)) ∈ S2 := by simp [S2]
  have hS_ne : (S1 ×ˢ S2).Nonempty := ⟨(x0, fun _ ↦ 1), hx0, hθ0⟩
  obtain ⟨⟨x, θ⟩, ⟨hx, hθ⟩, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hf.continuousOn
  refine ⟨x, θ, hx, fun n ↦ by simpa [S2] using hθ n (Set.mem_univ n), ?_⟩
  intro x' θ' hx' hθ'
  have hθ'' : θ' ∈ S2 := fun n _ ↦ by simpa using hθ' n
  exact hmax (Set.mk_mem_prod hx' hθ'')

/-- Global existence of an optimal solution `(G, \theta)` to the spectral efficiency maximization
problem (2) for `0 \le P`, `0 \le \sigma_n^2`, `0 < M_t`, and `0 < M_s`, proved via compactness of
the Frobenius precoder sphere and unit-modulus IRS torus. -/
theorem exists_isSpectralEfficiencyMax {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 ≤ σnSq) (hMt : 0 < Mt) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) :
    ∃ (G : Matrix (Fin Mt) (Fin Ms) ℂ) (θ : Fin Mi → ℂ),
      IsSpectralEfficiencyMax P σnSq H1 Hm H2 G θ := by
  obtain ⟨x, θ, hx, hθ, hmax⟩ :=
    exists_isMaxOn_euc hMt hMs (continuous_spectralEfficiency_euc hP hσ H1 Hm H2)
  refine ⟨eucToMatrix x, θ, (isTransmitPowerFeasible_eucToMatrix x).mpr hx, hθ, ?_⟩
  intro G' θ' hG' hθ'
  obtain ⟨x', hx', rfl⟩ := exists_euc_of_isTransmitPowerFeasible hG'
  exact hmax x' θ' hx' hθ'

/-! ### Physical Channel Models and Imperfect CSI (Section IV) -/

open PaperLib

/-- Uniform linear array (ULA) steering vector of length `N` with carrier wavelength
`\lambda`, antenna spacing `d_{\mathrm{as}}`, and angle `\varphi`:
`a(\varphi)_k = \frac{1}{\sqrt{N}} e^{j \frac{2\pi}{\lambda} d_{\mathrm{as}} k \sin \varphi}`. -/
def ulaSteeringVec (N : ℕ) (wavelength spacing angle : ℝ) : Fin N → ℂ :=
  fun (k : Fin N) =>
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((2 * Real.pi / wavelength) * spacing * ((k : ℕ) : ℝ) *
          Real.sin angle : ℝ) : ℂ))

/-- Definitional equation for `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (N : ℕ) (wavelength spacing angle : ℝ) :
    ulaSteeringVec N wavelength spacing angle = fun (k : Fin N) =>
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (((2 * Real.pi / wavelength) * spacing * ((k : ℕ) : ℝ) *
            Real.sin angle : ℝ) : ℂ)) :=
  rfl

/-- Entrywise evaluation of `ulaSteeringVec`. -/
@[simp, grind =]
theorem ulaSteeringVec_apply (N : ℕ) (wavelength spacing angle : ℝ) (k : Fin N) :
    ulaSteeringVec N wavelength spacing angle k =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (((2 * Real.pi / wavelength) * spacing * ((k : ℕ) : ℝ) *
            Real.sin angle : ℝ) : ℂ)) :=
  rfl

/-- For `0 < N`, the ULA steering vector has unit Euclidean norm squared:
`\sum_{k=0}^{N-1} |a(\varphi)_k|^2 = 1`. -/
theorem norm_sq_ulaSteeringVec_eq_one {N : ℕ} (hN : 0 < N)
    (wavelength spacing angle : ℝ) :
    ∑ k : Fin N, ‖ulaSteeringVec N wavelength spacing angle k‖ ^ 2 = 1 := by
  have hnorm (k : Fin N) : ‖ulaSteeringVec N wavelength spacing angle k‖ ^ 2 = 1 / (N : ℝ) := by
    rw [ulaSteeringVec_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hnorm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Expression of the normalized ULA steering vector `ulaSteeringVec` as the scalar multiple
`(1 / \sqrt{N}) • InformationTheory.steeringVector (-(2 d_{\mathrm{as}} / \lambda \sin \varphi)) N`
of the canonical unnormalized steering vector. -/
theorem ulaSteeringVec_eq_smul_steeringVector (N : ℕ) (wavelength spacing angle : ℝ) :
    ulaSteeringVec N wavelength spacing angle =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
        InformationTheory.steeringVector (-(2 * spacing / wavelength * Real.sin angle)) N := by
  ext k
  simp only [ulaSteeringVec_apply, Pi.smul_apply, smul_eq_mul,
    InformationTheory.steeringVector_apply]
  congr 2
  push_cast
  ring

/-- Half-wavelength spacing specialization `d_{\mathrm{as}} = \lambda / 2` of `ulaSteeringVec`
(for `\lambda \ne 0`) in terms of `InformationTheory.steeringVector (-Real.sin angle) N`. -/
theorem ulaSteeringVec_halfWavelength_eq (N : ℕ) {wavelength : ℝ} (hw : wavelength ≠ 0)
    (angle : ℝ) :
    ulaSteeringVec N wavelength (wavelength / 2) angle =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
        InformationTheory.steeringVector (-Real.sin angle) N := by
  rw [ulaSteeringVec_eq_smul_steeringVector]
  have hfreq : -(2 * (wavelength / 2) / wavelength * Real.sin angle) = -Real.sin angle := by
    field_simp
  rw [hfreq]

/-- Large-scale path loss gain `C(d) = C_0 (d / d_0)^{-\beta}` at distance `d` with reference
path loss `C_0` at reference distance `d_0` and path-loss exponent `\beta`. -/
def pathLossGain (C0 d d0 beta : ℝ) : ℝ :=
  InformationTheory.largeScalePathLoss C0 (d / d0) beta

/-- Definitional equation for `pathLossGain`. -/
theorem pathLossGain_def (C0 d d0 beta : ℝ) :
    pathLossGain C0 d d0 beta = C0 * (d / d0) ^ (-beta) :=
  InformationTheory.largeScalePathLoss_def C0 (d / d0) beta

/-- Exact identification of `pathLossGain` with canonical
`InformationTheory.largeScalePathLoss`. -/
theorem pathLossGain_eq_largeScalePathLoss (C0 d d0 beta : ℝ) :
    pathLossGain C0 d d0 beta = InformationTheory.largeScalePathLoss C0 (d / d0) beta :=
  rfl

/-- Nonnegativity of `pathLossGain` when `0 \le C_0`, `0 \le d`, and `0 \le d_0`. -/
theorem pathLossGain_nonneg {C0 d d0 : ℝ} (hC0 : 0 ≤ C0) (hd : 0 ≤ d) (hd0 : 0 ≤ d0)
    (beta : ℝ) :
    0 ≤ pathLossGain C0 d d0 beta := by
  rw [pathLossGain_def]
  exact mul_nonneg hC0 (Real.rpow_nonneg (div_nonneg hd hd0) (-beta))

/-- Positivity of `pathLossGain` when `0 < C_0`, `0 < d`, and `0 < d_0`. -/
theorem pathLossGain_pos {C0 d d0 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hd0 : 0 < d0)
    (beta : ℝ) :
    0 < pathLossGain C0 d d0 beta := by
  rw [pathLossGain_def]
  exact mul_pos hC0 (Real.rpow_pos_of_pos (div_pos hd hd0) (-beta))

/-- Rician fading MIMO channel matrix
`H = \sqrt{C(d)} \left( \sqrt{\frac{\gamma}{1 + \gamma}} a_r a_t^H +
\sqrt{\frac{1}{1 + \gamma}} H_{\mathrm{NLoS}} \right)`. -/
def ricianChannel {Mr Mt : ℕ} (pathLoss ricianFactor : ℝ) (ar : Fin Mr → ℂ)
    (atVec : Fin Mt → ℂ) (HNLoS : Matrix (Fin Mr) (Fin Mt) ℂ) :
    Matrix (Fin Mr) (Fin Mt) ℂ :=
  (Real.sqrt pathLoss : ℂ) •
    InformationTheory.ricianChannel ricianFactor (Matrix.vecMulVec ar (star atVec)) HNLoS

/-- Definitional equation for `ricianChannel`. -/
theorem ricianChannel_def {Mr Mt : ℕ} (pathLoss ricianFactor : ℝ) (ar : Fin Mr → ℂ)
    (atVec : Fin Mt → ℂ) (HNLoS : Matrix (Fin Mr) (Fin Mt) ℂ) :
    ricianChannel pathLoss ricianFactor ar atVec HNLoS =
      (Real.sqrt pathLoss : ℂ) •
        ((Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) •
            Matrix.vecMulVec ar (star atVec) +
          (Real.sqrt (1 / (1 + ricianFactor)) : ℂ) • HNLoS) := by
  rw [ricianChannel, InformationTheory.ricianChannel_def]

/-- Exact identification of `ricianChannel` with canonical
`InformationTheory.ricianChannel`. -/
theorem ricianChannel_eq_ricianChannel {Mr Mt : ℕ} (pathLoss ricianFactor : ℝ)
    (ar : Fin Mr → ℂ) (atVec : Fin Mt → ℂ) (HNLoS : Matrix (Fin Mr) (Fin Mt) ℂ) :
    ricianChannel pathLoss ricianFactor ar atVec HNLoS =
      (Real.sqrt pathLoss : ℂ) •
        InformationTheory.ricianChannel ricianFactor (Matrix.vecMulVec ar (star atVec)) HNLoS :=
  rfl

/-- Entrywise evaluation of `ricianChannel`. -/
@[simp, grind =]
theorem ricianChannel_apply {Mr Mt : ℕ} (pathLoss ricianFactor : ℝ) (ar : Fin Mr → ℂ)
    (atVec : Fin Mt → ℂ) (HNLoS : Matrix (Fin Mr) (Fin Mt) ℂ)
    (i : Fin Mr) (j : Fin Mt) :
    ricianChannel pathLoss ricianFactor ar atVec HNLoS i j =
      (Real.sqrt pathLoss : ℂ) *
        ((Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) * (ar i * star (atVec j)) +
          (Real.sqrt (1 / (1 + ricianFactor)) : ℂ) * HNLoS i j) := by
  simp [ricianChannel_def, Matrix.vecMulVec_apply]

/-- For unit-norm receive and transmit array response vectors `a_r` and `a_t`, the rank-one
LoS outer product `a_r a_t^H` has unit squared Frobenius norm: `\|a_r a_t^H\|_F^2 = 1`. -/
theorem frobenius_norm_sq_losComponent_eq_one {Mr Mt : ℕ}
    {ar : Fin Mr → ℂ} {atVec : Fin Mt → ℂ}
    (har : ∑ i : Fin Mr, ‖ar i‖ ^ 2 = 1) (hat : ∑ j : Fin Mt, ‖atVec j‖ ^ 2 = 1) :
    ‖Matrix.vecMulVec ar (star atVec)‖ ^ 2 = 1 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hentry (i : Fin Mr) (j : Fin Mt) :
      Complex.normSq (Matrix.vecMulVec ar (star atVec) i j) = ‖ar i‖ ^ 2 * ‖atVec j‖ ^ 2 := by
    simp [Matrix.vecMulVec_apply, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [hentry, ← Finset.sum_mul_sum, har, hat, mul_one]

private lemma ricianNlosCov_eq {Mr : ℕ} {pathLoss ricianFactor : ℝ}
    (hpl : 0 ≤ pathLoss) (hrf : 0 ≤ ricianFactor) :
    (((Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor)) : ℝ) : ℂ) •
        (1 : Matrix (Fin Mr) (Fin Mr) ℂ)) *
      (1 : Matrix (Fin Mr) (Fin Mr) ℂ) *
      ((((Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor)) : ℝ) : ℂ) •
        (1 : Matrix (Fin Mr) (Fin Mr) ℂ)))ᴴ =
      ((pathLoss * (1 / (1 + ricianFactor)) : ℂ) • 1) := by
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, RCLike.star_def, Complex.conj_ofReal]
  congr 1
  rw [← Complex.ofReal_mul]
  have hsq :
      (Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor))) *
        (Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor))) =
        pathLoss * (1 / (1 + ricianFactor)) := by
    calc
      (Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor))) *
          (Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor)))
          = (Real.sqrt pathLoss * Real.sqrt pathLoss) *
              (Real.sqrt (1 / (1 + ricianFactor)) *
                Real.sqrt (1 / (1 + ricianFactor))) := by
            ring
      _ = pathLoss * (1 / (1 + ricianFactor)) := by
            rw [Real.mul_self_sqrt hpl, Real.mul_self_sqrt (by positivity)]
  rw [hsq]
  push_cast
  rfl

/-- Entrywise proper complex Gaussian law for the Rician fading channel (17): when
`H_{\mathrm{NLoS}}` has i.i.d. standard proper complex Gaussian columns
(`ProbabilityTheory.complexGaussianMatrixMeasure 0 1`), each `(i, j)` entry of `ricianChannel` has
proper complex Gaussian law with mean `\sqrt{C(d) \frac{\gamma}{1+\gamma}} a_{r,i} a_{t,j}^*` and
variance `C(d) \frac{1}{1+\gamma}`. -/
theorem hasLaw_ricianChannel_entry_nlos {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Mr Mt : ℕ} {pathLoss ricianFactor : ℝ}
    (hpl : 0 ≤ pathLoss) (hrf : 0 ≤ ricianFactor)
    (ar : Fin Mr → ℂ) (atVec : Fin Mt → ℂ)
    {HNLoS : Ω → Matrix (Fin Mr) (Fin Mt) ℂ}
    (hHNLoS : ProbabilityTheory.HasLaw HNLoS
      (ProbabilityTheory.complexGaussianMatrixMeasure
        (0 : Matrix (Fin Mr) (Fin Mt) ℂ) (1 : Matrix (Fin Mr) (Fin Mr) ℂ)) μ)
    (i : Fin Mr) (j : Fin Mt) :
    ProbabilityTheory.HasLaw
      (fun ω (_ : Fin 1) ↦ ricianChannel pathLoss ricianFactor ar atVec (HNLoS ω) i j)
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Fin 1 ↦
          (Real.sqrt pathLoss * Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) *
            (ar i * star (atVec j)))
        ((pathLoss * (1 / (1 + ricianFactor)) : ℂ) • 1))
      μ := by
  let colj : Matrix (Fin Mr) (Fin Mt) ℂ → (Fin Mr → ℂ) := fun G r ↦ G r j
  have hcolj_meas : Measurable colj :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  have hcol_law :
      ProbabilityTheory.HasLaw (fun ω (r : Fin Mr) ↦ HNLoS ω r j)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Mr → ℂ) 1) μ := by
    have hmap := (ProbabilityTheory.hasLaw_map hcolj_meas.aemeasurable).comp hHNLoS
    have hcomp_col : colj ∘ ProbabilityTheory.colsToMatrix = Function.eval j := by
      ext cols r
      rfl
    have heval := MeasureTheory.measurePreserving_eval
      (fun _ : Fin Mt ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Mr → ℂ) 1) j
    have hpush :
        (ProbabilityTheory.complexGaussianMatrixMeasure
          (0 : Matrix (Fin Mr) (Fin Mt) ℂ) (1 : Matrix (Fin Mr) (Fin Mr) ℂ)).map colj =
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Mr → ℂ) 1 := by
      rw [ProbabilityTheory.complexGaussianMatrixMeasure_def]
      change ((MeasureTheory.Measure.pi fun _ : Fin Mt ↦
          TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Mr → ℂ) 1).map
            ProbabilityTheory.colsToMatrix).map colj = _
      rw [MeasureTheory.Measure.map_map hcolj_meas ProbabilityTheory.measurable_colsToMatrix,
        hcomp_col, heval.map_eq]
    rwa [hpush] at hmap
  have h_entry :
      ProbabilityTheory.HasLaw (fun ω (_ : Fin 1) ↦ HNLoS ω i j)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) μ := by
    have hproj1_meas : Measurable (fun z : Fin Mr → ℂ ↦ z ∘ (fun _ : Fin 1 ↦ i)) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply i
    have hmap1 := (ProbabilityTheory.hasLaw_map hproj1_meas.aemeasurable).comp hcol_law
    have hsub :
        (1 : Matrix (Fin Mr) (Fin Mr) ℂ).submatrix
            (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) =
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp
    rw [TauCeti.Probability.map_comp_properComplexGaussianMeasure
      (0 : Fin Mr → ℂ) Matrix.PosSemidef.one (fun _ : Fin 1 ↦ i), hsub] at hmap1
    exact hmap1
  set s : ℂ := ((Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor)) : ℝ) : ℂ)
  set L : Matrix (Fin 1) (Fin 1) ℂ := s • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  set m : Fin 1 → ℂ := fun _ ↦
    (Real.sqrt pathLoss * Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) *
      (ar i * star (atVec j))
  have haff := h_entry.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L m
  have hfun :
      (fun ω ↦ L *ᵥ (fun (_ : Fin 1) ↦ HNLoS ω i j) + m) =
        fun ω (_ : Fin 1) ↦ ricianChannel pathLoss ricianFactor ar atVec (HNLoS ω) i j := by
    ext ω k
    simp only [Pi.add_apply, L, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      ricianChannel_apply, s, m]
    push_cast
    ring
  have hmean : L *ᵥ (0 : Fin 1 → ℂ) + m = m := by
    simp [Matrix.mulVec_zero, zero_add]
  have hcov :
      L * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Lᴴ =
        ((pathLoss * (1 / (1 + ricianFactor)) : ℂ) • 1) :=
    ricianNlosCov_eq hpl hrf
  rwa [hfun, hmean, hcov] at haff

/-- Full joint proper complex Gaussian law for the Rician fading channel (17): when
`H_{\mathrm{NLoS}}` has i.i.d. standard proper complex Gaussian columns
(`ProbabilityTheory.complexGaussianMatrixMeasure 0 1`), `ricianChannel` has matrix proper complex
Gaussian law `ProbabilityTheory.complexGaussianMatrixMeasure` with LoS mean
`\sqrt{C(d) \frac{\gamma}{1+\gamma}} a_r a_t^H` and column covariance
`\left(C(d) \frac{1}{1+\gamma}\right) I_{M_r}`. -/
theorem hasLaw_ricianChannel {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Mr Mt : ℕ} {pathLoss ricianFactor : ℝ}
    (hpl : 0 ≤ pathLoss) (hrf : 0 ≤ ricianFactor)
    (ar : Fin Mr → ℂ) (atVec : Fin Mt → ℂ)
    {HNLoS : Ω → Matrix (Fin Mr) (Fin Mt) ℂ}
    (hHNLoS : ProbabilityTheory.HasLaw HNLoS
      (ProbabilityTheory.complexGaussianMatrixMeasure
        (0 : Matrix (Fin Mr) (Fin Mt) ℂ) (1 : Matrix (Fin Mr) (Fin Mr) ℂ)) μ) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ ricianChannel pathLoss ricianFactor ar atVec (HNLoS ω))
      (ProbabilityTheory.complexGaussianMatrixMeasure
        ((Real.sqrt pathLoss * Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) •
          Matrix.vecMulVec ar (star atVec))
        ((pathLoss * (1 / (1 + ricianFactor)) : ℂ) • 1))
      μ := by
  set M_out : Matrix (Fin Mr) (Fin Mt) ℂ :=
    (Real.sqrt pathLoss * Real.sqrt (ricianFactor / (1 + ricianFactor)) : ℂ) •
      Matrix.vecMulVec ar (star atVec)
  set Sigma_out : Matrix (Fin Mr) (Fin Mr) ℂ :=
    (pathLoss * (1 / (1 + ricianFactor)) : ℂ) • 1
  set s : ℂ := ((Real.sqrt pathLoss * Real.sqrt (1 / (1 + ricianFactor)) : ℝ) : ℂ)
  set L : Matrix (Fin Mr) (Fin Mr) ℂ := s • (1 : Matrix (Fin Mr) (Fin Mr) ℂ)
  let mCol : Fin Mt → Fin Mr → ℂ := fun k i ↦ M_out i k
  let f : Fin Mt → (Fin Mr → ℂ) → (Fin Mr → ℂ) := fun k z ↦ L *ᵥ z + mCol k
  let ν : Fin Mt → MeasureTheory.Measure (Fin Mr → ℂ) := fun _ ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Mr → ℂ) 1
  have hT_meas : Measurable (ricianChannel pathLoss ricianFactor ar atVec) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [ricianChannel_apply]
    fun_prop
  have hmap := (ProbabilityTheory.hasLaw_map hT_meas.aemeasurable).comp hHNLoS
  have hcol (k : Fin Mt) :
      (ν k).map (f k) =
        TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M_out i k) Sigma_out := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin Mr → ℂ) Matrix.PosSemidef.one L (mCol k)
    have hmean : L *ᵥ (0 : Fin Mr → ℂ) + mCol k = fun i ↦ M_out i k := by
      simp [Matrix.mulVec_zero, zero_add, mCol]
    have hcov : L * (1 : Matrix (Fin Mr) (Fin Mr) ℂ) * Lᴴ = Sigma_out :=
      ricianNlosCov_eq hpl hrf
    simpa only [f, ν, hmean, hcov] using haff
  have hmap_sf : ∀ k : Fin Mt, MeasureTheory.SigmaFinite ((ν k).map (f k)) := fun k ↦ by
    rw [hcol k]
    infer_instance
  have hf_meas : ∀ k : Fin Mt, Measurable (f k) := fun k ↦ by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [f, Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hcols_meas : Measurable (fun cols : Fin Mt → Fin Mr → ℂ ↦ fun k ↦ f k (cols k)) :=
    Measurable.of_eval fun k ↦ (hf_meas k).comp (measurable_pi_apply k)
  have hcomp :
      (ricianChannel pathLoss ricianFactor ar atVec ∘ ProbabilityTheory.colsToMatrix) =
        ProbabilityTheory.colsToMatrix ∘ (fun cols k ↦ f k (cols k)) := by
    ext cols i k
    simp only [Function.comp_apply, ProbabilityTheory.colsToMatrix_apply, ricianChannel_apply,
      f, Pi.add_apply, L, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      s, mCol, M_out, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    push_cast
    ring
  have hpush :
      (ProbabilityTheory.complexGaussianMatrixMeasure
        (0 : Matrix (Fin Mr) (Fin Mt) ℂ) (1 : Matrix (Fin Mr) (Fin Mr) ℂ)).map
          (ricianChannel pathLoss ricianFactor ar atVec) =
        ProbabilityTheory.complexGaussianMatrixMeasure M_out Sigma_out := by
    rw [ProbabilityTheory.complexGaussianMatrixMeasure_def,
      ProbabilityTheory.complexGaussianMatrixMeasure_def]
    simp_rw [← hcol]
    rw [← MeasureTheory.Measure.pi_map_pi fun k ↦ (hf_meas k).aemeasurable,
      MeasureTheory.Measure.map_map hT_meas ProbabilityTheory.measurable_colsToMatrix,
      MeasureTheory.Measure.map_map ProbabilityTheory.measurable_colsToMatrix hcols_meas,
      hcomp]
    rfl
  rwa [hpush] at hmap

/-- Imperfect channel state information model `\bar{H} = H + \Delta H`. -/
def imperfectChannelEstimate {Mr Mt : ℕ} (H deltaH : Matrix (Fin Mr) (Fin Mt) ℂ) :
    Matrix (Fin Mr) (Fin Mt) ℂ :=
  H + deltaH

/-- Definitional equation for `imperfectChannelEstimate`. -/
theorem imperfectChannelEstimate_def {Mr Mt : ℕ} (H deltaH : Matrix (Fin Mr) (Fin Mt) ℂ) :
    imperfectChannelEstimate H deltaH = H + deltaH :=
  rfl

/-- Entrywise evaluation of `imperfectChannelEstimate`. -/
@[simp, grind =]
theorem imperfectChannelEstimate_apply {Mr Mt : ℕ} (H deltaH : Matrix (Fin Mr) (Fin Mt) ℂ)
    (i : Fin Mr) (j : Fin Mt) :
    imperfectChannelEstimate H deltaH i j = H i j + deltaH i j :=
  rfl

/-- Channel estimation error variance `\gamma_H^2 = \delta \|H\|_F^2 / \sqrt{M_t M_r}`. -/
def channelErrorVariance (delta : ℝ) (Mt Mr : ℕ) (H : Matrix (Fin Mr) (Fin Mt) ℂ) : ℝ :=
  delta * ‖H‖ ^ 2 / Real.sqrt ((Mt * Mr : ℕ) : ℝ)

/-- Definitional equation for `channelErrorVariance`. -/
theorem channelErrorVariance_def (delta : ℝ) (Mt Mr : ℕ) (H : Matrix (Fin Mr) (Fin Mt) ℂ) :
    channelErrorVariance delta Mt Mr H = delta * ‖H‖ ^ 2 / Real.sqrt ((Mt * Mr : ℕ) : ℝ) :=
  rfl

/-- Nonnegativity of `channelErrorVariance` when `0 \le \delta`. -/
theorem channelErrorVariance_nonneg {delta : ℝ} (hdelta : 0 ≤ delta)
    (Mt Mr : ℕ) (H : Matrix (Fin Mr) (Fin Mt) ℂ) :
    0 ≤ channelErrorVariance delta Mt Mr H :=
  div_nonneg (mul_nonneg hdelta (sq_nonneg ‖H‖)) (Real.sqrt_nonneg _)

/-- Distributional law for the imperfect CSI model (19): if the flattened estimation error
`\Delta H` has centered proper complex Gaussian law `\mathcal{CN}(0, \gamma_H^2 I_{M_r M_t})`
with `\gamma_H^2 = \delta \|H\|_F^2 / \sqrt{M_t M_r}` and `0 \le \delta`, then the flattened
channel estimate `\bar{H} = H + \Delta H` has proper complex Gaussian law
`\mathcal{CN}(\mathrm{vec}(H), \gamma_H^2 I_{M_r M_t})`. -/
theorem hasLaw_imperfectChannelEstimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Mr Mt : ℕ} {delta : ℝ} (hdelta : 0 ≤ delta)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) {deltaH : Ω → Matrix (Fin Mr) (Fin Mt) ℂ}
    (hdeltaH : ProbabilityTheory.HasLaw
      (fun ω (ij : Fin Mr × Fin Mt) ↦ deltaH ω ij.1 ij.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((channelErrorVariance delta Mt Mr H : ℂ) • 1)) μ) :
    ProbabilityTheory.HasLaw
      (fun ω (ij : Fin Mr × Fin Mt) ↦ imperfectChannelEstimate H (deltaH ω) ij.1 ij.2)
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun ij : Fin Mr × Fin Mt ↦ H ij.1 ij.2)
        ((channelErrorVariance delta Mt Mr H : ℂ) • 1)) μ := by
  have hC : ((channelErrorVariance delta Mt Mr H : ℂ) •
      (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul
      (RCLike.ofReal_nonneg.mpr (channelErrorVariance_nonneg hdelta Mt Mr H))
  have haff := hdeltaH.affine_properComplexGaussianMeasure hC
    (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ) (fun ij ↦ H ij.1 ij.2)
  have hfun :
      (fun ω ↦ (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ) *ᵥ
          (fun ij ↦ deltaH ω ij.1 ij.2) + fun ij ↦ H ij.1 ij.2) =
        fun ω (ij : Fin Mr × Fin Mt) ↦ imperfectChannelEstimate H (deltaH ω) ij.1 ij.2 := by
    ext ω ij
    simp [imperfectChannelEstimate_apply, add_comm]
  have hmean :
      (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ) *ᵥ (0 : Fin Mr × Fin Mt → ℂ) +
          (fun ij : Fin Mr × Fin Mt ↦ H ij.1 ij.2) =
        fun ij : Fin Mr × Fin Mt ↦ H ij.1 ij.2 := by
    simp
  have hcov :
      (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ) *
          ((channelErrorVariance delta Mt Mr H : ℂ) •
            (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ)) *
          (1 : Matrix (Fin Mr × Fin Mt) (Fin Mr × Fin Mt) ℂ)ᴴ =
        (channelErrorVariance delta Mt Mr H : ℂ) • 1 := by
    simp
  rwa [hfun, hmean, hcov] at haff

/-! ### Non-Vacuity Witness (`M_t = 4, M_r = 2, M_i = 4, M_s = 2`) -/

/-- Sample IRS-to-user channel matrix `H_1 \in \mathbb{C}^{2 \times 4}` for non-vacuity. -/
def sampleH1 : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, 0, 1, 0; 0, 1, 0, 1]

/-- Sample BS-to-IRS channel matrix `H_m \in \mathbb{C}^{4 \times 4}` for non-vacuity. -/
def sampleHm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 0, 0; 0, 0, 1, 1; 1, -1, 0, 0; 0, 0, 1, -1]

/-- Sample direct BS-to-user channel matrix `H_2 \in \mathbb{C}^{2 \times 4}` for non-vacuity. -/
def sampleH2 : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, 0, 0, 1; 0, 1, 1, 0]

/-- Sample unit-modulus IRS reflection phase vector `\theta \in \mathbb{C}^4`. -/
def sampleTheta : Fin 4 → ℂ :=
  ![1, Complex.I, -1, -Complex.I]

/-- Sample transmit precoder `G \in \mathbb{C}^{4 \times 2}` satisfying `\|G\|_F^2 = 2`. -/
def sampleG : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1 / 2, 1 / 2; 1 / 2, -(1 / 2); Complex.I / 2, Complex.I / 2;
    Complex.I / 2, -(Complex.I / 2)]

/-- The sample IRS reflection vector `sampleTheta` satisfies `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_sampleTheta : IsUnitModulusPhase sampleTheta := by
  intro n
  fin_cases n <;> simp [sampleTheta]

/-- The sample transmit precoder `sampleG` satisfies `IsTransmitPowerFeasible` (`\|G\|_F^2 = 2`). -/
theorem isTransmitPowerFeasible_sampleG : IsTransmitPowerFeasible sampleG := by
  rw [isTransmitPowerFeasible_iff_sum_normSq]
  simp [sampleG, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num

/-- The normalized effective covariance matrix for the sample IRS-MIMO configuration with
`P = 10` and `\sigma_n^2 = 1` is positive definite. -/
theorem posDef_effectiveCovariance_sample :
    (effectiveCovariance (snrFactor 10 1 2)
      (effectiveChannel sampleH1 sampleHm sampleH2 sampleTheta) sampleG).PosDef :=
  posDef_effectiveCovariance (snrFactor_nonneg (by norm_num) (by norm_num) 2) _ _

private lemma effectiveChannel_sample :
    effectiveChannel sampleH1 sampleHm sampleH2 sampleTheta =
      !![1, 2, 0, 1; 0, 1, 1, 2 * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [effectiveChannel_def, irsReflectionMatrix_def, sampleH1, sampleHm, sampleH2,
        sampleTheta, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
      apply Complex.ext <;>
        · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
          norm_num

/-- Exact determinant of the sample normalized effective covariance matrix (`\det = 46`). -/
theorem det_effectiveCovariance_sample :
    (effectiveCovariance (snrFactor 10 1 2)
      (effectiveChannel sampleH1 sampleHm sampleH2 sampleTheta) sampleG).det.re = 46 := by
  have hcov :
      effectiveCovariance (snrFactor 10 1 2)
          (effectiveChannel sampleH1 sampleHm sampleH2 sampleTheta) sampleG =
        !![16, -5 - 5 * Complex.I; -5 + 5 * Complex.I, 6] := by
    rw [effectiveChannel_sample]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [effectiveCovariance_def, snrFactor_def, sampleG, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_four, Fin.sum_univ_two, smul_eq_mul]
        apply Complex.ext <;> simp <;> norm_num
  rw [hcov, Matrix.det_fin_two]
  simp
  norm_num

/-- The sample IRS-MIMO configuration (`M_t = 4, M_r = 2, M_i = 4, M_s = 2`, `P = 10`,
`\sigma_n^2 = 1`) achieves strictly positive spectral efficiency (`\log_2 46 > 0`). -/
theorem spectralEfficiency_sample_pos :
    0 < spectralEfficiency 10 1 sampleH1 sampleHm sampleH2 sampleTheta sampleG := by
  rw [spectralEfficiency_def, det_effectiveCovariance_sample]
  exact Real.logb_pos one_lt_two (by norm_num)

/-- For the sample IRS-MIMO channel `(sampleH1, sampleHm, sampleH2)` with `P = 10`,
`\sigma_n^2 = 1`, and `M_s = 2`, there exist an optimal precoder `G` and IRS phase vector
`\theta` satisfying `IsSpectralEfficiencyMax` with strictly positive spectral efficiency. -/
theorem exists_isSpectralEfficiencyMax_sample :
    ∃ (G : Matrix (Fin 4) (Fin 2) ℂ) (θ : Fin 4 → ℂ),
      IsSpectralEfficiencyMax 10 1 sampleH1 sampleHm sampleH2 G θ ∧
        0 < spectralEfficiency 10 1 sampleH1 sampleHm sampleH2 θ G := by
  obtain ⟨G, θ, hmax⟩ :=
    exists_isSpectralEfficiencyMax (Mr := 2) (Mi := 4) (Mt := 4) (Ms := 2)
      (P := 10) (σnSq := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      sampleH1 sampleHm sampleH2
  exact ⟨G, θ, hmax, lt_of_lt_of_le spectralEfficiency_sample_pos
    (hmax.2.2 sampleG sampleTheta isTransmitPowerFeasible_sampleG isUnitModulusPhase_sampleTheta)⟩

end Papers.arxiv_2510_26279
