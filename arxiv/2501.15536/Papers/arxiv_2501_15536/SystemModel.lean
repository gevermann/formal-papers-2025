module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# System Model and Channel Parameterization for IS-Assisted Radar Stealth

This module formalizes the wireless system model, signal and radar echo equations,
communication signal-to-noise ratio (SNR) constraint, inner-product sensing utility, array
steering vectors, and line-of-sight (LoS) channel parameterization for intelligent surface (IS)
assisted radar stealth against an unauthorized dual-functional base station (DFBS), proved in
standard Lean axioms.

## Main declarations

- `IsUnitModulus`, `phaseShiftMatrix`, `phaseShiftMatrix_conjTranspose_mul_self`: unit-modulus
  reflection coefficients and the diagonal IS phase-shift matrix.
- `effectiveDirectChannel`, `userReceivedSignal`, `effectiveEchoChannel`, `echoSignal`,
  `assumedEchoSignal`: downlink user received signal and actual versus IS-unaware radar echo
  models.
- `commSNR`, `commSNR_ge_iff`, `innerProductUtility`, `IsFeasiblePhaseShift`: communication SNR
  constraint, inner-product utility metric, and phase-shift feasibility.
- `ulaSteering`, `upaSteering`: uniform linear array (ULA) and uniform planar array (UPA)
  steering vectors and unit-norm identities.
- `LoSChannelParams`, `IsRegularLoSParams`, `LoSChannelParams.h₁`, `LoSChannelParams.h₂`,
  `LoSChannelParams.h₃`, `LoSChannelParams.genH₄`, `LoSChannelParams.genH₅`,
  `LoSChannelParams.h₄`, `LoSChannelParams.H₅`, `LoSChannelParams.genH₄_eq_h₄`,
  `LoSChannelParams.genH₅_eq_H₅`, `ulaUpaLoSChannelParams`: LoS channel parameterization,
  co-located transmit/receive array reduction, reflective-channel factorization, and ULA/UPA
  instantiation.

## Source correspondence

Corresponds to the system model, problem formulation, utility-based reformulation, and
simulation channel setup in `IS_edited.tex`:
- System model and LoS channel decomposition: `phaseShiftMatrix`, `effectiveDirectChannel`,
  `userReceivedSignal`, `effectiveEchoChannel`, `echoSignal`, `LoSChannelParams`, and
  `IsRegularLoSParams`.
- Problem formulation and inner-product utility approximation: `assumedEchoSignal`, `commSNR`,
  `innerProductUtility`, and `IsFeasiblePhaseShift`.
- Simulation array steering vectors: `ulaSteering`, `upaSteering`, and `ulaUpaLoSChannelParams`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_15536

section UnitModulusAndPhaseShift

/-- Predicate asserting that a complex reflection coefficient has unit modulus `‖z‖ = 1`. -/
def IsUnitModulus (z : ℂ) : Prop :=
  ‖z‖ = 1

@[simp, grind =]
theorem isUnitModulus_iff (z : ℂ) : IsUnitModulus z ↔ ‖z‖ = 1 :=
  Iff.rfl

/-- Extract `‖z‖ = 1` from `IsUnitModulus z`. -/
theorem norm_eq_one_of_isUnitModulus {z : ℂ} (hz : IsUnitModulus z) : ‖z‖ = 1 :=
  hz

/-- The complex unit `1` has unit modulus. -/
theorem isUnitModulus_one : IsUnitModulus 1 := by
  simp [isUnitModulus_iff]

/-- The product of two unit-modulus complex numbers has unit modulus. -/
theorem isUnitModulus_mul {w z : ℂ} (hw : IsUnitModulus w) (hz : IsUnitModulus z) :
    IsUnitModulus (w * z) := by
  rw [isUnitModulus_iff, norm_mul, norm_eq_one_of_isUnitModulus hw,
    norm_eq_one_of_isUnitModulus hz, mul_one]

/-- The complex conjugate of a unit-modulus complex number has unit modulus. -/
theorem isUnitModulus_star {z : ℂ} (hz : IsUnitModulus z) : IsUnitModulus (star z) := by
  simpa [isUnitModulus_iff] using hz

/-- Multiplying a unit-modulus complex number by its conjugate yields `1`. -/
theorem mul_star_of_isUnitModulus {z : ℂ} (hz : IsUnitModulus z) : z * star z = 1 := by
  change z * starRingEnd ℂ z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_one_of_isUnitModulus hz]
  norm_num

/-- Multiplying the conjugate of a unit-modulus complex number by itself yields `1`. -/
theorem star_mul_of_isUnitModulus {z : ℂ} (hz : IsUnitModulus z) : star z * z = 1 := by
  rw [mul_comm, mul_star_of_isUnitModulus hz]

/-- Every complex exponential `exp (-I * r)` with real phase `r` has unit modulus. -/
theorem isUnitModulus_exp_neg_I_mul (r : ℝ) :
    IsUnitModulus (Complex.exp (-Complex.I * (r : ℂ))) := by
  rw [isUnitModulus_iff, Complex.norm_exp]
  simp

/-- Diagonal `N × N` phase-shift matrix `diag(θ₁, ..., θₙ)` of an `N`-element IS. -/
def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal θ

/-- Definitional unfolding of `phaseShiftMatrix`. -/
theorem phaseShiftMatrix_def {N : ℕ} (θ : Fin N → ℂ) :
    phaseShiftMatrix θ = Matrix.diagonal θ :=
  rfl

/-- Entrywise formula for the diagonal IS phase-shift matrix. -/
@[simp]
theorem phaseShiftMatrix_apply {N : ℕ} (θ : Fin N → ℂ) (i j : Fin N) :
    phaseShiftMatrix θ i j = if i = j then θ i else 0 :=
  Matrix.diagonal_apply θ i j

/-- When every IS element has unit modulus, `phaseShiftMatrix θ` is unitary: `Θᴴ * Θ = 1`. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℂ)
    (hθ : ∀ n, IsUnitModulus (θ n)) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  ext i j
  simp only [phaseShiftMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simpa using star_mul_of_isUnitModulus (hθ i)
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · simp [hki]

/-- When every IS element has unit modulus, `Θ * Θᴴ = 1`. -/
theorem phaseShiftMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℂ)
    (hθ : ∀ n, IsUnitModulus (θ n)) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  ext i j
  simp only [phaseShiftMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simpa using mul_star_of_isUnitModulus (hθ i)
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hij]
    · simp [hik]

end UnitModulusAndPhaseShift

section SignalAndEchoModel

/-- Effective downlink scalar channel `h₁ + h₃ᵀ Θ h₂` from the DFBS transmit antenna to the
user terminal across direct path `h₁`, TA-to-IS channel `h₂`, IS-to-user channel `h₃`, and IS
phase shifts `θ`. -/
def effectiveDirectChannel {N : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ) : ℂ :=
  h₁ + dotProduct h₃ (phaseShiftMatrix θ *ᵥ h₂)

/-- Definitional unfolding of `effectiveDirectChannel`. -/
theorem effectiveDirectChannel_def {N : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ) :
    effectiveDirectChannel h₁ h₂ h₃ θ = h₁ + dotProduct h₃ (phaseShiftMatrix θ *ᵥ h₂) :=
  rfl

/-- Sum expansion `h₁ + ∑ n, h₃ n * θ n * h₂ n` of the effective downlink direct channel. -/
theorem effectiveDirectChannel_eq_sum {N : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ) :
    effectiveDirectChannel h₁ h₂ h₃ θ = h₁ + ∑ n : Fin N, h₃ n * θ n * h₂ n := by
  rw [effectiveDirectChannel_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, phaseShiftMatrix_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp [mul_assoc]
  · intro m _ hmn
    simp [Ne.symm hmn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Downlink received signal vector `(h₁ + h₃ᵀ Θ h₂) x + zU` at the user terminal over `L`
channel uses. -/
def userReceivedSignal {N L : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ)
    (x zU : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ effectiveDirectChannel h₁ h₂ h₃ θ * x l + zU l

/-- Definitional unfolding of `userReceivedSignal`. -/
theorem userReceivedSignal_def {N L : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ)
    (x zU : Fin L → ℂ) :
    userReceivedSignal h₁ h₂ h₃ θ x zU =
      fun l ↦ effectiveDirectChannel h₁ h₂ h₃ θ * x l + zU l :=
  rfl

/-- Entrywise formula for the downlink received signal at channel use `l`. -/
@[simp]
theorem userReceivedSignal_apply {N L : ℕ} (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ)
    (x zU : Fin L → ℂ) (l : Fin L) :
    userReceivedSignal h₁ h₂ h₃ θ x zU l =
      effectiveDirectChannel h₁ h₂ h₃ θ * x l + zU l :=
  rfl

/-- Effective radar return channel `h₄ + H₅ Θ h₃` from the user terminal to the `M` DFBS radar
receive antennas, combining direct user-to-RA link `h₄` and reflected IS-to-RA link `H₅`. -/
def effectiveEchoChannel {M N : ℕ} (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ)
    (h₃ : Fin N → ℂ) (θ : Fin N → ℂ) : Fin M → ℂ :=
  h₄ + H₅ *ᵥ (phaseShiftMatrix θ *ᵥ h₃)

/-- Definitional unfolding of `effectiveEchoChannel`. -/
theorem effectiveEchoChannel_def {M N : ℕ} (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ)
    (h₃ : Fin N → ℂ) (θ : Fin N → ℂ) :
    effectiveEchoChannel h₄ H₅ h₃ θ = h₄ + H₅ *ᵥ (phaseShiftMatrix θ *ᵥ h₃) :=
  rfl

/-- Entrywise formula for the effective echo channel at radar receive antenna `m`. -/
@[simp]
theorem effectiveEchoChannel_apply {M N : ℕ} (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ)
    (h₃ : Fin N → ℂ) (θ : Fin N → ℂ) (m : Fin M) :
    effectiveEchoChannel h₄ H₅ h₃ θ m = h₄ m + (H₅ *ᵥ (phaseShiftMatrix θ *ᵥ h₃)) m :=
  rfl

/-- Sum expansion `h₄ m + ∑ n, H₅ m n * θ n * h₃ n` of the effective echo channel at receive
antenna `m`. -/
theorem effectiveEchoChannel_eq_sum {M N : ℕ} (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ)
    (h₃ : Fin N → ℂ) (θ : Fin N → ℂ) (m : Fin M) :
    effectiveEchoChannel h₄ H₅ h₃ θ m = h₄ m + ∑ n : Fin N, H₅ m n * θ n * h₃ n := by
  rw [effectiveEchoChannel_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, phaseShiftMatrix_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp [mul_assoc]
  · intro k _ hkn
    simp [Ne.symm hkn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Actual radar echo matrix `ζ (h₄ + H₅ Θ h₃)(h₁ + h₃ᵀ Θ h₂) xᵀ + ZR` received across `M`
radar antennas and `L` channel uses, with target radar cross-section factor `ζ` and noise
`ZR`. -/
def echoSignal {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.vecMulVec
    (fun m ↦ ζ * effectiveEchoChannel h₄ H₅ h₃ θ m * effectiveDirectChannel h₁ h₂ h₃ θ) x + ZR

/-- Definitional unfolding of `echoSignal`. -/
theorem echoSignal_def {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) :
    echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR =
      Matrix.vecMulVec
        (fun m ↦ ζ * effectiveEchoChannel h₄ H₅ h₃ θ m * effectiveDirectChannel h₁ h₂ h₃ θ) x +
        ZR :=
  rfl

/-- Entrywise formula for the radar echo matrix at antenna `m` and channel use `l`. -/
@[simp]
theorem echoSignal_apply {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) (m : Fin M) (l : Fin L) :
    echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR m l =
      ζ * effectiveEchoChannel h₄ H₅ h₃ θ m * effectiveDirectChannel h₁ h₂ h₃ θ * x l +
        ZR m l :=
  rfl

/-- IS-unaware radar echo model `ζ h₄ h₁ xᵀ + ZR` assumed by the unauthorized DFBS during
maximum-likelihood angle-of-arrival estimation. -/
def assumedEchoSignal {M L : ℕ} (ζ h₁ : ℂ) (h₄ : Fin M → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.vecMulVec (fun m ↦ ζ * h₄ m * h₁) x + ZR

/-- Definitional unfolding of `assumedEchoSignal`. -/
theorem assumedEchoSignal_def {M L : ℕ} (ζ h₁ : ℂ) (h₄ : Fin M → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) :
    assumedEchoSignal ζ h₁ h₄ x ZR = Matrix.vecMulVec (fun m ↦ ζ * h₄ m * h₁) x + ZR :=
  rfl

/-- Entrywise formula for the IS-unaware radar echo matrix at antenna `m` and use `l`. -/
@[simp]
theorem assumedEchoSignal_apply {M L : ℕ} (ζ h₁ : ℂ) (h₄ : Fin M → ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) (m : Fin M) (l : Fin L) :
    assumedEchoSignal ζ h₁ h₄ x ZR m l = ζ * h₄ m * h₁ * x l + ZR m l :=
  rfl

/-- When the IS reflection vector vanishes (`θ = 0`), `echoSignal` reduces to
`assumedEchoSignal`. -/
theorem echoSignal_zero_phaseShift {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ) (x : Fin L → ℂ)
    (ZR : Matrix (Fin M) (Fin L) ℂ) :
    echoSignal ζ h₁ h₂ h₃ h₄ H₅ (0 : Fin N → ℂ) x ZR = assumedEchoSignal ζ h₁ h₄ x ZR := by
  ext m l
  simp only [echoSignal_apply, effectiveEchoChannel_eq_sum, effectiveDirectChannel_eq_sum,
    assumedEchoSignal_apply, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Downlink communication signal-to-noise ratio `(P / σSq) * ‖h₁ + h₃ᵀ Θ h₂‖ ^ 2` for transmit
power `P` and receiver noise variance `σSq`. -/
noncomputable def commSNR {N : ℕ} (P σSq : ℝ) (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (θ : Fin N → ℂ) : ℝ :=
  (P / σSq) * ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2

/-- Definitional unfolding of `commSNR`. -/
theorem commSNR_def {N : ℕ} (P σSq : ℝ) (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ) :
    commSNR P σSq h₁ h₂ h₃ θ = (P / σSq) * ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 :=
  rfl

/-- For positive transmit power `P` and noise variance `σSq`, the SNR constraint
`commSNR P σSq h₁ h₂ h₃ θ ≥ η` is equivalent to
`‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 ≥ η * σSq / P`. -/
theorem commSNR_ge_iff {N : ℕ} {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (θ : Fin N → ℂ) :
    commSNR P σSq h₁ h₂ h₃ θ ≥ η ↔
      ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 ≥ η * σSq / P := by
  rw [commSNR_def]
  constructor <;> intro h
  · rw [ge_iff_le, div_le_iff₀ hP]
    calc
      η * σSq ≤ ((P / σSq) * ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2) * σSq :=
        mul_le_mul_of_nonneg_right h hσ.le
      _ = ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 * P := by
        field_simp
  · rw [ge_iff_le] at h ⊢
    rw [div_le_iff₀ hP] at h
    calc
      η ≤ (‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 * P) / σSq :=
        (le_div_iff₀ hσ).2 h
      _ = (P / σSq) * ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 := by
        ring

/-- Inner-product sensing utility `‖(h₄ + H₅ Θ h₃)ᴴ ξR(ψ₄AoA)‖` measuring alignment between the
effective echo channel and the radar steering vector at the true user angle of arrival `ψ₄AoA`. -/
noncomputable def innerProductUtility {M N : ℕ} (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (h₃ : Fin N → ℂ) (ξR : ℝ → Fin M → ℂ)
    (ψ₄AoA : ℝ) (θ : Fin N → ℂ) : ℝ :=
  ‖∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ₄AoA m‖

/-- Definitional unfolding of `innerProductUtility`. -/
theorem innerProductUtility_def {M N : ℕ} (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ)
    (h₃ : Fin N → ℂ) (ξR : ℝ → Fin M → ℂ) (ψ₄AoA : ℝ) (θ : Fin N → ℂ) :
    innerProductUtility h₄ H₅ h₃ ξR ψ₄AoA θ =
      ‖∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ₄AoA m‖ :=
  rfl

/-- Feasibility of an IS phase-shift vector `θ`: every element satisfies `IsUnitModulus (θ n)`
and the downlink communication SNR meets the minimum threshold `η`. -/
def IsFeasiblePhaseShift {N : ℕ} (P σSq η : ℝ) (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (θ : Fin N → ℂ) : Prop :=
  (∀ n, IsUnitModulus (θ n)) ∧ commSNR P σSq h₁ h₂ h₃ θ ≥ η

/-- Characterization of `IsFeasiblePhaseShift`. -/
@[simp, grind =]
theorem isFeasiblePhaseShift_iff {N : ℕ} (P σSq η : ℝ) (h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (θ : Fin N → ℂ) :
    IsFeasiblePhaseShift P σSq η h₁ h₂ h₃ θ ↔
      (∀ n, IsUnitModulus (θ n)) ∧ commSNR P σSq h₁ h₂ h₃ θ ≥ η :=
  Iff.rfl

end SignalAndEchoModel

section SteeringAndLoSModel

/-- Uniform linear array (ULA) steering vector of length `K` with normalized antenna spacing
`dOverLam = ε / λ` and angle `ϑ`. -/
noncomputable def ulaSteering (K : ℕ) (dOverLam ϑ : ℝ) : Fin K → ℂ :=
  fun k ↦ Complex.exp (-Complex.I * ↑(2 * Real.pi * dOverLam * (k : ℝ) * Real.cos ϑ))

/-- Definitional unfolding of `ulaSteering`. -/
theorem ulaSteering_def (K : ℕ) (dOverLam ϑ : ℝ) :
    ulaSteering K dOverLam ϑ =
      fun k : Fin K ↦
        Complex.exp (-Complex.I * ↑(2 * Real.pi * dOverLam * (k : ℝ) * Real.cos ϑ)) :=
  rfl

/-- Entrywise formula for the `k`-th entry of the ULA steering vector. -/
@[simp]
theorem ulaSteering_apply (K : ℕ) (dOverLam ϑ : ℝ) (k : Fin K) :
    ulaSteering K dOverLam ϑ k =
      Complex.exp (-Complex.I * ↑(2 * Real.pi * dOverLam * (k : ℝ) * Real.cos ϑ)) :=
  rfl

/-- Every entry of `ulaSteering K dOverLam ϑ` has unit modulus `1`. -/
@[simp↓]
theorem ulaSteering_norm (K : ℕ) (dOverLam ϑ : ℝ) (k : Fin K) :
    ‖ulaSteering K dOverLam ϑ k‖ = 1 := by
  rw [ulaSteering_apply, Complex.norm_exp]
  simp

/-- Squared Euclidean norm sum `∑ k, ‖ulaSteering K dOverLam ϑ k‖ ^ 2 = K`. -/
@[simp↓]
theorem ulaSteering_normSq_sum (K : ℕ) (dOverLam ϑ : ℝ) :
    ∑ k : Fin K, ‖ulaSteering K dOverLam ϑ k‖ ^ 2 = (K : ℝ) := by
  simp_rw [ulaSteering_norm]
  simp

/-- Uniform planar array (UPA) steering vector `1_{Nz} ⊗ ulaSteering Ny dOverLam ϑ` indexed by
`Fin (Nz * Ny)` with `Ny` elements per row along the `y`-axis and `Nz` rows along the `z`-axis. -/
noncomputable def upaSteering (Ny Nz : ℕ) (dOverLam ϑ : ℝ) : Fin (Nz * Ny) → ℂ :=
  fun idx ↦
    Complex.exp (-Complex.I * ↑(2 * Real.pi * dOverLam * ((idx.val % Ny : ℕ) : ℝ) * Real.cos ϑ))

/-- Definitional unfolding of `upaSteering`. -/
theorem upaSteering_def (Ny Nz : ℕ) (dOverLam ϑ : ℝ) :
    upaSteering Ny Nz dOverLam ϑ =
      fun idx : Fin (Nz * Ny) ↦ Complex.exp
        (-Complex.I * ↑(2 * Real.pi * dOverLam * ((idx.val % Ny : ℕ) : ℝ) * Real.cos ϑ)) :=
  rfl

/-- Entrywise formula for the UPA steering vector at flattened index `idx`. -/
@[simp]
theorem upaSteering_apply (Ny Nz : ℕ) (dOverLam ϑ : ℝ) (idx : Fin (Nz * Ny)) :
    upaSteering Ny Nz dOverLam ϑ idx =
      Complex.exp
        (-Complex.I * ↑(2 * Real.pi * dOverLam * ((idx.val % Ny : ℕ) : ℝ) * Real.cos ϑ)) :=
  rfl

/-- Every entry of `upaSteering Ny Nz dOverLam ϑ` has unit modulus `1`. -/
@[simp↓]
theorem upaSteering_norm (Ny Nz : ℕ) (dOverLam ϑ : ℝ) (idx : Fin (Nz * Ny)) :
    ‖upaSteering Ny Nz dOverLam ϑ idx‖ = 1 := by
  rw [upaSteering_apply, Complex.norm_exp]
  simp

/-- Squared Euclidean norm sum of `upaSteering Ny Nz dOverLam ϑ` over `Fin (Nz * Ny)`. -/
@[simp↓]
theorem upaSteering_normSq_sum (Ny Nz : ℕ) (dOverLam ϑ : ℝ) :
    ∑ idx : Fin (Nz * Ny), ‖upaSteering Ny Nz dOverLam ϑ idx‖ ^ 2 = ((Nz * Ny : ℕ) : ℝ) := by
  simp_rw [upaSteering_norm]
  simp

/-- Line-of-sight (LoS) channel parameterization for a DFBS with `M` radar receive antennas and
an IS with `N` reflective elements, storing path-loss gains `α₁, α₂, α₃`, channel reference
phase factors `ξ₁, ..., ξ₅`, angles `ψ₂AoA, ψ₃AoD, ψ₄AoA, ψ₅AoA`, and steering families
`ξI, ξR`. -/
@[ext]
structure LoSChannelParams (M N : ℕ) where
  /-- Path-loss amplitude of the TA-to-user direct link (and co-located user-to-RA link). -/
  α₁ : ℝ
  /-- Path-loss amplitude of the TA-to-IS link (and co-located IS-to-RA link). -/
  α₂ : ℝ
  /-- Path-loss amplitude of the IS-to-user link. -/
  α₃ : ℝ
  /-- Reference unit-modulus complex phase factor of the TA-to-user link. -/
  ξ₁ : ℂ
  /-- Reference unit-modulus complex phase factor of the TA-to-IS link. -/
  ξ₂ : ℂ
  /-- Reference unit-modulus complex phase factor of the IS-to-user link. -/
  ξ₃ : ℂ
  /-- Reference unit-modulus complex phase factor of the user-to-RA link. -/
  ξ₄ : ℂ
  /-- Reference unit-modulus complex phase factor of the IS-to-RA link. -/
  ξ₅ : ℂ
  /-- Angle of arrival at the IS from the DFBS transmit antenna. -/
  ψ₂AoA : ℝ
  /-- Angle of departure from the IS to the user terminal. -/
  ψ₃AoD : ℝ
  /-- Ground-truth angle of arrival at the radar receive array from the user terminal. -/
  ψ₄AoA : ℝ
  /-- Angle of arrival at the radar receive array from the IS. -/
  ψ₅AoA : ℝ
  /-- Steering vector map `ϑ ↦ ξI(ϑ) ∈ ℂ^N` of the intelligent surface. -/
  ξI : ℝ → Fin N → ℂ
  /-- Steering vector map `ϑ ↦ ξR(ϑ) ∈ ℂ^M` of the radar receive antenna array. -/
  ξR : ℝ → Fin M → ℂ

/-- Regularity predicate on `LoSChannelParams M N` requiring nonnegative path-loss amplitudes and
unit-modulus reference phases and steering-vector entries. -/
structure IsRegularLoSParams {M N : ℕ} (p : LoSChannelParams M N) : Prop where
  /-- Nonnegativity of `p.α₁`. -/
  alpha₁_nonneg : 0 ≤ p.α₁
  /-- Nonnegativity of `p.α₂`. -/
  alpha₂_nonneg : 0 ≤ p.α₂
  /-- Nonnegativity of `p.α₃`. -/
  alpha₃_nonneg : 0 ≤ p.α₃
  /-- Unit-modulus condition on `p.ξ₁`. -/
  xi₁_unit : IsUnitModulus p.ξ₁
  /-- Unit-modulus condition on `p.ξ₂`. -/
  xi₂_unit : IsUnitModulus p.ξ₂
  /-- Unit-modulus condition on `p.ξ₃`. -/
  xi₃_unit : IsUnitModulus p.ξ₃
  /-- Unit-modulus condition on `p.ξ₄`. -/
  xi₄_unit : IsUnitModulus p.ξ₄
  /-- Unit-modulus condition on `p.ξ₅`. -/
  xi₅_unit : IsUnitModulus p.ξ₅
  /-- Unit-modulus condition on every entry of the IS steering vector `p.ξI ϑ n`. -/
  ξI_unit : ∀ ϑ n, IsUnitModulus (p.ξI ϑ n)
  /-- Unit-modulus condition on every entry of the radar steering vector `p.ξR ϑ m`. -/
  ξR_unit : ∀ ϑ m, IsUnitModulus (p.ξR ϑ m)

/-- Equivalence unfolding `IsRegularLoSParams p` into its ten component conditions. -/
theorem isRegularLoSParams_iff {M N : ℕ} (p : LoSChannelParams M N) :
    IsRegularLoSParams p ↔
      0 ≤ p.α₁ ∧ 0 ≤ p.α₂ ∧ 0 ≤ p.α₃ ∧
      IsUnitModulus p.ξ₁ ∧ IsUnitModulus p.ξ₂ ∧ IsUnitModulus p.ξ₃ ∧
      IsUnitModulus p.ξ₄ ∧ IsUnitModulus p.ξ₅ ∧
      (∀ ϑ n, IsUnitModulus (p.ξI ϑ n)) ∧ (∀ ϑ m, IsUnitModulus (p.ξR ϑ m)) := by
  constructor
  · intro hp
    exact ⟨hp.alpha₁_nonneg, hp.alpha₂_nonneg, hp.alpha₃_nonneg, hp.xi₁_unit, hp.xi₂_unit,
      hp.xi₃_unit, hp.xi₄_unit, hp.xi₅_unit, hp.ξI_unit, hp.ξR_unit⟩
  · rintro ⟨hα₁, hα₂, hα₃, hξ₁, hξ₂, hξ₃, hξ₄, hξ₅, hξI, hξR⟩
    exact ⟨hα₁, hα₂, hα₃, hξ₁, hξ₂, hξ₃, hξ₄, hξ₅, hξI, hξR⟩

/-- TA-to-user direct scalar channel `h₁ = α₁ ξ₁`. -/
def LoSChannelParams.h₁ {M N : ℕ} (p : LoSChannelParams M N) : ℂ :=
  (p.α₁ : ℂ) * p.ξ₁

/-- Definitional unfolding of `LoSChannelParams.h₁`. -/
theorem LoSChannelParams.h₁_def {M N : ℕ} (p : LoSChannelParams M N) :
    p.h₁ = (p.α₁ : ℂ) * p.ξ₁ :=
  rfl

/-- TA-to-IS channel vector `h₂ = α₂ ξ₂ ξI(ψ₂AoA)`. -/
def LoSChannelParams.h₂ {M N : ℕ} (p : LoSChannelParams M N) : Fin N → ℂ :=
  fun n ↦ (p.α₂ : ℂ) * p.ξ₂ * p.ξI p.ψ₂AoA n

/-- Definitional unfolding of `LoSChannelParams.h₂`. -/
theorem LoSChannelParams.h₂_def {M N : ℕ} (p : LoSChannelParams M N) :
    p.h₂ = fun n ↦ (p.α₂ : ℂ) * p.ξ₂ * p.ξI p.ψ₂AoA n :=
  rfl

/-- Entrywise formula for `LoSChannelParams.h₂`. -/
@[simp]
theorem LoSChannelParams.h₂_apply {M N : ℕ} (p : LoSChannelParams M N) (n : Fin N) :
    p.h₂ n = (p.α₂ : ℂ) * p.ξ₂ * p.ξI p.ψ₂AoA n :=
  rfl

/-- IS-to-user channel vector `h₃ = α₃ ξ₃ ξI(ψ₃AoD)`. -/
def LoSChannelParams.h₃ {M N : ℕ} (p : LoSChannelParams M N) : Fin N → ℂ :=
  fun n ↦ (p.α₃ : ℂ) * p.ξ₃ * p.ξI p.ψ₃AoD n

/-- Definitional unfolding of `LoSChannelParams.h₃`. -/
theorem LoSChannelParams.h₃_def {M N : ℕ} (p : LoSChannelParams M N) :
    p.h₃ = fun n ↦ (p.α₃ : ℂ) * p.ξ₃ * p.ξI p.ψ₃AoD n :=
  rfl

/-- Entrywise formula for `LoSChannelParams.h₃`. -/
@[simp]
theorem LoSChannelParams.h₃_apply {M N : ℕ} (p : LoSChannelParams M N) (n : Fin N) :
    p.h₃ n = (p.α₃ : ℂ) * p.ξ₃ * p.ξI p.ψ₃AoD n :=
  rfl

/-- General user-to-RA channel vector `genH₄(α₄) = α₄ ξ₄ ξR(ψ₄AoA)` prior to the co-located
TA/RA path-loss identification `α₄ = α₁`. -/
def LoSChannelParams.genH₄ {M N : ℕ} (p : LoSChannelParams M N) (α₄ : ℝ) : Fin M → ℂ :=
  fun m ↦ (α₄ : ℂ) * p.ξ₄ * p.ξR p.ψ₄AoA m

/-- Definitional unfolding of `LoSChannelParams.genH₄`. -/
theorem LoSChannelParams.genH₄_def {M N : ℕ} (p : LoSChannelParams M N) (α₄ : ℝ) :
    p.genH₄ α₄ = fun m ↦ (α₄ : ℂ) * p.ξ₄ * p.ξR p.ψ₄AoA m :=
  rfl

/-- Entrywise formula for `LoSChannelParams.genH₄`. -/
@[simp]
theorem LoSChannelParams.genH₄_apply {M N : ℕ} (p : LoSChannelParams M N) (α₄ : ℝ) (m : Fin M) :
    p.genH₄ α₄ m = (α₄ : ℂ) * p.ξ₄ * p.ξR p.ψ₄AoA m :=
  rfl

/-- General IS-to-RA channel matrix `genH₅(α₅, ψ₅AoD) = α₅ ξ₅ ξR(ψ₅AoA) ξI(ψ₅AoD)ᵀ` prior to
the co-located TA/RA identifications `α₅ = α₂` and `ψ₅AoD = ψ₂AoA`. -/
def LoSChannelParams.genH₅ {M N : ℕ} (p : LoSChannelParams M N) (α₅ ψ₅AoD : ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ (α₅ : ℂ) * p.ξ₅ * p.ξR p.ψ₅AoA m * p.ξI ψ₅AoD n

/-- Definitional unfolding of `LoSChannelParams.genH₅`. -/
theorem LoSChannelParams.genH₅_def {M N : ℕ} (p : LoSChannelParams M N) (α₅ ψ₅AoD : ℝ) :
    p.genH₅ α₅ ψ₅AoD =
      Matrix.of fun m n ↦ (α₅ : ℂ) * p.ξ₅ * p.ξR p.ψ₅AoA m * p.ξI ψ₅AoD n :=
  rfl

/-- Entrywise formula for `LoSChannelParams.genH₅`. -/
@[simp]
theorem LoSChannelParams.genH₅_apply {M N : ℕ} (p : LoSChannelParams M N) (α₅ ψ₅AoD : ℝ)
    (m : Fin M) (n : Fin N) :
    p.genH₅ α₅ ψ₅AoD m n = (α₅ : ℂ) * p.ξ₅ * p.ξR p.ψ₅AoA m * p.ξI ψ₅AoD n :=
  rfl

/-- Co-located user-to-RA channel vector `h₄ = α₁ ξ₄ ξR(ψ₄AoA)`. -/
def LoSChannelParams.h₄ {M N : ℕ} (p : LoSChannelParams M N) : Fin M → ℂ :=
  p.genH₄ p.α₁

/-- Definitional unfolding of `LoSChannelParams.h₄`. -/
theorem LoSChannelParams.h₄_def {M N : ℕ} (p : LoSChannelParams M N) :
    p.h₄ = p.genH₄ p.α₁ :=
  rfl

/-- Entrywise formula for `LoSChannelParams.h₄`. -/
@[simp]
theorem LoSChannelParams.h₄_apply {M N : ℕ} (p : LoSChannelParams M N) (m : Fin M) :
    p.h₄ m = (p.α₁ : ℂ) * p.ξ₄ * p.ξR p.ψ₄AoA m :=
  rfl

/-- Co-located IS-to-RA channel matrix `H₅ = α₂ ξ₅ ξR(ψ₅AoA) ξI(ψ₂AoA)ᵀ`. -/
def LoSChannelParams.H₅ {M N : ℕ} (p : LoSChannelParams M N) : Matrix (Fin M) (Fin N) ℂ :=
  p.genH₅ p.α₂ p.ψ₂AoA

/-- Definitional unfolding of `LoSChannelParams.H₅`. -/
theorem LoSChannelParams.H₅_def {M N : ℕ} (p : LoSChannelParams M N) :
    p.H₅ = p.genH₅ p.α₂ p.ψ₂AoA :=
  rfl

/-- Entrywise formula for `LoSChannelParams.H₅`. -/
@[simp]
theorem LoSChannelParams.H₅_apply {M N : ℕ} (p : LoSChannelParams M N) (m : Fin M) (n : Fin N) :
    p.H₅ m n = (p.α₂ : ℂ) * p.ξ₅ * p.ξR p.ψ₅AoA m * p.ξI p.ψ₂AoA n :=
  rfl

/-- Under `α₄ = p.α₁`, the general user-to-RA channel `p.genH₄ α₄` equals `p.h₄`. -/
theorem LoSChannelParams.genH₄_eq_h₄ {M N : ℕ} (p : LoSChannelParams M N) {α₄ : ℝ}
    (hα : α₄ = p.α₁) :
    p.genH₄ α₄ = p.h₄ := by
  subst hα
  rfl

/-- Under `α₅ = p.α₂` and `ψ₅AoD = p.ψ₂AoA`, `p.genH₅ α₅ ψ₅AoD` equals `p.H₅`. -/
theorem LoSChannelParams.genH₅_eq_H₅ {M N : ℕ} (p : LoSChannelParams M N) {α₅ ψ₅AoD : ℝ}
    (hα : α₅ = p.α₂) (hψ : ψ₅AoD = p.ψ₂AoA) :
    p.genH₅ α₅ ψ₅AoD = p.H₅ := by
  subst hα hψ
  rfl

/-- Under regularity, the modulus of `p.h₁` equals the path-loss amplitude `p.α₁`. -/
theorem LoSChannelParams.norm_h₁ {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) :
    ‖p.h₁‖ = p.α₁ := by
  rw [LoSChannelParams.h₁_def, norm_mul, Complex.norm_of_nonneg hp.alpha₁_nonneg,
    norm_eq_one_of_isUnitModulus hp.xi₁_unit, mul_one]

/-- Under regularity, every entry of `p.h₂` has modulus `p.α₂`. -/
theorem LoSChannelParams.norm_h₂ {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (n : Fin N) :
    ‖p.h₂ n‖ = p.α₂ := by
  rw [LoSChannelParams.h₂_apply, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₂_nonneg,
    norm_eq_one_of_isUnitModulus hp.xi₂_unit,
    norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA n), mul_one, mul_one]

/-- Under regularity, every entry of `p.h₃` has modulus `p.α₃`. -/
theorem LoSChannelParams.norm_h₃ {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (n : Fin N) :
    ‖p.h₃ n‖ = p.α₃ := by
  rw [LoSChannelParams.h₃_apply, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₃_nonneg,
    norm_eq_one_of_isUnitModulus hp.xi₃_unit,
    norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₃AoD n), mul_one, mul_one]

/-- Under regularity, every entry of `p.h₄` has modulus `p.α₁`. -/
theorem LoSChannelParams.norm_h₄ {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (m : Fin M) :
    ‖p.h₄ m‖ = p.α₁ := by
  rw [LoSChannelParams.h₄_apply, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₁_nonneg,
    norm_eq_one_of_isUnitModulus hp.xi₄_unit,
    norm_eq_one_of_isUnitModulus (hp.ξR_unit p.ψ₄AoA m), mul_one, mul_one]

/-- Under regularity, every entry of `p.H₅` has modulus `p.α₂`. -/
theorem LoSChannelParams.norm_H₅ {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (m : Fin M) (n : Fin N) :
    ‖p.H₅ m n‖ = p.α₂ := by
  rw [LoSChannelParams.H₅_apply, norm_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg hp.alpha₂_nonneg, norm_eq_one_of_isUnitModulus hp.xi₅_unit,
    norm_eq_one_of_isUnitModulus (hp.ξR_unit p.ψ₅AoA m),
    norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA n), mul_one, mul_one, mul_one]

/-- Factorization of the effective downlink direct channel in terms of the scalar reflected
channel variable `ν = α₂ h₃ᵀ Θ ξI(ψ₂AoA)`: `effectiveDirectChannel p.h₁ p.h₂ p.h₃ θ =
p.h₁ + p.ξ₂ * ν`. -/
theorem LoSChannelParams.effectiveDirectChannel_eq {M N : ℕ} (p : LoSChannelParams M N)
    (θ : Fin N → ℂ) :
    effectiveDirectChannel p.h₁ p.h₂ p.h₃ θ =
      p.h₁ + p.ξ₂ * ((p.α₂ : ℂ) * dotProduct p.h₃ (phaseShiftMatrix θ *ᵥ p.ξI p.ψ₂AoA)) := by
  rw [effectiveDirectChannel_eq_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, phaseShiftMatrix_def, Matrix.diagonal_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp [LoSChannelParams.h₂_apply]
    ring
  · intro k _ hkn
    simp [Ne.symm hkn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Factorization of the effective radar echo channel in terms of `ν = α₂ h₃ᵀ Θ ξI(ψ₂AoA)`:
at each antenna `m`,
`effectiveEchoChannel p.h₄ p.H₅ p.h₃ θ m = p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν`. -/
theorem LoSChannelParams.effectiveEchoChannel_eq {M N : ℕ} (p : LoSChannelParams M N)
    (θ : Fin N → ℂ) (m : Fin M) :
    effectiveEchoChannel p.h₄ p.H₅ p.h₃ θ m =
      p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m *
        ((p.α₂ : ℂ) * dotProduct p.h₃ (phaseShiftMatrix θ *ᵥ p.ξI p.ψ₂AoA)) := by
  rw [effectiveEchoChannel_eq_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, phaseShiftMatrix_def, Matrix.diagonal_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp [LoSChannelParams.H₅_apply]
    ring
  · intro k _ hkn
    simp [Ne.symm hkn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Concrete LoS channel parameterization using a UPA steering vector `upaSteering Ny Nz dIOverLam`
at the IS and a ULA steering vector `ulaSteering M dROverLam` at the radar receive array. -/
noncomputable def ulaUpaLoSChannelParams (M Ny Nz : ℕ) (α₁ α₂ α₃ dIOverLam dROverLam : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ) (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    LoSChannelParams M (Nz * Ny) where
  α₁ := α₁
  α₂ := α₂
  α₃ := α₃
  ξ₁ := ξ₁
  ξ₂ := ξ₂
  ξ₃ := ξ₃
  ξ₄ := ξ₄
  ξ₅ := ξ₅
  ψ₂AoA := ψ₂AoA
  ψ₃AoD := ψ₃AoD
  ψ₄AoA := ψ₄AoA
  ψ₅AoA := ψ₅AoA
  ξI := fun ϑ ↦ upaSteering Ny Nz dIOverLam ϑ
  ξR := fun ϑ ↦ ulaSteering M dROverLam ϑ

@[simp]
theorem ulaUpaLoSChannelParams_ψ₄AoA (M Ny Nz : ℕ) (α₁ α₂ α₃ dIOverLam dROverLam : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ) (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    (ulaUpaLoSChannelParams M Ny Nz α₁ α₂ α₃ dIOverLam dROverLam ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA).ψ₄AoA = ψ₄AoA :=
  rfl

@[simp]
theorem ulaUpaLoSChannelParams_ψ₅AoA (M Ny Nz : ℕ) (α₁ α₂ α₃ dIOverLam dROverLam : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ) (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    (ulaUpaLoSChannelParams M Ny Nz α₁ α₂ α₃ dIOverLam dROverLam ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA).ψ₅AoA = ψ₅AoA :=
  rfl

@[simp]
theorem ulaUpaLoSChannelParams_ξI (M Ny Nz : ℕ) (α₁ α₂ α₃ dIOverLam dROverLam : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ) (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    (ulaUpaLoSChannelParams M Ny Nz α₁ α₂ α₃ dIOverLam dROverLam ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA).ξI = fun ϑ ↦ upaSteering Ny Nz dIOverLam ϑ :=
  rfl

@[simp]
theorem ulaUpaLoSChannelParams_ξR (M Ny Nz : ℕ) (α₁ α₂ α₃ dIOverLam dROverLam : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ) (ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ) :
    (ulaUpaLoSChannelParams M Ny Nz α₁ α₂ α₃ dIOverLam dROverLam ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA).ξR = fun ϑ ↦ ulaSteering M dROverLam ϑ :=
  rfl

/-- The ULA/UPA LoS channel parameterization satisfies `IsRegularLoSParams` whenever the path-loss
gains are nonnegative and the five reference complex factors have unit modulus. -/
theorem isRegularLoSParams_ulaUpa {M Ny Nz : ℕ} {α₁ α₂ α₃ dIOverLam dROverLam : ℝ}
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : ℂ} {ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
    (hξ₁ : IsUnitModulus ξ₁) (hξ₂ : IsUnitModulus ξ₂) (hξ₃ : IsUnitModulus ξ₃)
    (hξ₄ : IsUnitModulus ξ₄) (hξ₅ : IsUnitModulus ξ₅) :
    IsRegularLoSParams
      (ulaUpaLoSChannelParams M Ny Nz α₁ α₂ α₃ dIOverLam dROverLam ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
        ψ₂AoA ψ₃AoD ψ₄AoA ψ₅AoA) where
  alpha₁_nonneg := hα₁
  alpha₂_nonneg := hα₂
  alpha₃_nonneg := hα₃
  xi₁_unit := hξ₁
  xi₂_unit := hξ₂
  xi₃_unit := hξ₃
  xi₄_unit := hξ₄
  xi₅_unit := hξ₅
  ξI_unit := fun ϑ idx ↦ upaSteering_norm Ny Nz dIOverLam ϑ idx
  ξR_unit := fun ϑ m ↦ ulaSteering_norm M dROverLam ϑ m

end SteeringAndLoSModel

end Papers.arxiv_2501_15536
