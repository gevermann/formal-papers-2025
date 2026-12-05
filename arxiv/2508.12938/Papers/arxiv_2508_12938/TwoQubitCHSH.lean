module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12938.PinchingEntropy
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Two-Qubit Projectors, Lemma 1 Spectral Bijection, and Explicit CHSH Operator

This module formalizes Appendix Section 3 (`eqn44`, `eqn49`–`eqn56`, Lemma 1, and `eqn97`–`eqn101`)
of Bhattacharyya–Chatterjee–Agrawal–Deb (`arXiv:2508.12938v1`).

1. **Qubit projector `Q(θ)` and dichotomic observable (`eqn44`)**: `angleProj 𝕜 θ`, Hermiticity,
   idempotence, unit trace, `IsBinaryProjMeas`, and `angleObs 𝕜 θ = cos θ σ_z + sin θ σ_x`.
2. **Lemma 1 spectral bijection (`eqn49`–`eqn56`)**: exact eigenvalues `1 ± cos(φ / 2)` and unit
   eigenvectors of `Q(0) + Q(φ)`, together with the bijections `[0, π] ↔ {(λ₁, λ₂)}` and
   `(0, π) ↔ {(λ₁, λ₂) : 1 < λ₁ < 2}` inverted by `φ = 2 arccos((λ₁ - λ₂) / 2)`.
3. **Explicit `4 × 4` two-qubit CHSH operator (`eqn97`–`eqn101`)**: identification with
   `generalCHSH (angleObs 𝕜 0) (angleObs 𝕜 φA) (angleObs 𝕜 0) (angleObs 𝕜 φB)`, explicit
   block-matrix entries, `CHSH²` identity, `‖CHSH‖_F = 4`, exact spectral norm
   `‖CHSH‖_op = 2 √(1 + |sin φ_A sin φ_B|) ≤ 2 √2`, and exact `±2 √2` feasibility on `[-2√2, 2√2]`.

## Main declarations

- `Papers.«arxiv-2508.12938».angleProj`, `Papers.«arxiv-2508.12938».angleObs`,
  `Papers.«arxiv-2508.12938».isBinaryProjMeas_angleProj`.
- `Papers.«arxiv-2508.12938».spectrum_angleProj_zero_add`,
  `Papers.«arxiv-2508.12938».angleFromEigDiff`,
  `Papers.«arxiv-2508.12938».lemma1_bijOn_Icc`,
  `Papers.«arxiv-2508.12938».lemma1_bijOn_Ioo`.
- `Papers.«arxiv-2508.12938».twoQubitCHSH`,
  `Papers.«arxiv-2508.12938».twoQubitCHSH_apply`,
  `Papers.«arxiv-2508.12938».twoQubitSigmaYY`,
  `Papers.«arxiv-2508.12938».twoQubitCHSH_mul_self`,
  `Papers.«arxiv-2508.12938».frobenius_norm_twoQubitCHSH`,
  `Papers.«arxiv-2508.12938».l2_opNorm_twoQubitCHSH`,
  `Papers.«arxiv-2508.12938».exists_isDensityMatrix_twoQubitCHSH_eq`.

## Source correspondence

- Appendix Section 3 (`eqn44`, `eqn49`–`eqn56`, Lemma 1): `angleProj`, `angleObs`,
  `spectrum_angleProj_zero_add`, `lemma1_bijOn_Icc`, `lemma1_bijOn_Ioo`.
- Appendix Section 3 (`eqn92`, `eqn97`–`eqn101`): `twoQubitCHSH`, `twoQubitCHSH_apply`,
  `twoQubitCHSH_mul_self`, `frobenius_norm_twoQubitCHSH`, `l2_opNorm_twoQubitCHSH`,
  `abs_re_trace_mul_twoQubitCHSH_le`, `exists_isDensityMatrix_twoQubitCHSH_eq`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Angle-parameterized qubit projectors `Q(θ)` and observables -/

section AngleProjector

/-- Rank-1 qubit projector `Q(θ) = |v(θ)⟩⟨v(θ)|` (`eqn44`) with
`v(θ) = (cos(θ / 2), sin(θ / 2))ᵀ`. -/
def angleProj (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => ((Real.cos (θ / 2) ^ 2 : ℝ) : 𝕜)
  | 0, 1 => ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : 𝕜)
  | 1, 0 => ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : 𝕜)
  | 1, 1 => ((Real.sin (θ / 2) ^ 2 : ℝ) : 𝕜)

/-- Dichotomic observable `angleObs 𝕜 θ = Q(θ) - (I - Q(θ)) = cos θ σ_z + sin θ σ_x`. -/
def angleObs (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  dichotomicObs (angleProj 𝕜 θ) (1 - angleProj 𝕜 θ)

variable {𝕜 : Type*} [RCLike 𝕜]

theorem angleProj_apply_00 (θ : ℝ) : angleProj 𝕜 θ 0 0 = ((Real.cos (θ / 2) ^ 2 : ℝ) : 𝕜) := by rfl
theorem angleProj_apply_01 (θ : ℝ) :
    angleProj 𝕜 θ 0 1 = ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : 𝕜) := by rfl
theorem angleProj_apply_10 (θ : ℝ) :
    angleProj 𝕜 θ 1 0 = ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : 𝕜) := by rfl
theorem angleProj_apply_11 (θ : ℝ) : angleProj 𝕜 θ 1 1 = ((Real.sin (θ / 2) ^ 2 : ℝ) : 𝕜) := by rfl

theorem isHermitian_angleProj (θ : ℝ) : (angleProj 𝕜 θ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, angleProj, RCLike.star_def]

theorem angleProj_mul_self (θ : ℝ) : angleProj 𝕜 θ * angleProj 𝕜 θ = angleProj 𝕜 θ := by
  have hid : ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 + ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, angleProj, Matrix.of_apply] <;> push_cast
  · linear_combination ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 * hid
  · linear_combination ((Real.cos (θ / 2) : ℝ) : 𝕜) * ((Real.sin (θ / 2) : ℝ) : 𝕜) * hid
  · linear_combination ((Real.cos (θ / 2) : ℝ) : 𝕜) * ((Real.sin (θ / 2) : ℝ) : 𝕜) * hid
  · linear_combination ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 * hid

theorem posSemidef_angleProj (θ : ℝ) : (angleProj 𝕜 θ).PosSemidef := by
  have hsq : angleProj 𝕜 θ * (angleProj 𝕜 θ)ᴴ = angleProj 𝕜 θ := by
    rw [(isHermitian_angleProj θ).eq, angleProj_mul_self]
  rw [← hsq]
  simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (angleProj 𝕜 θ)

@[simp]
theorem trace_angleProj (θ : ℝ) : (angleProj 𝕜 θ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, angleProj, Matrix.of_apply,
    ← map_add, Real.cos_sq_add_sin_sq, map_one]

theorem isDensityMatrix_angleProj (θ : ℝ) : (angleProj 𝕜 θ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_angleProj θ, trace_angleProj θ⟩

theorem angleProj_zero :
    angleProj 𝕜 0 = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : 𝕜) else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [angleProj]

theorem angleProj_pi :
    angleProj 𝕜 Real.pi =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : 𝕜) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angleProj, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Two-outcome projective measurement `{Q(θ), I - Q(θ)}`. -/
theorem isBinaryProjMeas_angleProj (θ : ℝ) :
    IsBinaryProjMeas ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ] := by
  rw [isBinaryProjMeas_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> [exact isHermitian_angleProj θ;
      exact Matrix.isHermitian_one.sub (isHermitian_angleProj θ)]
  · have hmul := angleProj_mul_self (𝕜 := 𝕜) θ
    fin_cases i <;> fin_cases j <;> simp [hmul, Matrix.mul_sub, Matrix.sub_mul]
  · simp [Fin.sum_univ_two]

theorem angleObs_def (θ : ℝ) :
    angleObs 𝕜 θ = dichotomicObs (angleProj 𝕜 θ) (1 - angleProj 𝕜 θ) := by rfl

theorem angleObs_eq_cos_sin (θ : ℝ) :
    angleObs 𝕜 θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ((Real.cos θ : ℝ) : 𝕜) | 0, 1 => ((Real.sin θ : ℝ) : 𝕜)
      | 1, 0 => ((Real.sin θ : ℝ) : 𝕜) | 1, 1 => ((-Real.cos θ : ℝ) : 𝕜) := by
  have hc1R : 2 * Real.cos (θ / 2) ^ 2 - 1 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact h.symm
  have hsR : 2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have hc2R : 1 - 2 * Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    nlinarith [hc1R, Real.cos_sq_add_sin_sq (θ / 2)]
  have hc1 : 2 * ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 - 1 = ((Real.cos θ : ℝ) : 𝕜) := by
    exact_mod_cast hc1R
  have hs : 2 * (((Real.cos (θ / 2) : ℝ) : 𝕜) * ((Real.sin (θ / 2) : ℝ) : 𝕜)) =
      ((Real.sin θ : ℝ) : 𝕜) := by exact_mod_cast hsR
  have hc2 : 1 - 2 * ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 = ((Real.cos θ : ℝ) : 𝕜) := by
    exact_mod_cast hc2R
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [angleObs_def, dichotomicObs_def, angleProj, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, ↓reduceIte] <;> push_cast
  · linear_combination hc1
  · linear_combination hs
  · linear_combination hs
  · linear_combination -hc2

theorem isHermitian_angleObs (θ : ℝ) : (angleObs 𝕜 θ).IsHermitian :=
  isHermitian_dichotomicObs (isHermitian_angleProj θ)
    (Matrix.isHermitian_one.sub (isHermitian_angleProj θ))

@[simp]
theorem angleObs_sq_eq_one (θ : ℝ) : angleObs 𝕜 θ * angleObs 𝕜 θ = 1 :=
  dichotomicObs_sq_eq_one (angleProj_mul_self θ) (add_sub_cancel (angleProj 𝕜 θ) 1)

theorem angleObs_eq_pauli (θ : ℝ) :
    angleObs ℂ θ = TauCeti.pauli ![Real.sin θ, 0, Real.cos θ] := by
  ext i j; rw [angleObs_eq_cos_sin, TauCeti.pauli_apply]; fin_cases i <;> fin_cases j <;> simp

end AngleProjector

/-! ### 2. Lemma 1: Spectrum of `Q(0) + Q(φ)` and bijection on `[0, π]` / `(0, π)` -/

section LemmaOne

private def angleSumVecPlus (𝕜 : Type*) [RCLike 𝕜] (φ : ℝ) : Fin 2 → 𝕜 :=
  ![((Real.cos (φ / 4) : ℝ) : 𝕜), ((Real.sin (φ / 4) : ℝ) : 𝕜)]

private def angleSumVecMinus (𝕜 : Type*) [RCLike 𝕜] (φ : ℝ) : Fin 2 → 𝕜 :=
  ![((-Real.sin (φ / 4) : ℝ) : 𝕜), ((Real.cos (φ / 4) : ℝ) : 𝕜)]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Algebraic identity `(Q(0) + Q(φ) - 1)² = cos²(φ / 2) • 1` (`eqn49`–`eqn56`). -/
theorem angleProj_zero_add_sub_one_sq (φ : ℝ) :
    (angleProj 𝕜 0 + angleProj 𝕜 φ - 1) * (angleProj 𝕜 0 + angleProj 𝕜 φ - 1) =
      (Real.cos (φ / 2) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hid : ((Real.cos (φ / 2) : ℝ) : 𝕜) ^ 2 + ((Real.sin (φ / 2) : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, angleProj,
      Matrix.of_apply, ↓reduceIte, zero_div, Real.cos_zero, Real.sin_zero] <;> push_cast
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) ^ 2 * hid
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.sin (φ / 2) : ℝ) : 𝕜) * hid
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.sin (φ / 2) : ℝ) : 𝕜) * hid
  · linear_combination (((Real.sin (φ / 2) : ℝ) : 𝕜) ^ 2 - 1) * hid

private lemma angleSumVecPlus_ne_zero (φ : ℝ) : angleSumVecPlus 𝕜 φ ≠ 0 := by
  intro h; have h0 := congrArg RCLike.re (congrFun h 0)
  have h1 := congrArg RCLike.re (congrFun h 1)
  simp [angleSumVecPlus] at h0 h1; nlinarith [Real.cos_sq_add_sin_sq (φ / 4)]

private lemma angleSumVecMinus_ne_zero (φ : ℝ) : angleSumVecMinus 𝕜 φ ≠ 0 := by
  intro h; have h0 := congrArg RCLike.re (congrFun h 0)
  have h1 := congrArg RCLike.re (congrFun h 1)
  simp [angleSumVecMinus] at h0 h1; nlinarith [Real.cos_sq_add_sin_sq (φ / 4)]

private lemma trig_quarter_eqs (φ : ℝ) :
    2 * ((Real.cos (φ / 4) : ℝ) : 𝕜) ^ 2 = 1 + ((Real.cos (φ / 2) : ℝ) : 𝕜) ∧
      2 * ((Real.sin (φ / 4) : ℝ) : 𝕜) ^ 2 = 1 - ((Real.cos (φ / 2) : ℝ) : 𝕜) ∧
      ((Real.sin (φ / 2) : ℝ) : 𝕜) =
        2 * ((Real.cos (φ / 4) : ℝ) : 𝕜) * ((Real.sin (φ / 4) : ℝ) : 𝕜) ∧
      ((Real.cos (φ / 2) : ℝ) : 𝕜) ^ 2 + ((Real.sin (φ / 2) : ℝ) : 𝕜) ^ 2 = 1 := by
  have haR : 2 * Real.cos (φ / 4) ^ 2 = 1 + Real.cos (φ / 2) := by
    have h := Real.cos_two_mul (φ / 4); rw [show 2 * (φ / 4) = φ / 2 by ring] at h; linarith
  have hbR : 2 * Real.sin (φ / 4) ^ 2 = 1 - Real.cos (φ / 2) := by
    nlinarith [haR, Real.cos_sq_add_sin_sq (φ / 4)]
  have hsR : Real.sin (φ / 2) = 2 * Real.cos (φ / 4) * Real.sin (φ / 4) := by
    have h := Real.sin_two_mul (φ / 4); rw [show 2 * (φ / 4) = φ / 2 by ring] at h; linarith
  exact ⟨by exact_mod_cast haR, by exact_mod_cast hbR, by exact_mod_cast hsR,
    by exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)⟩

private lemma angleProj_zero_add_mulVec_plus (φ : ℝ) :
    (angleProj 𝕜 0 + angleProj 𝕜 φ) *ᵥ angleSumVecPlus 𝕜 φ =
      (1 + Real.cos (φ / 2)) • angleSumVecPlus 𝕜 φ := by
  obtain ⟨ha, hb, hs, hcs⟩ := trig_quarter_eqs (𝕜 := 𝕜) φ
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, Matrix.add_apply, Fin.sum_univ_two, dotProduct, angleProj,
      angleSumVecPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      RCLike.real_smul_eq_coe_mul, zero_div, Real.cos_zero, Real.sin_zero] <;> push_cast
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.sin (φ / 4) : ℝ) : 𝕜) * hs +
      ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.cos (φ / 4) : ℝ) : 𝕜) * hb
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.cos (φ / 4) : ℝ) : 𝕜) * hs +
      ((Real.sin (φ / 4) : ℝ) : 𝕜) * (((Real.cos (φ / 2) : ℝ) : 𝕜) * ha + hcs)

private lemma angleProj_zero_add_mulVec_minus (φ : ℝ) :
    (angleProj 𝕜 0 + angleProj 𝕜 φ) *ᵥ angleSumVecMinus 𝕜 φ =
      (1 - Real.cos (φ / 2)) • angleSumVecMinus 𝕜 φ := by
  obtain ⟨ha, hb, hs, hcs⟩ := trig_quarter_eqs (𝕜 := 𝕜) φ
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, Matrix.add_apply, Fin.sum_univ_two, dotProduct, angleProj,
      angleSumVecMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      RCLike.real_smul_eq_coe_mul, zero_div, Real.cos_zero, Real.sin_zero] <;> push_cast
  · linear_combination ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.cos (φ / 4) : ℝ) : 𝕜) * hs +
      ((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.sin (φ / 4) : ℝ) : 𝕜) * ha
  · linear_combination -((Real.cos (φ / 2) : ℝ) : 𝕜) * ((Real.sin (φ / 4) : ℝ) : 𝕜) * hs +
      ((Real.cos (φ / 4) : ℝ) : 𝕜) * (-((Real.cos (φ / 2) : ℝ) : 𝕜) * hb + hcs)

/-- **Spectrum of `Q(0) + Q(φ)`**: the real spectrum of `angleProj 𝕜 0 + angleProj 𝕜 φ` is
precisely `{1 + cos(φ / 2), 1 - cos(φ / 2)}`. -/
theorem spectrum_angleProj_zero_add (φ : ℝ) :
    spectrum ℝ (angleProj 𝕜 0 + angleProj 𝕜 φ) =
      {1 + Real.cos (φ / 2), 1 - Real.cos (φ / 2)} := by
  ext μ; constructor
  · intro hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
    set S := angleProj 𝕜 0 + angleProj 𝕜 φ
    set T : Matrix (Fin 2) (Fin 2) 𝕜 := S - 1
    have hTsq : T * T = (Real.cos (φ / 2) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
      angleProj_zero_add_sub_one_sq φ
    have hL : S - μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
        T + (1 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      simp only [T, sub_smul, one_smul]; abel
    have hR : (2 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - S =
        (1 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - T := by
      simp only [T, sub_smul, one_smul, show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
        1 + 1 from two_smul _ _]; abel
    have hcom : T * ((1 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) =
        ((1 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * T := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hsq : (S - μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) *
        ((2 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - S) =
        ((1 + Real.cos (φ / 2) - μ) * (1 - Real.cos (φ / 2) - μ) : ℝ) •
          (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      let I : Matrix (Fin 2) (Fin 2) 𝕜 := (1 - μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
      have h1 : (T + I) * (I - T) = I * I - T * T := by
        rw [add_mul, mul_sub T I T, mul_sub I I T, show T * I = I * T from hcom]; abel
      have hII : I * I = ((1 - μ) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
        dsimp [I]; rw [smul_mul_smul_comm, one_mul, ← sq]
      rw [hL, hR, h1, hII, hTsq, ← sub_smul]
      congr 1; ring
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    set c : ℝ := (1 + Real.cos (φ / 2) - μ) * (1 - Real.cos (φ / 2) - μ)
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hnot.1))
      (sub_ne_zero.mpr (Ne.symm hnot.2))
    have hunit : IsUnit (c • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).det := by
      rw [@RCLike.real_smul_eq_coe_smul 𝕜, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one]
      have hck : ((c : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hc
      exact (IsUnit.mk0 ((c : ℝ) : 𝕜) hck).pow 2
    rw [← hsq, Matrix.det_mul] at hunit
    have hdet : IsUnit (μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - S).det := by
      rw [show μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - S =
        -(S - μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) by abel, Matrix.det_neg, Fintype.card_fin]
      simpa using isUnit_of_mul_isUnit_left hunit
    exact hμ hdet
  · intro hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    intro hdet; obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    rcases hμ with hμ | hμ
    · have hker : (μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - (angleProj 𝕜 0 + angleProj 𝕜 φ)) *ᵥ
          angleSumVecPlus 𝕜 φ = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          angleProj_zero_add_mulVec_plus, hμ, sub_self]
      have h0 := congrArg (u.inv *ᵥ ·) hker
      rw [Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact angleSumVecPlus_ne_zero φ h0
    · have hker : (μ • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - (angleProj 𝕜 0 + angleProj 𝕜 φ)) *ᵥ
          angleSumVecMinus 𝕜 φ = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          angleProj_zero_add_mulVec_minus, hμ, sub_self]
      have h0 := congrArg (u.inv *ᵥ ·) hker
      rw [Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact angleSumVecMinus_ne_zero φ h0

/-- Inverse angle formula `φ = 2 arccos((λ₁ - λ₂) / 2)` from `eqn49` and `eqn53`. -/
def angleFromEigDiff (lam1 lam2 : ℝ) : ℝ :=
  2 * Real.arccos ((lam1 - lam2) / 2)

theorem angleFromEigDiff_def (lam1 lam2 : ℝ) :
    angleFromEigDiff lam1 lam2 = 2 * Real.arccos ((lam1 - lam2) / 2) := by rfl

theorem angleFromEigDiff_one_pm_cos {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    angleFromEigDiff (1 + Real.cos (φ / 2)) (1 - Real.cos (φ / 2)) = φ := by
  rw [angleFromEigDiff_def, show (1 + Real.cos (φ / 2) - (1 - Real.cos (φ / 2))) / 2 =
    Real.cos (φ / 2) by ring, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  ring

/-- **Lemma 1 (branch injectivity)**: `φ ↦ 1 + cos(φ / 2)` and `φ ↦ 1 - cos(φ / 2)` are each
injective on `[0, π]`. -/
theorem lemma1_injOn_Icc :
    Set.InjOn (fun φ : ℝ ↦ 1 + Real.cos (φ / 2)) (Set.Icc 0 Real.pi) ∧
      Set.InjOn (fun φ : ℝ ↦ 1 - Real.cos (φ / 2)) (Set.Icc 0 Real.pi) := by
  have hcos : Set.InjOn (fun φ : ℝ ↦ Real.cos (φ / 2)) (Set.Icc 0 Real.pi) := by
    intro φ₁ h₁ φ₂ h₂ heq
    have := Real.strictAntiOn_cos.injOn
      ⟨by linarith [h₁.1], by linarith [h₁.2, Real.pi_pos]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2, Real.pi_pos]⟩ heq
    linarith
  refine ⟨fun φ₁ h₁ φ₂ h₂ heq ↦ hcos h₁ h₂ (by linarith),
    fun φ₁ h₁ φ₂ h₂ heq ↦ hcos h₁ h₂ (by linarith)⟩

/-- **Lemma 1 (closed interval `[0, π]`)**: `φ ↦ (1 + cos(φ / 2), 1 - cos(φ / 2))` is a
bijection from `[0, π]` onto `{ (λ₁, λ₂) | 1 ≤ λ₁ ≤ 2, 0 ≤ λ₂ ≤ 1, λ₁ + λ₂ = 2 }`. -/
theorem lemma1_bijOn_Icc :
    Set.BijOn (fun φ : ℝ ↦ (1 + Real.cos (φ / 2), 1 - Real.cos (φ / 2))) (Set.Icc 0 Real.pi)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 1 2 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2 = 2} := by
  refine ⟨fun φ hφ ↦ ?_, fun φ₁ h₁ φ₂ h₂ heq ↦ ?_, fun p hp ↦ ?_⟩
  · have hcos0 : 0 ≤ Real.cos (φ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hcos1 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩
  · exact lemma1_injOn_Icc.1 h₁ h₂ (congrArg Prod.fst heq)
  · set φ : ℝ := angleFromEigDiff p.1 p.2
    have hc0 : 0 ≤ (p.1 - p.2) / 2 := by linarith [hp.1.1, hp.2.2]
    have hc1 : (p.1 - p.2) / 2 ≤ 1 := by linarith [hp.1.2, hp.2.1.1]
    have hcos : Real.cos (φ / 2) = (p.1 - p.2) / 2 := by
      rw [show φ / 2 = Real.arccos ((p.1 - p.2) / 2) by simp [φ, angleFromEigDiff]]
      exact Real.cos_arccos (by linarith) hc1
    refine ⟨φ, ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _), by
      have := Real.arccos_le_pi_div_two.mpr hc0; dsimp [φ, angleFromEigDiff]; linarith⟩,
      Prod.ext ?_ ?_⟩ <;> linarith [hp.2.2]

/-- **Lemma 1 (non-integer interior `(0, π)`)**: `φ ↦ (1 + cos(φ / 2), 1 - cos(φ / 2))` is a
bijection from `(0, π)` onto `{ (λ₁, λ₂) | 1 < λ₁ < 2, λ₁ + λ₂ = 2 }`. -/
theorem lemma1_bijOn_Ioo :
    Set.BijOn (fun φ : ℝ ↦ (1 + Real.cos (φ / 2), 1 - Real.cos (φ / 2))) (Set.Ioo 0 Real.pi)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo 1 2 ∧ p.1 + p.2 = 2} := by
  refine ⟨fun φ hφ ↦ ?_, fun φ₁ h₁ φ₂ h₂ heq ↦ ?_, fun p hp ↦ ?_⟩
  · have hpos : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hlt1 : Real.cos (φ / 2) < 1 := by
      have h0 : (0 : ℝ) < φ / 2 := by linarith [hφ.1]
      simpa using Real.strictAntiOn_cos (⟨le_refl 0, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
        ⟨h0.le, by linarith [hφ.2]⟩ h0
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  · exact lemma1_injOn_Icc.1 ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ (congrArg Prod.fst heq)
  · set φ : ℝ := angleFromEigDiff p.1 p.2
    have hc0 : 0 < (p.1 - p.2) / 2 := by linarith [hp.1.1, hp.2]
    have hc1 : (p.1 - p.2) / 2 < 1 := by linarith [hp.1.2, hp.2]
    have hφ0 : 0 < φ := by
      have harc : 0 < Real.arccos ((p.1 - p.2) / 2) := by
        rw [← Real.arccos_one]
        exact Real.strictAntiOn_arccos ⟨by linarith, hc1.le⟩ ⟨by norm_num, le_refl 1⟩ hc1
      dsimp [φ, angleFromEigDiff]; linarith
    have hφπ : φ < Real.pi := by
      have := Real.arccos_lt_pi_div_two.mpr hc0; dsimp [φ, angleFromEigDiff]; linarith
    have hcos : Real.cos (φ / 2) = (p.1 - p.2) / 2 := by
      rw [show φ / 2 = Real.arccos ((p.1 - p.2) / 2) by simp [φ, angleFromEigDiff]]
      exact Real.cos_arccos (by linarith) hc1.le
    refine ⟨φ, ⟨hφ0, hφπ⟩, Prod.ext ?_ ?_⟩ <;> linarith [hp.2]

end LemmaOne

/-! ### 3. Explicit two-qubit CHSH operator (`eqn97`–`eqn101`), `‖CHSH‖_F`, and `‖CHSH‖_op` -/

section TwoQubitCHSHBasic

/-- Two-qubit CHSH operator `A₁(φ_A) ⊗ B₂(0) - A₀(0) ⊗ B₂(0) - A₀(0) ⊗ B₃(φ_B) -
A₁(φ_A) ⊗ B₃(φ_B)` on `Fin 2 × Fin 2` (`eqn92`, `eqn97`–`eqn101`). -/
def twoQubitCHSH (𝕜 : Type*) [RCLike 𝕜] (φA φB : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  generalCHSH (angleObs 𝕜 0) (angleObs 𝕜 φA) (angleObs 𝕜 0) (angleObs 𝕜 φB)

/-- Real-valued involution `(i σ_y) ⊗ (i σ_y) = -(σ_y ⊗ σ_y)` appearing in `CHSH²`. -/
def twoQubitSigmaYY (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  let Y : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
  Y ⊗ₖ Y

variable {𝕜 : Type*} [RCLike 𝕜]

theorem twoQubitCHSH_def (φA φB : ℝ) :
    twoQubitCHSH 𝕜 φA φB =
      generalCHSH (angleObs 𝕜 0) (angleObs 𝕜 φA) (angleObs 𝕜 0) (angleObs 𝕜 φB) := by rfl

theorem isHermitian_twoQubitCHSH (φA φB : ℝ) : (twoQubitCHSH 𝕜 φA φB).IsHermitian :=
  isHermitian_generalCHSH (isHermitian_angleObs 0) (isHermitian_angleObs φA)
    (isHermitian_angleObs 0) (isHermitian_angleObs φB)

theorem twoQubitCHSH_apply (φA φB : ℝ) (a b a' b' : Fin 2) :
    twoQubitCHSH 𝕜 φA φB (a, b) (a', b') =
      let cA := Real.cos φA; let sA := Real.sin φA
      let cB := Real.cos φB; let sB := Real.sin φB
      let r : ℝ := match a, a', b, b' with
        | 0, 0, 0, 0 => cA - 1 - cB - cA * cB
        | 0, 0, 0, 1 | 0, 0, 1, 0 => -sB - cA * sB
        | 0, 0, 1, 1 => -cA + 1 + cB + cA * cB
        | 0, 1, 0, 0 | 1, 0, 0, 0 => sA - sA * cB
        | 0, 1, 0, 1 | 0, 1, 1, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 => -sA * sB
        | 0, 1, 1, 1 | 1, 0, 1, 1 => sA * cB - sA
        | 1, 1, 0, 0 => -cA + 1 + cB + cA * cB
        | 1, 1, 0, 1 | 1, 1, 1, 0 => sB + cA * sB
        | 1, 1, 1, 1 => cA - 1 - cB - cA * cB
      (r : 𝕜) := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp only [twoQubitCHSH_def, generalCHSH_def, angleObs_eq_cos_sin, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Real.cos_zero, Real.sin_zero] <;>
    · push_cast; ring

theorem twoQubitSigmaYY_mul_self : twoQubitSigmaYY 𝕜 * twoQubitSigmaYY 𝕜 = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [twoQubitSigmaYY, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]

theorem trace_twoQubitSigmaYY : (twoQubitSigmaYY 𝕜).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, twoQubitSigmaYY]

private lemma twoQubitSigmaYY_eigen_witness :
    ∃ vPlus vMinus : Fin 2 × Fin 2 → 𝕜, vPlus ≠ 0 ∧ vMinus ≠ 0 ∧
      twoQubitSigmaYY 𝕜 *ᵥ vPlus = vPlus ∧ twoQubitSigmaYY 𝕜 *ᵥ vMinus = -vMinus := by
  let vPlus : Fin 2 × Fin 2 → 𝕜 := fun | (0, 0) | (1, 1) => 1 | _ => 0
  let vMinus : Fin 2 × Fin 2 → 𝕜 := fun | (0, 0) => 1 | (1, 1) => -1 | _ => 0
  refine ⟨vPlus, vMinus, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [vPlus] using congrFun h (0, 0)
  · intro h; simpa [vMinus] using congrFun h (0, 0)
  · ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitSigmaYY,
        vPlus]
  · ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitSigmaYY,
        vMinus]

private lemma angleObs_zero_sub_mul_add (θ : ℝ) :
    (angleObs 𝕜 0 - angleObs 𝕜 θ) * (angleObs 𝕜 0 + angleObs 𝕜 θ) =
      (2 * Real.sin θ : ℝ) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => (1 : 𝕜) | 1, 0 => (-1 : 𝕜) | _, _ => 0 := by
  have hc : ((Real.cos θ : ℝ) : 𝕜) ^ 2 + ((Real.sin θ : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, angleObs_eq_cos_sin, Matrix.of_apply,
      Real.cos_zero, Real.sin_zero] <;> push_cast <;>
    [linear_combination -hc; ring; ring; linear_combination -hc]

private lemma angleObs_add_mul_sub (θ : ℝ) :
    (angleObs 𝕜 0 + angleObs 𝕜 θ) * (angleObs 𝕜 0 - angleObs 𝕜 θ) =
      (-(2 * Real.sin θ) : ℝ) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => (1 : 𝕜) | 1, 0 => (-1 : 𝕜) | _, _ => 0 := by
  have h1 : (angleObs 𝕜 0 - angleObs 𝕜 θ) * (angleObs 𝕜 0 + angleObs 𝕜 θ) =
      angleObs 𝕜 0 * angleObs 𝕜 θ - angleObs 𝕜 θ * angleObs 𝕜 0 := by
    rw [sub_mul, mul_add, mul_add, angleObs_sq_eq_one 0, angleObs_sq_eq_one θ]; abel
  have h2 : (angleObs 𝕜 0 + angleObs 𝕜 θ) * (angleObs 𝕜 0 - angleObs 𝕜 θ) =
      -((angleObs 𝕜 0 - angleObs 𝕜 θ) * (angleObs 𝕜 0 + angleObs 𝕜 θ)) := by
    rw [add_mul, mul_sub, mul_sub, angleObs_sq_eq_one 0, angleObs_sq_eq_one θ, h1]; abel
  rw [h2, angleObs_zero_sub_mul_add, ← neg_smul]

private lemma angleObs_zero_add_sq (θ : ℝ) :
    (angleObs 𝕜 0 + angleObs 𝕜 θ) * (angleObs 𝕜 0 + angleObs 𝕜 θ) =
      (2 + 2 * Real.cos θ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hc : ((Real.cos θ : ℝ) : 𝕜) ^ 2 + ((Real.sin θ : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, angleObs_eq_cos_sin, Matrix.of_apply, RCLike.real_smul_eq_coe_mul,
      ↓reduceIte, Real.cos_zero, Real.sin_zero] <;> push_cast <;>
    [linear_combination hc; ring; ring; linear_combination hc]

private lemma angleObs_zero_sub_sq (θ : ℝ) :
    (angleObs 𝕜 0 - angleObs 𝕜 θ) * (angleObs 𝕜 0 - angleObs 𝕜 θ) =
      (2 - 2 * Real.cos θ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hc : ((Real.cos θ : ℝ) : 𝕜) ^ 2 + ((Real.sin θ : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, angleObs_eq_cos_sin, Matrix.of_apply, RCLike.real_smul_eq_coe_mul,
      ↓reduceIte, Real.cos_zero, Real.sin_zero] <;> push_cast <;>
    [linear_combination hc; ring; ring; linear_combination hc]

/-- Tsirelson-type algebraic square identity:
`CHSH(φ_A, φ_B)² = 4 • 1 + (4 sin φ_A sin φ_B) • (i σ_y ⊗ i σ_y)`. -/
theorem twoQubitCHSH_mul_self (φA φB : ℝ) :
    twoQubitCHSH 𝕜 φA φB * twoQubitCHSH 𝕜 φA φB =
      (4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) +
        (4 * Real.sin φA * Real.sin φB : ℝ) • twoQubitSigmaYY 𝕜 := by
  let A0 := angleObs 𝕜 0; let A1 := angleObs 𝕜 φA
  let B2 := angleObs 𝕜 0; let B3 := angleObs 𝕜 φB
  let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 1 => (1 : 𝕜) | 1, 0 => (-1 : 𝕜) | _, _ => 0
  have hchsh : twoQubitCHSH 𝕜 φA φB = A1 ⊗ₖ (B2 - B3) - A0 ⊗ₖ (B2 + B3) := by
    rw [twoQubitCHSH_def, generalCHSH_def]; ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
  have h1 : A1 * A0 - A0 * A1 = (-(2 * Real.sin φA) : ℝ) • Y := by
    have ha : (A0 - A1) * (A0 + A1) = A0 * A1 - A1 * A0 := by
      rw [sub_mul, mul_add, mul_add, angleObs_sq_eq_one 0, angleObs_sq_eq_one φA]; abel
    rw [show A1 * A0 - A0 * A1 = -((A0 - A1) * (A0 + A1)) by rw [ha]; abel,
      angleObs_zero_sub_mul_add, ← neg_smul]
  rw [hchsh, sub_mul, mul_sub, mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, angleObs_sq_eq_one φA,
    angleObs_sq_eq_one 0, angleObs_zero_sub_sq, angleObs_zero_add_sq,
    angleObs_zero_sub_mul_add, angleObs_add_mul_sub]
  have hsum1 : (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 - 2 * Real.cos φB : ℝ) •
      (1 : Matrix (Fin 2) (Fin 2) 𝕜)) +
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 + 2 * Real.cos φB : ℝ) •
      (1 : Matrix (Fin 2) (Fin 2) 𝕜)) =
      (4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
    rw [Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.one_kronecker_one, ← add_smul]
    congr 1; ring
  have hsub_kron (X₁ X₂ Z : Matrix (Fin 2) (Fin 2) 𝕜) :
      X₁ ⊗ₖ Z - X₂ ⊗ₖ Z = (X₁ - X₂) ⊗ₖ Z := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
  have hcross : (A1 * A0) ⊗ₖ ((2 * Real.sin φB : ℝ) • Y) +
      (A0 * A1) ⊗ₖ ((-(2 * Real.sin φB) : ℝ) • Y) =
      (-(4 * Real.sin φA * Real.sin φB) : ℝ) • twoQubitSigmaYY 𝕜 := by
    rw [Matrix.kronecker_smul, Matrix.kronecker_smul, neg_smul, ← smul_neg, ← smul_add,
      ← sub_eq_add_neg, hsub_kron, h1, Matrix.smul_kronecker, smul_smul]
    change _ • (Y ⊗ₖ Y) = _ • twoQubitSigmaYY 𝕜; congr 1; ring
  rw [show (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 - 2 * Real.cos φB : ℝ) • 1) -
      (A1 * A0) ⊗ₖ ((2 * Real.sin φB : ℝ) • Y) -
      ((A0 * A1) ⊗ₖ ((-(2 * Real.sin φB) : ℝ) • Y) -
        (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 + 2 * Real.cos φB : ℝ) • 1)) =
      ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 - 2 * Real.cos φB : ℝ) • 1) +
        (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ ((2 + 2 * Real.cos φB : ℝ) • 1)) -
      ((A1 * A0) ⊗ₖ ((2 * Real.sin φB : ℝ) • Y) +
        (A0 * A1) ⊗ₖ ((-(2 * Real.sin φB) : ℝ) • Y)) by abel,
    hsum1, hcross, neg_smul, sub_neg_eq_add]

end TwoQubitCHSHBasic

section FrobeniusTwoQubit

open scoped Matrix.Norms.Frobenius

/-- Exact Frobenius norm of the two-qubit CHSH operator: `‖CHSH(φ_A, φ_B)‖_F = 4`. -/
theorem frobenius_norm_twoQubitCHSH {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB‖ = 4 := by
  have hsq : ‖twoQubitCHSH 𝕜 φA φB‖ ^ 2 = 16 := by
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
      (isHermitian_twoQubitCHSH φA φB).eq, twoQubitCHSH_mul_self, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_twoQubitSigmaYY, smul_zero, add_zero,
      Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    norm_num [RCLike.smul_re]
  nlinarith [norm_nonneg (twoQubitCHSH 𝕜 φA φB)]

end FrobeniusTwoQubit

section OpNormTwoQubit

open scoped Matrix.Norms.L2Operator

/-- Exact spectral norm of the two-qubit CHSH operator:
`‖CHSH(φ_A, φ_B)‖_op = 2 √(1 + |sin φ_A sin φ_B|)`. -/
theorem l2_opNorm_twoQubitCHSH {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB‖ = 2 * Real.sqrt (1 + |Real.sin φA * Real.sin φB|) := by
  let M := twoQubitCHSH 𝕜 φA φB; let a : ℝ := 4; let c : ℝ := 4 * Real.sin φA * Real.sin φB
  have hMsq : Mᴴ * M = a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) +
      c • twoQubitSigmaYY 𝕜 := by
    rw [(isHermitian_twoQubitCHSH φA φB).eq]; exact twoQubitCHSH_mul_self φA φB
  have hmax : IsGreatest (spectrum ℝ (Mᴴ * M)) (‖M‖ ^ 2) :=
    Matrix.isGreatest_spectrum_conjTranspose_mul_self M
  have hub : ∀ μ ∈ spectrum ℝ (Mᴴ * M), μ ≤ a + |c| := by
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
    have hcom : ((a - μ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)) *
          (c • twoQubitSigmaYY 𝕜) =
        (c • twoQubitSigmaYY 𝕜) *
          ((a - μ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, one_mul, mul_comm c]
    have hprod : ((a - μ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) +
          c • twoQubitSigmaYY 𝕜) *
        ((a - μ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) -
          c • twoQubitSigmaYY 𝕜) =
        (((a - μ) ^ 2 - c ^ 2 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
      rw [add_mul, mul_sub, mul_sub, hcom, sub_add_sub_cancel, smul_mul_smul_comm,
        smul_mul_smul_comm, one_mul, twoQubitSigmaYY_mul_self, ← sq, ← sq, ← sub_smul]
    have hdiff_eq : Mᴴ * M - μ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) =
        (a - μ : ℝ) • 1 + c • twoQubitSigmaYY 𝕜 := by rw [hMsq, sub_smul]; abel
    by_contra hlt; push Not at hlt
    have hcoef_pos : 0 < (μ - a) ^ 2 - c ^ 2 := by
      have h1 : |c| < μ - a := by linarith
      nlinarith [sq_abs c, abs_nonneg c]
    have hcoef_ne : ((a - μ) ^ 2 - c ^ 2 : ℝ) ≠ 0 := by
      have : (a - μ) ^ 2 = (μ - a) ^ 2 := by ring
      linarith
    have hunit : IsUnit ((((a - μ) ^ 2 - c ^ 2 : ℝ)) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)).det := by
      rw [@RCLike.real_smul_eq_coe_smul 𝕜, Matrix.det_smul, Matrix.det_one, mul_one]
      have hk : ((((a - μ) ^ 2 - c ^ 2 : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast hcoef_ne
      exact (IsUnit.mk0 _ hk).pow _
    rw [← hprod, Matrix.det_mul] at hunit
    have hneg_unit : IsUnit (μ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) - Mᴴ * M).det := by
      rw [show μ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) - Mᴴ * M =
        -((a - μ : ℝ) • 1 + c • twoQubitSigmaYY 𝕜) by rw [← hdiff_eq]; abel,
        Matrix.det_neg, Fintype.card_prod, Fintype.card_fin]
      simpa using isUnit_of_mul_isUnit_left hunit
    exact hμ hneg_unit
  obtain ⟨vPlus, vMinus, hvP0, hvM0, hvP, hvM⟩ := twoQubitSigmaYY_eigen_witness (𝕜 := 𝕜)
  have hmem_eig (s : ℝ) (v : Fin 2 × Fin 2 → 𝕜) (hv0 : v ≠ 0)
      (hv : twoQubitSigmaYY 𝕜 *ᵥ v = s • v) : a + s * c ∈ spectrum ℝ (Mᴴ * M) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    intro hdet; obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hker : ((a + s * c : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) - Mᴴ * M) *ᵥ v =
        0 := by
      simp only [Matrix.sub_mulVec, hMsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hv, smul_smul]
      rw [← add_smul, mul_comm c s, sub_self]
    have h0 := congrArg (u.inv *ᵥ ·) hker
    rw [Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact hv0 h0
  have hmem_abs : a + |c| ∈ spectrum ℝ (Mᴴ * M) := by
    rcases le_or_gt 0 c with hc | hc
    · simpa [abs_of_nonneg hc] using hmem_eig 1 vPlus hvP0 (by simpa using hvP)
    · simpa [abs_of_neg hc, ← sub_eq_add_neg] using
        hmem_eig (-1) vMinus hvM0 (by simpa using hvM)
  have hsq_eq : ‖M‖ ^ 2 = a + |c| := le_antisymm (hub _ hmax.1) (hmax.2 hmem_abs)
  have hc_eq : |c| = 4 * |Real.sin φA * Real.sin φB| := by
    rw [show c = 4 * (Real.sin φA * Real.sin φB) by ring, abs_mul, abs_of_pos (by norm_num)]
  have hnorm_sq : ‖M‖ ^ 2 = 4 * (1 + |Real.sin φA * Real.sin φB|) := by linarith
  rw [← Real.sqrt_sq (norm_nonneg M), hnorm_sq, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Universal Tsirelson upper bound: `‖twoQubitCHSH 𝕜 φA φB‖_op ≤ 2 √2`. -/
theorem l2_opNorm_twoQubitCHSH_le {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB‖ ≤ 2 * Real.sqrt 2 := by
  rw [l2_opNorm_twoQubitCHSH]
  have hsin : |Real.sin φA * Real.sin φB| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one φA, Real.abs_sin_le_one φB,
      abs_nonneg (Real.sin φA), abs_nonneg (Real.sin φB)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- Every two-qubit density matrix satisfies `|Re Tr(ρ CHSH(φ_A, φ_B))| ≤ 2 √2`. -/
theorem abs_re_trace_mul_twoQubitCHSH_le {𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix) (φA φB : ℝ) :
    |RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace| ≤ 2 * Real.sqrt 2 := by
  have htr : ρ.traceNorm = 1 := by rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]
  rw [abs_le]; constructor
  · have h1 := re_trace_mul_le_l2_opNorm_mul_traceNorm (-twoQubitCHSH 𝕜 φA φB) ρ
    rw [Matrix.trace_mul_comm, Matrix.mul_neg, Matrix.trace_neg, map_neg, norm_neg, htr,
      mul_one] at h1
    linarith [l2_opNorm_twoQubitCHSH_le (𝕜 := 𝕜) φA φB]
  · have h1 := re_trace_mul_le_l2_opNorm_mul_traceNorm (twoQubitCHSH 𝕜 φA φB) ρ
    rw [Matrix.trace_mul_comm, htr, mul_one] at h1
    exact h1.trans (l2_opNorm_twoQubitCHSH_le (𝕜 := 𝕜) φA φB)

end OpNormTwoQubit

/-! ### 4. Explicit `±2 √2` eigenstates and two-qubit feasibility on `[-2√2, 2√2]` -/

section TwoQubitFeasibility

private def tsirelsonVecPlus (𝕜 : Type*) [RCLike 𝕜] : Fin 2 × Fin 2 → 𝕜 := fun
  | (0, 0) | (1, 1) => ((Real.sqrt 2 - 1 : ℝ) : 𝕜) | (0, 1) => -1 | (1, 0) => 1

private def tsirelsonVecMinus (𝕜 : Type*) [RCLike 𝕜] : Fin 2 × Fin 2 → 𝕜 := fun
  | (0, 0) | (1, 1) => ((Real.sqrt 2 + 1 : ℝ) : 𝕜) | (0, 1) => 1 | (1, 0) => -1

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma tsirelsonVecPlus_mulVec :
    twoQubitCHSH 𝕜 (Real.pi / 2) (Real.pi / 2) *ᵥ tsirelsonVecPlus 𝕜 =
      (2 * Real.sqrt 2 : ℝ) • tsirelsonVecPlus 𝕜 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : 𝕜) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, dotProduct,
      twoQubitCHSH_apply, tsirelsonVecPlus, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Pi.smul_apply, RCLike.real_smul_eq_coe_mul] <;>
    push_cast <;> ring_nf
  all_goals simp only [hsq2]; ring

private lemma tsirelsonVecMinus_mulVec :
    twoQubitCHSH 𝕜 (Real.pi / 2) (Real.pi / 2) *ᵥ tsirelsonVecMinus 𝕜 =
      (-(2 * Real.sqrt 2) : ℝ) • tsirelsonVecMinus 𝕜 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : 𝕜) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, dotProduct,
      twoQubitCHSH_apply, tsirelsonVecMinus, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Pi.smul_apply, RCLike.real_smul_eq_coe_mul] <;>
    push_cast <;> ring_nf
  all_goals simp only [hsq2]; ring

private lemma pureKet_isDensityMatrix {n : Type*} [Fintype n] (v : n → 𝕜) {c : ℝ}
    (hc : 0 < c) (hnorm : (star v ⬝ᵥ v) = ((c : ℝ) : 𝕜)) :
    (c⁻¹ • Matrix.vecMulVec v (star v)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · exact (Matrix.posSemidef_vecMulVec_self_star v).smul (inv_nonneg.mpr hc.le)
  · rw [Matrix.trace_smul, show Matrix.trace (Matrix.vecMulVec v (star v)) = star v ⬝ᵥ v from by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm],
      hnorm, RCLike.real_smul_eq_coe_mul, ← map_mul, inv_mul_cancel₀ hc.ne', map_one]

/-- Every CHSH score `S ∈ [-2√2, 2√2]` is attained by a two-qubit density matrix at the
canonical angles `(π / 2, π / 2)`. -/
theorem exists_isDensityMatrix_twoQubitCHSH_eq {S : ℝ}
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH 𝕜 (Real.pi / 2) (Real.pi / 2)).trace = S := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : 𝕜) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  let cPlus : ℝ := 8 - 4 * Real.sqrt 2; let cMinus : ℝ := 8 + 4 * Real.sqrt 2
  have hcPlus_pos : 0 < cPlus := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hcMinus_pos : 0 < cMinus := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); linarith
  have hnormPlus : star (tsirelsonVecPlus 𝕜) ⬝ᵥ tsirelsonVecPlus 𝕜 = ((cPlus : ℝ) : 𝕜) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, tsirelsonVecPlus,
      Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
    dsimp [cPlus]; push_cast; ring_nf; simp [hsq2]; ring
  have hnormMinus : star (tsirelsonVecMinus 𝕜) ⬝ᵥ tsirelsonVecMinus 𝕜 = ((cMinus : ℝ) : 𝕜) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, tsirelsonVecMinus,
      Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
    dsimp [cMinus]; push_cast; ring_nf; simp [hsq2]; ring
  let ρPlus := cPlus⁻¹ • Matrix.vecMulVec (tsirelsonVecPlus 𝕜) (star (tsirelsonVecPlus 𝕜))
  let ρMinus := cMinus⁻¹ • Matrix.vecMulVec (tsirelsonVecMinus 𝕜) (star (tsirelsonVecMinus 𝕜))
  let M := twoQubitCHSH 𝕜 (Real.pi / 2) (Real.pi / 2)
  have hscore (v : Fin 2 × Fin 2 → 𝕜) {c lam : ℝ} (hc : c ≠ 0) (hn : star v ⬝ᵥ v = ((c : ℝ) : 𝕜))
      (heig : M *ᵥ v = lam • v) :
      RCLike.re ((c⁻¹ • Matrix.vecMulVec v (star v)) * M).trace = lam := by
    have htr : (Matrix.vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [Matrix.smul_mul, Matrix.trace_smul, htr, heig, dotProduct_smul, hn,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, ← map_mul, ← map_mul,
      RCLike.ofReal_re]
    field_simp [hc]
  have hrt2_pos : 0 < 2 * Real.sqrt 2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  let t : ℝ := (S + 2 * Real.sqrt 2) / (4 * Real.sqrt 2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hS.1]) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hS.2])
  refine ⟨t • ρPlus + (1 - t) • ρMinus, Matrix.convex_setOf_isDensityMatrix
    (pureKet_isDensityMatrix _ hcPlus_pos hnormPlus)
    (pureKet_isDensityMatrix _ hcMinus_pos hnormMinus) ht0 (sub_nonneg.mpr ht1) (by ring), ?_⟩
  rw [add_mul, Matrix.trace_add, show (t • ρPlus) * M = t • (ρPlus * M) from
      Matrix.smul_mul _ _ _,
    show ((1 - t) • ρMinus) * M = (1 - t) • (ρMinus * M) from Matrix.smul_mul _ _ _,
    Matrix.trace_smul, Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re,
    hscore _ hcPlus_pos.ne' hnormPlus tsirelsonVecPlus_mulVec,
    hscore _ hcMinus_pos.ne' hnormMinus tsirelsonVecMinus_mulVec]
  dsimp [t]; field_simp [hrt2_pos.ne']; ring

end TwoQubitFeasibility

end Papers.arxiv_2508_12938

end
