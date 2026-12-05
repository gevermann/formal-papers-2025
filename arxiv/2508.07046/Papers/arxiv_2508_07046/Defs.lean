module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shared Definitions for Geometry-Controlled Bell Revivals (`arXiv:2508.07046v2`)

Core definitions and API lemmas for the single-excitation two-qubit density matrix,
collective symmetric/antisymmetric amplitudes, binary entropy in bits, Lorentzian bath
spectral density, four-mode pseudomode evolution matrix `M(φ)`, energy-dependent Schur
self-energy `Σ(z, φ)`, dark-branch decay prefactor `Λ₀`, and Bernoulli survival probability.

Qubit computational basis convention on `Fin 2`: index `0` denotes the ground state
`|g⟩` and index `1` denotes the excited state `|e⟩`, so on `Fin 2 × Fin 2` we have
`(1, 1) = |ee⟩`, `(1, 0) = |eg⟩`, `(0, 1) = |ge⟩`, and `(0, 0) = |gg⟩`.

## Main declarations
- `singleExcitationState`: reduced two-qubit density matrix `ρ_{AB}` in the
  single-excitation sector.
- `symAmp`, `antisymAmp`: collective symmetric and antisymmetric qubit amplitudes.
- `binEntropyBits`: binary Shannon entropy `h(x)` in bits (`log₂`).
- `lorentzianSpectralDensity`: Lorentzian bath spectral density `J_L(ω)`.
- `fourModeMatrix`, `qubitBlockMatrix`, `couplingBlockMatrix`, `sensorBlockMatrix`,
  `bathBlockMatrix`: four-mode pseudomode evolution matrix `M(φ)` and its `2 × 2` blocks.
- `fourModeSelfEnergy`, `darkDecayPrefactor`: on-shell self-energy and near-node decay rate
  prefactor `Λ₀`.
- `bernoulliSurvivalProb`, `singleShotFisherInfo`: dark-state survival probability and
  single-shot Bernoulli Fisher information.

## Source correspondence
- `Manuscript.tex` lines 88–98, 111–116, 176–224, 379–395, 491–496, 582–615, 721–733,
  791–798, 845–916 (`arXiv:2508.07046v2`).
-/

namespace Papers.arxiv_2508_07046

open Complex
open scoped ComplexOrder

public section

/-- Two-qubit reduced density matrix `ρ_{AB}` in the single-excitation sector with excited
qubit amplitudes `α₁` (on `|eg⟩`) and `α₂` (on `|ge⟩`), and residual bath population
`1 - ‖α₁‖^2 - ‖α₂‖^2` (on `|gg⟩`). On `Fin 2`, `0` represents `|g⟩` and `1` represents
`|e⟩`. -/
@[expose] noncomputable def singleExcitationState (α₁ α₂ : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = (1, 0) ∧ j = (1, 0) then ((‖α₁‖ ^ 2 : ℝ) : ℂ)
    else if i = (1, 0) ∧ j = (0, 1) then α₁ * star α₂
    else if i = (0, 1) ∧ j = (1, 0) then α₂ * star α₁
    else if i = (0, 1) ∧ j = (0, 1) then ((‖α₂‖ ^ 2 : ℝ) : ℂ)
    else if i = (0, 0) ∧ j = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
    else 0

theorem singleExcitationState_def (α₁ α₂ : ℂ) :
    singleExcitationState α₁ α₂ =
      Matrix.of fun i j ↦
        if i = (1, 0) ∧ j = (1, 0) then ((‖α₁‖ ^ 2 : ℝ) : ℂ)
        else if i = (1, 0) ∧ j = (0, 1) then α₁ * star α₂
        else if i = (0, 1) ∧ j = (1, 0) then α₂ * star α₁
        else if i = (0, 1) ∧ j = (0, 1) then ((‖α₂‖ ^ 2 : ℝ) : ℂ)
        else if i = (0, 0) ∧ j = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
        else 0 := rfl

@[simp]
theorem singleExcitationState_apply (α₁ α₂ : ℂ) (i j : Fin 2 × Fin 2) :
    singleExcitationState α₁ α₂ i j =
      if i = (1, 0) ∧ j = (1, 0) then ((‖α₁‖ ^ 2 : ℝ) : ℂ)
      else if i = (1, 0) ∧ j = (0, 1) then α₁ * star α₂
      else if i = (0, 1) ∧ j = (1, 0) then α₂ * star α₁
      else if i = (0, 1) ∧ j = (0, 1) then ((‖α₂‖ ^ 2 : ℝ) : ℂ)
      else if i = (0, 0) ∧ j = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
      else 0 := rfl

@[simp]
theorem singleExcitationState_isHermitian (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).IsHermitian := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.conjTranspose_apply, mul_comm]

@[simp]
theorem singleExcitationState_trace (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    singleExcitationState_apply]
  norm_num

theorem singleExcitationState_posSemidef {α₁ α₂ : ℂ} (h : ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 ≤ 1) :
    (singleExcitationState α₁ α₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (singleExcitationState_isHermitian α₁ α₂)
    fun x ↦ ?_
  have hsum :
      star x ⬝ᵥ (singleExcitationState α₁ α₂).mulVec x =
        ((‖x (1, 0)‖ ^ 2 * ‖α₁‖ ^ 2 : ℝ) : ℂ) +
        (star (x (1, 0)) * (α₁ * star α₂) * x (0, 1) +
         star (x (0, 1)) * (α₂ * star α₁) * x (1, 0)) +
        ((‖x (0, 1)‖ ^ 2 * ‖α₂‖ ^ 2 : ℝ) : ℂ) +
        ((‖x (0, 0)‖ ^ 2 * (1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2) : ℝ) : ℂ) := by
    have hx10 : star (x (1, 0)) * x (1, 0) = ((‖x (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hx01 : star (x (0, 1)) * x (0, 1) = ((‖x (0, 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hx00 : star (x (0, 0)) * x (0, 0) = ((‖x (0, 0)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      singleExcitationState_apply, Pi.star_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one,
      one_ne_zero, and_false, and_true, ↓reduceIte]
    calc
      _ = (star (x (1, 0)) * x (1, 0)) * ((‖α₁‖ ^ 2 : ℝ) : ℂ) +
          (star (x (1, 0)) * (α₁ * star α₂) * x (0, 1) +
           star (x (0, 1)) * (α₂ * star α₁) * x (1, 0)) +
          (star (x (0, 1)) * x (0, 1)) * ((‖α₂‖ ^ 2 : ℝ) : ℂ) +
          (star (x (0, 0)) * x (0, 0)) * ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = _ := by rw [hx10, hx01, hx00]; push_cast; ring
  have hsq :
      (star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂) *
        star (star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂) =
      ((‖x (1, 0)‖ ^ 2 * ‖α₁‖ ^ 2 : ℝ) : ℂ) +
        (star (x (1, 0)) * (α₁ * star α₂) * x (0, 1) +
         star (x (0, 1)) * (α₂ * star α₁) * x (1, 0)) +
        ((‖x (0, 1)‖ ^ 2 * ‖α₂‖ ^ 2 : ℝ) : ℂ) := by
    have hx10 : star (x (1, 0)) * x (1, 0) = ((‖x (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hx01 : star (x (0, 1)) * x (0, 1) = ((‖x (0, 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have ha1 : α₁ * star α₁ = ((‖α₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    have ha2 : α₂ * star α₂ = ((‖α₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    simp only [star_add, star_mul, star_star]
    calc
      (star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂) *
          (star α₁ * x (1, 0) + star α₂ * x (0, 1))
          = (star (x (1, 0)) * x (1, 0)) * (α₁ * star α₁) +
            (star (x (1, 0)) * (α₁ * star α₂) * x (0, 1) +
             star (x (0, 1)) * (α₂ * star α₁) * x (1, 0)) +
            (star (x (0, 1)) * x (0, 1)) * (α₂ * star α₂) := by ring
      _ = _ := by rw [hx10, hx01, ha1, ha2]; push_cast; ring
  rw [hsum, ← hsq]
  have h1 : (0 : ℝ) ≤ ‖star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂‖ ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ ‖x (0, 0)‖ ^ 2 * (1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hre : ((star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂) *
      star (star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂)) =
      ((‖star (x (1, 0)) * α₁ + star (x (0, 1)) * α₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [hre, ← Complex.ofReal_add]
  exact_mod_cast add_nonneg h1 h2

theorem singleExcitationState_isDensityMatrix {α₁ α₂ : ℂ} (h : ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 ≤ 1) :
    (singleExcitationState α₁ α₂).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨singleExcitationState_posSemidef h, singleExcitationState_trace α₁ α₂⟩

/-- Symmetric collective qubit amplitude `s = (α₁ + α₂) / √2`. -/
@[expose] noncomputable def symAmp (α₁ α₂ : ℂ) : ℂ :=
  (α₁ + α₂) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem symAmp_def (α₁ α₂ : ℂ) :
    symAmp α₁ α₂ = (α₁ + α₂) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- Antisymmetric collective qubit amplitude `a = (α₁ - α₂) / √2`. -/
@[expose] noncomputable def antisymAmp (α₁ α₂ : ℂ) : ℂ :=
  (α₁ - α₂) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem antisymAmp_def (α₁ α₂ : ℂ) :
    antisymAmp α₁ α₂ = (α₁ - α₂) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- Excited amplitude `α₁ = (s + a) / √2` reconstructed from collective amplitudes. -/
@[expose] noncomputable def alphaOne (s a : ℂ) : ℂ :=
  (s + a) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem alphaOne_def (s a : ℂ) :
    alphaOne s a = (s + a) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- Excited amplitude `α₂ = (s - a) / √2` reconstructed from collective amplitudes. -/
@[expose] noncomputable def alphaTwo (s a : ℂ) : ℂ :=
  (s - a) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem alphaTwo_def (s a : ℂ) :
    alphaTwo s a = (s - a) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl

private lemma sqrt_two_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

@[simp]
theorem alphaOne_symAmp_antisymAmp (α₁ α₂ : ℂ) :
    alphaOne (symAmp α₁ α₂) (antisymAmp α₁ α₂) = α₁ := by
  rw [alphaOne_def, symAmp_def, antisymAmp_def]
  field_simp [sqrt_two_ne_zero_complex]
  rw [sqrt_two_sq_complex]
  ring

@[simp]
theorem alphaTwo_symAmp_antisymAmp (α₁ α₂ : ℂ) :
    alphaTwo (symAmp α₁ α₂) (antisymAmp α₁ α₂) = α₂ := by
  rw [alphaTwo_def, symAmp_def, antisymAmp_def]
  field_simp [sqrt_two_ne_zero_complex]
  rw [sqrt_two_sq_complex]
  ring

@[simp]
theorem symAmp_alphaOne_alphaTwo (s a : ℂ) :
    symAmp (alphaOne s a) (alphaTwo s a) = s := by
  rw [symAmp_def, alphaOne_def, alphaTwo_def]
  field_simp [sqrt_two_ne_zero_complex]
  rw [sqrt_two_sq_complex]
  ring

@[simp]
theorem antisymAmp_alphaOne_alphaTwo (s a : ℂ) :
    antisymAmp (alphaOne s a) (alphaTwo s a) = a := by
  rw [antisymAmp_def, alphaOne_def, alphaTwo_def]
  field_simp [sqrt_two_ne_zero_complex]
  rw [sqrt_two_sq_complex]
  ring

theorem normSq_symAmp_add_antisymAmp (α₁ α₂ : ℂ) :
    ‖symAmp α₁ α₂‖ ^ 2 + ‖antisymAmp α₁ α₂‖ ^ 2 = ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 := by
  rw [symAmp_def, antisymAmp_def, norm_div, norm_div, div_pow, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem normSq_alphaOne_add_alphaTwo (s a : ℂ) :
    ‖alphaOne s a‖ ^ 2 + ‖alphaTwo s a‖ ^ 2 = ‖s‖ ^ 2 + ‖a‖ ^ 2 := by
  have h := normSq_symAmp_add_antisymAmp (alphaOne s a) (alphaTwo s a)
  rw [symAmp_alphaOne_alphaTwo, antisymAmp_alphaOne_alphaTwo] at h
  exact h.symm

/-- Binary Shannon entropy `h(x) = -x log₂ x - (1 - x) log₂(1 - x)` measured in bits. -/
@[expose] noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

theorem binEntropyBits_def (x : ℝ) :
    binEntropyBits x = Real.binEntropy x / Real.log 2 := rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

@[simp]
theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  rw [one_div, binEntropyBits_two_inv]

theorem binEntropyBits_one_sub (x : ℝ) : binEntropyBits (1 - x) = binEntropyBits x := by
  rw [binEntropyBits_def, Real.binEntropy_one_sub, ← binEntropyBits_def]

theorem binEntropyBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binEntropyBits x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg (by norm_num))

theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 := by
  rw [binEntropyBits_def, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

theorem binEntropyBits_eq_one_iff (x : ℝ) : binEntropyBits x = 1 ↔ x = 1 / 2 := by
  rw [binEntropyBits_def, div_eq_one_iff_eq (Real.log_pos (by norm_num)).ne',
    Real.binEntropy_eq_log_two, one_div]

theorem binEntropyBits_eq_zero_iff (x : ℝ) : binEntropyBits x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [binEntropyBits_def, div_eq_zero_iff]
  simpa [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using Real.binEntropy_eq_zero (p := x)

/-- Lorentzian bath spectral density `J_L(ω) = γ λ^2 / ((ω - ω₀)^2 + λ^2)`. -/
@[expose] noncomputable def lorentzianSpectralDensity (ω₀ γ lam ω : ℝ) : ℝ :=
  γ * lam ^ 2 / ((ω - ω₀) ^ 2 + lam ^ 2)

theorem lorentzianSpectralDensity_def (ω₀ γ lam ω : ℝ) :
    lorentzianSpectralDensity ω₀ γ lam ω = γ * lam ^ 2 / ((ω - ω₀) ^ 2 + lam ^ 2) := rfl

theorem lorentzianSpectralDensity_nonneg {ω₀ γ lam ω : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ lorentzianSpectralDensity ω₀ γ lam ω := by
  rw [lorentzianSpectralDensity_def]
  positivity

@[simp]
theorem lorentzianSpectralDensity_at_resonance (ω₀ γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    lorentzianSpectralDensity ω₀ γ lam ω₀ = γ := by
  rw [lorentzianSpectralDensity_def]
  simp [hlam]

theorem lorentzianSpectralDensity_le_peak {ω₀ γ lam ω : ℝ} (hγ : 0 ≤ γ) (hlam : lam ≠ 0) :
    lorentzianSpectralDensity ω₀ γ lam ω ≤ γ := by
  rw [lorentzianSpectralDensity_def, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ω - ω₀)]

/-- Unperturbed `2 × 2` qubit Hamiltonian block `A(φ) = diag(-i(ω₀ + J), -i(ω₀ - J))`. -/
@[expose] noncomputable def qubitBlockMatrix (ω₀ J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![-I * ((ω₀ + J : ℝ) : ℂ), -I * ((ω₀ - J : ℝ) : ℂ)]

theorem qubitBlockMatrix_def (ω₀ J : ℝ) :
    qubitBlockMatrix ω₀ J =
      Matrix.diagonal ![-I * ((ω₀ + J : ℝ) : ℂ), -I * ((ω₀ - J : ℝ) : ℂ)] := rfl

@[simp]
theorem qubitBlockMatrix_apply (ω₀ J : ℝ) (i j : Fin 2) :
    qubitBlockMatrix ω₀ J i j =
      if i = j then
        (if i = 0 then -I * ((ω₀ + J : ℝ) : ℂ) else -I * ((ω₀ - J : ℝ) : ℂ))
      else 0 := by
  rw [qubitBlockMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

/-- System-pseudomode coupling block `B(φ)` in the four-mode evolution matrix. -/
@[expose] noncomputable def couplingBlockMatrix (g φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ)
       else -(g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ))
    else
      (if j = 0 then (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ)
       else 2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ))

theorem couplingBlockMatrix_def (g φ : ℝ) :
    couplingBlockMatrix g φ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ)
           else -(g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ))
        else
          (if j = 0 then (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ)
           else 2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ)) := rfl

@[simp]
theorem couplingBlockMatrix_apply (g φ : ℝ) (i j : Fin 2) :
    couplingBlockMatrix g φ i j =
      if i = 0 then
        (if j = 0 then 2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ)
         else -(g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ))
      else
        (if j = 0 then (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ)
         else 2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ)) := rfl

/-- Qubit-to-pseudomode coupling block `C = i g I₂`. -/
@[expose] noncomputable def sensorBlockMatrix (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I * (g : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem sensorBlockMatrix_def (g : ℝ) :
    sensorBlockMatrix g = (I * (g : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp]
theorem sensorBlockMatrix_apply (g : ℝ) (i j : Fin 2) :
    sensorBlockMatrix g i j = if i = j then I * (g : ℂ) else 0 := by
  rw [sensorBlockMatrix_def]
  simp [Matrix.one_apply]

/-- Bath pseudomode block `D = (-λ + i ω₀) I₂`. -/
@[expose] noncomputable def bathBlockMatrix (ω₀ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(lam : ℂ) + I * (ω₀ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem bathBlockMatrix_def (ω₀ lam : ℝ) :
    bathBlockMatrix ω₀ lam = (-(lam : ℂ) + I * (ω₀ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp]
theorem bathBlockMatrix_apply (ω₀ lam : ℝ) (i j : Fin 2) :
    bathBlockMatrix ω₀ lam i j = if i = j then -(lam : ℂ) + I * (ω₀ : ℂ) else 0 := by
  rw [bathBlockMatrix_def]
  simp [Matrix.one_apply]

/-- Equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4` indexing the qubit and pseudomode blocks. -/
@[expose] def fourModeSplitEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  (finSumFinEquiv (m := 2) (n := 2))

theorem fourModeSplitEquiv_def :
    fourModeSplitEquiv = (finSumFinEquiv (m := 2) (n := 2)) := rfl

/-- Four-mode continuum-limit pseudomode evolution matrix `M(φ)` acting on
`[s(t), a(t), β(t), α(t)]ᵀ`, where `φ = k₀ d`. -/
@[expose] noncomputable def fourModeMatrix (ω₀ J g lam φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.fromBlocks (qubitBlockMatrix ω₀ J) (couplingBlockMatrix g φ)
    (sensorBlockMatrix g) (bathBlockMatrix ω₀ lam)).submatrix
    fourModeSplitEquiv.symm fourModeSplitEquiv.symm

theorem fourModeMatrix_def (ω₀ J g lam φ : ℝ) :
    fourModeMatrix ω₀ J g lam φ =
      (Matrix.fromBlocks (qubitBlockMatrix ω₀ J) (couplingBlockMatrix g φ)
        (sensorBlockMatrix g) (bathBlockMatrix ω₀ lam)).submatrix
        fourModeSplitEquiv.symm fourModeSplitEquiv.symm := rfl

theorem fourModeMatrix_submatrix_splitEquiv (ω₀ J g lam φ : ℝ) :
    (fourModeMatrix ω₀ J g lam φ).submatrix fourModeSplitEquiv fourModeSplitEquiv =
      Matrix.fromBlocks (qubitBlockMatrix ω₀ J) (couplingBlockMatrix g φ)
        (sensorBlockMatrix g) (bathBlockMatrix ω₀ lam) := by
  rw [fourModeMatrix_def, Matrix.submatrix_submatrix]
  simp

/-- Energy-dependent self-energy matrix `Σ(z, φ) = B(φ)(D - z I₂)⁻¹ C`. -/
@[expose] noncomputable def fourModeSelfEnergy (ω₀ g lam φ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((g : ℂ) ^ 2 / (z + (lam : ℂ) - I * (ω₀ : ℂ))) •
    Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then ((2 * Real.cos φ ^ 2 : ℝ) : ℂ) else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
      else
        (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ) else ((2 * Real.sin φ ^ 2 : ℝ) : ℂ))

theorem fourModeSelfEnergy_def (ω₀ g lam φ : ℝ) (z : ℂ) :
    fourModeSelfEnergy ω₀ g lam φ z =
      ((g : ℂ) ^ 2 / (z + (lam : ℂ) - I * (ω₀ : ℂ))) •
        Matrix.of fun i j ↦
          if i = 0 then
            (if j = 0 then ((2 * Real.cos φ ^ 2 : ℝ) : ℂ) else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
          else
            (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ)
             else ((2 * Real.sin φ ^ 2 : ℝ) : ℂ)) := rfl

@[simp]
theorem fourModeSelfEnergy_apply (ω₀ g lam φ : ℝ) (z : ℂ) (i j : Fin 2) :
    fourModeSelfEnergy ω₀ g lam φ z i j =
      ((g : ℂ) ^ 2 / (z + (lam : ℂ) - I * (ω₀ : ℂ))) *
        if i = 0 then
          (if j = 0 then ((2 * Real.cos φ ^ 2 : ℝ) : ℂ) else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
        else
          (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ)
           else ((2 * Real.sin φ ^ 2 : ℝ) : ℂ)) := rfl

/-- Dimensionless-in-displacement quadratic dark-state decay prefactor `Λ₀`:
`2 g^2 J^2 λ / (J^2 λ^2 + (g^2 + 2 J ω₀ - J^2)^2)`. -/
@[expose] noncomputable def darkDecayPrefactor (ω₀ J g lam : ℝ) : ℝ :=
  2 * g ^ 2 * J ^ 2 * lam / (J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2)

theorem darkDecayPrefactor_def (ω₀ J g lam : ℝ) :
    darkDecayPrefactor ω₀ J g lam =
      2 * g ^ 2 * J ^ 2 * lam / (J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2) := rfl

theorem darkDecayPrefactor_nonneg (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ darkDecayPrefactor ω₀ J g lam := by
  rw [darkDecayPrefactor_def]
  positivity

/-- Static (`z = 0`) Schur-complement decay prefactor quoted for comparison in Appendix C.3:
`2 g^2 J^2 λ / (J^2 λ^2 + (g^2 + J ω₀)^2)`. -/
@[expose] noncomputable def staticDarkDecayPrefactor (ω₀ J g lam : ℝ) : ℝ :=
  2 * g ^ 2 * J ^ 2 * lam / (J ^ 2 * lam ^ 2 + (g ^ 2 + J * ω₀) ^ 2)

theorem staticDarkDecayPrefactor_def (ω₀ J g lam : ℝ) :
    staticDarkDecayPrefactor ω₀ J g lam =
      2 * g ^ 2 * J ^ 2 * lam / (J ^ 2 * lam ^ 2 + (g ^ 2 + J * ω₀) ^ 2) := rfl

/-- Dark-state survival probability `P_s(δd) = exp(-Λ₀ T_int (k₀ δd)^2)` over interrogation
duration `T_int`. -/
@[expose] noncomputable def bernoulliSurvivalProb (lam₀ Tint k₀ δd : ℝ) : ℝ :=
  Real.exp (-(lam₀ * Tint * (k₀ * δd) ^ 2))

theorem bernoulliSurvivalProb_def (lam₀ Tint k₀ δd : ℝ) :
    bernoulliSurvivalProb lam₀ Tint k₀ δd = Real.exp (-(lam₀ * Tint * (k₀ * δd) ^ 2)) := rfl

theorem bernoulliSurvivalProb_pos (lam₀ Tint k₀ δd : ℝ) :
    0 < bernoulliSurvivalProb lam₀ Tint k₀ δd :=
  Real.exp_pos _

theorem bernoulliSurvivalProb_le_one {lam₀ Tint : ℝ} (hlam : 0 ≤ lam₀) (hT : 0 ≤ Tint)
    (k₀ δd : ℝ) : bernoulliSurvivalProb lam₀ Tint k₀ δd ≤ 1 := by
  rw [bernoulliSurvivalProb_def, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- Exact single-shot Bernoulli Fisher information `I₁(δd)` for estimating displacement `δd`
from dark-branch survival probability `P_s(δd)`. -/
@[expose] noncomputable def singleShotFisherInfo (lam₀ Tint k₀ δd : ℝ) : ℝ :=
  4 * lam₀ ^ 2 * Tint ^ 2 * k₀ ^ 4 * δd ^ 2 * bernoulliSurvivalProb lam₀ Tint k₀ δd /
    (1 - bernoulliSurvivalProb lam₀ Tint k₀ δd)

theorem singleShotFisherInfo_def (lam₀ Tint k₀ δd : ℝ) :
    singleShotFisherInfo lam₀ Tint k₀ δd =
      4 * lam₀ ^ 2 * Tint ^ 2 * k₀ ^ 4 * δd ^ 2 * bernoulliSurvivalProb lam₀ Tint k₀ δd /
        (1 - bernoulliSurvivalProb lam₀ Tint k₀ δd) := rfl

/-- Closed-form maximal CHSH Bell parameter
`S_max(P₁, P₂) = 2 √(4 P₁ P₂ + max(4 P₁ P₂, (1 - 2 P₁ - 2 P₂)²))`
for the single-excitation two-qubit state (`Manuscript.tex`, Eq. `eq:SmaxPiecewise`). -/
@[expose] noncomputable def singleExcitationSmax (P₁ P₂ : ℝ) : ℝ :=
  2 * Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2))

theorem singleExcitationSmax_def (P₁ P₂ : ℝ) :
    singleExcitationSmax P₁ P₂ =
      2 * Real.sqrt (4 * P₁ * P₂ + max (4 * P₁ * P₂) ((1 - 2 * P₁ - 2 * P₂) ^ 2)) := rfl

end

end Papers.arxiv_2508_07046
