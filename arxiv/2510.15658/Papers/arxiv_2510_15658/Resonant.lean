module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfried Segnou, Riccardo Muolo, Marie
   Dorchain, Hiroya Nakao, Timoteo Carletti, "Synchronization of nonlinearly coupled
   Stuart-Landau oscillators on networks", arXiv:2510.15658 (v1),
   https://arxiv.org/abs/2510.15658, DOI: https://doi.org/10.1098/rspa.2025.0907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexQuadratic
public import Papers.arxiv_2510_15658.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Resonant Autonomous Stability Analysis (`a = b + 1`)

This module formalizes Section 3.1 of Segnou et al. (`arXiv:2510.15658v1`), covering the autonomous
`2 × 2` complex mode Jacobian `J_α = J_0 + Λ^{(α)} J_h` in the resonant case `a = b + 1`, its
eigenvalue formula, the dispersion relation `λ(Λ^{(α)})`, the quartic/quadratic polynomial
instability condition `S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)` via the Bilharz–Frank complex quadratic
Hurwitz theorem, and the real-eigenvalue specialization including the non-monotone threshold
minimum `â = (1 - 1 / log |W_LC|) / 2`.

## Main declarations

* `Papers.«arxiv-2510.15658».resonantJacobianCoupling`, `resonantJacobian`,
  `modeJacobian_resonant`: autonomous decomposition `J_α = J_0 + Λ J_h` for `a = b + 1`.
* `Papers.«arxiv-2510.15658».resonantPhi`, `resonantGamma`, `resonantEpsilon`,
  `trace_resonantJacobian`, `det_resonantJacobian`: auxiliary parameters `φ, γ, ε` and
  real/imaginary parts of `tr J_α` and `det J_α`.
* `Papers.«arxiv-2510.15658».resonantEigenvaluePlus`, `resonantEigenvalueMinus`,
  `dispersionRelation`, `instabilityPolyS1`, `instabilityPolyS2`,
  `dispersionRelation_pos_iff_of_trace_re_nonpos`: eigenvalue formula and instability region
  `S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)`.
* `Papers.«arxiv-2510.15658».realDispersionRelation`, `realDispersionThreshold`,
  `realDispersionRelation_neg_of_gamma_neg_of_muRe_nonneg`,
  `errata_remark1_gamma_neg_positive_growth`, `realDispersionRelation_pos_of_gamma_pos`,
  `realDispersionThreshold_nonmonotone`, `realDispersionThreshold_strictAntiOn_of_one_le`:
  real-eigenvalue dispersion curve `λ(x)`, threshold `x_2`, non-monotone behavior in `a` when
  `|W_LC| < 1`, and strict decrease in `a` when `1 ≤ |W_LC|`.

## Source correspondence

- Source preprint: `CarlettiEtAl.tex` (`arXiv:2510.15658v1`).
- `\label{ssec:autonom}`, `\eqref{eq:Jalphaaut}`, `\eqref{eq:J0haut}`, `\eqref{eq:newvar}`,
  `\eqref{eq:eigenvalues}`, `\eqref{eq:reldisp}`, `\eqref{eq:condS2S1}`:
  `resonantJacobianCoupling`, `resonantJacobian`, `modeJacobian_resonant`, `resonantPhi`,
  `resonantGamma`, `resonantEpsilon`, `trace_resonantJacobian`, `det_resonantJacobian`,
  `resonantEigenvaluePlus`, `resonantEigenvalueMinus`, `dispersionRelation`,
  `instabilityPolyS1`, `instabilityPolyS2`, `dispersionRelation_pos_iff_of_trace_re_nonpos`.
- Remark 1 (`\label{GrowthratesGen}`, `\label{eq:x2}`):
  `realDispersionRelation`, `realDispersionThreshold`, `realDispersionRelation_deriv_zero`,
  `realDispersionRelation_neg_of_gamma_neg_of_muRe_nonneg`,
  `realDispersionRelation_pos_of_gamma_pos`, `realDispersionThreshold_sign_independent`,
  `realDispersionThreshold_nonmonotone`, `realDispersionThreshold_strictAntiOn_of_one_le`.
-/

@[expose] public section

open Complex Matrix Polynomial
open scoped Real

namespace Papers.arxiv_2510_15658

/-! ### Autonomous Resonant Mode Jacobian (`a = b + 1`) -/

section ResonantJacobian

/-- Coupling matrix `J_h` in the resonant decomposition `J_α = J_0 + Λ^{(α)} J_h`
(`\eqref{eq:J0haut}`). -/
noncomputable def resonantJacobianCoupling (σ β μ : ℂ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((lcAmplitude σ β ^ (2 * (a - 1)) : ℝ) : ℂ) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (((2 * a - 1) * μ.re : ℝ) : ℂ)
    | 0, 1 => ((-μ.im : ℝ) : ℂ)
    | 1, 0 => (((2 * a - 1) * μ.im : ℝ) : ℂ)
    | 1, 1 => (μ.re : ℂ)

/-- Entrywise evaluation of `resonantJacobianCoupling`. -/
@[simp, grind =]
theorem resonantJacobianCoupling_apply (σ β μ : ℂ) (a : ℝ) (i j : Fin 2) :
    resonantJacobianCoupling σ β μ a i j =
      ((lcAmplitude σ β ^ (2 * (a - 1)) : ℝ) : ℂ) *
        match i, j with
        | 0, 0 => (((2 * a - 1) * μ.re : ℝ) : ℂ)
        | 0, 1 => ((-μ.im : ℝ) : ℂ)
        | 1, 0 => (((2 * a - 1) * μ.im : ℝ) : ℂ)
        | 1, 1 => (μ.re : ℂ) := rfl

/-- Autonomous resonant `2 × 2` Jacobian `J_α = J_0 + Λ J_h` (`\eqref{eq:Jalphaaut}`). -/
noncomputable def resonantJacobian (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modeJacobian0 σ β + Λ • resonantJacobianCoupling σ β μ a

/-- Entrywise evaluation of `resonantJacobian`. -/
@[simp, grind =]
theorem resonantJacobian_apply (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (i j : Fin 2) :
    resonantJacobian σ β μ a Λ i j =
      modeJacobian0 σ β i j + Λ * resonantJacobianCoupling σ β μ a i j := rfl

/-- When `a = b + 1`, the time-dependent mode Jacobian `modeJacobian` reduces to the autonomous
matrix `resonantJacobian σ β μ (b + 1) Λ` for all `t : ℝ`. -/
theorem modeJacobian_resonant (σ β μ : ℂ) (b : ℝ) (Λ : ℂ) (t : ℝ) :
    modeJacobian σ β μ (b + 1) b Λ t = resonantJacobian σ β μ (b + 1) Λ := by
  have hT₁ : couplingCoeff1 μ (b + 1) b (lcFrequency σ β) t = μ.re := by
    simp [couplingCoeff1_def]
  have hT₂ : couplingCoeff2 μ (b + 1) b (lcFrequency σ β) t = μ.im := by
    simp [couplingCoeff2_def]
  have hp2 : (b + 1) + b = 2 * (b + 1) - 1 := by ring
  have hp3 : (b + 1) - b = 1 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeJacobian_apply, resonantJacobian_apply, hT₁, hT₂, hp2, hp3] <;> ring

end ResonantJacobian

/-! ### Auxiliary Parameters `φ, γ, ε` and Matrix Invariants -/

section Invariants

/-- Auxiliary parameter `φ = 2 a |W_LC|^{2(a - 1)} μ_Re` (`\eqref{eq:newvar}`). -/
noncomputable def resonantPhi (σ β μ : ℂ) (a : ℝ) : ℝ :=
  2 * a * lcAmplitude σ β ^ (2 * (a - 1)) * μ.re

/-- Definitional unfolding of `resonantPhi`. -/
theorem resonantPhi_def (σ β μ : ℂ) (a : ℝ) :
    resonantPhi σ β μ a = 2 * a * lcAmplitude σ β ^ (2 * (a - 1)) * μ.re := rfl

/-- Auxiliary parameter `γ = -(2 β_Im (σ_Re / β_Re) μ_Im + 2 σ_Re μ_Re) |W_LC|^{2(a - 1)}`
(`\eqref{eq:newvar}`). -/
noncomputable def resonantGamma (σ β μ : ℂ) (a : ℝ) : ℝ :=
  -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re) * lcAmplitude σ β ^ (2 * (a - 1))

/-- Definitional unfolding of `resonantGamma`. -/
theorem resonantGamma_def (σ β μ : ℂ) (a : ℝ) :
    resonantGamma σ β μ a =
      -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re) *
        lcAmplitude σ β ^ (2 * (a - 1)) := rfl

/-- Auxiliary parameter `ε = (2a - 1)(μ_Re^2 + μ_Im^2) |W_LC|^{4(a - 1)}`
(`\eqref{eq:newvar}`). -/
noncomputable def resonantEpsilon (σ β μ : ℂ) (a : ℝ) : ℝ :=
  (2 * a - 1) * (μ.re ^ 2 + μ.im ^ 2) * lcAmplitude σ β ^ (4 * (a - 1))

/-- Definitional unfolding of `resonantEpsilon`. -/
theorem resonantEpsilon_def (σ β μ : ℂ) (a : ℝ) :
    resonantEpsilon σ β μ a =
      (2 * a - 1) * (μ.re ^ 2 + μ.im ^ 2) * lcAmplitude σ β ^ (4 * (a - 1)) := rfl

/-- Trace of `resonantJacobian σ β μ a Λ`:
`tr J_α = (-2 σ_Re + φ Λ_Re) + i (φ Λ_Im)`. -/
theorem trace_resonantJacobian (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    Matrix.trace (resonantJacobian σ β μ a Λ) =
      ((-2 * σ.re + resonantPhi σ β μ a * Λ.re : ℝ) : ℂ) +
        Complex.I * ((resonantPhi σ β μ a * Λ.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Matrix.trace, Fin.sum_univ_two, resonantPhi_def]
    ring
  · simp [Matrix.trace, Fin.sum_univ_two, resonantPhi_def]
    ring

/-- Determinant of `resonantJacobian σ β μ a Λ` in the supercritical regime:
`det J_α = (γ Λ_Re + ε (Λ_Re^2 - Λ_Im^2)) + i (γ Λ_Im + 2 ε Λ_Re Λ_Im)`. -/
theorem det_resonantJacobian {σ β μ : ℂ} (h : IsSupercriticalSL σ β) (a : ℝ) (Λ : ℂ) :
    Matrix.det (resonantJacobian σ β μ a Λ) =
      ((resonantGamma σ β μ a * Λ.re +
          resonantEpsilon σ β μ a * (Λ.re ^ 2 - Λ.im ^ 2) : ℝ) : ℂ) +
        Complex.I * ((resonantGamma σ β μ a * Λ.im +
          2 * resonantEpsilon σ β μ a * Λ.re * Λ.im : ℝ) : ℂ) := by
  have hpow : lcAmplitude σ β ^ (2 * (a - 1)) * lcAmplitude σ β ^ (2 * (a - 1)) =
      lcAmplitude σ β ^ (4 * (a - 1)) := by
    rw [← Real.rpow_add (lcAmplitude_pos h)]
    congr 1
    ring
  apply Complex.ext
  · simp [Matrix.det_fin_two, resonantJacobian_apply, modeJacobian0_apply,
      resonantJacobianCoupling_apply, resonantGamma_def, resonantEpsilon_def,
      -Complex.ofReal_pow]
    linear_combination ((2 * a - 1) * (μ.re ^ 2 + μ.im ^ 2) * (Λ.re ^ 2 - Λ.im ^ 2)) * hpow
  · simp [Matrix.det_fin_two, resonantJacobian_apply, modeJacobian0_apply,
      resonantJacobianCoupling_apply, resonantGamma_def, resonantEpsilon_def,
      -Complex.ofReal_pow]
    linear_combination (2 * (2 * a - 1) * (μ.re ^ 2 + μ.im ^ 2) * Λ.re * Λ.im) * hpow

end Invariants

/-! ### Eigenvalues, Dispersion Relation, and Instability Polynomials -/

section DispersionAndInstability

/-- Real part `A` of the discriminant `(tr J_α)^2 - 4 det J_α` (`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantDiscriminantRe (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℝ :=
  (Matrix.trace (resonantJacobian σ β μ a Λ)).re ^ 2 -
    (Matrix.trace (resonantJacobian σ β μ a Λ)).im ^ 2 -
    4 * (Matrix.det (resonantJacobian σ β μ a Λ)).re

/-- Imaginary part `B` of the discriminant `(tr J_α)^2 - 4 det J_α` (`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantDiscriminantIm (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℝ :=
  2 * (Matrix.trace (resonantJacobian σ β μ a Λ)).re *
    (Matrix.trace (resonantJacobian σ β μ a Λ)).im -
    4 * (Matrix.det (resonantJacobian σ β μ a Λ)).im

/-- Square-root real-part term `ϖ = √((A + √(A^2 + B^2)) / 2)` (`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantVarpi (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℝ :=
  let A := resonantDiscriminantRe σ β μ a Λ
  let B := resonantDiscriminantIm σ β μ a Λ
  Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)

/-- Sign-adjusted square-root imaginary-part term `δ` (`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantDelta (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℝ :=
  let A := resonantDiscriminantRe σ β μ a Λ
  let B := resonantDiscriminantIm σ β μ a Λ
  (if 0 ≤ B then 1 else -1) * Real.sqrt ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)

/-- Dominant eigenvalue `λ_+ = 1/2 [(tr J_α)_Re + ϖ] + i/2 [(tr J_α)_Im + δ]`
(`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantEigenvaluePlus (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℂ :=
  (((Matrix.trace (resonantJacobian σ β μ a Λ)).re + resonantVarpi σ β μ a Λ) / 2 : ℝ) +
    Complex.I *
      (((Matrix.trace (resonantJacobian σ β μ a Λ)).im + resonantDelta σ β μ a Λ) / 2 : ℝ)

/-- Subdominant eigenvalue `λ_- = 1/2 [(tr J_α)_Re - ϖ] + i/2 [(tr J_α)_Im - δ]`
(`\eqref{eq:eigenvalues}`). -/
noncomputable def resonantEigenvalueMinus (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℂ :=
  (((Matrix.trace (resonantJacobian σ β μ a Λ)).re - resonantVarpi σ β μ a Λ) / 2 : ℝ) +
    Complex.I *
      (((Matrix.trace (resonantJacobian σ β μ a Λ)).im - resonantDelta σ β μ a Λ) / 2 : ℝ)

private lemma varpi_sq_sub_delta_sq (A B : ℝ) :
    let w := Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)
    let d := (if 0 ≤ B then (1 : ℝ) else -1) * Real.sqrt ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)
    w ^ 2 - d ^ 2 = A ∧ 2 * w * d = B := by
  intro w d
  have hrad : |A| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : 0 ≤ (A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := by
    have := neg_abs_le A
    linarith
  have h2 : 0 ≤ (-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := by
    have := le_abs_self A
    linarith
  have hw2 : w ^ 2 = (A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := Real.sq_sqrt h1
  have hsgn2 : (if 0 ≤ B then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hd2 : d ^ 2 = (-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := by
    dsimp [d]
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt h2]
  refine ⟨by linarith [hw2, hd2], ?_⟩
  have hprod : Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) *
      Real.sqrt ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) = |B| / 2 := by
    rw [← Real.sqrt_mul h1]
    have hdiff : ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) *
        ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) = (|B| / 2) ^ 2 := by
      have hsq : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
      calc ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) * ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)
          = (Real.sqrt (A ^ 2 + B ^ 2) ^ 2 - A ^ 2) / 4 := by ring
        _ = (B ^ 2) / 4 := by rw [hsq]; ring
        _ = (|B| / 2) ^ 2 := by rw [← sq_abs]; ring
    rw [hdiff, Real.sqrt_sq (by positivity)]
  calc 2 * w * d
      = (if 0 ≤ B then (1 : ℝ) else -1) *
          (2 * (w * Real.sqrt ((-A + Real.sqrt (A ^ 2 + B ^ 2)) / 2))) := by
        dsimp [w, d]
        ring
    _ = (if 0 ≤ B then (1 : ℝ) else -1) * (2 * (|B| / 2)) := by rw [hprod]
    _ = B := by
        split_ifs with hB
        · rw [abs_of_nonneg hB]; ring
        · rw [abs_of_neg (not_le.mp hB)]; ring

/-- Both `resonantEigenvaluePlus` and `resonantEigenvalueMinus` are roots of the characteristic
polynomial `s^2 - (tr J_α) s + det J_α = 0` (`\eqref{eq:eigenvalues}`). -/
theorem resonantEigenvalues_isRoot (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    let trJ := Matrix.trace (resonantJacobian σ β μ a Λ)
    let detJ := Matrix.det (resonantJacobian σ β μ a Λ)
    (resonantEigenvaluePlus σ β μ a Λ) ^ 2 - trJ * resonantEigenvaluePlus σ β μ a Λ + detJ = 0 ∧
    (resonantEigenvalueMinus σ β μ a Λ) ^ 2 -
      trJ * resonantEigenvalueMinus σ β μ a Λ + detJ = 0 := by
  intro trJ detJ
  obtain ⟨hre, him⟩ := varpi_sq_sub_delta_sq
    (resonantDiscriminantRe σ β μ a Λ) (resonantDiscriminantIm σ β μ a Λ)
  change (resonantVarpi σ β μ a Λ) ^ 2 - (resonantDelta σ β μ a Λ) ^ 2 =
    resonantDiscriminantRe σ β μ a Λ at hre
  change 2 * resonantVarpi σ β μ a Λ * resonantDelta σ β μ a Λ =
    resonantDiscriminantIm σ β μ a Λ at him
  dsimp only [resonantDiscriminantRe, resonantDiscriminantIm] at hre him
  constructor
  · apply Complex.ext
    · simp [resonantEigenvaluePlus, sq]
      linarith
    · simp [resonantEigenvaluePlus, sq]
      linarith
  · apply Complex.ext
    · simp [resonantEigenvalueMinus, sq]
      linarith
    · simp [resonantEigenvalueMinus, sq]
      linarith

/-- Dispersion relation `λ(Λ^{(α)}) = max Re λ_α` (`\eqref{eq:reldisp}`). -/
noncomputable def dispersionRelation (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) : ℝ :=
  max (resonantEigenvaluePlus σ β μ a Λ).re (resonantEigenvalueMinus σ β μ a Λ).re

/-- Closed-form expression `λ(Λ^{(α)}) = 1/2 [(tr J_α)_Re + ϖ]`. -/
theorem dispersionRelation_eq_half_trace_add_varpi (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    dispersionRelation σ β μ a Λ =
      ((Matrix.trace (resonantJacobian σ β μ a Λ)).re + resonantVarpi σ β μ a Λ) / 2 := by
  have hw : 0 ≤ resonantVarpi σ β μ a Λ := Real.sqrt_nonneg _
  dsimp [dispersionRelation, resonantEigenvaluePlus, resonantEigenvalueMinus]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, one_mul, sub_self, add_zero]
  exact max_eq_left (by linarith)

/-- `dispersionRelation σ β μ a Λ` is strictly positive if and only if the characteristic
polynomial `s^2 - (tr J_α) s + det J_α` is not complex Hurwitz stable (i.e., admits a root with
non-negative real part, or strictly positive real part). -/
theorem dispersionRelation_pos_iff_exists_root_re_pos (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    0 < dispersionRelation σ β μ a Λ ↔
      ∃ s : ℂ,
        s ^ 2 - Matrix.trace (resonantJacobian σ β μ a Λ) * s +
          Matrix.det (resonantJacobian σ β μ a Λ) = 0 ∧ 0 < s.re := by
  let trJ := Matrix.trace (resonantJacobian σ β μ a Λ)
  let detJ := Matrix.det (resonantJacobian σ β μ a Λ)
  let l1 := resonantEigenvaluePlus σ β μ a Λ
  let l2 := resonantEigenvalueMinus σ β μ a Λ
  obtain ⟨hr1, hr2⟩ := resonantEigenvalues_isRoot σ β μ a Λ
  have hsum : l1 + l2 = trJ := by
    apply Complex.ext <;> simp [l1, l2, resonantEigenvaluePlus, resonantEigenvalueMinus] <;> ring
  have hprod : l1 * l2 = detJ := by
    calc l1 * l2 = l1 * (trJ - l1) := by rw [← hsum]; ring
      _ = detJ := by dsimp only [trJ, detJ, l1]; linear_combination -hr1
  constructor
  · intro hpos
    rcases lt_max_iff.mp hpos with h1 | h2
    · exact ⟨l1, hr1, h1⟩
    · exact ⟨l2, hr2, h2⟩
  · rintro ⟨s, hs, hspos⟩
    have hfac : (s - l1) * (s - l2) = 0 := by
      calc (s - l1) * (s - l2)
          = s ^ 2 - (l1 + l2) * s + l1 * l2 := by ring
        _ = s ^ 2 - trJ * s + detJ := by rw [hsum, hprod]
        _ = 0 := hs
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1] at hspos
      exact lt_of_lt_of_le hspos (le_max_left _ _)
    · rw [sub_eq_zero.mp h2] at hspos
      exact lt_of_lt_of_le hspos (le_max_right _ _)

/-- Quartic instability polynomial `S_2(x) = C_{24} x^4 + C_{23} x^3 + C_{22} x^2 + C_{21} x`
(`\eqref{eq:condS2S1}`). -/
noncomputable def instabilityPolyS2 (σ β μ : ℂ) (a : ℝ) : Polynomial ℝ :=
  let φ := resonantPhi σ β μ a
  let γ := resonantGamma σ β μ a
  let ε := resonantEpsilon σ β μ a
  C (φ ^ 2 * ε) * X ^ 4 +
    C (φ ^ 2 * γ - 4 * φ * σ.re * ε) * X ^ 3 +
    C (4 * σ.re ^ 2 * ε - 4 * φ * σ.re * γ) * X ^ 2 +
    C (4 * σ.re ^ 2 * γ) * X

/-- Quadratic instability polynomial `S_1(x) = C_{12} x^2 + C_{11} x + C_{10}`
(`\eqref{eq:condS2S1}`). -/
noncomputable def instabilityPolyS1 (σ β μ : ℂ) (a : ℝ) : Polynomial ℝ :=
  let φ := resonantPhi σ β μ a
  let γ := resonantGamma σ β μ a
  let ε := resonantEpsilon σ β μ a
  C (4 * ε ^ 2 - φ ^ 2 * ε) * X ^ 2 +
    C (4 * γ * ε - φ ^ 2 * γ) * X +
    C (γ ^ 2 + 2 * φ * σ.re * γ + 4 * σ.re ^ 2 * ε)

/-- Bilharz–Frank determinant identity for the characteristic polynomial of `resonantJacobian`:
`a_1 b_1 d_1 + a_1^2 c_1 - d_1^2 = S_2(Λ_Re) - Λ_Im^2 S_1(Λ_Re)` where
`tr J_α = -(a_1 + i b_1)` and `det J_α = c_1 + i d_1`. -/
theorem bilharz_frank_resonant_identity {σ β μ : ℂ} (h : IsSupercriticalSL σ β) (a : ℝ) (Λ : ℂ) :
    let trJ := Matrix.trace (resonantJacobian σ β μ a Λ)
    let detJ := Matrix.det (resonantJacobian σ β μ a Λ)
    (-trJ.re) * (-trJ.im) * detJ.im + (-trJ.re) ^ 2 * detJ.re - detJ.im ^ 2 =
      (instabilityPolyS2 σ β μ a).eval Λ.re - Λ.im ^ 2 * (instabilityPolyS1 σ β μ a).eval Λ.re := by
  intro trJ detJ
  have htr : trJ.re = -2 * σ.re + resonantPhi σ β μ a * Λ.re ∧
      trJ.im = resonantPhi σ β μ a * Λ.im := by
    have ht := trace_resonantJacobian σ β μ a Λ
    exact ⟨by simpa using congrArg Complex.re ht, by simpa using congrArg Complex.im ht⟩
  have hdet : detJ.re = resonantGamma σ β μ a * Λ.re +
        resonantEpsilon σ β μ a * (Λ.re ^ 2 - Λ.im ^ 2) ∧
      detJ.im = resonantGamma σ β μ a * Λ.im +
        2 * resonantEpsilon σ β μ a * Λ.re * Λ.im := by
    have hd := det_resonantJacobian (μ := μ) h a Λ
    have hre := congrArg Complex.re hd
    have him := congrArg Complex.im hd
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, sub_zero, add_zero, zero_add] at hre him
    exact ⟨hre, him⟩
  rw [htr.1, htr.2, hdet.1, hdet.2]
  simp only [instabilityPolyS2, instabilityPolyS1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- **Full Routh–Hurwitz instability characterization**: in the supercritical regime,
`dispersionRelation σ β μ a Λ > 0` if and only if either `(tr J_α)_Re > 0`, or
`S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)`, or `(tr J_α)_Re = 0` with `(tr J_α)_Im^2 + 4 (det J_α)_Re < 0`. -/
theorem dispersionRelation_pos_iff {σ β μ : ℂ} (h : IsSupercriticalSL σ β) (a : ℝ) (Λ : ℂ) :
    0 < dispersionRelation σ β μ a Λ ↔
      0 < (Matrix.trace (resonantJacobian σ β μ a Λ)).re ∨
        (instabilityPolyS2 σ β μ a).eval Λ.re <
          Λ.im ^ 2 * (instabilityPolyS1 σ β μ a).eval Λ.re ∨
        ((Matrix.trace (resonantJacobian σ β μ a Λ)).re = 0 ∧
          (Matrix.trace (resonantJacobian σ β μ a Λ)).im ^ 2 +
            4 * (Matrix.det (resonantJacobian σ β μ a Λ)).re < 0) := by
  let trJ := Matrix.trace (resonantJacobian σ β μ a Λ)
  let detJ := Matrix.det (resonantJacobian σ β μ a Λ)
  have hbf := bilharz_frank_resonant_identity (μ := μ) h a Λ
  dsimp only at hbf
  rw [dispersionRelation_pos_iff_exists_root_re_pos]
  have hhurw := ODE.forall_re_neg_of_complex_quadratic_iff
    (a := -trJ.re) (b := -trJ.im) (c := detJ.re) (d := detJ.im)
  have hpoly : ∀ s : ℂ,
      s ^ 2 + (((-trJ.re : ℝ) : ℂ) + ((-trJ.im : ℝ) : ℂ) * Complex.I) * s +
        ((detJ.re : ℂ) + (detJ.im : ℂ) * Complex.I) =
      s ^ 2 - trJ * s + detJ := by
    intro s
    have htr_eq : ((-trJ.re : ℝ) : ℂ) + ((-trJ.im : ℝ) : ℂ) * Complex.I = -trJ := by
      apply Complex.ext <;> simp
    have hdet_eq : (detJ.re : ℂ) + (detJ.im : ℂ) * Complex.I = detJ := by
      apply Complex.ext <;> simp
    rw [htr_eq, hdet_eq]
    ring
  simp_rw [hpoly] at hhurw
  -- Note: `dispersionRelation > 0` is equivalent to `¬ (∀ s, root → s.re < 0)` except at
  -- boundary cases where `max Re λ = 0` (i.e., `trJ.re ≤ 0` and `bf = 0`).
  rw [← dispersionRelation_pos_iff_exists_root_re_pos,
    dispersionRelation_eq_half_trace_add_varpi]
  dsimp only [resonantVarpi, resonantDiscriminantRe, resonantDiscriminantIm]
  set τr := trJ.re
  set τi := trJ.im
  set Δr := detJ.re
  set Δi := detJ.im
  set A := τr ^ 2 - τi ^ 2 - 4 * Δr
  set B := 2 * τr * τi - 4 * Δi
  have halg : B ^ 2 + 4 * τr ^ 2 * A - 4 * τr ^ 4 =
      -16 * ((instabilityPolyS2 σ β μ a).eval Λ.re -
        Λ.im ^ 2 * (instabilityPolyS1 σ β μ a).eval Λ.re) := by
    rw [← hbf]
    dsimp [A, B]
    ring
  constructor
  · intro hpos
    by_cases hτ : 0 < τr
    · exact Or.inl hτ
    · push Not at hτ
      have hw_gt : -τr < Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) := by linarith
      have hw_sq : (-τr) ^ 2 < (A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := by
        calc (-τr) ^ 2 < (Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)) ^ 2 :=
              sq_lt_sq.mpr (by
                rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
                exact hw_gt)
          _ = (A + Real.sqrt (A ^ 2 + B ^ 2)) / 2 := Real.sq_sqrt (by
              have : |A| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
              linarith [neg_abs_le A])
      have hrad_gt : 2 * τr ^ 2 - A < Real.sqrt (A ^ 2 + B ^ 2) := by linarith
      by_cases h2 : 2 * τr ^ 2 - A < 0
      · have hsum_neg : τi ^ 2 + 4 * Δr < 0 := by dsimp [A] at h2; nlinarith
        by_cases hτ0 : τr = 0
        · exact Or.inr (Or.inr ⟨hτ0, hsum_neg⟩)
        · have hτneg : τr < 0 := lt_of_le_of_ne hτ hτ0
          have hbf_neg : (-τr) * (-τi) * Δi + (-τr) ^ 2 * Δr - Δi ^ 2 < 0 := by
            have hid : 4 * ((-τr) * (-τi) * Δi + (-τr) ^ 2 * Δr - Δi ^ 2) =
                τr ^ 2 * (τi ^ 2 + 4 * Δr) - (τr * τi - 2 * Δi) ^ 2 := by ring
            nlinarith [sq_pos_of_neg hτneg, hsum_neg, sq_nonneg (τr * τi - 2 * Δi)]
          rw [hbf] at hbf_neg
          exact Or.inr (Or.inl (by linarith))
      · push Not at h2
        have hsq2 : (2 * τr ^ 2 - A) ^ 2 < A ^ 2 + B ^ 2 := by
          calc (2 * τr ^ 2 - A) ^ 2 < (Real.sqrt (A ^ 2 + B ^ 2)) ^ 2 :=
                sq_lt_sq.mpr (by
                  rw [abs_of_nonneg h2, abs_of_nonneg (Real.sqrt_nonneg _)]
                  exact hrad_gt)
            _ = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
        have hpos_alg : 0 < B ^ 2 + 4 * τr ^ 2 * A - 4 * τr ^ 4 := by linarith
        rw [halg] at hpos_alg
        exact Or.inr (Or.inl (by linarith))
  · rintro (hτ | hS | ⟨hτ0, hsum_neg⟩)
    · have : 0 ≤ Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) := Real.sqrt_nonneg _
      linarith
    · by_cases hτ : 0 < τr
      · have : 0 ≤ Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) := Real.sqrt_nonneg _
        linarith
      · push Not at hτ
        have hpos_alg : 0 < B ^ 2 + 4 * τr ^ 2 * A - 4 * τr ^ 4 := by rw [halg]; linarith
        have hrad_gt : 2 * τr ^ 2 - A < Real.sqrt (A ^ 2 + B ^ 2) := by
          by_cases h2 : 2 * τr ^ 2 - A < 0
          · exact lt_of_lt_of_le h2 (Real.sqrt_nonneg _)
          · push Not at h2
            have hsq : (2 * τr ^ 2 - A) ^ 2 < (Real.sqrt (A ^ 2 + B ^ 2)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; linarith
            have hlt := sq_lt_sq.mp hsq
            rwa [abs_of_nonneg h2, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
        have hw_sq : (-τr) ^ 2 < (Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by
            have : |A| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
            linarith [neg_abs_le A])]
          linarith
        have hw_gt : -τr < Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) := by
          have hlt := sq_lt_sq.mp hw_sq
          rwa [abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
        linarith
    · have hA : 0 < A := by dsimp [A]; rw [hτ0]; linarith
      have hrad : A ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
        calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA.le).symm
          _ ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hw : 0 < Real.sqrt ((A + Real.sqrt (A ^ 2 + B ^ 2)) / 2) :=
        Real.sqrt_pos.mpr (by linarith)
      linarith

/-- **Polynomial instability criterion (`\eqref{eq:condS2S1}`)**: when `(tr J_α)_Re ≤ 0` and
`(tr J_α)_Im^2 + 4 (det J_α)_Re ≥ 0`, the dispersion relation `λ(Λ)` is strictly positive if and
only if `S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)`. -/
theorem dispersionRelation_pos_iff_of_trace_re_nonpos {σ β μ : ℂ} (h : IsSupercriticalSL σ β)
    (a : ℝ) (Λ : ℂ) (htr : (Matrix.trace (resonantJacobian σ β μ a Λ)).re ≤ 0)
    (hdisc : 0 ≤ (Matrix.trace (resonantJacobian σ β μ a Λ)).im ^ 2 +
      4 * (Matrix.det (resonantJacobian σ β μ a Λ)).re) :
    0 < dispersionRelation σ β μ a Λ ↔
      (instabilityPolyS2 σ β μ a).eval Λ.re <
        Λ.im ^ 2 * (instabilityPolyS1 σ β μ a).eval Λ.re := by
  rw [dispersionRelation_pos_iff h a Λ]
  constructor
  · rintro (hpos | hS | ⟨_, hneg⟩)
    · linarith
    · exact hS
    · linarith
  · exact fun hS ↦ Or.inr (Or.inl hS)

end DispersionAndInstability

/-! ### Real Laplacian Eigenvalue Branch (`Remark 1`) -/

section RealEigenvalues

/-- Real-eigenvalue dispersion curve `λ(x)` as a function of `x = -Λ^{(α)} ≥ 0`
(`\label{GrowthratesGen}`). -/
noncomputable def realDispersionRelation (σ β μ : ℂ) (a x : ℝ) : ℝ :=
  let φ := resonantPhi σ β μ a
  let γ := resonantGamma σ β μ a
  let ε := resonantEpsilon σ β μ a
  (-2 * σ.re - φ * x +
      Real.sqrt (4 * σ.re ^ 2 + 4 * (σ.re * φ + γ) * x + (φ ^ 2 - 4 * ε) * x ^ 2)) / 2

/-- At `x = 0` (uniform mode `Λ = 0`), `realDispersionRelation` vanishes when `0 ≤ σ.re`. -/
theorem realDispersionRelation_zero {σ β μ : ℂ} (hσ : 0 ≤ σ.re) (a : ℝ) :
    realDispersionRelation σ β μ a 0 = 0 := by
  dsimp [realDispersionRelation]
  have h4 : 4 * σ.re ^ 2 + 4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * 0 +
      (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * 0 ^ 2 = (2 * σ.re) ^ 2 := by ring
  rw [h4, Real.sqrt_sq (by linarith)]
  ring

/-- Derivative of `realDispersionRelation` at `x = 0` equals `γ / (2 σ_Re)` (`Footnote 2`). -/
theorem realDispersionRelation_deriv_zero {σ β μ : ℂ} (hσ : 0 < σ.re) (a : ℝ) :
    HasDerivAt (realDispersionRelation σ β μ a) (resonantGamma σ β μ a / (2 * σ.re)) 0 := by
  let φ := resonantPhi σ β μ a
  let γ := resonantGamma σ β μ a
  let ε := resonantEpsilon σ β μ a
  let g : ℝ → ℝ := fun x ↦
    4 * σ.re ^ 2 + 4 * (σ.re * φ + γ) * x + (φ ^ 2 - 4 * ε) * x ^ 2
  have hg : HasDerivAt g (4 * (σ.re * φ + γ)) 0 := by
    have h0 : HasDerivAt (fun _ : ℝ ↦ 4 * σ.re ^ 2) 0 0 := hasDerivAt_const 0 _
    have h1 : HasDerivAt (fun x : ℝ ↦ 4 * (σ.re * φ + γ) * x) (4 * (σ.re * φ + γ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * (σ.re * φ + γ))
    have h2 : HasDerivAt (fun x : ℝ ↦ (φ ^ 2 - 4 * ε) * x ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (φ ^ 2 - 4 * ε)
    exact ((h0.add h1).add h2).congr_deriv (by ring)
  have hg0 : g 0 ≠ 0 := by
    dsimp [g]
    have h4 : 0 < 4 * σ.re ^ 2 := by positivity
    linarith
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (g x))
      (4 * (σ.re * φ + γ) / (2 * Real.sqrt (g 0))) 0 :=
    hg.sqrt hg0
  have hlin : HasDerivAt (fun x ↦ -2 * σ.re - φ * x) (-φ) 0 :=
    ((hasDerivAt_const (0 : ℝ) (-2 * σ.re)).sub ((hasDerivAt_id (0 : ℝ)).const_mul φ)).congr_deriv
      (by ring)
  have htot := (hlin.add hsqrt).div_const 2
  have hg0_val : Real.sqrt (g 0) = 2 * σ.re := by
    have : g 0 = (2 * σ.re) ^ 2 := by dsimp [g]; ring
    rw [this, Real.sqrt_sq (by linarith)]
  refine htot.congr_deriv ?_
  rw [hg0_val]
  dsimp [γ]
  field_simp [hσ.ne']
  ring

/-- Second root `x_2 = γ / ε` of the determinant along the real Laplacian axis (`\eqref{eq:x2}`). -/
noncomputable def realDispersionThreshold (σ β μ : ℂ) (a : ℝ) : ℝ :=
  resonantGamma σ β μ a / resonantEpsilon σ β μ a

/-- When `ε > 0` and `-2 σ_Re - φ x_2 ≤ 0`, `realDispersionRelation` vanishes at `x_2 = γ / ε`. -/
theorem realDispersionRelation_threshold_eq_zero {σ β μ : ℂ} {a : ℝ}
    (hε : resonantEpsilon σ β μ a ≠ 0)
    (htr : -2 * σ.re - resonantPhi σ β μ a * realDispersionThreshold σ β μ a ≤ 0) :
    realDispersionRelation σ β μ a (realDispersionThreshold σ β μ a) = 0 := by
  dsimp [realDispersionRelation, realDispersionThreshold] at htr ⊢
  have hdisc : 4 * σ.re ^ 2 + 4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) *
      (resonantGamma σ β μ a / resonantEpsilon σ β μ a) +
      (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) *
      (resonantGamma σ β μ a / resonantEpsilon σ β μ a) ^ 2 =
      (2 * σ.re + resonantPhi σ β μ a * (resonantGamma σ β μ a / resonantEpsilon σ β μ a)) ^ 2 := by
    field_simp [hε]
    ring
  rw [hdisc, Real.sqrt_sq (by linarith)]
  ring

/-- When `γ < 0`, `ε > 0`, and `μ_Re ≥ 0` (so `φ ≥ 0`), `realDispersionRelation σ β μ a x < 0`
for all `x > 0` (Remark 1). -/
theorem realDispersionRelation_neg_of_gamma_neg_of_muRe_nonneg {σ β μ : ℂ}
    (h : IsSupercriticalSL σ β) {a x : ℝ}
    (hγ : resonantGamma σ β μ a < 0) (hε : 0 < resonantEpsilon σ β μ a)
    (hμ : 0 ≤ μ.re) (ha : 0 ≤ a) (hx : 0 < x) :
    realDispersionRelation σ β μ a x < 0 := by
  have hφ : 0 ≤ resonantPhi σ β μ a := by
    dsimp [resonantPhi]
    have := Real.rpow_pos_of_pos (lcAmplitude_pos h) (2 * (a - 1))
    positivity
  have hpos_lin : 0 < 2 * σ.re + resonantPhi σ β μ a * x := by nlinarith [h.1]
  dsimp [realDispersionRelation]
  have hdisc_lt : 4 * σ.re ^ 2 + 4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * x +
      (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * x ^ 2 <
      (2 * σ.re + resonantPhi σ β μ a * x) ^ 2 := by
    nlinarith [sq_pos_of_pos hx]
  have hsqrt_lt : Real.sqrt (4 * σ.re ^ 2 +
      4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * x +
      (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * x ^ 2) <
      2 * σ.re + resonantPhi σ β μ a * x := by
    by_cases hnonneg : 0 ≤ 4 * σ.re ^ 2 +
        4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * x +
        (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * x ^ 2
    · rw [← Real.sqrt_sq hpos_lin.le]
      exact Real.sqrt_lt_sqrt hnonneg hdisc_lt
    · push Not at hnonneg
      rw [Real.sqrt_eq_zero_of_nonpos hnonneg.le]
      exact hpos_lin
  linarith

/-- Counterexample showing why Remark 1 requires a trace-dissipativity condition (such as
`μ_Re ≥ 0`): for `σ = 1`, `β = 1 + 10i`, `μ = -1 + i`, `a = 1`, we have `γ = -18 < 0` and
`x_2 = -9 < 0`, yet `realDispersionRelation σ β μ 1 2 = 1 > 0`. -/
theorem errata_remark1_gamma_neg_positive_growth :
    let σ : ℂ := 1
    let β : ℂ := 1 + 10 * Complex.I
    let μ : ℂ := -1 + Complex.I
    IsSupercriticalSL σ β ∧
      resonantGamma σ β μ 1 < 0 ∧
      realDispersionThreshold σ β μ 1 < 0 ∧
      0 < realDispersionRelation σ β μ 1 2 := by
  intro σ β μ
  have hlc : lcAmplitude σ β = 1 := by
    simp [lcAmplitude_def, σ, β]
  refine ⟨by simp [isSupercriticalSL_iff, σ, β], ?_, ?_, ?_⟩
  · simp [resonantGamma_def, hlc, σ, β, μ]
  · simp [realDispersionThreshold, resonantGamma_def, resonantEpsilon_def, hlc, σ, β, μ]
    norm_num
  · simp [realDispersionRelation, resonantPhi_def, resonantGamma_def, resonantEpsilon_def,
      hlc, σ, β, μ]
    norm_num

/-- When `γ > 0` and `ε > 0`, `realDispersionRelation σ β μ a x > 0` on the entire interval
`0 < x < x_2` (`Remark 1`). -/
theorem realDispersionRelation_pos_of_gamma_pos {σ β μ : ℂ} {a x : ℝ}
    (_hγ : 0 < resonantGamma σ β μ a) (hε : 0 < resonantEpsilon σ β μ a)
    (hx0 : 0 < x) (hx2 : x < realDispersionThreshold σ β μ a) :
    0 < realDispersionRelation σ β μ a x := by
  have hdet_neg : -resonantGamma σ β μ a * x + resonantEpsilon σ β μ a * x ^ 2 < 0 := by
    dsimp [realDispersionThreshold] at hx2
    have hlt : resonantEpsilon σ β μ a * x < resonantGamma σ β μ a := by
      linarith [(lt_div_iff₀ hε).mp hx2]
    nlinarith
  have hdisc_gt : (2 * σ.re + resonantPhi σ β μ a * x) ^ 2 <
      4 * σ.re ^ 2 + 4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * x +
        (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * x ^ 2 := by
    linarith
  have hsqrt_gt : |2 * σ.re + resonantPhi σ β μ a * x| <
      Real.sqrt (4 * σ.re ^ 2 + 4 * (σ.re * resonantPhi σ β μ a + resonantGamma σ β μ a) * x +
        (resonantPhi σ β μ a ^ 2 - 4 * resonantEpsilon σ β μ a) * x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  dsimp [realDispersionRelation]
  have := le_abs_self (2 * σ.re + resonantPhi σ β μ a * x)
  linarith

/-- For `a > 1/2` in the supercritical regime with `μ ≠ 0`, `realDispersionThreshold σ β μ a`
simplifies to `γ_1 / ((2a - 1) |W_LC|^{2(a - 1)})`, so its sign is independent of `a`. -/
theorem realDispersionThreshold_eq_div {σ β μ : ℂ} (h : IsSupercriticalSL σ β)
    (hμ : μ ≠ 0) {a : ℝ} (ha : 1 / 2 < a) :
    realDispersionThreshold σ β μ a =
      (-(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re) / (μ.re ^ 2 + μ.im ^ 2)) /
        ((2 * a - 1) * lcAmplitude σ β ^ (2 * (a - 1))) := by
  have hlc : 0 < lcAmplitude σ β := lcAmplitude_pos h
  have hμ2 : 0 < μ.re ^ 2 + μ.im ^ 2 := by
    have : μ.re ≠ 0 ∨ μ.im ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hμ (Complex.ext h0.1 h0.2)
    rcases this with hr | hi <;> positivity
  have h2a : 0 < 2 * a - 1 := by linarith
  have hp1 : 0 < lcAmplitude σ β ^ (2 * (a - 1)) := Real.rpow_pos_of_pos hlc _
  have hp2 : lcAmplitude σ β ^ (4 * (a - 1)) =
      lcAmplitude σ β ^ (2 * (a - 1)) * lcAmplitude σ β ^ (2 * (a - 1)) := by
    rw [← Real.rpow_add hlc]
    congr 1
    ring
  dsimp [realDispersionThreshold, resonantGamma, resonantEpsilon]
  rw [hp2]
  field_simp [hμ2.ne', h2a.ne', hp1.ne']

/-- **Non-monotone dependence of `x_2(a)` when `|W_LC| < 1` (`Remark 1`)**: for `0 < |W_LC| < 1`
and `γ > 0`, `realDispersionThreshold σ β μ a` is strictly decreasing on `(1/2, aHat]` and strictly
increasing on `[aHat, ∞)`, attaining its unique minimum at `aHat = (1 - 1 / log |W_LC|) / 2`. -/
theorem realDispersionThreshold_nonmonotone {σ β μ : ℂ} (h : IsSupercriticalSL σ β)
    (hlc_lt : lcAmplitude σ β < 1) (hμ : μ ≠ 0)
    (hnum : 0 < -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re)) :
    let aHat := (1 - 1 / Real.log (lcAmplitude σ β)) / 2
    1 / 2 < aHat ∧
      StrictAntiOn (realDispersionThreshold σ β μ) (Set.Ioc (1 / 2) aHat) ∧
      StrictMonoOn (realDispersionThreshold σ β μ) (Set.Ici aHat) := by
  intro aHat
  have hlc : 0 < lcAmplitude σ β := lcAmplitude_pos h
  have hlog : Real.log (lcAmplitude σ β) < 0 := Real.log_neg hlc hlc_lt
  have haHat : 1 / 2 < aHat := by
    dsimp [aHat]
    have : 1 / Real.log (lcAmplitude σ β) < 0 := div_neg_of_pos_of_neg zero_lt_one hlog
    linarith
  have hμ2 : 0 < μ.re ^ 2 + μ.im ^ 2 := by
    have : μ.re ≠ 0 ∨ μ.im ≠ 0 := by
      by_contra h0; push Not at h0; exact hμ (Complex.ext h0.1 h0.2)
    rcases this with hr | hi <;> positivity
  let C : ℝ := -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re) / (μ.re ^ 2 + μ.im ^ 2)
  have hC : 0 < C := div_pos hnum hμ2
  let g : ℝ → ℝ := fun a ↦ (2 * a - 1) * lcAmplitude σ β ^ (2 * (a - 1))
  have hg_pos : ∀ a ∈ Set.Ioi (1 / 2 : ℝ), 0 < g a := by
    intro a ha
    have : 0 < 2 * a - 1 := by linarith [ha.out]
    have := Real.rpow_pos_of_pos hlc (2 * (a - 1))
    dsimp [g]
    positivity
  have hg_deriv : ∀ a : ℝ, HasDerivAt g
      ((2 + (2 * a - 1) * (2 * Real.log (lcAmplitude σ β))) *
        lcAmplitude σ β ^ (2 * (a - 1))) a := by
    intro a
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 a := by
      simpa using ((hasDerivAt_id a).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ lcAmplitude σ β ^ (2 * (x - 1)))
        (lcAmplitude σ β ^ (2 * (a - 1)) * Real.log (lcAmplitude σ β) * 2) a := by
      simp_rw [Real.rpow_def_of_pos hlc]
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.log (lcAmplitude σ β) * (2 * (x - 1)))
          (Real.log (lcAmplitude σ β) * 2) a := by
        simpa using (((hasDerivAt_id a).sub_const 1).const_mul 2).const_mul
          (Real.log (lcAmplitude σ β))
      refine ((Real.hasDerivAt_exp _).comp a hexp).congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hg_mono : StrictMonoOn g (Set.Ioc (1 / 2) aHat) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc (1 / 2) aHat)
      (fun a ha ↦ (hg_deriv a).continuousAt.continuousWithinAt) fun a ha ↦ ?_
    rw [interior_Ioc] at ha
    rw [(hg_deriv a).deriv]
    have hp := Real.rpow_pos_of_pos hlc (2 * (a - 1))
    have hfac : 0 < 2 + (2 * a - 1) * (2 * Real.log (lcAmplitude σ β)) := by
      have hlt : 2 * a - 1 < -1 / Real.log (lcAmplitude σ β) := by
        have := ha.2
        dsimp [aHat] at this
        have hdiv : -1 / Real.log (lcAmplitude σ β) = -(1 / Real.log (lcAmplitude σ β)) := by ring
        linarith
      have hmul : (2 * a - 1) * (-Real.log (lcAmplitude σ β)) < 1 := by
        have := mul_lt_mul_of_pos_right hlt (neg_pos.mpr hlog)
        have hcancel : (-1 / Real.log (lcAmplitude σ β)) * (-Real.log (lcAmplitude σ β)) = 1 := by
          field_simp [hlog.ne]
        linarith
      linarith
    exact mul_pos hfac hp
  have hg_anti : StrictAntiOn g (Set.Ici aHat) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici aHat)
      (fun a ha ↦ (hg_deriv a).continuousAt.continuousWithinAt) fun a ha ↦ ?_
    rw [interior_Ici] at ha
    rw [(hg_deriv a).deriv]
    have hp := Real.rpow_pos_of_pos hlc (2 * (a - 1))
    have hfac : 2 + (2 * a - 1) * (2 * Real.log (lcAmplitude σ β)) < 0 := by
      have hgt : -1 / Real.log (lcAmplitude σ β) < 2 * a - 1 := by
        have ha' : (1 - 1 / Real.log (lcAmplitude σ β)) / 2 < a := ha
        linarith [show -1 / Real.log (lcAmplitude σ β) = -(1 / Real.log (lcAmplitude σ β)) by ring]
      have hmul : 1 < (2 * a - 1) * (-Real.log (lcAmplitude σ β)) := by
        have := mul_lt_mul_of_pos_right hgt (neg_pos.mpr hlog)
        have hcancel : (-1 / Real.log (lcAmplitude σ β)) * (-Real.log (lcAmplitude σ β)) = 1 := by
          field_simp [hlog.ne]
        linarith
      linarith
    exact mul_neg_of_neg_of_pos hfac hp
  refine ⟨haHat, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [realDispersionThreshold_eq_div h hμ hx.1, realDispersionThreshold_eq_div h hμ hy.1]
    exact div_lt_div_of_pos_left hC (hg_pos x hx.1) (hg_mono hx hy hxy)
  · intro x hx y hy hxy
    have hx' : 1 / 2 < x := lt_of_lt_of_le haHat hx
    have hy' : 1 / 2 < y := lt_of_lt_of_le haHat hy
    rw [realDispersionThreshold_eq_div h hμ hx', realDispersionThreshold_eq_div h hμ hy']
    exact div_lt_div_of_pos_left hC (hg_pos y hy') (hg_anti hx hy hxy)

/-- **Monotone decrease of `x_2(a)` when `|W_LC| ≥ 1` (`Remark 1`)**: for `|W_LC| ≥ 1` and
`γ > 0`, `realDispersionThreshold σ β μ a` is strictly decreasing on `(1/2, ∞)`. -/
theorem realDispersionThreshold_strictAntiOn_of_one_le {σ β μ : ℂ} (h : IsSupercriticalSL σ β)
    (hlc_ge : 1 ≤ lcAmplitude σ β) (hμ : μ ≠ 0)
    (hnum : 0 < -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re)) :
    StrictAntiOn (realDispersionThreshold σ β μ) (Set.Ioi (1 / 2)) := by
  have hlc : 0 < lcAmplitude σ β := lcAmplitude_pos h
  have hlog : 0 ≤ Real.log (lcAmplitude σ β) := Real.log_nonneg hlc_ge
  have hμ2 : 0 < μ.re ^ 2 + μ.im ^ 2 := by
    have : μ.re ≠ 0 ∨ μ.im ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hμ (Complex.ext h0.1 h0.2)
    rcases this with hr | hi <;> positivity
  let C : ℝ := -(2 * β.im * (σ.re / β.re) * μ.im + 2 * σ.re * μ.re) / (μ.re ^ 2 + μ.im ^ 2)
  have hC : 0 < C := div_pos hnum hμ2
  let g : ℝ → ℝ := fun a ↦ (2 * a - 1) * lcAmplitude σ β ^ (2 * (a - 1))
  have hg_pos : ∀ a ∈ Set.Ioi (1 / 2 : ℝ), 0 < g a := by
    intro a ha
    have : 0 < 2 * a - 1 := by linarith [ha.out]
    have := Real.rpow_pos_of_pos hlc (2 * (a - 1))
    dsimp [g]
    positivity
  have hg_deriv : ∀ a : ℝ, HasDerivAt g
      ((2 + (2 * a - 1) * (2 * Real.log (lcAmplitude σ β))) *
        lcAmplitude σ β ^ (2 * (a - 1))) a := by
    intro a
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 a := by
      simpa using ((hasDerivAt_id a).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ lcAmplitude σ β ^ (2 * (x - 1)))
        (lcAmplitude σ β ^ (2 * (a - 1)) * Real.log (lcAmplitude σ β) * 2) a := by
      simp_rw [Real.rpow_def_of_pos hlc]
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.log (lcAmplitude σ β) * (2 * (x - 1)))
          (Real.log (lcAmplitude σ β) * 2) a := by
        simpa using (((hasDerivAt_id a).sub_const 1).const_mul 2).const_mul
          (Real.log (lcAmplitude σ β))
      refine ((Real.hasDerivAt_exp _).comp a hexp).congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hg_mono : StrictMonoOn g (Set.Ioi (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (1 / 2))
      (fun a _ ↦ (hg_deriv a).continuousAt.continuousWithinAt) fun a ha ↦ ?_
    rw [interior_Ioi] at ha
    rw [(hg_deriv a).deriv]
    have hp := Real.rpow_pos_of_pos hlc (2 * (a - 1))
    have h2a : 0 < 2 * a - 1 := by linarith [ha.out]
    have hfac : 0 < 2 + (2 * a - 1) * (2 * Real.log (lcAmplitude σ β)) := by
      have : 0 ≤ (2 * a - 1) * (2 * Real.log (lcAmplitude σ β)) := by positivity
      linarith
    exact mul_pos hfac hp
  intro x hx y hy hxy
  rw [realDispersionThreshold_eq_div h hμ hx, realDispersionThreshold_eq_div h hμ hy]
  exact div_lt_div_of_pos_left hC (hg_pos x hx) (hg_mono hx hy hxy)

end RealEigenvalues

end Papers.arxiv_2510_15658
