/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_15106.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Higher-Order Boussinesq System: Spectral Schemes and Non-Homogeneous Nonlinearity

Algebraic spectral-solver derivations and the non-homogeneous variational nonlinearity example in
Section 3 of Capistrano-Filho, Muñoz, and Quintero (`arXiv:2502.15106`,
`5-KdV-existence-numerics-R2.tex`):

1. **Fourier symbol matrix and Cramer's rule** (Subsection 3.1, eqs. (3.1)–(3.2)):
   `symbolMatrix`, `det_symbolMatrix`, `det_symbolMatrix_neg`, `det_symbolMatrix_ne_zero`,
   `cramer_symbolMatrix_iff`, `petviashvili_quotient_eq_one`, `fig1_params_admissible`.
2. **Homogeneous stabilizing factors** (Subsection 3.1, eqs. (3.5)–(3.8)):
   `stabilizingFactor_eq_one_iff`, `stabilizingFactor_eq_one`, `stabilizingFactor_rpow_add_one`,
   `petviashvili_homog_scaling_iff`.
3. **Implicit-explicit `θ`-scheme time stepping** (Subsubsection 3.1.1, eqs. (3.9)–(3.14)):
   `dispW1`, `dispW2`, `fourier_boussinesq_dt_iff`, `dispW1_mul_dispW2_eq_ofReal`,
   `thetaSchemeDenom_re_ge_one`, `thetaSchemeDenom_ne_zero`, `thetaScheme_elim_iff`.
4. **Non-homogeneous nonlinearity example** (Subsection 3.2, lines 1201–1215):
   `nonhomF`, `nonhomF_zero`, `contDiff_top_nonhomF`, `contDiff_nonhomF`, `fderiv_nonhomF_apply`,
   `fderiv_fderiv_nonhomF_apply`, `H1Var_nonhomF`, `H2Var_nonhomF`, `radialDeriv_nonhomF`,
   `radialDeriv_radialDeriv_nonhomF`, `nonhomF_assumption_a`, `nonhomF_assumption_b`,
   `K_nonhomF_gaussian_pos`, `nonhomF_assumption_c`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Lines 931–1026 (`\label{v_eq}`–`\label{iteration_4}`): Subsection 3.1 Fourier symbol matrix,
    Cramer's rule, Petviashvili quotient, and homogeneous stabilizing factors.
  * Line 1054: Figure 1 admissible parameter witness.
  * Lines 1122–1158 (`\label{u_equation}`–`\label{evol2}`): Subsubsection 3.1.1 dispersive symbols
    `W₁, W₂`, denominator positivity, and `θ`-scheme elimination.
  * Lines 1201–1215: Subsection 3.2 non-homogeneous potential `F`, `H₁`, `H₂`, and assumptions
    (a)–(c).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti

namespace Papers.arxiv_2502_15106

/-! ### 1. Fourier Symbol Matrix and Cramer's Rule (Subsection 3.1) -/

/-- Fourier symbol matrix `D(k)` of the linear traveling-wave operator in Subsection 3.1. -/
def symbolMatrix (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ω * (1 + d * k ^ 2 + d₂ * k ^ 4)
    | 0, 1 => 1 - c * k ^ 2 + c₂ * k ^ 4
    | 1, 0 => 1 - a * k ^ 2 + a₂ * k ^ 4
    | 1, 1 => -ω * (1 + b * k ^ 2 + b₂ * k ^ 4)

theorem symbolMatrix_def (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -ω * (1 + d * k ^ 2 + d₂ * k ^ 4)
        | 0, 1 => 1 - c * k ^ 2 + c₂ * k ^ 4
        | 1, 0 => 1 - a * k ^ 2 + a₂ * k ^ 4
        | 1, 1 => -ω * (1 + b * k ^ 2 + b₂ * k ^ 4) := (rfl)

@[simp] theorem symbolMatrix_apply_00 (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k 0 0 = -ω * (1 + d * k ^ 2 + d₂ * k ^ 4) := (rfl)

@[simp] theorem symbolMatrix_apply_01 (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k 0 1 = 1 - c * k ^ 2 + c₂ * k ^ 4 := (rfl)

@[simp] theorem symbolMatrix_apply_10 (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k 1 0 = 1 - a * k ^ 2 + a₂ * k ^ 4 := (rfl)

@[simp] theorem symbolMatrix_apply_11 (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k 1 1 = -ω * (1 + b * k ^ 2 + b₂ * k ^ 4) := (rfl)

/-- Explicit determinant of the Fourier symbol matrix `D(k)`. -/
theorem det_symbolMatrix (a b c a₂ b₂ c₂ d d₂ ω k : ℝ) :
    (symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k).det =
      (-ω * (1 + d * k ^ 2 + d₂ * k ^ 4)) * (-ω * (1 + b * k ^ 2 + b₂ * k ^ 4)) -
        (1 - c * k ^ 2 + c₂ * k ^ 4) * (1 - a * k ^ 2 + a₂ * k ^ 4) := by
  rw [Matrix.det_fin_two]
  simp only [symbolMatrix_apply_00, symbolMatrix_apply_01, symbolMatrix_apply_10,
    symbolMatrix_apply_11]

/-- For symmetric dispersion parameters `d = b > 0`, `d₂ = b₂ > 0` and sub-critical wave speed
`|ω| < omegaMax a b c a₂ b₂ c₂` (which entails `a, c < 0` and `a₂, c₂ > 0`), the symbol
determinant `det D(k)` is strictly negative for every wavenumber `k ∈ ℝ`. -/
theorem det_symbolMatrix_neg {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (k : ℝ) :
    (symbolMatrix a b c a₂ b₂ c₂ b b₂ ω k).det < 0 := by
  rw [det_symbolMatrix]
  have h1 := abs_lt_one_of_lt_omegaMax hω
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hk4 : 0 ≤ k ^ 4 := by positivity
  set P : ℝ := 1 + b * k ^ 2 + b₂ * k ^ 4
  have hP : 0 ≤ |ω| * P := mul_nonneg (abs_nonneg ω) (by positivity)
  have hA : |ω| * P < 1 - a * k ^ 2 + a₂ * k ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_abs_lt_neg_a_of_lt_omegaMax hb hω).le hk2,
      mul_le_mul_of_nonneg_right (mul_abs_lt_a₂_of_lt_omegaMax hb₂ hω).le hk4]
  have hC : |ω| * P < 1 - c * k ^ 2 + c₂ * k ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_abs_lt_neg_c_of_lt_omegaMax hb hω).le hk2,
      mul_le_mul_of_nonneg_right (mul_abs_lt_c₂_of_lt_omegaMax hb₂ hω).le hk4]
  have hprod := mul_lt_mul'' hC hA hP hP
  have hsq : (-ω * P) * (-ω * P) = (|ω| * P) * (|ω| * P) := by
    calc (-ω * P) * (-ω * P) = ω ^ 2 * P ^ 2 := by ring
      _ = |ω| ^ 2 * P ^ 2 := by rw [sq_abs]
      _ = (|ω| * P) * (|ω| * P) := by ring
  linarith

/-- Consequently, `det D(k) ≠ 0` for every wavenumber `k ∈ ℝ` in the sub-critical regime. -/
theorem det_symbolMatrix_ne_zero {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (k : ℝ) :
    (symbolMatrix a b c a₂ b₂ c₂ b b₂ ω k).det ≠ 0 :=
  (det_symbolMatrix_neg hb hb₂ hω k).ne

/-- Cramer's rule equivalence between the Fourier-transformed traveling-wave system and the
explicit expressions (3.1)–(3.2). -/
theorem cramer_symbolMatrix_iff {a b c a₂ b₂ c₂ d d₂ ω k : ℝ}
    (hdet : (symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k).det ≠ 0)
    (vHat ψHat H1Hat H2Hat : ℂ) :
    let D := symbolMatrix a b c a₂ b₂ c₂ d d₂ ω k
    ((D 0 0 : ℂ) * vHat + (D 0 1 : ℂ) * ψHat = H1Hat ∧
      (D 1 0 : ℂ) * vHat + (D 1 1 : ℂ) * ψHat = H2Hat) ↔
      (vHat = (H1Hat * (D 1 1 : ℂ) - H2Hat * (D 0 1 : ℂ)) / (D.det : ℂ) ∧
        ψHat = (H2Hat * (D 0 0 : ℂ) - H1Hat * (D 1 0 : ℂ)) / (D.det : ℂ)) := by
  intro D
  have hdetC : (D.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  have hdetEq : (D.det : ℂ) = (D 0 0 : ℂ) * (D 1 1 : ℂ) - (D 0 1 : ℂ) * (D 1 0 : ℂ) := by
    rw [Matrix.det_fin_two]; push_cast; rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [eq_div_iff hdetC, hdetEq]; linear_combination (D 1 1 : ℂ) * h1 - (D 0 1 : ℂ) * h2,
      by rw [eq_div_iff hdetC, hdetEq]; linear_combination (D 0 0 : ℂ) * h2 - (D 1 0 : ℂ) * h1⟩
  · rintro ⟨hv, hψ⟩
    rw [eq_div_iff hdetC] at hv hψ
    have h1' : (D.det : ℂ) * ((D 0 0 : ℂ) * vHat + (D 0 1 : ℂ) * ψHat - H1Hat) = 0 := by
      linear_combination (D 0 0 : ℂ) * hv + (D 0 1 : ℂ) * hψ + H1Hat * hdetEq.symm
    have h2' : (D.det : ℂ) * ((D 1 0 : ℂ) * vHat + (D 1 1 : ℂ) * ψHat - H2Hat) = 0 := by
      linear_combination (D 1 0 : ℂ) * hv + (D 1 1 : ℂ) * hψ + H2Hat * hdetEq.symm
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hdetC),
      sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hdetC)⟩

/-- Petviashvili quotient fixed-point identity (`P₁(v) = 1` / `P₂(ψ) = 1`, Subsection 3.1). -/
theorem petviashvili_quotient_eq_one {ι : Type*} (s : Finset ι) (det vHat rhs : ι → ℂ)
    (heq : ∀ k ∈ s, det k * vHat k = rhs k) (hden : ∑ k ∈ s, rhs k * vHat k ≠ 0) :
    (∑ k ∈ s, det k * vHat k ^ 2) / (∑ k ∈ s, rhs k * vHat k) = 1 := by
  have hnum : ∑ k ∈ s, det k * vHat k ^ 2 = ∑ k ∈ s, rhs k * vHat k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [sq, ← mul_assoc, heq k hk]
  rw [hnum, div_self hden]

/-! ### 2. Homogeneous Stabilizing Factors (Subsection 3.1, eqs. 3.5–3.8) -/

/-- Characterization of the homogeneous stabilizing factor (`\label{Pequations}`–
`\label{solit_curve}`): for `p, M, α > 0`, `α² / α^{p + 2} · M = 1 ↔ α = M^{1/p}`. -/
theorem stabilizingFactor_eq_one_iff {p M α : ℝ} (hp : 0 < p) (hM : 0 < M) (hα : 0 < α) :
    α ^ (2 : ℕ) / α ^ (p + 2) * M = 1 ↔ α = M ^ (1 / p) := by
  have hpow : α ^ (p + 2) = α ^ p * α ^ (2 : ℕ) := by rw [Real.rpow_add hα, Real.rpow_two]
  have hp_ne : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
  have hsimp : α ^ (2 : ℕ) / α ^ (p + 2) * M = M / α ^ p := by
    rw [hpow]; field_simp [pow_ne_zero 2 hα.ne', hp_ne]
  rw [hsimp, div_eq_one_iff_eq hp_ne]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, ← Real.rpow_mul hM.le, one_div_mul_cancel hp.ne', Real.rpow_one]⟩
  calc α = (α ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hα.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = M ^ (1 / p) := by rw [h]

/-- Direct substitution of `α = M^{1/p}` into `α² / α^{p + 2} · M = 1` (eqs. (3.5)–(3.6)). -/
theorem stabilizingFactor_eq_one {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    (M ^ (1 / p)) ^ (2 : ℕ) / (M ^ (1 / p)) ^ (p + 2) * M = 1 :=
  (stabilizingFactor_eq_one_iff hp hM (Real.rpow_pos_of_pos hM (1 / p))).mpr rfl

/-- Iteration rescaling identity `α^{p + 1} = M^{(p + 1)/p}` justifying eqs. (3.7)–(3.8). -/
theorem stabilizingFactor_rpow_add_one {p M : ℝ} (hM : 0 < M) :
    (M ^ (1 / p)) ^ (p + 1) = M ^ ((p + 1) / p) := by
  rw [← Real.rpow_mul hM.le, one_div_mul_eq_div]

/-- Petviashvili scaling equivalence for `(p + 1)`-homogeneous nonlinearities: `(α² · num) /
(α^{p + 1} · (α · den)) = 1 ↔ α = (num / den)^{1/p}`. -/
theorem petviashvili_homog_scaling_iff {p num den α : ℝ} (hp : 0 < p)
    (hM : 0 < num / den) (hα : 0 < α) :
    (α ^ (2 : ℕ) * num) / (α ^ (p + 1) * (α * den)) = 1 ↔ α = (num / den) ^ (1 / p) := by
  have hcomb : α ^ (p + 1) * α = α ^ (p + 2) := by
    calc α ^ (p + 1) * α = α ^ (p + 1) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = α ^ (p + 1 + 1) := (Real.rpow_add hα (p + 1) 1).symm
      _ = α ^ (p + 2) := by ring_nf
  rw [show (α ^ (2 : ℕ) * num) / (α ^ (p + 1) * (α * den)) =
      α ^ (2 : ℕ) / α ^ (p + 2) * (num / den) by rw [← mul_assoc, hcomb]; ring]
  exact stabilizingFactor_eq_one_iff hp hM hα

/-! ### 3. Implicit-Explicit `θ`-Scheme Time Stepping (Subsubsection 3.1.1) -/

/-- First Fourier dispersive multiplier `W₁(k)` in the evolution system (3.9). -/
def dispW1 (c c₂ d d₂ k : ℝ) : ℂ :=
  (-Complex.I * k + c * Complex.I * k ^ 3 - c₂ * Complex.I * k ^ 5) /
    (1 + d * k ^ 2 + d₂ * k ^ 4)

/-- Second Fourier dispersive multiplier `W₂(k)` in the evolution system (3.10). -/
def dispW2 (a a₂ b b₂ k : ℝ) : ℂ :=
  (-Complex.I * k + a * Complex.I * k ^ 3 - a₂ * Complex.I * k ^ 5) /
    (1 + b * k ^ 2 + b₂ * k ^ 4)

theorem dispW1_def (c c₂ d d₂ k : ℝ) :
    dispW1 c c₂ d d₂ k =
      (-Complex.I * k + c * Complex.I * k ^ 3 - c₂ * Complex.I * k ^ 5) /
        (1 + d * k ^ 2 + d₂ * k ^ 4) := (rfl)

theorem dispW2_def (a a₂ b b₂ k : ℝ) :
    dispW2 a a₂ b b₂ k =
      (-Complex.I * k + a * Complex.I * k ^ 3 - a₂ * Complex.I * k ^ 5) /
        (1 + b * k ^ 2 + b₂ * k ^ 4) := (rfl)

/-- Algebraic reduction of the Fourier-transformed fifth-order Boussinesq evolution equations
(Subsubsection 3.1.1) to eqs. (3.9)–(3.10). -/
theorem fourier_boussinesq_dt_iff {a b c a₂ b₂ c₂ d d₂ k : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hd : 0 < d) (hd₂ : 0 < d₂)
    (uHat ηHat uDot ηDot H1Hat H2Hat : ℂ) :
    ((1 + (d : ℂ) * (k : ℂ) ^ 2 + (d₂ : ℂ) * (k : ℂ) ^ 4) * uDot +
        (Complex.I * k + c * (Complex.I * k) ^ 3 + c₂ * (Complex.I * k) ^ 5) * ηHat =
          Complex.I * k * H1Hat ∧
      (1 + (b : ℂ) * (k : ℂ) ^ 2 + (b₂ : ℂ) * (k : ℂ) ^ 4) * ηDot +
        (Complex.I * k + a * (Complex.I * k) ^ 3 + a₂ * (Complex.I * k) ^ 5) * uHat =
          Complex.I * k * H2Hat) ↔
      (uDot = dispW1 c c₂ d d₂ k * ηHat +
          Complex.I * k * H1Hat / (1 + d * k ^ 2 + d₂ * k ^ 4) ∧
        ηDot = dispW2 a a₂ b b₂ k * uHat +
          Complex.I * k * H2Hat / (1 + b * k ^ 2 + b₂ * k ^ 4)) := by
  have hd_ne : (1 + (d : ℂ) * (k : ℂ) ^ 2 + (d₂ : ℂ) * (k : ℂ) ^ 4) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + d * k ^ 2 + d₂ * k ^ 4).ne'
  have hb_ne : (1 + (b : ℂ) * (k : ℂ) ^ 2 + (b₂ : ℂ) * (k : ℂ) ^ 4) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + b * k ^ 2 + b₂ * k ^ 4).ne'
  have hI (α α₂ : ℝ) : Complex.I * (k : ℂ) + (α : ℂ) * (Complex.I * k) ^ 3 +
      (α₂ : ℂ) * (Complex.I * k) ^ 5 =
      -(-Complex.I * k + α * Complex.I * k ^ 3 - α₂ * Complex.I * k ^ 5) := by
    have hi3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
    have hi5 : Complex.I ^ 5 = Complex.I := by
      linear_combination (Complex.I ^ 3 - Complex.I) * Complex.I_sq
    rw [mul_pow, mul_pow, hi3, hi5]; ring
  rw [dispW1_def, dispW2_def, hI c c₂, hI a a₂]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hd_ne]; linear_combination h1,
      by rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hb_ne]; linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hd_ne] at h1
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hb_ne] at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- The product `W₁(k) · W₂(k)` is real-valued for all real parameters and wavenumbers `k`. -/
theorem dispW1_mul_dispW2_eq_ofReal (a b c a₂ b₂ c₂ d d₂ k : ℝ) :
    dispW1 c c₂ d d₂ k * dispW2 a a₂ b b₂ k =
      ((-(k ^ 2 * (1 - c * k ^ 2 + c₂ * k ^ 4) * (1 - a * k ^ 2 + a₂ * k ^ 4)) /
        ((1 + d * k ^ 2 + d₂ * k ^ 4) * (1 + b * k ^ 2 + b₂ * k ^ 4)) : ℝ) : ℂ) := by
  rw [dispW1_def, dispW2_def, div_mul_div_comm]
  have hnum :
      (-Complex.I * (k : ℂ) + c * Complex.I * k ^ 3 - c₂ * Complex.I * k ^ 5) *
        (-Complex.I * k + a * Complex.I * k ^ 3 - a₂ * Complex.I * k ^ 5) =
      ((-(k ^ 2 * (1 - c * k ^ 2 + c₂ * k ^ 4) * (1 - a * k ^ 2 + a₂ * k ^ 4)) : ℝ) : ℂ) := by
    push_cast
    linear_combination (k : ℂ) ^ 2 * (1 - c * k ^ 2 + c₂ * k ^ 4) *
      (1 - a * k ^ 2 + a₂ * k ^ 4) * Complex.I_sq
  rw [hnum]; push_cast; rfl

/-- Under the standing sign assumptions, the `θ`-scheme denominator `1 - Δt² W₁ W₂ θ²` has real
part at least `1` for every wavenumber `k`, step size `Δt`, and implicitness parameter `θ`. -/
theorem thetaSchemeDenom_re_ge_one {a b c a₂ b₂ c₂ d d₂ : ℝ}
    (ha : a < 0) (hc : c < 0) (hb : 0 < b) (hd : 0 < d)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂)
    (k Δt θ : ℝ) :
    1 ≤ (1 - (Δt : ℂ) ^ 2 * dispW1 c c₂ d d₂ k * dispW2 a a₂ b b₂ k * (θ : ℂ) ^ 2).re := by
  set r : ℝ := k ^ 2 * (1 - c * k ^ 2 + c₂ * k ^ 4) * (1 - a * k ^ 2 + a₂ * k ^ 4) /
    ((1 + d * k ^ 2 + d₂ * k ^ 4) * (1 + b * k ^ 2 + b₂ * k ^ 4))
  have hmul : (Δt : ℂ) ^ 2 * dispW1 c c₂ d d₂ k * dispW2 a a₂ b b₂ k * (θ : ℂ) ^ 2 =
      ((-(Δt ^ 2 * r * θ ^ 2) : ℝ) : ℂ) := by
    rw [mul_assoc ((Δt : ℂ) ^ 2), dispW1_mul_dispW2_eq_ofReal]; push_cast [r]; ring
  rw [hmul, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hA : 0 ≤ 1 - a * k ^ 2 + a₂ * k ^ 4 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg k),
      mul_nonneg ha₂.le (show (0 : ℝ) ≤ k ^ 4 by positivity)]
  have hC : 0 ≤ 1 - c * k ^ 2 + c₂ * k ^ 4 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hc.le) (sq_nonneg k),
      mul_nonneg hc₂.le (show (0 : ℝ) ≤ k ^ 4 by positivity)]
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) hC) hA) (by positivity)
  linarith [mul_nonneg (mul_nonneg (sq_nonneg Δt) hr) (sq_nonneg θ)]

/-- Nonvanishing of the `θ`-scheme denominator `1 - Δt² W₁ W₂ θ²` for all `k, Δt, θ ∈ ℝ` under the
standing sign assumptions (Subsubsection 3.1.1, eq. (3.13)). -/
theorem thetaSchemeDenom_ne_zero {a b c a₂ b₂ c₂ d d₂ : ℝ}
    (ha : a < 0) (hc : c < 0) (hb : 0 < b) (hd : 0 < d)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂)
    (k Δt θ : ℝ) :
    1 - (Δt : ℂ) ^ 2 * dispW1 c c₂ d d₂ k * dispW2 a a₂ b b₂ k * (θ : ℂ) ^ 2 ≠ 0 := by
  intro hzero
  have hre := thetaSchemeDenom_re_ge_one ha hc hb hd ha₂ hb₂ hc₂ hd₂ k Δt θ
  rw [hzero, Complex.zero_re] at hre
  linarith

/-- Exact algebraic equivalence between the coupled implicit-explicit `θ`-scheme (3.11)–(3.12)
and the eliminated update formulas (3.13)–(3.14). -/
theorem thetaScheme_elim_iff {u₀ u₁ η₀ η₁ L₁ L₂ W₁ W₂ : ℂ} {Δt θ : ℝ}
    (hΔt : Δt ≠ 0)
    (hdenom : 1 - (Δt : ℂ) ^ 2 * W₁ * W₂ * (θ : ℂ) ^ 2 ≠ 0) :
    ((u₁ - u₀) / (Δt : ℂ) = W₁ * ((θ : ℂ) * η₁ + (1 - (θ : ℂ)) * η₀) + L₁ ∧
      (η₁ - η₀) / (Δt : ℂ) = W₂ * ((θ : ℂ) * u₁ + (1 - (θ : ℂ)) * u₀) + L₂) ↔
      (u₁ = ((1 + (Δt : ℂ) ^ 2 * W₁ * W₂ * (θ : ℂ) * (1 - (θ : ℂ))) * u₀ +
          (Δt : ℂ) * W₁ * η₀ + (Δt : ℂ) ^ 2 * W₁ * (θ : ℂ) * L₂ + (Δt : ℂ) * L₁) /
            (1 - (Δt : ℂ) ^ 2 * W₁ * W₂ * (θ : ℂ) ^ 2) ∧
        η₁ = η₀ + (Δt : ℂ) * (θ : ℂ) * W₂ * u₁ +
          (Δt : ℂ) * (1 - (θ : ℂ)) * W₂ * u₀ + (Δt : ℂ) * L₂) := by
  have hd : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  constructor
  · rintro ⟨h1, h2⟩
    have h1m := (div_eq_iff hd).mp h1
    have h2m := (div_eq_iff hd).mp h2
    have hη₁ : η₁ = η₀ + (Δt : ℂ) * (θ : ℂ) * W₂ * u₁ +
        (Δt : ℂ) * (1 - (θ : ℂ)) * W₂ * u₀ + (Δt : ℂ) * L₂ := by linear_combination h2m
    exact ⟨by rw [eq_div_iff hdenom]; linear_combination h1m + (Δt : ℂ) * W₁ * (θ : ℂ) * hη₁, hη₁⟩
  · rintro ⟨hu₁, hη₁⟩
    have hu₁m := (eq_div_iff hdenom).mp hu₁
    exact ⟨by rw [div_eq_iff hd]; linear_combination hu₁m - (Δt : ℂ) * W₁ * (θ : ℂ) * hη₁,
      by rw [div_eq_iff hd]; linear_combination hη₁⟩

/-! ### 4. Section 3.2 Non-Homogeneous Nonlinearity Example -/

/-- Non-homogeneous variational potential of Subsection 3.2 (line 1203):
`F(η, ∂_x η, u, ∂_x u) = (1/4) u⁴ + u (∂_x u)² + (1/4) η⁴ + η (∂_x η)²`. -/
def nonhomF (w : R4) : ℝ :=
  (1 / 4) * w 2 ^ 4 + w 2 * w 3 ^ 2 + (1 / 4) * w 0 ^ 4 + w 0 * w 1 ^ 2

theorem nonhomF_def (w : R4) :
    nonhomF w = (1 / 4) * w 2 ^ 4 + w 2 * w 3 ^ 2 + (1 / 4) * w 0 ^ 4 + w 0 * w 1 ^ 2 := (rfl)

@[simp] theorem nonhomF_zero : nonhomF 0 = 0 := by
  simp [nonhomF_def]

private abbrev pR4 (i : Fin 4) : R4 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma pR4_apply (i : Fin 4) (w : R4) : pR4 i w = w i := (rfl)

private lemma eR4_apply (i j : Fin 4) : eR4 i j = if j = i then 1 else 0 := by
  rw [eR4_def]; simp [EuclideanSpace.single]

/-- `nonhomF` is `C^∞` on `ℝ⁴`. -/
theorem contDiff_top_nonhomF : ContDiff ℝ (⊤ : ℕ∞) nonhomF := by
  have hc (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun w : R4 ↦ w i) := (pR4 i).contDiff
  exact (((contDiff_const.mul ((hc 2).pow 4)).add ((hc 2).mul ((hc 3).pow 2))).add
    (contDiff_const.mul ((hc 0).pow 4))).add ((hc 0).mul ((hc 1).pow 2))

/-- `nonhomF` is `C²` on `ℝ⁴`. -/
theorem contDiff_nonhomF : ContDiff ℝ 2 nonhomF :=
  contDiff_top_nonhomF.of_le (by simp)

private def nonhomFDeriv (w : R4) : R4 →L[ℝ] ℝ :=
  (w 0 ^ 3 + w 1 ^ 2) • pR4 0 + (2 * w 0 * w 1) • pR4 1 +
    (w 2 ^ 3 + w 3 ^ 2) • pR4 2 + (2 * w 2 * w 3) • pR4 3

private lemma hasFDerivAt_coord_pow_succ (i : Fin 4) (n : ℕ) (w : R4) :
    HasFDerivAt (fun x : R4 ↦ x i ^ (n + 1)) ((((n + 1 : ℕ) : ℝ) * w i ^ n) • pR4 i) w := by
  have h : HasFDerivAt (fun x : R4 ↦ x i ^ (n + 1)) (((n + 1) • w i ^ n) • pR4 i) w :=
    ((pR4 i).hasFDerivAt (x := w)).pow (n + 1)
  simpa only [nsmul_eq_mul] using h

private lemma hasFDerivAt_coord_mul_sq (i j : Fin 4) (w : R4) :
    HasFDerivAt (fun x : R4 ↦ x i * x j ^ 2)
      ((w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j) w := by
  have h : HasFDerivAt (fun x : R4 ↦ x i * x j ^ 2)
      (w i • (((2 : ℕ) : ℝ) * w j ^ 1) • pR4 j + w j ^ 2 • pR4 i) w :=
    ((pR4 i).hasFDerivAt (x := w)).mul (hasFDerivAt_coord_pow_succ j 1 w)
  have heq : w i • (((2 : ℕ) : ℝ) * w j ^ 1) • pR4 j + w j ^ 2 • pR4 i =
      (w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j := by
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, pR4_apply]; push_cast; ring
  rwa [heq] at h

private lemma hasFDerivAt_nonhomF (w : R4) : HasFDerivAt nonhomF (nonhomFDeriv w) w := by
  have hpair (i j : Fin 4) :
      HasFDerivAt (fun x : R4 ↦ (1 / 4 : ℝ) * x i ^ 4 + x i * x j ^ 2)
        ((w i ^ 3 + w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j) w := by
    have h : HasFDerivAt (fun x : R4 ↦ (1 / 4 : ℝ) * x i ^ 4 + x i * x j ^ 2)
        ((1 / 4 : ℝ) • (((4 : ℕ) : ℝ) * w i ^ 3) • pR4 i +
          ((w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j)) w :=
      ((hasFDerivAt_coord_pow_succ i 3 w).const_mul (1 / 4 : ℝ)).add
        (hasFDerivAt_coord_mul_sq i j w)
    have heq : (1 / 4 : ℝ) • (((4 : ℕ) : ℝ) * w i ^ 3) • pR4 i +
        ((w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j) =
        (w i ^ 3 + w j ^ 2) • pR4 i + (2 * w i * w j) • pR4 j := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, pR4_apply]; push_cast; ring
    rwa [heq] at h
  have hsum : HasFDerivAt nonhomF
      (((w 2 ^ 3 + w 3 ^ 2) • pR4 2 + (2 * w 2 * w 3) • pR4 3) +
        ((w 0 ^ 3 + w 1 ^ 2) • pR4 0 + (2 * w 0 * w 1) • pR4 1)) w := by
    have h := (hpair 2 3).add (hpair 0 1)
    have hf : ((fun x : R4 ↦ (1 / 4 : ℝ) * x 2 ^ 4 + x 2 * x 3 ^ 2) +
        fun x : R4 ↦ (1 / 4 : ℝ) * x 0 ^ 4 + x 0 * x 1 ^ 2) = nonhomF :=
      funext fun x ↦ by simp only [Pi.add_apply, nonhomF_def]; ring
    rwa [hf] at h
  have heq : ((w 2 ^ 3 + w 3 ^ 2) • pR4 2 + (2 * w 2 * w 3) • pR4 3) +
      ((w 0 ^ 3 + w 1 ^ 2) • pR4 0 + (2 * w 0 * w 1) • pR4 1) = nonhomFDeriv w := by
    ext v; simp only [nonhomFDeriv, add_apply, smul_apply, smul_eq_mul, pR4_apply]; ring
  rwa [heq] at hsum

private lemma fderiv_nonhomF_eq : fderiv ℝ nonhomF = nonhomFDeriv :=
  funext fun w ↦ (hasFDerivAt_nonhomF w).fderiv

/-- Explicit first Fréchet derivative of `nonhomF`. -/
theorem fderiv_nonhomF_apply (w h : R4) :
    fderiv ℝ nonhomF w h =
      (w 0 ^ 3 + w 1 ^ 2) * h 0 + 2 * w 0 * w 1 * h 1 +
        (w 2 ^ 3 + w 3 ^ 2) * h 2 + 2 * w 2 * w 3 * h 3 := by
  rw [fderiv_nonhomF_eq]
  simp only [nonhomFDeriv, add_apply, smul_apply, smul_eq_mul, pR4_apply]

private def nonhomFDeriv2 (w : R4) : R4 →L[ℝ] (R4 →L[ℝ] ℝ) :=
  ((3 * w 0 ^ 2) • pR4 0 + (2 * w 1) • pR4 1).smulRight (pR4 0) +
  ((2 * w 1) • pR4 0 + (2 * w 0) • pR4 1).smulRight (pR4 1) +
  ((3 * w 2 ^ 2) • pR4 2 + (2 * w 3) • pR4 3).smulRight (pR4 2) +
  ((2 * w 3) • pR4 2 + (2 * w 2) • pR4 3).smulRight (pR4 3)

private lemma hasFDerivAt_nonhomFDeriv (w : R4) :
    HasFDerivAt nonhomFDeriv (nonhomFDeriv2 w) w := by
  have hc (i j : Fin 4) : HasFDerivAt (fun x : R4 ↦ x i ^ 3 + x j ^ 2)
      ((3 * w i ^ 2) • pR4 i + (2 * w j) • pR4 j) w := by
    have h : HasFDerivAt (fun x : R4 ↦ x i ^ 3 + x j ^ 2)
        ((((3 : ℕ) : ℝ) * w i ^ 2) • pR4 i + (((2 : ℕ) : ℝ) * w j ^ 1) • pR4 j) w :=
      (hasFDerivAt_coord_pow_succ i 2 w).add (hasFDerivAt_coord_pow_succ j 1 w)
    have heq : (((3 : ℕ) : ℝ) * w i ^ 2) • pR4 i + (((2 : ℕ) : ℝ) * w j ^ 1) • pR4 j =
        (3 * w i ^ 2) • pR4 i + (2 * w j) • pR4 j := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, pR4_apply]; push_cast; ring
    rwa [heq] at h
  have hm (i j : Fin 4) : HasFDerivAt (fun x : R4 ↦ 2 * x i * x j)
      ((2 * w j) • pR4 i + (2 * w i) • pR4 j) w := by
    have h : HasFDerivAt (fun x : R4 ↦ 2 * x i * x j)
        ((2 * w i) • pR4 j + w j • (2 : ℝ) • pR4 i) w :=
      (((pR4 i).hasFDerivAt (x := w)).const_mul (2 : ℝ)).mul ((pR4 j).hasFDerivAt (x := w))
    have heq : (2 * w i) • pR4 j + w j • (2 : ℝ) • pR4 i =
        (2 * w j) • pR4 i + (2 * w i) • pR4 j := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, pR4_apply]; ring
    rwa [heq] at h
  exact ((((hc 0 1).smul_const (pR4 0)).add ((hm 0 1).smul_const (pR4 1))).add
    ((hc 2 3).smul_const (pR4 2))).add ((hm 2 3).smul_const (pR4 3))

/-- Explicit second Fréchet derivative of `nonhomF`. -/
theorem fderiv_fderiv_nonhomF_apply (w h₁ h₂ : R4) :
    fderiv ℝ (fderiv ℝ nonhomF) w h₁ h₂ =
      (3 * w 0 ^ 2 * h₁ 0 + 2 * w 1 * h₁ 1) * h₂ 0 +
      (2 * w 1 * h₁ 0 + 2 * w 0 * h₁ 1) * h₂ 1 +
      (3 * w 2 ^ 2 * h₁ 2 + 2 * w 3 * h₁ 3) * h₂ 2 +
      (2 * w 3 * h₁ 2 + 2 * w 2 * h₁ 3) * h₂ 3 := by
  rw [fderiv_nonhomF_eq, (hasFDerivAt_nonhomFDeriv w).fderiv]
  simp only [nonhomFDeriv2, add_apply, smulRight_apply, smul_apply, smul_eq_mul, pR4_apply]

/-- First variational Euler–Lagrange nonlinearity for `nonhomF` (Subsection 3.2, line 1210):
`H₁(q, r, z, s, t, w) = q³ - r² - 2 z q`. -/
theorem H1Var_nonhomF (q r z s t w : ℝ) :
    H1Var nonhomF q r z s t w = q ^ 3 - r ^ 2 - 2 * z * q := by
  rw [H1Var_def]; dsimp only
  rw [fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply,
    fderiv_fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply]
  simp only [eR4_apply]; norm_num; ring

/-- Second variational Euler–Lagrange nonlinearity for `nonhomF` (Subsection 3.2, line 1214):
`H₂(q, r, z, s, t, w) = s³ - t² - 2 w s`. -/
theorem H2Var_nonhomF (q r z s t w : ℝ) :
    H2Var nonhomF q r z s t w = s ^ 3 - t ^ 2 - 2 * w * s := by
  rw [H2Var_def]; dsimp only
  rw [fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply,
    fderiv_fderiv_nonhomF_apply, fderiv_fderiv_nonhomF_apply]
  simp only [eR4_apply]; norm_num; ring

/-- Explicit Euler radial derivative `G(w) = w · ∇F(w)` for `nonhomF`. -/
theorem radialDeriv_nonhomF (w : R4) :
    radialDeriv nonhomF w = w 0 ^ 4 + 3 * w 0 * w 1 ^ 2 + w 2 ^ 4 + 3 * w 2 * w 3 ^ 2 := by
  rw [radialDeriv_def, fderiv_nonhomF_apply]; ring

/-- Explicit second Euler radial derivative `w · ∇G(w)` for `nonhomF`. -/
theorem radialDeriv_radialDeriv_nonhomF (w : R4) :
    radialDeriv (radialDeriv nonhomF) w =
      4 * w 0 ^ 4 + 9 * w 0 * w 1 ^ 2 + 4 * w 2 ^ 4 + 9 * w 2 * w 3 ^ 2 := by
  have hG : radialDeriv nonhomF =
      fun x : R4 ↦ x 0 ^ 4 + 3 * (x 0 * x 1 ^ 2) + x 2 ^ 4 + 3 * (x 2 * x 3 ^ 2) :=
    funext fun x ↦ by rw [radialDeriv_nonhomF]; ring
  rw [radialDeriv_def, hG]
  have hd : HasFDerivAt
      (fun x : R4 ↦ x 0 ^ 4 + 3 * (x 0 * x 1 ^ 2) + x 2 ^ 4 + 3 * (x 2 * x 3 ^ 2))
      ((((4 : ℕ) : ℝ) * w 0 ^ 3) • pR4 0 +
        (3 : ℝ) • ((w 1 ^ 2) • pR4 0 + (2 * w 0 * w 1) • pR4 1) +
        (((4 : ℕ) : ℝ) * w 2 ^ 3) • pR4 2 +
        (3 : ℝ) • ((w 3 ^ 2) • pR4 2 + (2 * w 2 * w 3) • pR4 3)) w :=
    (((hasFDerivAt_coord_pow_succ 0 3 w).add
      ((hasFDerivAt_coord_mul_sq 0 1 w).const_mul (3 : ℝ))).add
      (hasFDerivAt_coord_pow_succ 2 3 w)).add
      ((hasFDerivAt_coord_mul_sq 2 3 w).const_mul (3 : ℝ))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, pR4_apply]; push_cast; ring

/-- `nonhomF` satisfies structural assumption (a) with `p = 1`:
`(1 + 2) G(w) ≤ w · ∇G(w)` for all `w ∈ ℝ⁴`. -/
theorem nonhomF_assumption_a (w : R4) :
    (1 + 2) * radialDeriv nonhomF w ≤ radialDeriv (radialDeriv nonhomF) w := by
  rw [radialDeriv_nonhomF, radialDeriv_radialDeriv_nonhomF]
  linarith [sq_nonneg (w 0 ^ 2), sq_nonneg (w 2 ^ 2)]

/-- `nonhomF` satisfies structural assumption (b) with `q₁ = 1`, `q₂ = 2`, and `C = 12`:
`‖D² F(w)‖ ≤ C (‖w‖^1 + ‖w‖^2)` for all `w ∈ ℝ⁴`. -/
theorem nonhomF_assumption_b :
    ∃ C > 0, ∀ w : R4,
      ‖fderiv ℝ (fderiv ℝ nonhomF) w‖ ≤ C * (‖w‖ ^ (1 : ℝ) + ‖w‖ ^ (2 : ℝ)) := by
  refine ⟨12, by norm_num, fun w ↦ ?_⟩
  rw [Real.rpow_one, Real.rpow_two, fderiv_nonhomF_eq, (hasFDerivAt_nonhomFDeriv w).fderiv]
  have hcoord (v : R4) (i : Fin 4) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hsmul (a b : ℝ) (i j k : Fin 4) :
      ‖(a • pR4 i + b • pR4 j).smulRight (pR4 k)‖ ≤ |a| + |b| := by
    have hab : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
    refine opNorm_le_bound _ hab fun h₁ ↦
      opNorm_le_bound _ (mul_nonneg hab (norm_nonneg h₁)) fun h₂ ↦ ?_
    simp only [smulRight_apply, add_apply, smul_apply, smul_eq_mul, pR4_apply, Real.norm_eq_abs,
      abs_mul]
    have hlin : |a * h₁ i + b * h₁ j| ≤ (|a| + |b|) * ‖h₁‖ := by
      calc |a * h₁ i + b * h₁ j|
          ≤ |a| * |h₁ i| + |b| * |h₁ j| := by
            simpa only [abs_mul] using abs_add_le (a * h₁ i) (b * h₁ j)
        _ ≤ |a| * ‖h₁‖ + |b| * ‖h₁‖ := by gcongr <;> exact hcoord h₁ _
        _ = (|a| + |b|) * ‖h₁‖ := by ring
    exact mul_le_mul hlin (hcoord h₂ k) (abs_nonneg _) (mul_nonneg hab (norm_nonneg _))
  have hsq (i : Fin 4) : |3 * w i ^ 2| ≤ 3 * ‖w‖ ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    gcongr; exact hcoord w i
  have hlin (i : Fin 4) : |2 * w i| ≤ 2 * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr; exact hcoord w i
  have htri : ‖nonhomFDeriv2 w‖ ≤
      ‖((3 * w 0 ^ 2) • pR4 0 + (2 * w 1) • pR4 1).smulRight (pR4 0)‖ +
      ‖((2 * w 1) • pR4 0 + (2 * w 0) • pR4 1).smulRight (pR4 1)‖ +
      ‖((3 * w 2 ^ 2) • pR4 2 + (2 * w 3) • pR4 3).smulRight (pR4 2)‖ +
      ‖((2 * w 3) • pR4 2 + (2 * w 2) • pR4 3).smulRight (pR4 3)‖ := by
    unfold nonhomFDeriv2
    grw [norm_add_le, norm_add_le, norm_add_le]
  linarith [htri, hsmul (3 * w 0 ^ 2) (2 * w 1) 0 1 0, hsmul (2 * w 1) (2 * w 0) 0 1 1,
    hsmul (3 * w 2 ^ 2) (2 * w 3) 2 3 2, hsmul (2 * w 3) (2 * w 2) 2 3 3,
    hsq 0, hsq 2, hlin 0, hlin 1, hlin 2, hlin 3, sq_nonneg ‖w‖]

/-- Explicit positivity of `K nonhomF` at the Gaussian witness `(g, g) ∈ H²(ℝ) × H²(ℝ)` where
`g(x) = exp (-x²)`. -/
theorem K_nonhomF_gaussian_pos :
    0 < K nonhomF (energyMk realLineGaussianH2 realLineGaussianH2) := by
  let g : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp (-4 * x ^ 2) + 8 * x ^ 2 * Real.exp (-3 * x ^ 2)
  have hae : (fun x ↦ nonhomF (jet1 (energyMk realLineGaussianH2 realLineGaussianH2) x)) =ᵐ[volume]
      g := by
    filter_upwards [h2ValueL_realLineGaussianH2_ae, h2DerivL_realLineGaussianH2_ae] with x hv hd
    rw [nonhomF_def, jet1_apply_0, jet1_apply_1, jet1_apply_2, jet1_apply_3,
      energyMk_fst, energyMk_snd, hv, hd]
    have h4 : Real.exp (-x ^ 2) ^ 4 = Real.exp (-4 * x ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-x ^ 2) * Real.exp (-x ^ 2) ^ 2 = Real.exp (-3 * x ^ 2) := by
      rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
    dsimp only [g]
    linear_combination (1 / 2) * h4 + 8 * x ^ 2 * h3
  have hint1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-4 * x ^ 2)) (volume : Measure ℝ) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).const_mul (1 / 2)
  have hint2 : Integrable (fun x : ℝ ↦ 8 * x ^ 2 * Real.exp (-3 * x ^ 2)) (volume : Measure ℝ) := by
    refine ((integrable_rpow_mul_exp_neg_mul_sq (b := (3 : ℝ)) (by norm_num)
      (by norm_num : (-1 : ℝ) < (2 : ℝ))).const_mul 8).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.rpow_two, mul_assoc]
  have hpos : ∀ x : ℝ, 0 < g x := fun x ↦ by
    have h1 : 0 < (1 / 2 : ℝ) * Real.exp (-4 * x ^ 2) := mul_pos (by norm_num) (Real.exp_pos _)
    have h2 : 0 ≤ 8 * x ^ 2 * Real.exp (-3 * x ^ 2) := by positivity
    dsimp only [g]; linarith
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  rw [K_def, integral_congr_ae hae,
    integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) (hint1.add hint2), hsupp]
  simp

/-- `nonhomF` satisfies structural assumption (c): there exists `u ∈ X` with `K nonhomF u > 0`. -/
theorem nonhomF_assumption_c : ∃ u : EnergySpace, 0 < K nonhomF u :=
  ⟨energyMk realLineGaussianH2 realLineGaussianH2, K_nonhomF_gaussian_pos⟩

/-- Intended-domain non-vacuity check on the Figure 1 parameter regime
(`b = d = 2, b₂ = d₂ = 5, a = c = -2, a₂ = c₂ = 20, ω = 4/5`, Subsection 3.1, line 1054):
`|ω| < omegaMax` and `det D(k) < 0` for every wavenumber `k ∈ ℝ`. -/
theorem fig1_params_admissible :
    |(4 / 5 : ℝ)| < omegaMax (-2) 2 (-2) 20 5 20 ∧
      ∀ k : ℝ, (symbolMatrix (-2) 2 (-2) 20 5 20 2 5 (4 / 5) k).det < 0 := by
  have hω : |(4 / 5 : ℝ)| < omegaMax (-2) 2 (-2) 20 5 20 := by rw [omegaMax_def]; norm_num
  exact ⟨hω, det_symbolMatrix_neg (by norm_num) (by norm_num) hω⟩

end Papers.arxiv_2502_15106
