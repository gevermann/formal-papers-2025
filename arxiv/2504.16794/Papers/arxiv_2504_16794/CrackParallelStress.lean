module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Hakimzadeh, Noel Walkington, Carlos
   Mora-Corral, George Gazonas, Kaushik Dayal, "Crack Face Contact Modeling is Essential to
   Predict Crack-Parallel Stresses", arXiv:2504.16794 (v1), https://arxiv.org/abs/2504.16794,
   DOI: https://doi.org/10.1115/1.4068510. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16794.ConstitutiveModels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crack-Parallel Loading Analysis Across Constitutive Splits and Poisson Regimes

Formalization of Section 3 ("Crack Growth and Stress Distribution under Crack-Parallel Stresses",
`manuscript.tex`, lines 537–820) of Hakimzadeh, Walkington, Mora-Corral, Gazonas, and Dayal,
*Crack Face Contact
Modeling is Essential to Predict Crack-Parallel Stresses* (`arXiv:2504.16794v1`).

## Main declarations

- `Papers.«arxiv-2504.16794».crackParallelFarFieldStress`,
  `Papers.«arxiv-2504.16794».crackParallelStrain`:
  uniaxial far-field crack-parallel stress `σ₀ e₁ ⊗ e₁` and corresponding linear elastic strain.
- `Papers.«arxiv-2504.16794».isotropicStress_crackParallelStrain`,
  `Papers.«arxiv-2504.16794».eq_crackParallelStrain_of_isotropicStress_eq`:
  exact equivalence between `crackParallelStrain` and Hooke's law `σ(ε) = σ₀ e₁ ⊗ e₁`.
- `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_tension`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_tension_normal_compression`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_tension_parallel_zero`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_tension_negPoisson`,
  `Papers.«arxiv-2504.16794».volDevSplitStress_crackParallel_tension`:
  tensile crack-parallel damaged-stress evaluations for `ν ≥ 0` and `ν < 0`.
- `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_zeroPoisson_compression`,
  `Papers.«arxiv-2504.16794».volDevSplitStress_crackParallel_zeroPoisson_compression`,
  `Papers.«arxiv-2504.16794».volDevSplitStress_crackParallel_compression`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_posPoisson_compression`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_negPoisson_compression`:
  compressive crack-parallel damaged-stress evaluations across `ν = 0`, `ν > 0`, and `ν < 0`.
- `Papers.«arxiv-2504.16794».spectralSplitStress_crackParallel_counterexample`,
  `Papers.«arxiv-2504.16794».crackParallel_intended_domain_witness`:
  disproof of the unscaled source expression (missing `λ` factor at `manuscript.tex:561`) and
  joint intended-domain satisfiability witness.
-/

public section

namespace Papers.arxiv_2504_16794

open Matrix

private theorem spectralSplitStress_stdBasis (lam mu d0 d1 d2 : ℝ) :
    spectralSplitStress lam mu ![d0, d1, d2] ![e1, e2, e3] =
      (lam * macaulayNeg (d0 + d1 + d2) + 2 * mu * macaulayNeg d0) • vecOuter e1 e1 +
        (lam * macaulayNeg (d0 + d1 + d2) + 2 * mu * macaulayNeg d1) • vecOuter e2 e2 +
        (lam * macaulayNeg (d0 + d1 + d2) + 2 * mu * macaulayNeg d2) • vecOuter e3 e3 := by
  simp [spectralSplitStress_def, Fin.sum_univ_three, add_assoc]

/-! ### Crack-Parallel Loading Analysis -/

/-- Uniaxial far-field crack-parallel stress tensor `σ₀ e₁ ⊗ e₁` for a crack with normal `e₂`. -/
def crackParallelFarFieldStress (σ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σ₀ • vecOuter e1 e1

theorem crackParallelFarFieldStress_def (σ₀ : ℝ) :
    crackParallelFarFieldStress σ₀ = σ₀ • vecOuter e1 e1 := by rfl

/-- Linear elastic strain tensor corresponding to uniaxial crack-parallel stress `σ₀ e₁ ⊗ e₁`:
`ε = (σ₀ / (μ (3 λ + 2 μ))) diag(λ + μ, -λ / 2, -λ / 2)`. -/
noncomputable def crackParallelStrain (lam mu σ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (σ₀ / (mu * (3 * lam + 2 * mu))) •
    Matrix.diagonal ![lam + mu, -(lam / 2), -(lam / 2)]

theorem crackParallelStrain_def (lam mu σ₀ : ℝ) :
    crackParallelStrain lam mu σ₀ =
      (σ₀ / (mu * (3 * lam + 2 * mu))) •
        Matrix.diagonal ![lam + mu, -(lam / 2), -(lam / 2)] := by rfl

private theorem crackParallelStrain_zero_zero (lam mu σ₀ : ℝ) :
    crackParallelStrain lam mu σ₀ 0 0 = σ₀ * (lam + mu) / (mu * (3 * lam + 2 * mu)) := by
  simp [crackParallelStrain_def, div_mul_eq_mul_div]

private theorem crackParallelStrain_one_one (lam mu σ₀ : ℝ) :
    crackParallelStrain lam mu σ₀ 1 1 = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
  simp [crackParallelStrain_def, div_mul_eq_mul_div, neg_div]

private theorem crackParallelStrain_two_two (lam mu σ₀ : ℝ) :
    crackParallelStrain lam mu σ₀ 2 2 = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
  simp [crackParallelStrain_def, div_mul_eq_mul_div, neg_div]

private theorem crackParallelStrain_off_diag (lam mu σ₀ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    crackParallelStrain lam mu σ₀ i j = 0 := by
  simp [crackParallelStrain_def, Matrix.diagonal_apply_ne _ hij]

private theorem trace_crackParallelStrain {lam mu : ℝ} (hmu : mu ≠ 0) (σ₀ : ℝ) :
    (crackParallelStrain lam mu σ₀).trace = σ₀ / (3 * lam + 2 * mu) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, crackParallelStrain_zero_zero,
    crackParallelStrain_one_one, crackParallelStrain_two_two]
  by_cases hbulk : 3 * lam + 2 * mu = 0
  · simp [hbulk]
  · field_simp [hmu, hbulk]
    ring

/-- Under isotropic linear elasticity (`μ ≠ 0` and `3 λ + 2 μ ≠ 0`), `crackParallelStrain lam mu σ₀`
produces the uniaxial crack-parallel stress `σ₀ e₁ ⊗ e₁`. -/
theorem isotropicStress_crackParallelStrain {lam mu : ℝ} (hmu : mu ≠ 0)
    (hbulk : 3 * lam + 2 * mu ≠ 0) (σ₀ : ℝ) :
    isotropicStress lam mu (crackParallelStrain lam mu σ₀) =
      crackParallelFarFieldStress σ₀ := by
  have hbulk' : lam * 3 + mu * 2 ≠ 0 := fun h ↦ hbulk (by linear_combination h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isotropicStress_def,
      trace_crackParallelStrain hmu, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply, Pi.single_apply,
      crackParallelStrain_zero_zero, crackParallelStrain_one_one, crackParallelStrain_two_two,
      crackParallelStrain_off_diag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      crackParallelStrain_off_diag _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      crackParallelStrain_off_diag _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      crackParallelStrain_off_diag _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      crackParallelStrain_off_diag _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      crackParallelStrain_off_diag _ _ _ (by decide : (2 : Fin 3) ≠ 1)] <;>
    norm_num <;>
    field_simp [hmu, hbulk, hbulk'] <;>
    ring_nf
  have hfact :
      σ₀ * lam * (lam * 3 + mu * 2)⁻¹ * 3 + σ₀ * mu * (lam * 3 + mu * 2)⁻¹ * 2 =
        σ₀ * ((lam * 3 + mu * 2) * (lam * 3 + mu * 2)⁻¹) := by ring
  rw [hfact, mul_inv_cancel₀ hbulk', mul_one]

/-- Uniqueness of the isotropic linear elastic strain tensor producing `σ₀ e₁ ⊗ e₁` when `μ ≠ 0`
and `3 λ + 2 μ ≠ 0`. -/
theorem eq_crackParallelStrain_of_isotropicStress_eq {lam mu σ₀ : ℝ} (hmu : mu ≠ 0)
    (hbulk : 3 * lam + 2 * mu ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : isotropicStress lam mu ε = crackParallelFarFieldStress σ₀) :
    ε = crackParallelStrain lam mu σ₀ := by
  have h00 := congr_fun (congr_fun hσ 0) 0
  have h11 := congr_fun (congr_fun hσ 1) 1
  have h22 := congr_fun (congr_fun hσ 2) 2
  simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply, Pi.single_apply,
    Matrix.trace, Fin.sum_univ_three] at h00 h11 h22
  norm_num at h00 h11 h22
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [crackParallelStrain_zero_zero, eq_div_iff (mul_ne_zero hmu hbulk)]
    linear_combination (lam + mu) * h00 - (lam / 2) * h11 - (lam / 2) * h22
  · have hij := congr_fun (congr_fun hσ 0) 1
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · have hij := congr_fun (congr_fun hσ 0) 2
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · have hij := congr_fun (congr_fun hσ 1) 0
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · rw [crackParallelStrain_one_one, eq_div_iff (mul_ne_zero hmu hbulk)]
    linear_combination (lam + mu) * h11 - (lam / 2) * h00 - (lam / 2) * h22
  · have hij := congr_fun (congr_fun hσ 1) 2
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · have hij := congr_fun (congr_fun hσ 2) 0
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · have hij := congr_fun (congr_fun hσ 2) 1
    simp only [isotropicStress_def, crackParallelFarFieldStress_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, vecOuter_apply, e1_apply,
      Pi.single_apply] at hij
    norm_num [hmu] at hij
    rw [crackParallelStrain_off_diag _ _ _ (by decide), hij]
  · rw [crackParallelStrain_two_two, eq_div_iff (mul_ne_zero hmu hbulk)]
    linear_combination (lam + mu) * h22 - (lam / 2) * h00 - (lam / 2) * h11

/-- Under tensile crack-parallel loading (`σ₀ > 0`) with `μ > 0`, `3 λ + 2 μ > 0`, and `λ ≥ 0`
(nonnegative Poisson's ratio), the spectral-split damaged stress tensor evaluates to
`-(σ₀ λ / (3 λ + 2 μ)) (e₂ ⊗ e₂ + e₃ ⊗ e₃)`. -/
theorem spectralSplitStress_crackParallel_tension {lam mu σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hmu : 0 < mu)
    (hbulk : 0 < 3 * lam + 2 * mu) (hlam : 0 ≤ lam) :
    let ε := crackParallelStrain lam mu σ₀
    spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] =
      (-(σ₀ * lam / (3 * lam + 2 * mu))) • (vecOuter e2 e2 + vecOuter e3 e3) := by
  intro ε
  have hden : 0 < mu * (3 * lam + 2 * mu) := mul_pos hmu hbulk
  have he0 : 0 < ε 0 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_zero_zero]
    exact div_pos (mul_pos hσ₀ (by linarith)) hden
  have he1 : ε 1 1 ≤ 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_one_one]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hσ₀.le (by linarith))) hden.le
  have hsum : ε 0 0 + ε 1 1 + ε 2 2 = σ₀ / (3 * lam + 2 * mu) := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc, ε] using
      trace_crackParallelStrain hmu.ne' σ₀
  have hsum_pos : 0 < ε 0 0 + ε 1 1 + ε 2 2 := by
    rw [hsum]
    exact div_pos hσ₀ hbulk
  have hneg_sum : macaulayNeg (ε 0 0 + ε 1 1 + ε 2 2) = 0 := by
    rw [macaulayNeg_def, min_eq_left hsum_pos.le]
  have hneg_0 : macaulayNeg (ε 0 0) = 0 := by
    rw [macaulayNeg_def, min_eq_left he0.le]
  have hneg_1 : macaulayNeg (ε 1 1) = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
    rw [macaulayNeg_def, min_eq_right he1]
    exact crackParallelStrain_one_one lam mu σ₀
  have hneg_2 : macaulayNeg (ε 2 2) = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
    have he2 : ε 2 2 = ε 1 1 := by
      dsimp only [ε]
      rw [crackParallelStrain_two_two, crackParallelStrain_one_one]
    rw [he2]
    exact hneg_1
  have hcoeff : 2 * mu * (-(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu))) =
      -(σ₀ * lam / (3 * lam + 2 * mu)) := by
    field_simp [hmu.ne', hbulk.ne']
  rw [spectralSplitStress_stdBasis, hneg_sum, hneg_0, hneg_1, hneg_2]
  simp [hcoeff, smul_add]

/-- When Poisson's ratio is strictly positive (`λ > 0`), spectral splitting produces a spurious
compressive normal stress `-(σ₀ λ / (3 λ + 2 μ)) < 0` in the crack-normal `e₂` direction under
tensile crack-parallel loading (`σ₀ > 0`). -/
theorem spectralSplitStress_crackParallel_tension_normal_compression {lam mu σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (hlam : 0 < lam) :
    let ε := crackParallelStrain lam mu σ₀
    spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] 1 1 < 0 := by
  intro ε
  rw [spectralSplitStress_crackParallel_tension hσ₀ hmu hbulk hlam.le]
  simp only [Matrix.smul_apply, Matrix.add_apply, vecOuter_apply, e2_apply, e3_apply,
    Pi.single_apply, smul_eq_mul]
  norm_num
  exact div_pos (mul_pos hσ₀ hlam) hbulk

/-- Under tensile crack-parallel loading (`σ₀ > 0`) with `λ ≥ 0`, spectral splitting predicts zero
stress along the crack-parallel `e₁` direction instead of sustaining `σ₀`. -/
theorem spectralSplitStress_crackParallel_tension_parallel_zero {lam mu σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (hlam : 0 ≤ lam) :
    let ε := crackParallelStrain lam mu σ₀
    spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] 0 0 = 0 := by
  intro ε
  rw [spectralSplitStress_crackParallel_tension hσ₀ hmu hbulk hlam]
  simp [vecOuter_apply, e2_apply, e3_apply]

/-- In the auxetic tensile regime (`σ₀ > 0`, `μ > 0`, `3 λ + 2 μ > 0`, `λ < 0`, equivalently
`ν < 0`), lateral expansion gives strictly positive transverse strains `ε₁, ε₂ > 0`, so the
spectral-split damaged stress vanishes identically and fails to sustain `σ₀ e₁ ⊗ e₁`. -/
theorem spectralSplitStress_crackParallel_tension_negPoisson {lam mu σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (hlam : lam < 0) :
    let ε := crackParallelStrain lam mu σ₀
    0 < ε 1 1 ∧
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] = 0 := by
  intro ε
  have hden : 0 < mu * (3 * lam + 2 * mu) := mul_pos hmu hbulk
  have he0 : 0 < ε 0 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_zero_zero]
    exact div_pos (mul_pos hσ₀ (by linarith)) hden
  have he1 : 0 < ε 1 1 := by
    dsimp only [ε]
    rw [crackParallelStrain_one_one]
    have hnum : 0 < -(σ₀ * (lam / 2)) := by nlinarith
    exact div_pos hnum hden
  have he2 : 0 < ε 2 2 := by
    have he2_eq : ε 2 2 = ε 1 1 := by
      dsimp only [ε]
      rw [crackParallelStrain_two_two, crackParallelStrain_one_one]
    rw [he2_eq]
    exact he1
  have hsum : 0 < ε 0 0 + ε 1 1 + ε 2 2 := by linarith
  refine ⟨he1, ?_⟩
  rw [spectralSplitStress_stdBasis]
  simp only [macaulayNeg_def, min_eq_left hsum.le, min_eq_left he0.le, min_eq_left he1.le,
    min_eq_left he2.le]
  simp

/-- Under tensile crack-parallel loading (`σ₀ > 0`) with `μ ≠ 0` and `3 λ + 2 μ > 0`, the
volumetric-deviatoric split damaged stress tensor vanishes identically (`σ_split = 0`), failing
to sustain the far-field crack-parallel stress `σ₀ e₁ ⊗ e₁`. -/
theorem volDevSplitStress_crackParallel_tension {lam mu σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hmu : mu ≠ 0)
    (hbulk : 0 < 3 * lam + 2 * mu) :
    volDevSplitStress lam mu (crackParallelStrain lam mu σ₀) = 0 := by
  have htr_pos : 0 < (crackParallelStrain lam mu σ₀).trace := by
    rw [trace_crackParallelStrain hmu]
    exact div_pos hσ₀ hbulk
  simp [volDevSplitStress_def, macaulayNeg_def, min_eq_left htr_pos.le]

/-- Under compressive crack-parallel loading (`σ₀ < 0`) with `μ ≠ 0` and `3 λ + 2 μ > 0`,
volumetric-deviatoric splitting always produces an isotropic hydrostatic stress
`((λ + 2 μ / 3) σ₀ / (3 λ + 2 μ)) I ≠ σ₀ e₁ ⊗ e₁`, independent of the sign of `ν`. -/
theorem volDevSplitStress_crackParallel_compression {lam mu σ₀ : ℝ} (hσ₀ : σ₀ < 0)
    (hmu : mu ≠ 0) (hbulk : 0 < 3 * lam + 2 * mu) :
    volDevSplitStress lam mu (crackParallelStrain lam mu σ₀) =
        ((bulkModulus lam mu * σ₀) / (3 * lam + 2 * mu)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      volDevSplitStress lam mu (crackParallelStrain lam mu σ₀) ≠
        crackParallelFarFieldStress σ₀ := by
  have htr : (crackParallelStrain lam mu σ₀).trace = σ₀ / (3 * lam + 2 * mu) :=
    trace_crackParallelStrain hmu σ₀
  have htr_neg : (crackParallelStrain lam mu σ₀).trace ≤ 0 := by
    rw [htr]
    exact div_nonpos_of_nonpos_of_nonneg hσ₀.le hbulk.le
  have hval :
      volDevSplitStress lam mu (crackParallelStrain lam mu σ₀) =
        ((bulkModulus lam mu * σ₀) / (3 * lam + 2 * mu)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [volDevSplitStress_def, macaulayNeg_def, min_eq_right htr_neg, htr]
    congr 1
    ring
  refine ⟨hval, ?_⟩
  intro heq
  rw [hval] at heq
  have h11 := congr_fun (congr_fun heq 1) 1
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, crackParallelFarFieldStress_def,
    vecOuter_apply, e1_apply, Pi.single_apply, Fin.one_eq_zero_iff] at h11
  norm_num at h11
  have hbulk_mul : bulkModulus lam mu * 3 = 3 * lam + 2 * mu := by
    rw [bulkModulus_def]
    ring
  have hbk_nz : bulkModulus lam mu ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul] at hbulk_mul
    linarith
  rcases h11 with hzero | hdenom
  · rcases hzero with hb0 | hs0
    · exact hbk_nz hb0
    · linarith
  · linarith

/-- In the zero-Poisson-ratio regime (`λ = 0`, `μ > 0`) under compressive crack-parallel loading
(`σ₀ < 0`), spectral splitting reproduces the uniform intact stress `σ₀ e₁ ⊗ e₁`. -/
theorem spectralSplitStress_crackParallel_zeroPoisson_compression {mu σ₀ : ℝ} (hmu : 0 < mu)
    (hσ₀ : σ₀ < 0) :
    let ε := crackParallelStrain 0 mu σ₀
    spectralSplitStress 0 mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] =
      crackParallelFarFieldStress σ₀ := by
  intro ε
  have he0_val : ε 0 0 = σ₀ / (2 * mu) := by
    dsimp only [ε]
    rw [crackParallelStrain_zero_zero]
    field_simp [hmu.ne']
    ring
  have he0 : ε 0 0 ≤ 0 := by
    rw [he0_val]
    exact div_nonpos_of_nonpos_of_nonneg hσ₀.le (by linarith)
  have he1_val : ε 1 1 = 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_one_one]
    simp
  have he2_val : ε 2 2 = 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_two_two]
    simp
  have hneg_0 : macaulayNeg (ε 0 0) = σ₀ / (2 * mu) := by
    rw [macaulayNeg_def, min_eq_right he0, he0_val]
  have hneg_1 : macaulayNeg (ε 1 1) = 0 := by simp [macaulayNeg_def, he1_val]
  have hneg_2 : macaulayNeg (ε 2 2) = 0 := by simp [macaulayNeg_def, he2_val]
  have hcoeff : 2 * mu * (σ₀ / (2 * mu)) = σ₀ := by
    field_simp [hmu.ne']
  rw [spectralSplitStress_stdBasis, hneg_0, hneg_1, hneg_2]
  simp [hcoeff, crackParallelFarFieldStress_def]

/-- In the zero-Poisson-ratio regime (`λ = 0`, `μ > 0`) under compressive crack-parallel loading
(`σ₀ < 0`), volumetric-deviatoric splitting yields a purely hydrostatic stress `(σ₀ / 3) I`
rather than the uniaxial crack-parallel stress `σ₀ e₁ ⊗ e₁`. -/
theorem volDevSplitStress_crackParallel_zeroPoisson_compression {mu σ₀ : ℝ} (hmu : 0 < mu)
    (hσ₀ : σ₀ < 0) :
    volDevSplitStress 0 mu (crackParallelStrain 0 mu σ₀) =
      (σ₀ / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hcomp :=
    (volDevSplitStress_crackParallel_compression hσ₀ hmu.ne' (show 0 < 3 * (0 : ℝ) + 2 * mu by
      linarith)).1
  rw [hcomp, bulkModulus_def]
  congr 1
  field_simp [hmu.ne']

/-- In the positive-Poisson-ratio compressive regime (`σ₀ < 0`, `μ > 0`, `λ > 0`), lateral
expansion (`ε₁, ε₂ > 0`) gives `⟨ε₁⟩₋ = ⟨ε₂⟩₋ = 0`, so spectral splitting yields a hydrostatic-plus-
axial stress strictly different from `σ₀ e₁ ⊗ e₁` (with spurious transverse stresses
`λ σ₀ / (3 λ + 2 μ) < 0` across the crack face). -/
theorem spectralSplitStress_crackParallel_posPoisson_compression {lam mu σ₀ : ℝ} (hσ₀ : σ₀ < 0)
    (hmu : 0 < mu) (hlam : 0 < lam) :
    let ε := crackParallelStrain lam mu σ₀
    spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] =
        crackParallelFarFieldStress σ₀ +
          (lam * σ₀ / (3 * lam + 2 * mu)) • (vecOuter e2 e2 + vecOuter e3 e3) ∧
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] ≠
        crackParallelFarFieldStress σ₀ := by
  intro ε
  have hbulk : 0 < 3 * lam + 2 * mu := by linarith
  have hden : 0 < mu * (3 * lam + 2 * mu) := mul_pos hmu hbulk
  have he0 : ε 0 0 ≤ 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_zero_zero]
    have hnum : σ₀ * (lam + mu) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hσ₀.le (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  have he1 : 0 ≤ ε 1 1 := by
    dsimp only [ε]
    rw [crackParallelStrain_one_one]
    exact div_nonneg (by nlinarith) hden.le
  have he2 : 0 ≤ ε 2 2 := by
    have he2_eq : ε 2 2 = ε 1 1 := by
      dsimp only [ε]
      rw [crackParallelStrain_two_two, crackParallelStrain_one_one]
    rw [he2_eq]
    exact he1
  have hsum : ε 0 0 + ε 1 1 + ε 2 2 = σ₀ / (3 * lam + 2 * mu) := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc, ε] using
      trace_crackParallelStrain hmu.ne' σ₀
  have hsum_neg : ε 0 0 + ε 1 1 + ε 2 2 ≤ 0 := by
    rw [hsum]
    exact div_nonpos_of_nonpos_of_nonneg hσ₀.le hbulk.le
  have hneg_sum : macaulayNeg (ε 0 0 + ε 1 1 + ε 2 2) = σ₀ / (3 * lam + 2 * mu) := by
    rw [macaulayNeg_def, min_eq_right hsum_neg, hsum]
  have hneg_0 : macaulayNeg (ε 0 0) = σ₀ * (lam + mu) / (mu * (3 * lam + 2 * mu)) := by
    rw [macaulayNeg_def, min_eq_right he0]
    exact crackParallelStrain_zero_zero lam mu σ₀
  have hneg_1 : macaulayNeg (ε 1 1) = 0 := by
    rw [macaulayNeg_def, min_eq_left he1]
  have hneg_2 : macaulayNeg (ε 2 2) = 0 := by
    rw [macaulayNeg_def, min_eq_left he2]
  have hc0 :
      lam * (σ₀ / (3 * lam + 2 * mu)) +
        2 * mu * (σ₀ * (lam + mu) / (mu * (3 * lam + 2 * mu))) = σ₀ := by
    field_simp [hmu.ne', hbulk.ne']
    ring
  have hc1 : lam * (σ₀ / (3 * lam + 2 * mu)) + 2 * mu * 0 = lam * σ₀ / (3 * lam + 2 * mu) := by
    ring
  have hval :
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] =
        crackParallelFarFieldStress σ₀ +
          (lam * σ₀ / (3 * lam + 2 * mu)) • (vecOuter e2 e2 + vecOuter e3 e3) := by
    rw [spectralSplitStress_stdBasis, hneg_sum, hneg_0, hneg_1, hneg_2, hc0, hc1,
      crackParallelFarFieldStress_def]
    simp [smul_add, add_assoc]
  refine ⟨hval, ?_⟩
  intro heq
  rw [hval] at heq
  have h11 := congr_fun (congr_fun heq 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, crackParallelFarFieldStress_def, vecOuter_apply,
    e1_apply, e2_apply, e3_apply, Pi.single_apply, smul_eq_mul] at h11
  norm_num at h11
  rcases h11 with (rfl | rfl) | hb0
  · linarith
  · linarith
  · linarith

/-- In the auxetic compressive regime (`σ₀ < 0`, `μ > 0`, `3 λ + 2 μ > 0`, `λ < 0`, equivalently
`ν < 0`), lateral contraction gives strictly negative transverse strains `ε₁, ε₂ < 0`, so under
uniform strain all three principal strains and trace are negative and spectral splitting matches
`isotropicStress lam mu ε = σ₀ e₁ ⊗ e₁`. -/
theorem spectralSplitStress_crackParallel_negPoisson_compression {lam mu σ₀ : ℝ} (hσ₀ : σ₀ < 0)
    (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (hlam : lam < 0) :
    let ε := crackParallelStrain lam mu σ₀
    ε 1 1 < 0 ∧
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] =
        crackParallelFarFieldStress σ₀ := by
  intro ε
  have hbulk' : lam * 3 + mu * 2 ≠ 0 := fun h ↦ hbulk.ne' (by linear_combination h)
  have hden : 0 < mu * (3 * lam + 2 * mu) := mul_pos hmu hbulk
  have he0 : ε 0 0 < 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_zero_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hσ₀ (by linarith)) hden
  have he1 : ε 1 1 < 0 := by
    dsimp only [ε]
    rw [crackParallelStrain_one_one]
    exact div_neg_of_neg_of_pos (by nlinarith) hden
  have he2 : ε 2 2 < 0 := by
    have he2_eq : ε 2 2 = ε 1 1 := by
      dsimp only [ε]
      rw [crackParallelStrain_two_two, crackParallelStrain_one_one]
    rw [he2_eq]
    exact he1
  have hsum : ε 0 0 + ε 1 1 + ε 2 2 = σ₀ / (3 * lam + 2 * mu) := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc, ε] using
      trace_crackParallelStrain hmu.ne' σ₀
  have hsum_neg : ε 0 0 + ε 1 1 + ε 2 2 < 0 := by
    rw [hsum]
    exact div_neg_of_neg_of_pos hσ₀ hbulk
  have hneg_sum : macaulayNeg (ε 0 0 + ε 1 1 + ε 2 2) = σ₀ / (3 * lam + 2 * mu) := by
    rw [macaulayNeg_def, min_eq_right hsum_neg.le, hsum]
  have hneg_0 : macaulayNeg (ε 0 0) = σ₀ * (lam + mu) / (mu * (3 * lam + 2 * mu)) := by
    rw [macaulayNeg_def, min_eq_right he0.le]
    exact crackParallelStrain_zero_zero lam mu σ₀
  have hneg_1 : macaulayNeg (ε 1 1) = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
    rw [macaulayNeg_def, min_eq_right he1.le]
    exact crackParallelStrain_one_one lam mu σ₀
  have hneg_2 : macaulayNeg (ε 2 2) = -(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu)) := by
    rw [macaulayNeg_def, min_eq_right he2.le]
    exact crackParallelStrain_two_two lam mu σ₀
  have hc0 :
      lam * (σ₀ / (3 * lam + 2 * mu)) +
        2 * mu * (σ₀ * (lam + mu) / (mu * (3 * lam + 2 * mu))) = σ₀ := by
    field_simp [hmu.ne', hbulk.ne', hbulk']
    ring_nf
    have hfact :
        σ₀ * lam * (lam * 3 + mu * 2)⁻¹ * 3 + σ₀ * mu * (lam * 3 + mu * 2)⁻¹ * 2 =
          σ₀ * ((lam * 3 + mu * 2) * (lam * 3 + mu * 2)⁻¹) := by ring
    rw [hfact, mul_inv_cancel₀ hbulk', mul_one]
  have hc1 :
      lam * (σ₀ / (3 * lam + 2 * mu)) +
        2 * mu * (-(σ₀ * (lam / 2)) / (mu * (3 * lam + 2 * mu))) = 0 := by
    field_simp [hmu.ne', hbulk.ne']
    ring
  refine ⟨he1, ?_⟩
  rw [spectralSplitStress_stdBasis, hneg_sum, hneg_0, hneg_1, hneg_2, hc0, hc1,
    crackParallelFarFieldStress_def]
  simp

/-- Symmetry of the uniaxial crack-parallel strain tensor `crackParallelStrain lam mu σ₀`. -/
theorem isSymm_crackParallelStrain (lam mu σ₀ : ℝ) :
    (crackParallelStrain lam mu σ₀).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crackParallelStrain_def]

/-- The standard frame `![e1, e2, e3]` is orthonormal in `EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal_stdBasis_fin3 :
    Orthonormal ℝ (fun a : Fin 3 ↦ WithLp.toLp 2 (![e1, e2, e3] a)) := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      e1_apply, e2_apply, e3_apply]

/-- Each standard basis vector `![e1, e2, e3] a` is an eigenvector of
`crackParallelStrain lam mu σ₀` with eigenvalue `(crackParallelStrain lam mu σ₀) a a`. -/
theorem crackParallelStrain_mulVec_stdBasis (lam mu σ₀ : ℝ) (a : Fin 3) :
    crackParallelStrain lam mu σ₀ *ᵥ ![e1, e2, e3] a =
      (crackParallelStrain lam mu σ₀ a a) • ![e1, e2, e3] a := by
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1_apply, e2_apply, e3_apply,
      crackParallelStrain_off_diag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      crackParallelStrain_off_diag _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      crackParallelStrain_off_diag _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      crackParallelStrain_off_diag _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      crackParallelStrain_off_diag _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      crackParallelStrain_off_diag _ _ _ (by decide : (2 : Fin 3) ≠ 1)]

/-- Counterexample disproving the unscaled formula
`-(σ₀ / (3 λ + 2 μ)) (e₂ ⊗ e₂ + e₃ ⊗ e₃)` printed in the source under uniaxial crack-parallel
tension (`σ₀ > 0`, `μ > 0`, `3 λ + 2 μ > 0`, `λ > 0`): for `λ = 2`, `μ = 1`, `σ₀ = 1`, the exact
spectral-split stress is `-(1 / 4) (e₂ ⊗ e₂ + e₃ ⊗ e₃)` rather than
`-(1 / 8) (e₂ ⊗ e₂ + e₃ ⊗ e₃)`. -/
theorem spectralSplitStress_crackParallel_counterexample :
    ∃ (lam mu σ₀ : ℝ),
      0 < σ₀ ∧ 0 < mu ∧ 0 < 3 * lam + 2 * mu ∧ 0 < lam ∧
      let ε := crackParallelStrain lam mu σ₀
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] ≠
        (-(σ₀ / (3 * lam + 2 * mu))) • (vecOuter e2 e2 + vecOuter e3 e3) := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  rw [spectralSplitStress_crackParallel_tension (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  simp only [Matrix.smul_apply, Matrix.add_apply, vecOuter_apply, e2_apply, e3_apply,
    Pi.single_apply, smul_eq_mul] at h11
  norm_num at h11

/-- Intended-domain joint satisfiability check: there exist non-degenerate 3D isotropic elastic
moduli `λ, μ > 0` (with positive bulk modulus `3 λ + 2 μ > 0` and positive Poisson's ratio `ν > 0`)
and tensile crack-parallel loading `σ₀ > 0` such that the symmetric strain tensor
`ε = crackParallelStrain lam mu σ₀` satisfies Hooke's law `σ(ε) = σ₀ e₁ ⊗ e₁` while spectral
splitting yields strictly negative crack-normal stress `(σ_split)₁₁ < 0` and zero crack-parallel
stress `(σ_split)₀₀ = 0`. -/
theorem crackParallel_intended_domain_witness :
    ∃ (lam mu σ₀ : ℝ),
      0 < σ₀ ∧ 0 < mu ∧ 0 < 3 * lam + 2 * mu ∧ 0 < lam ∧
      0 < poissonRatio lam mu ∧
      (crackParallelStrain lam mu σ₀).IsSymm ∧
      isotropicStress lam mu (crackParallelStrain lam mu σ₀) =
        crackParallelFarFieldStress σ₀ ∧
      let ε := crackParallelStrain lam mu σ₀
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] 1 1 < 0 ∧
      spectralSplitStress lam mu ![ε 0 0, ε 1 1, ε 2 2] ![e1, e2, e3] 0 0 = 0 := by
  refine ⟨2, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    isSymm_crackParallelStrain 2 1 10,
    isotropicStress_crackParallelStrain (by norm_num) (by norm_num) 10,
    spectralSplitStress_crackParallel_tension_normal_compression
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectralSplitStress_crackParallel_tension_parallel_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  rw [poissonRatio_pos_iff (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2504_16794
