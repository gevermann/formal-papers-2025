module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed-Stress Sequential Flow, Elasticity Energy Estimates, and Lemma 1

This module formalizes the fixed-stress sequential iterative scheme for mixed-dimensional
fractured contact poromechanics from Sections 5.1–5.2 of Zabegaev–Berre–Keilegavlen–Kumar
(arXiv:2501.07441):

1. Fixed-stress auxiliary stabilization coefficients (`Poromechanics.fsBeta`,
   `Poromechanics.fsCfc`, `Poromechanics.fsGammaC`, `Poromechanics.fsBetaC`,
   `Poromechanics.fsChi`) together with their complete algebraic and positivity API,
   establishing that both contraction factors equal `1 / (β ^ 2 * λ ^ 2) < 1`.
2. Erratum C counterexample (`Poromechanics.erratumC_massBalance_fixedPoint_inconsistent`)
   demonstrating that the literal matrix mass-balance iteration in `eq:mass_balance_fs`
   is inconsistent at a steady/fixed point, alongside the repaired fixed-point equivalence
   (`Poromechanics.repaired_massBalance_fixedPoint_iff`).
3. Matrix and fracture volumetric stress rates (`Poromechanics.volumetricStressRate`,
   `Poromechanics.fractureStressRate`), the calculus bridge
   `Poromechanics.hasDerivAt_symm_bilin_self`, and Step A flow energy estimates
   (pointwise `Poromechanics.flow_energy_estimate_pointwise` and time-integrated
   `Poromechanics.flow_energy_estimate_integral`).
4. Step B elasticity energy estimates (pointwise
   `Poromechanics.elasticity_energy_estimate_pointwise` and time-integrated
   `Poromechanics.elasticity_energy_estimate_integral`).
5. Lemma 1 (`Poromechanics.lemma1_girault_contact_estimate`), combining the flow and
   elasticity estimates and completing the squares in both matrix and fracture stress rates,
   together with a non-vacuous `[Nontrivial]` active witness on `ℝ`.

## Main declarations

- `Poromechanics.fsBeta`, `Poromechanics.fsCfc`, `Poromechanics.fsGammaC`,
  `Poromechanics.fsBetaC`, `Poromechanics.fsChi`,
  `Poromechanics.lam_mul_fsBeta_sub_one`, `Poromechanics.one_lt_lam_mul_fsBeta`,
  `Poromechanics.fsBeta_pos`, `Poromechanics.fsCfc_pos`, `Poromechanics.fsGammaC_pos`,
  `Poromechanics.fsBetaC_pos`, `Poromechanics.fsChi_pos`,
  `Poromechanics.inv_fsBeta_sq_lam_sq_lt_one`, `Poromechanics.fsChi_sq_eq`,
  `Poromechanics.inv_fsChi_sq_eq`, `Poromechanics.fsBetaC_eq_fsGammaC_mul`,
  `Poromechanics.fsGammaC_sq_div_fsChi_sq_eq`, `Poromechanics.two_mul_fsGammaC_div_fsChi_sq_eq`,
  `Poromechanics.fsChi_sq_div_fsBetaC_mul_fsBeta_eq`,
  `Poromechanics.fsChi_sq_div_fsBetaC_mul_fsBeta_lt_one`.
- `Poromechanics.erratumC_massBalance_fixedPoint_inconsistent`,
  `Poromechanics.repaired_massBalance_fixedPoint_iff`.
- `Poromechanics.volumetricStressRate`, `Poromechanics.norm_sq_volumetricStressRate`,
  `Poromechanics.fractureStressRate`, `Poromechanics.smul_fractureStressRate`,
  `Poromechanics.norm_sq_fractureStressRate`, `Poromechanics.hasDerivAt_symm_bilin_self`,
  `Poromechanics.flow_energy_estimate_pointwise`,
  `Poromechanics.flow_energy_estimate_integral`.
- `Poromechanics.elasticity_energy_estimate_pointwise`,
  `Poromechanics.elasticity_energy_estimate_integral`.
- `Poromechanics.lemma1_girault_contact_estimate`,
  `Poromechanics.exists_fixedStressFlow_witness`.

## Source correspondence

- `main.tex`, Section 5.1 (lines 560–581): `fsBeta`, `fsCfc`, `fsGammaC`, `fsBetaC`, `fsChi`,
  `volumetricStressRate`, `fractureStressRate`.
- `main.tex`, Section 5.1: `erratumC_massBalance_fixedPoint_inconsistent`,
  `repaired_massBalance_fixedPoint_iff`.
- `main.tex`, Section 5.2:
  `flow_energy_estimate_pointwise`, `flow_energy_estimate_integral`,
  `elasticity_energy_estimate_pointwise`, `elasticity_energy_estimate_integral`,
  `lemma1_girault_contact_estimate`.

## Formalization Notes

- **Erratum C (`eq:mass_balance_fs`, lines 612–630)**: In Step A of the fixed-stress scheme,
  the matrix mass balance keeps `+ α ∇·u^k` on the left-hand side while also placing
  `-(α / λ) ∂_t σ_v^k` on the right-hand side (with `∂_t σ_v = α ∂_t p - λ ∇·∂_t u`, line 580).
  At a fixed point `p^{k+1} = p^k`, this double-counts the `∇·u` term and produces a wrong sign
  on `α^2 / λ`; see `Poromechanics.erratumC_massBalance_fixedPoint_inconsistent` and the
  repaired Girault–Kumar–Wheeler form in `Poromechanics.repaired_massBalance_fixedPoint_iff`.
- **Minor typo (`eq:lemma_flow`, line 816)**: The fracture Darcy flux norm
  `‖μ_f^{1/2} K_c^{-1/2} δ_2 ζ‖` is missing its square exponent `^2`, which is restored in
  `eq:girault_contraction` (line 795) and in `Poromechanics.flow_energy_estimate_pointwise`.
- **Minor typo (`eq:girault_contraction`, line 800)**: The fracture stress norm on the
  right-hand side is written with subscript `Ω^t` instead of `Ω_l^t`; formalized on the
  fracture Hilbert space `HC` in `Poromechanics.lemma1_girault_contact_estimate`.
-/

public section

namespace Papers.arxiv_2501_07441.Poromechanics

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Fixed-Stress Auxiliary Coefficients -/

section AuxCoefficients

/-- Matrix fixed-stress auxiliary coefficient
`β = 1 / (M α^2) + (c_f / α^2) φ_0 + 1 / λ`. -/
noncomputable def fsBeta (invM α c_f φ₀ lam : ℝ) : ℝ :=
  invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam

theorem fsBeta_def (invM α c_f φ₀ lam : ℝ) :
    fsBeta invM α c_f φ₀ lam = invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam := by
  rfl

@[simp, grind =]
theorem fsBeta_eq (invM α c_f φ₀ lam : ℝ) :
    fsBeta invM α c_f φ₀ lam = invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam := by
  rfl

/-- Fracture fluid compressibility coefficient `c_{fc} = a_0 c_f`. -/
def fsCfc (a₀ c_f : ℝ) : ℝ :=
  a₀ * c_f

theorem fsCfc_def (a₀ c_f : ℝ) :
    fsCfc a₀ c_f = a₀ * c_f := by
  rfl

@[simp, grind =]
theorem fsCfc_eq (a₀ c_f : ℝ) :
    fsCfc a₀ c_f = a₀ * c_f := by
  rfl

/-- Fracture fixed-stress stabilization coefficient `γ_c = c_{fc} / (λ β - 1)`. -/
noncomputable def fsGammaC (invM α c_f φ₀ lam a₀ : ℝ) : ℝ :=
  fsCfc a₀ c_f / (lam * fsBeta invM α c_f φ₀ lam - 1)

theorem fsGammaC_def (invM α c_f φ₀ lam a₀ : ℝ) :
    fsGammaC invM α c_f φ₀ lam a₀ =
      fsCfc a₀ c_f / (lam * fsBeta invM α c_f φ₀ lam - 1) := by
  rfl

@[simp, grind =]
theorem fsGammaC_eq (invM α c_f φ₀ lam a₀ : ℝ) :
    fsGammaC invM α c_f φ₀ lam a₀ =
      a₀ * c_f / (lam * (invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam) - 1) := by
  rfl

/-- Combined fracture storage-stabilization coefficient `β_c = c_{fc} + γ_c`. -/
noncomputable def fsBetaC (invM α c_f φ₀ lam a₀ : ℝ) : ℝ :=
  fsCfc a₀ c_f + fsGammaC invM α c_f φ₀ lam a₀

theorem fsBetaC_def (invM α c_f φ₀ lam a₀ : ℝ) :
    fsBetaC invM α c_f φ₀ lam a₀ =
      fsCfc a₀ c_f + fsGammaC invM α c_f φ₀ lam a₀ := by
  rfl

@[simp, grind =]
theorem fsBetaC_eq (invM α c_f φ₀ lam a₀ : ℝ) :
    fsBetaC invM α c_f φ₀ lam a₀ =
      a₀ * c_f + a₀ * c_f / (lam * (invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam) - 1) := by
  rfl

/-- Fracture stress scaling coefficient `χ = √(c_{fc} / (λ^2 β - λ))`. -/
noncomputable def fsChi (invM α c_f φ₀ lam a₀ : ℝ) : ℝ :=
  Real.sqrt (fsCfc a₀ c_f / (lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam))

theorem fsChi_def (invM α c_f φ₀ lam a₀ : ℝ) :
    fsChi invM α c_f φ₀ lam a₀ =
      Real.sqrt (fsCfc a₀ c_f / (lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam)) := by
  rfl

@[simp, grind =]
theorem fsChi_eq (invM α c_f φ₀ lam a₀ : ℝ) :
    fsChi invM α c_f φ₀ lam a₀ =
      Real.sqrt (a₀ * c_f / (lam ^ 2 * (invM / α ^ 2 + c_f / α ^ 2 * φ₀ + 1 / lam) - lam)) := by
  rfl

/-- Exact formula for `λ β - 1` when `λ ≠ 0`. -/
theorem lam_mul_fsBeta_sub_one {invM α c_f φ₀ lam : ℝ} (hlam : lam ≠ 0) :
    lam * fsBeta invM α c_f φ₀ lam - 1 = lam * (invM + c_f * φ₀) / α ^ 2 := by
  rw [fsBeta_def]
  field_simp [hlam]
  ring

/-- Positivity of `λ β - 1`, i.e., `1 < λ β`, under positive physical parameters. -/
theorem one_lt_lam_mul_fsBeta {invM α c_f φ₀ lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀) :
    1 < lam * fsBeta invM α c_f φ₀ lam := by
  have hsub : 0 < lam * fsBeta invM α c_f φ₀ lam - 1 := by
    rw [lam_mul_fsBeta_sub_one hlam.ne']
    positivity
  linarith

/-- Positivity of the matrix fixed-stress coefficient `β`. -/
theorem fsBeta_pos {invM α c_f φ₀ lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀) :
    0 < fsBeta invM α c_f φ₀ lam := by
  have h1 := one_lt_lam_mul_fsBeta hlam hα hstor
  nlinarith

/-- Positivity of the fracture compressibility coefficient `c_{fc}`. -/
theorem fsCfc_pos {a₀ c_f : ℝ} (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    0 < fsCfc a₀ c_f := by
  rw [fsCfc_def]
  positivity

/-- Positivity of the fracture stabilization coefficient `γ_c`. -/
theorem fsGammaC_pos {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    0 < fsGammaC invM α c_f φ₀ lam a₀ := by
  rw [fsGammaC_def]
  have hden : 0 < lam * fsBeta invM α c_f φ₀ lam - 1 := by
    linarith [one_lt_lam_mul_fsBeta hlam hα hstor]
  exact div_pos (fsCfc_pos ha₀ hcf) hden

/-- Positivity of the combined fracture coefficient `β_c`. -/
theorem fsBetaC_pos {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    0 < fsBetaC invM α c_f φ₀ lam a₀ := by
  rw [fsBetaC_def]
  exact add_pos (fsCfc_pos ha₀ hcf) (fsGammaC_pos hlam hα hstor ha₀ hcf)

/-- Positivity of the fracture stress scaling coefficient `χ`. -/
theorem fsChi_pos {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    0 < fsChi invM α c_f φ₀ lam a₀ := by
  rw [fsChi_def]
  have h1 := one_lt_lam_mul_fsBeta hlam hα hstor
  have hden : 0 < lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam := by
    have hfac : lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam =
        lam * (lam * fsBeta invM α c_f φ₀ lam - 1) := by ring
    rw [hfac]
    exact mul_pos hlam (by linarith)
  exact Real.sqrt_pos.mpr (div_pos (fsCfc_pos ha₀ hcf) hden)

/-- The matrix contraction factor `1 / (β^2 λ^2)` lies strictly in `(0, 1)`. -/
theorem inv_fsBeta_sq_lam_sq_lt_one {invM α c_f φ₀ lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀) :
    0 < 1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) ∧
      1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) < 1 := by
  have h1 : 1 < lam * fsBeta invM α c_f φ₀ lam := one_lt_lam_mul_fsBeta hlam hα hstor
  have hsq : 1 < fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2 := by
    have heq : fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2 =
        (lam * fsBeta invM α c_f φ₀ lam) ^ 2 := by ring
    rw [heq]
    nlinarith
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr hsq⟩

/-- Exact identity `χ^2 = γ_c / λ`. -/
theorem fsChi_sq_eq {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    fsChi invM α c_f φ₀ lam a₀ ^ 2 = fsGammaC invM α c_f φ₀ lam a₀ / lam := by
  rw [fsChi_def, fsGammaC_def]
  have h1 := one_lt_lam_mul_fsBeta hlam hα hstor
  have hden : 0 < lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam := by
    have hfac : lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam =
        lam * (lam * fsBeta invM α c_f φ₀ lam - 1) := by ring
    rw [hfac]
    exact mul_pos hlam (by linarith)
  rw [Real.sq_sqrt (le_of_lt (div_pos (fsCfc_pos ha₀ hcf) hden))]
  have hne : lam * fsBeta invM α c_f φ₀ lam - 1 ≠ 0 := by linarith
  have hne2 : lam ^ 2 * fsBeta invM α c_f φ₀ lam - lam ≠ 0 := hden.ne'
  field_simp [hlam.ne', hne, hne2]

/-- Exact formula `1 / χ^2 = λ^2 (1/M + c_f φ_0) / (c_{fc} α^2)`. -/
theorem inv_fsChi_sq_eq {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    1 / fsChi invM α c_f φ₀ lam a₀ ^ 2 =
      lam ^ 2 * (invM + c_f * φ₀) / (fsCfc a₀ c_f * α ^ 2) := by
  rw [fsChi_sq_eq hlam hα hstor ha₀ hcf, fsGammaC_def, lam_mul_fsBeta_sub_one hlam.ne']
  have hcfc : fsCfc a₀ c_f ≠ 0 := (fsCfc_pos ha₀ hcf).ne'
  field_simp [hlam.ne', hα.ne', hstor.ne', hcfc]

/-- Exact relation `β_c = γ_c λ β`. -/
theorem fsBetaC_eq_fsGammaC_mul {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀) :
    fsBetaC invM α c_f φ₀ lam a₀ =
      fsGammaC invM α c_f φ₀ lam a₀ * lam * fsBeta invM α c_f φ₀ lam := by
  rw [fsBetaC_def, fsGammaC_def]
  have hne : lam * fsBeta invM α c_f φ₀ lam - 1 ≠ 0 := by
    linarith [one_lt_lam_mul_fsBeta hlam hα hstor]
  field_simp [hne]
  ring

/-- Exact identity `γ_c^2 / χ^2 = β_c / β` relating the squared fracture stabilization and scaling
coefficients. -/
theorem fsGammaC_sq_div_fsChi_sq_eq {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    fsGammaC invM α c_f φ₀ lam a₀ ^ 2 / fsChi invM α c_f φ₀ lam a₀ ^ 2 =
      fsBetaC invM α c_f φ₀ lam a₀ / fsBeta invM α c_f φ₀ lam := by
  rw [fsChi_sq_eq hlam hα hstor ha₀ hcf, fsBetaC_eq_fsGammaC_mul hlam hα hstor]
  have hβ : fsBeta invM α c_f φ₀ lam ≠ 0 := (fsBeta_pos hlam hα hstor).ne'
  have hγ : fsGammaC invM α c_f φ₀ lam a₀ ≠ 0 := (fsGammaC_pos hlam hα hstor ha₀ hcf).ne'
  field_simp [hlam.ne', hβ, hγ]

/-- Exact identity `2 γ_c / χ^2 = 2 λ` relating the fracture pressure–jump cross-term weight to
`2 λ`. -/
theorem two_mul_fsGammaC_div_fsChi_sq_eq {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    2 * fsGammaC invM α c_f φ₀ lam a₀ / fsChi invM α c_f φ₀ lam a₀ ^ 2 = 2 * lam := by
  rw [fsChi_sq_eq hlam hα hstor ha₀ hcf]
  have hγ : fsGammaC invM α c_f φ₀ lam a₀ ≠ 0 := (fsGammaC_pos hlam hα hstor ha₀ hcf).ne'
  field_simp [hlam.ne', hγ]

/-- Both fixed-stress contraction factors coincide: `χ^2 / (β_c β) = 1 / (β^2 λ^2)`. -/
theorem fsChi_sq_div_fsBetaC_mul_fsBeta_eq {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    fsChi invM α c_f φ₀ lam a₀ ^ 2 /
        (fsBetaC invM α c_f φ₀ lam a₀ * fsBeta invM α c_f φ₀ lam) =
      1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2) := by
  rw [fsChi_sq_eq hlam hα hstor ha₀ hcf, fsBetaC_eq_fsGammaC_mul hlam hα hstor]
  have hβ : fsBeta invM α c_f φ₀ lam ≠ 0 := (fsBeta_pos hlam hα hstor).ne'
  have hγ : fsGammaC invM α c_f φ₀ lam a₀ ≠ 0 := (fsGammaC_pos hlam hα hstor ha₀ hcf).ne'
  field_simp [hlam.ne', hβ, hγ]

/-- The fracture contraction factor satisfies `χ^2 / (β_c β) < 1`. -/
theorem fsChi_sq_div_fsBetaC_mul_fsBeta_lt_one {invM α c_f φ₀ lam a₀ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) :
    fsChi invM α c_f φ₀ lam a₀ ^ 2 /
        (fsBetaC invM α c_f φ₀ lam a₀ * fsBeta invM α c_f φ₀ lam) < 1 := by
  rw [fsChi_sq_div_fsBetaC_mul_fsBeta_eq hlam hα hstor ha₀ hcf]
  exact (inv_fsBeta_sq_lam_sq_lt_one hlam hα hstor).2

end AuxCoefficients

/-! ### 2. Erratum C: Fixed-Point Inconsistency of `eq:mass_balance_fs` and Repaired Form -/

section ErratumC

/-- Fixed-point inconsistency counterexample for uncancelled volumetric strain in fixed-stress
matrix mass balance: with positive parameters `lam = α = invM = c_f = φ₀ = 1` and a fixed point
`p' = 1`, `divU' = -2` of the coupled Biot mass balance `(invM + c_f * φ₀) * p' + α * divU' = 0`,
retaining `+ α * divU'` on the left-hand side while placing `-(α / lam) * dσv` on the right-hand
side fails under both sign conventions `dσv = α * p' - lam * divU'` (`1 ≠ -3`) and
`dσv = lam * divU' - α * p'` (`1 ≠ 3`). -/
theorem erratumC_massBalance_fixedPoint_inconsistent :
    ∃ (lam α invM c_f φ₀ p' divU' : ℝ),
      0 < lam ∧ 0 < α ∧ 0 < invM ∧ 0 < c_f ∧ 0 < φ₀ ∧
      (invM + c_f * φ₀) * p' + α * divU' = 0 ∧
      ((invM + c_f * φ₀ + α ^ 2 / lam) * p' + α * divU' ≠
        -(α / lam) * (α * p' - lam * divU')) ∧
      ((invM + c_f * φ₀ + α ^ 2 / lam) * p' + α * divU' ≠
        -(α / lam) * (lam * divU' - α * p')) := by
  refine ⟨1, 1, 1, 1, 1, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Fixed-point consistency of the Girault–Kumar–Wheeler fixed-stress matrix mass balance: for
`lam ≠ 0`, `α ≠ 0`, and `β = fsBeta invM α c_f φ₀ lam`, the stabilized mass balance
`α^2 β p' + divZ = (α / lam) (α p' - lam divU') + rhs` is equivalent to the coupled Biot mass
balance `(invM + c_f φ₀) p' + α divU' + divZ = rhs`. -/
theorem repaired_massBalance_fixedPoint_iff {invM α c_f φ₀ lam p' divU' divZ rhs : ℝ}
    (hlam : lam ≠ 0) (hα : α ≠ 0) :
    α ^ 2 * fsBeta invM α c_f φ₀ lam * p' + divZ =
        (α / lam) * (α * p' - lam * divU') + rhs ↔
      (invM + c_f * φ₀) * p' + α * divU' + divZ = rhs := by
  have hcoeff : α ^ 2 * fsBeta invM α c_f φ₀ lam = invM + c_f * φ₀ + α ^ 2 / lam := by
    rw [fsBeta_def]
    field_simp [hlam, hα]
  have hrhs : (α / lam) * (α * p' - lam * divU') = (α ^ 2 / lam) * p' - α * divU' := by
    field_simp [hlam]
  rw [hcoeff, hrhs]
  constructor <;> intro h <;> linarith

end ErratumC

/-! ### 3. Volumetric Stress Rates and Calculus Bridge -/

section StressRates

variable {HΩ HC : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]

/-- Time derivative of matrix volumetric mean stress `∂_t σ_v = α ∂_t p - λ ∇·∂_t u`. -/
def volumetricStressRate (α lam : ℝ) (dp ddivU : HΩ) : HΩ :=
  α • dp - lam • ddivU

theorem volumetricStressRate_def (α lam : ℝ) (dp ddivU : HΩ) :
    volumetricStressRate α lam dp ddivU = α • dp - lam • ddivU := by
  rfl

@[simp, grind =]
theorem volumetricStressRate_zero (α lam : ℝ) :
    volumetricStressRate α lam (0 : HΩ) (0 : HΩ) = 0 := by
  simp [volumetricStressRate_def]

@[simp, grind =]
theorem norm_sq_volumetricStressRate (α lam : ℝ) (dp ddivU : HΩ) :
    ‖volumetricStressRate α lam dp ddivU‖ ^ 2 =
      ‖α • dp‖ ^ 2 - 2 * lam * (α * ⟪dp, ddivU⟫_ℝ) + lam ^ 2 * ‖ddivU‖ ^ 2 := by
  rw [volumetricStressRate_def, norm_sub_sq_real, norm_smul (lam : ℝ) ddivU,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Time derivative of fracture volumetric stress `∂_t σ_f = χ⁻¹ (γ_c ∂_t p_c - ∂_t ⟦u_n⟧)`,
satisfying `χ ∂_t σ_f = γ_c ∂_t p_c - ∂_t ⟦u_n⟧` for `χ ≠ 0`. -/
noncomputable def fractureStressRate (χ γ_c : ℝ) (dpc duN : HC) : HC :=
  χ⁻¹ • (γ_c • dpc - duN)

theorem fractureStressRate_def (χ γ_c : ℝ) (dpc duN : HC) :
    fractureStressRate χ γ_c dpc duN = χ⁻¹ • (γ_c • dpc - duN) := by
  rfl

@[simp, grind =]
theorem fractureStressRate_zero (χ γ_c : ℝ) :
    fractureStressRate χ γ_c (0 : HC) (0 : HC) = 0 := by
  simp [fractureStressRate_def]

@[simp, grind =]
theorem smul_fractureStressRate {χ : ℝ} (hχ : χ ≠ 0) (γ_c : ℝ) (dpc duN : HC) :
    χ • fractureStressRate χ γ_c dpc duN = γ_c • dpc - duN := by
  rw [fractureStressRate_def, smul_smul, mul_inv_cancel₀ hχ, one_smul]

@[simp, grind =]
theorem norm_sq_fractureStressRate {χ : ℝ} (hχ : χ ≠ 0) (γ_c : ℝ) (dpc duN : HC) :
    ‖fractureStressRate χ γ_c dpc duN‖ ^ 2 =
      (γ_c ^ 2 / χ ^ 2) * ‖dpc‖ ^ 2 - (2 * γ_c / χ ^ 2) * ⟪dpc, duN⟫_ℝ +
        (1 / χ ^ 2) * ‖duN‖ ^ 2 := by
  rw [fractureStressRate_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [hχ]

end StressRates

section CalculusBridge

/-- Derivative of the quadratic form `s ↦ ⟪A (z s), z s⟫_ℝ` for a continuous symmetric linear
operator `A` on a real inner product space `H`. -/
theorem hasDerivAt_symm_bilin_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hAsymm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    {z : ℝ → H} {dz : H} {τ : ℝ} (hz : HasDerivAt z dz τ) :
    HasDerivAt (fun s ↦ ⟪A (z s), z s⟫_ℝ) (2 * ⟪A dz, z τ⟫_ℝ) τ := by
  have hAz : HasDerivAt (fun s ↦ A (z s)) (A dz) τ := A.hasFDerivAt.comp_hasDerivAt τ hz
  have hprod := hAz.inner ℝ hz
  have heq : ⟪A (z τ), dz⟫_ℝ + ⟪A dz, z τ⟫_ℝ = 2 * ⟪A dz, z τ⟫_ℝ := by
    have h1 : ⟪A (z τ), dz⟫_ℝ = ⟪A dz, z τ⟫_ℝ := by
      rw [hAsymm (z τ) dz, real_inner_comm]
    linarith
  simpa only [heq] using hprod

end CalculusBridge

/-! ### 4. Step A Flow Energy Estimates (`eq:lemma_flow`) -/

section FlowEstimates

variable {HΩ Hz HC Hζ : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]
  [NormedAddCommGroup Hζ] [InnerProductSpace ℝ Hζ]

/-- Pointwise-in-time fixed-stress flow energy estimate: combining the difference matrix mass
balance, time-differentiated matrix Darcy law, fracture mass balance, and time-differentiated
fracture Darcy law via Young's inequality yields the instantaneous flow dissipation bound. -/
theorem flow_energy_estimate_pointwise
    {β β_c γ_c α lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (A_z : Hz →L[ℝ] Hz) (A_ζ : Hζ →L[ℝ] Hζ)
    {dp₂ divZ₂ dσv₁ : HΩ} {z₂ dz₂ : Hz}
    {dpc₂ dpc₁ duN₁ divZeta₂ jumpZ₂ : HC} {ζ₂ dζ₂ : Hζ}
    (hmass : α ^ 2 * β * ‖dp₂‖ ^ 2 + ⟪divZ₂, dp₂⟫_ℝ = (α / lam) * ⟪dσv₁, dp₂⟫_ℝ)
    (hdarcy : ⟪A_z dz₂, z₂⟫_ℝ = ⟪dp₂, divZ₂⟫_ℝ - ⟪dpc₂, jumpZ₂⟫_ℝ)
    (hfmass : β_c * ‖dpc₂‖ ^ 2 + (1 / 12) * ⟪divZeta₂, dpc₂⟫_ℝ - ⟪jumpZ₂, dpc₂⟫_ℝ =
      ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ)
    (hfdarcy : ⟪A_ζ dζ₂, ζ₂⟫_ℝ = ⟪dpc₂, divZeta₂⟫_ℝ) :
    ‖α • dp₂‖ ^ 2 + (2 / β) * ⟪A_z dz₂, z₂⟫_ℝ + 2 * (β_c / β) * ‖dpc₂‖ ^ 2 +
        (2 / (12 * β)) * ⟪A_ζ dζ₂, ζ₂⟫_ℝ ≤
      (1 / (β ^ 2 * lam ^ 2)) * ‖dσv₁‖ ^ 2 + (2 / β) * ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ := by
  have hnormα : ‖α • dp₂‖ ^ 2 = α ^ 2 * ‖dp₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcomm1 : ⟪dp₂, divZ₂⟫_ℝ = ⟪divZ₂, dp₂⟫_ℝ := real_inner_comm _ _
  have hcomm2 : ⟪dpc₂, jumpZ₂⟫_ℝ = ⟪jumpZ₂, dpc₂⟫_ℝ := real_inner_comm _ _
  have hcomm3 : ⟪dpc₂, divZeta₂⟫_ℝ = ⟪divZeta₂, dpc₂⟫_ℝ := real_inner_comm _ _
  have hcomb :
      α ^ 2 * β * ‖dp₂‖ ^ 2 + ⟪A_z dz₂, z₂⟫_ℝ + β_c * ‖dpc₂‖ ^ 2 +
          (1 / 12) * ⟪A_ζ dζ₂, ζ₂⟫_ℝ =
        (α / lam) * ⟪dσv₁, dp₂⟫_ℝ + ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ := by
    linarith
  -- Young's inequality: (2 / (β λ)) ⟪dσv₁, α dp₂⟫ ≤ ‖α dp₂‖² + (1 / (β² λ²)) ‖dσv₁‖².
  have hyoung :
      (2 / β) * ((α / lam) * ⟪dσv₁, dp₂⟫_ℝ) ≤
        ‖α • dp₂‖ ^ 2 + (1 / (β ^ 2 * lam ^ 2)) * ‖dσv₁‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖(1 / (β * lam)) • dσv₁ - α • dp₂‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hnonneg
    have h1 : (1 / (β * lam)) ^ 2 = 1 / (β ^ 2 * lam ^ 2) := by
      field_simp [hβ.ne', hlam.ne']
    have h2 : 2 * (1 / (β * lam) * (α * ⟪dσv₁, dp₂⟫_ℝ)) =
        (2 / β) * ((α / lam) * ⟪dσv₁, dp₂⟫_ℝ) := by
      field_simp [hβ.ne', hlam.ne']
    rw [h1, h2] at hnonneg
    linarith
  have hscale :
      2 * ‖α • dp₂‖ ^ 2 + (2 / β) * ⟪A_z dz₂, z₂⟫_ℝ + 2 * (β_c / β) * ‖dpc₂‖ ^ 2 +
          (2 / (12 * β)) * ⟪A_ζ dζ₂, ζ₂⟫_ℝ =
        (2 / β) * ((α / lam) * ⟪dσv₁, dp₂⟫_ℝ) +
          (2 / β) * ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ := by
    have hmul := congrArg (fun x ↦ (2 / β) * x) hcomb
    rw [hnormα]
    have hlhs : (2 / β) * (α ^ 2 * β * ‖dp₂‖ ^ 2 + ⟪A_z dz₂, z₂⟫_ℝ +
        β_c * ‖dpc₂‖ ^ 2 + (1 / 12) * ⟪A_ζ dζ₂, ζ₂⟫_ℝ) =
        2 * (α ^ 2 * ‖dp₂‖ ^ 2) + (2 / β) * ⟪A_z dz₂, z₂⟫_ℝ +
          2 * (β_c / β) * ‖dpc₂‖ ^ 2 + (2 / (12 * β)) * ⟪A_ζ dζ₂, ζ₂⟫_ℝ := by
      field_simp [hβ.ne']
    have hrhs : (2 / β) * ((α / lam) * ⟪dσv₁, dp₂⟫_ℝ + ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ) =
        (2 / β) * ((α / lam) * ⟪dσv₁, dp₂⟫_ℝ) + (2 / β) * ⟪γ_c • dpc₁ - duN₁, dpc₂⟫_ℝ := by
      ring
    linarith
  linarith

/-- Time-integrated fixed-stress flow energy estimate over `[0, t]`: integrates
`flow_energy_estimate_pointwise` over `[0, t]` and evaluates the Darcy flux quadratic forms at
time `t` via `hasDerivAt_symm_bilin_self` under zero initial conditions `z₂ 0 = 0`, `ζ₂ 0 = 0`. -/
theorem flow_energy_estimate_integral
    {β β_c γ_c α lam t : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (ht : 0 ≤ t)
    (A_z : Hz →L[ℝ] Hz) (hAz_symm : ∀ u v, ⟪A_z u, v⟫_ℝ = ⟪u, A_z v⟫_ℝ)
    (A_ζ : Hζ →L[ℝ] Hζ) (hAζ_symm : ∀ u v, ⟪A_ζ u, v⟫_ℝ = ⟪u, A_ζ v⟫_ℝ)
    {dp₂ divZ₂ dσv₁ : ℝ → HΩ} {z₂ dz₂ : ℝ → Hz}
    {dpc₂ dpc₁ duN₁ divZeta₂ jumpZ₂ : ℝ → HC} {ζ₂ dζ₂ : ℝ → Hζ}
    (hz₀ : z₂ 0 = 0) (hζ₀ : ζ₂ 0 = 0)
    (hdz : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z₂ (dz₂ τ) τ)
    (hdζ : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ζ₂ (dζ₂ τ) τ)
    (hmass : ∀ τ ∈ Icc (0 : ℝ) t,
      α ^ 2 * β * ‖dp₂ τ‖ ^ 2 + ⟪divZ₂ τ, dp₂ τ⟫_ℝ = (α / lam) * ⟪dσv₁ τ, dp₂ τ⟫_ℝ)
    (hdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
      ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪dp₂ τ, divZ₂ τ⟫_ℝ - ⟪dpc₂ τ, jumpZ₂ τ⟫_ℝ)
    (hfmass : ∀ τ ∈ Icc (0 : ℝ) t,
      β_c * ‖dpc₂ τ‖ ^ 2 + (1 / 12) * ⟪divZeta₂ τ, dpc₂ τ⟫_ℝ - ⟪jumpZ₂ τ, dpc₂ τ⟫_ℝ =
        ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ)
    (hfdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
      ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪dpc₂ τ, divZeta₂ τ⟫_ℝ)
    (hi_dp₂ : IntervalIntegrable (fun τ ↦ ‖α • dp₂ τ‖ ^ 2) volume 0 t)
    (hi_dz₂ : IntervalIntegrable (fun τ ↦ ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ) volume 0 t)
    (hi_dpc₂ : IntervalIntegrable (fun τ ↦ ‖dpc₂ τ‖ ^ 2) volume 0 t)
    (hi_dζ₂ : IntervalIntegrable (fun τ ↦ ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) volume 0 t)
    (hi_dσv₁ : IntervalIntegrable (fun τ ↦ ‖dσv₁ τ‖ ^ 2) volume 0 t)
    (hi_frac_cross : IntervalIntegrable
      (fun τ ↦ ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) volume 0 t) :
    (∫ τ in (0 : ℝ)..t, ‖α • dp₂ τ‖ ^ 2) +
        (1 / β) * ⟪A_z (z₂ t), z₂ t⟫_ℝ +
        2 * (β_c / β) * (∫ τ in (0 : ℝ)..t, ‖dpc₂ τ‖ ^ 2) +
        (1 / (12 * β)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ ≤
      (1 / (β ^ 2 * lam ^ 2)) * (∫ τ in (0 : ℝ)..t, ‖dσv₁ τ‖ ^ 2) +
        (2 / β) * (∫ τ in (0 : ℝ)..t, ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) := by
  have huIcc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hftc_z : ∫ τ in (0 : ℝ)..t, 2 * ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪A_z (z₂ t), z₂ t⟫_ℝ := by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ ⟪A_z (z₂ s), z₂ s⟫_ℝ) (2 * ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ) τ := by
      intro τ hτ
      rw [huIcc] at hτ
      exact hasDerivAt_symm_bilin_self A_z hAz_symm (hdz τ hτ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi_dz₂.const_mul 2)
    rw [hz₀, map_zero, inner_zero_left, sub_zero] at h
    exact h
  have hftc_ζ : ∫ τ in (0 : ℝ)..t, 2 * ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ := by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ ⟪A_ζ (ζ₂ s), ζ₂ s⟫_ℝ) (2 * ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) τ := by
      intro τ hτ
      rw [huIcc] at hτ
      exact hasDerivAt_symm_bilin_self A_ζ hAζ_symm (hdζ τ hτ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi_dζ₂.const_mul 2)
    rw [hζ₀, map_zero, inner_zero_left, sub_zero] at h
    exact h
  have hmono :
      ∫ τ in (0 : ℝ)..t,
          (‖α • dp₂ τ‖ ^ 2 + (2 / β) * ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ +
            2 * (β_c / β) * ‖dpc₂ τ‖ ^ 2 + (2 / (12 * β)) * ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) ≤
        ∫ τ in (0 : ℝ)..t,
          ((1 / (β ^ 2 * lam ^ 2)) * ‖dσv₁ τ‖ ^ 2 +
            (2 / β) * ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ (fun τ hτ ↦ ?_)
    · exact ((hi_dp₂.add (hi_dz₂.const_mul (2 / β))).add
        (hi_dpc₂.const_mul (2 * (β_c / β)))).add (hi_dζ₂.const_mul (2 / (12 * β)))
    · exact (hi_dσv₁.const_mul (1 / (β ^ 2 * lam ^ 2))).add (hi_frac_cross.const_mul (2 / β))
    · exact flow_energy_estimate_pointwise hβ hlam A_z A_ζ
        (hmass τ hτ) (hdarcy τ hτ) (hfmass τ hτ) (hfdarcy τ hτ)
  have hlhs_eq :
      ∫ τ in (0 : ℝ)..t,
          (‖α • dp₂ τ‖ ^ 2 + (2 / β) * ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ +
            2 * (β_c / β) * ‖dpc₂ τ‖ ^ 2 + (2 / (12 * β)) * ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) =
        (∫ τ in (0 : ℝ)..t, ‖α • dp₂ τ‖ ^ 2) +
          (1 / β) * ⟪A_z (z₂ t), z₂ t⟫_ℝ +
          2 * (β_c / β) * (∫ τ in (0 : ℝ)..t, ‖dpc₂ τ‖ ^ 2) +
          (1 / (12 * β)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ := by
    rw [intervalIntegral.integral_add
        ((hi_dp₂.add (hi_dz₂.const_mul (2 / β))).add (hi_dpc₂.const_mul (2 * (β_c / β))))
        (hi_dζ₂.const_mul (2 / (12 * β))),
      intervalIntegral.integral_add (hi_dp₂.add (hi_dz₂.const_mul (2 / β)))
        (hi_dpc₂.const_mul (2 * (β_c / β))),
      intervalIntegral.integral_add hi_dp₂ (hi_dz₂.const_mul (2 / β)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hz_eq : (2 / β) * (∫ τ in (0 : ℝ)..t, ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ) =
        (1 / β) * ⟪A_z (z₂ t), z₂ t⟫_ℝ := by
      rw [← hftc_z, intervalIntegral.integral_const_mul]
      ring
    have hζ_eq : (2 / (12 * β)) * (∫ τ in (0 : ℝ)..t, ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) =
        (1 / (12 * β)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ := by
      rw [← hftc_ζ, intervalIntegral.integral_const_mul]
      ring
    linarith
  have hrhs_eq :
      ∫ τ in (0 : ℝ)..t,
          ((1 / (β ^ 2 * lam ^ 2)) * ‖dσv₁ τ‖ ^ 2 +
            (2 / β) * ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) =
        (1 / (β ^ 2 * lam ^ 2)) * (∫ τ in (0 : ℝ)..t, ‖dσv₁ τ‖ ^ 2) +
          (2 / β) * (∫ τ in (0 : ℝ)..t, ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) := by
    rw [intervalIntegral.integral_add
        (hi_dσv₁.const_mul (1 / (β ^ 2 * lam ^ 2))) (hi_frac_cross.const_mul (2 / β)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

end FlowEstimates

/-! ### 5. Step B Elasticity Energy Estimates (`eq:lemma_elasticity`) -/

section ElasticityEstimates

variable {HΩ HC HT : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]
  [NormedAddCommGroup HT]

/-- Pointwise-in-time poroelastic momentum energy estimate: from the time-differentiated difference
momentum balance tested against the displacement-rate increment and the Korn–trace inequality
`D (‖duN₂‖^2 + ‖duT₂‖^2) ≤ epsNormSq`, multiplying by `2 λ > 0` yields the instantaneous momentum
balance bound. -/
theorem elasticity_energy_estimate_pointwise
    {G lam α D epsNormSq contactPairing : ℝ} (hG : 0 < G) (hlam : 0 < lam)
    {dp₂ ddivU₂ : HΩ} {dpc₂ duN₂ : HC} {duT₂ : HT}
    (helast : 2 * G * epsNormSq + lam * ‖ddivU₂‖ ^ 2 - α * ⟪dp₂, ddivU₂⟫_ℝ -
      ⟪dpc₂, duN₂⟫_ℝ - contactPairing = 0)
    (hkorn : D * (‖duN₂‖ ^ 2 + ‖duT₂‖ ^ 2) ≤ epsNormSq) :
    4 * G * lam * D * (‖duN₂‖ ^ 2 + ‖duT₂‖ ^ 2) + 2 * lam ^ 2 * ‖ddivU₂‖ ^ 2 -
        2 * lam * (α * ⟪dp₂, ddivU₂⟫_ℝ) - 2 * lam * ⟪dpc₂, duN₂⟫_ℝ ≤
      2 * lam * contactPairing := by
  have h1 : 4 * G * lam * D * (‖duN₂‖ ^ 2 + ‖duT₂‖ ^ 2) ≤ 4 * G * lam * epsNormSq := by
    have hcoeff : 0 < 4 * G * lam := by positivity
    nlinarith
  have h2 : 4 * G * lam * epsNormSq + 2 * lam ^ 2 * ‖ddivU₂‖ ^ 2 -
      2 * lam * (α * ⟪dp₂, ddivU₂⟫_ℝ) - 2 * lam * ⟪dpc₂, duN₂⟫_ℝ =
      2 * lam * contactPairing := by
    nlinarith
  linarith

/-- Time-integrated poroelastic momentum energy estimate over `[0, t]`: integrates
`elasticity_energy_estimate_pointwise` over `[0, t]`. -/
theorem elasticity_energy_estimate_integral
    {G lam α D t : ℝ} (hG : 0 < G) (hlam : 0 < lam) (ht : 0 ≤ t)
    {epsNormSq contactPairing : ℝ → ℝ}
    {dp₂ ddivU₂ : ℝ → HΩ} {dpc₂ duN₂ : ℝ → HC} {duT₂ : ℝ → HT}
    (helast : ∀ τ ∈ Icc (0 : ℝ) t,
      2 * G * epsNormSq τ + lam * ‖ddivU₂ τ‖ ^ 2 - α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ -
        ⟪dpc₂ τ, duN₂ τ⟫_ℝ - contactPairing τ = 0)
    (hkorn : ∀ τ ∈ Icc (0 : ℝ) t, D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) ≤ epsNormSq τ)
    (hi_duN₂ : IntervalIntegrable (fun τ ↦ ‖duN₂ τ‖ ^ 2) volume 0 t)
    (hi_duT₂ : IntervalIntegrable (fun τ ↦ ‖duT₂ τ‖ ^ 2) volume 0 t)
    (hi_ddivU₂ : IntervalIntegrable (fun τ ↦ ‖ddivU₂ τ‖ ^ 2) volume 0 t)
    (hi_mat_cross : IntervalIntegrable (fun τ ↦ α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) volume 0 t)
    (hi_frac_elast : IntervalIntegrable (fun τ ↦ ⟪dpc₂ τ, duN₂ τ⟫_ℝ) volume 0 t)
    (hi_contact : IntervalIntegrable contactPairing volume 0 t) :
    4 * G * lam * D * ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) + (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) +
        2 * lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) -
        2 * lam * (∫ τ in (0 : ℝ)..t, α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) -
        2 * lam * (∫ τ in (0 : ℝ)..t, ⟪dpc₂ τ, duN₂ τ⟫_ℝ) ≤
      2 * lam * (∫ τ in (0 : ℝ)..t, contactPairing τ) := by
  have hi_u : IntervalIntegrable (fun τ ↦ ‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) volume 0 t :=
    hi_duN₂.add hi_duT₂
  have hmono :
      ∫ τ in (0 : ℝ)..t,
          (4 * G * lam * D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) + 2 * lam ^ 2 * ‖ddivU₂ τ‖ ^ 2 -
            2 * lam * (α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) - 2 * lam * ⟪dpc₂ τ, duN₂ τ⟫_ℝ) ≤
        ∫ τ in (0 : ℝ)..t, (2 * lam * contactPairing τ) := by
    refine intervalIntegral.integral_mono_on ht ?_ (hi_contact.const_mul (2 * lam)) (fun τ hτ ↦ ?_)
    · exact (((hi_u.const_mul (4 * G * lam * D)).add
        (hi_ddivU₂.const_mul (2 * lam ^ 2))).sub
        (hi_mat_cross.const_mul (2 * lam))).sub (hi_frac_elast.const_mul (2 * lam))
    · exact elasticity_energy_estimate_pointwise hG hlam (helast τ hτ) (hkorn τ hτ)
  have hlhs :
      ∫ τ in (0 : ℝ)..t,
          (4 * G * lam * D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) + 2 * lam ^ 2 * ‖ddivU₂ τ‖ ^ 2 -
            2 * lam * (α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) - 2 * lam * ⟪dpc₂ τ, duN₂ τ⟫_ℝ) =
        4 * G * lam * D * ((∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) +
            (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2)) +
          2 * lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) -
          2 * lam * (∫ τ in (0 : ℝ)..t, α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) -
          2 * lam * (∫ τ in (0 : ℝ)..t, ⟪dpc₂ τ, duN₂ τ⟫_ℝ) := by
    rw [intervalIntegral.integral_sub
        (((hi_u.const_mul (4 * G * lam * D)).add (hi_ddivU₂.const_mul (2 * lam ^ 2))).sub
          (hi_mat_cross.const_mul (2 * lam)))
        (hi_frac_elast.const_mul (2 * lam)),
      intervalIntegral.integral_sub
        ((hi_u.const_mul (4 * G * lam * D)).add (hi_ddivU₂.const_mul (2 * lam ^ 2)))
        (hi_mat_cross.const_mul (2 * lam)),
      intervalIntegral.integral_add
        (hi_u.const_mul (4 * G * lam * D)) (hi_ddivU₂.const_mul (2 * lam ^ 2)),
      intervalIntegral.integral_const_mul (4 * G * lam * D)
        (fun τ ↦ ‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2),
      intervalIntegral.integral_const_mul (2 * lam ^ 2) (fun τ ↦ ‖ddivU₂ τ‖ ^ 2),
      intervalIntegral.integral_const_mul (2 * lam) (fun τ ↦ α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ),
      intervalIntegral.integral_const_mul (2 * lam) (fun τ ↦ ⟪dpc₂ τ, duN₂ τ⟫_ℝ),
      intervalIntegral.integral_add hi_duN₂ hi_duT₂]
  rw [hlhs, intervalIntegral.integral_const_mul (2 * lam) contactPairing] at hmono
  exact hmono

end ElasticityEstimates

/-! ### 6. Lemma 1: Combined Flow–Elasticity Contraction Estimate (`eq:girault_contraction`) -/

section LemmaOne

variable {HΩ Hz HC Hζ HT : Type*}
  [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]
  [NormedAddCommGroup Hζ] [InnerProductSpace ℝ Hζ]
  [NormedAddCommGroup HT]

/-- Pointwise Young inequality for the fracture stress–pressure cross-term:
`(2 / β) ⟪χ ∂_t δ_1 σ_f, ∂_t δ_2 p_c⟫ ≤
  (β_c / β) ‖∂_t δ_2 p_c‖^2 + (χ^2 / (β_c β)) ‖∂_t δ_1 σ_f‖^2`. -/
private lemma fracture_young_pointwise {β β_c χ : ℝ} (hβ : 0 < β) (hβc : 0 < β_c)
    (dσf₁ dpc₂ : HC) :
    (2 / β) * ⟪χ • dσf₁, dpc₂⟫_ℝ ≤
      (β_c / β) * ‖dpc₂‖ ^ 2 + (χ ^ 2 / (β_c * β)) * ‖dσf₁‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖(χ / Real.sqrt β_c) • dσf₁ - Real.sqrt β_c • dpc₂‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at hnonneg
  have hsq : Real.sqrt β_c ^ 2 = β_c := Real.sq_sqrt hβc.le
  have hsqrt_ne : Real.sqrt β_c ≠ 0 := (Real.sqrt_pos.mpr hβc).ne'
  have hmul : (χ / Real.sqrt β_c) ^ 2 = χ ^ 2 / β_c := by
    rw [div_pow, hsq]
  have hcross : 2 * (χ / Real.sqrt β_c * (Real.sqrt β_c * ⟪dσf₁, dpc₂⟫_ℝ)) =
      2 * (χ * ⟪dσf₁, dpc₂⟫_ℝ) := by
    field_simp [hsqrt_ne]
  rw [hsq, hmul, hcross] at hnonneg
  have hdiv : 2 * (χ * ⟪dσf₁, dpc₂⟫_ℝ) / β ≤
      (β_c * ‖dpc₂‖ ^ 2 + (χ ^ 2 / β_c) * ‖dσf₁‖ ^ 2) / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  rw [inner_smul_left, RCLike.conj_to_real]
  have h1 : (2 / β) * (χ * ⟪dσf₁, dpc₂⟫_ℝ) = 2 * (χ * ⟪dσf₁, dpc₂⟫_ℝ) / β := by ring
  have h2 : (β_c * ‖dpc₂‖ ^ 2 + (χ ^ 2 / β_c) * ‖dσf₁‖ ^ 2) / β =
      (β_c / β) * ‖dpc₂‖ ^ 2 + (χ ^ 2 / (β_c * β)) * ‖dσf₁‖ ^ 2 := by
    field_simp [hβ.ne', hβc.ne']
  linarith

/-- Combined flow–elasticity fixed-stress energy inequality with contact traction pairing:
under positive Lamé parameters `G, λ > 0`, Biot coefficient `α > 0`, positive matrix storage
`1/M + c_f φ_0 > 0`, and positive fracture aperture `a_0 > 0` and compressibility `c_f > 0`,
combining `flow_energy_estimate_integral` and `elasticity_energy_estimate_integral` over `[0, t]`
and completing the matrix and fracture volumetric stress squares bounds the coupled step-2 energy
by the step-1 stress energies plus `2 λ` times the integrated contact traction pairing. -/
theorem lemma1_girault_contact_estimate
    {invM α c_f φ₀ lam a₀ G D t : ℝ}
    (hG : 0 < G) (hlam : 0 < lam) (hα : 0 < α) (hstor : 0 < invM + c_f * φ₀)
    (ha₀ : 0 < a₀) (hcf : 0 < c_f) (ht : 0 ≤ t)
    (A_z : Hz →L[ℝ] Hz) (hAz_symm : ∀ u v, ⟪A_z u, v⟫_ℝ = ⟪u, A_z v⟫_ℝ)
    (A_ζ : Hζ →L[ℝ] Hζ) (hAζ_symm : ∀ u v, ⟪A_ζ u, v⟫_ℝ = ⟪u, A_ζ v⟫_ℝ)
    {dp₂ ddivU₂ divZ₂ dp₁ ddivU₁ : ℝ → HΩ}
    {z₂ dz₂ : ℝ → Hz}
    {dpc₂ duN₂ dpc₁ duN₁ divZeta₂ jumpZ₂ : ℝ → HC}
    {ζ₂ dζ₂ : ℝ → Hζ}
    {duT₂ : ℝ → HT}
    {epsNormSq contactPairing : ℝ → ℝ}
    (hz₀ : z₂ 0 = 0) (hζ₀ : ζ₂ 0 = 0)
    (hdz : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z₂ (dz₂ τ) τ)
    (hdζ : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ζ₂ (dζ₂ τ) τ)
    (hmass : ∀ τ ∈ Icc (0 : ℝ) t,
      α ^ 2 * fsBeta invM α c_f φ₀ lam * ‖dp₂ τ‖ ^ 2 + ⟪divZ₂ τ, dp₂ τ⟫_ℝ =
        (α / lam) * ⟪volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ), dp₂ τ⟫_ℝ)
    (hdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
      ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪dp₂ τ, divZ₂ τ⟫_ℝ - ⟪dpc₂ τ, jumpZ₂ τ⟫_ℝ)
    (hfmass : ∀ τ ∈ Icc (0 : ℝ) t,
      fsBetaC invM α c_f φ₀ lam a₀ * ‖dpc₂ τ‖ ^ 2 +
          (1 / 12) * ⟪divZeta₂ τ, dpc₂ τ⟫_ℝ - ⟪jumpZ₂ τ, dpc₂ τ⟫_ℝ =
        ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ)
    (hfdarcy : ∀ τ ∈ Icc (0 : ℝ) t,
      ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪dpc₂ τ, divZeta₂ τ⟫_ℝ)
    (helast : ∀ τ ∈ Icc (0 : ℝ) t,
      2 * G * epsNormSq τ + lam * ‖ddivU₂ τ‖ ^ 2 - α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ -
        ⟪dpc₂ τ, duN₂ τ⟫_ℝ - contactPairing τ = 0)
    (hkorn : ∀ τ ∈ Icc (0 : ℝ) t, D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) ≤ epsNormSq τ)
    (hi_dp₂ : IntervalIntegrable (fun τ ↦ ‖α • dp₂ τ‖ ^ 2) volume 0 t)
    (hi_dz₂ : IntervalIntegrable (fun τ ↦ ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ) volume 0 t)
    (hi_dpc₂ : IntervalIntegrable (fun τ ↦ ‖dpc₂ τ‖ ^ 2) volume 0 t)
    (hi_dζ₂ : IntervalIntegrable (fun τ ↦ ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ) volume 0 t)
    (hi_dσv₁ : IntervalIntegrable
      (fun τ ↦ ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) volume 0 t)
    (hi_dσf₁ : IntervalIntegrable
      (fun τ ↦ ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
        (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2) volume 0 t)
    (hi_frac_cross : IntervalIntegrable
      (fun τ ↦ ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) volume 0 t)
    (hi_duN₂ : IntervalIntegrable (fun τ ↦ ‖duN₂ τ‖ ^ 2) volume 0 t)
    (hi_duT₂ : IntervalIntegrable (fun τ ↦ ‖duT₂ τ‖ ^ 2) volume 0 t)
    (hi_ddivU₂ : IntervalIntegrable (fun τ ↦ ‖ddivU₂ τ‖ ^ 2) volume 0 t)
    (hi_mat_cross : IntervalIntegrable (fun τ ↦ α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) volume 0 t)
    (hi_frac_elast : IntervalIntegrable (fun τ ↦ ⟪dpc₂ τ, duN₂ τ⟫_ℝ) volume 0 t)
    (hi_contact : IntervalIntegrable contactPairing volume 0 t) :
    (∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) +
        lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) +
        (1 / fsBeta invM α c_f φ₀ lam) * ⟪A_z (z₂ t), z₂ t⟫_ℝ +
        (1 / (12 * fsBeta invM α c_f φ₀ lam)) * ⟪A_ζ (ζ₂ t), ζ₂ t⟫_ℝ +
        (∫ τ in (0 : ℝ)..t,
          ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
            (fsGammaC invM α c_f φ₀ lam a₀) (dpc₂ τ) (duN₂ τ)‖ ^ 2) +
        (4 * G * lam * D - 1 / fsChi invM α c_f φ₀ lam a₀ ^ 2) *
          (∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) +
        (4 * G * lam * D) * (∫ τ in (0 : ℝ)..t, ‖duT₂ τ‖ ^ 2) ≤
      (1 / (fsBeta invM α c_f φ₀ lam ^ 2 * lam ^ 2)) *
          (∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ)‖ ^ 2) +
        (fsChi invM α c_f φ₀ lam a₀ ^ 2 /
          (fsBetaC invM α c_f φ₀ lam a₀ * fsBeta invM α c_f φ₀ lam)) *
          (∫ τ in (0 : ℝ)..t,
            ‖fractureStressRate (fsChi invM α c_f φ₀ lam a₀)
              (fsGammaC invM α c_f φ₀ lam a₀) (dpc₁ τ) (duN₁ τ)‖ ^ 2) +
        2 * lam * (∫ τ in (0 : ℝ)..t, contactPairing τ) := by
  set β := fsBeta invM α c_f φ₀ lam
  set γ_c := fsGammaC invM α c_f φ₀ lam a₀
  set β_c := fsBetaC invM α c_f φ₀ lam a₀
  set χ := fsChi invM α c_f φ₀ lam a₀
  have hβ : 0 < β := fsBeta_pos hlam hα hstor
  have hβc : 0 < β_c := fsBetaC_pos hlam hα hstor ha₀ hcf
  have hχ : 0 < χ := fsChi_pos hlam hα hstor ha₀ hcf
  have hflow := flow_energy_estimate_integral hβ hlam ht A_z hAz_symm A_ζ hAζ_symm
    hz₀ hζ₀ hdz hdζ hmass hdarcy hfmass hfdarcy
    hi_dp₂ hi_dz₂ hi_dpc₂ hi_dζ₂ hi_dσv₁ hi_frac_cross
  have helast_int := elasticity_energy_estimate_integral hG hlam ht
    helast hkorn hi_duN₂ hi_duT₂ hi_ddivU₂ hi_mat_cross hi_frac_elast hi_contact
  -- Complete the matrix volumetric stress square under the integral.
  have hmat_sq :
      ∫ τ in (0 : ℝ)..t, ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2 =
        (∫ τ in (0 : ℝ)..t, ‖α • dp₂ τ‖ ^ 2) -
          2 * lam * (∫ τ in (0 : ℝ)..t, α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) +
          lam ^ 2 * (∫ τ in (0 : ℝ)..t, ‖ddivU₂ τ‖ ^ 2) := by
    have hfun : (fun τ ↦ ‖volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)‖ ^ 2) =
        fun τ ↦ ‖α • dp₂ τ‖ ^ 2 - 2 * lam * (α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ) +
          lam ^ 2 * ‖ddivU₂ τ‖ ^ 2 := by
      ext τ
      exact norm_sq_volumetricStressRate α lam (dp₂ τ) (ddivU₂ τ)
    rw [hfun,
      intervalIntegral.integral_add
        (hi_dp₂.sub (hi_mat_cross.const_mul (2 * lam))) (hi_ddivU₂.const_mul (lam ^ 2)),
      intervalIntegral.integral_sub hi_dp₂ (hi_mat_cross.const_mul (2 * lam)),
      intervalIntegral.integral_const_mul (2 * lam) (fun τ ↦ α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ),
      intervalIntegral.integral_const_mul (lam ^ 2) (fun τ ↦ ‖ddivU₂ τ‖ ^ 2)]
  -- Complete the fracture stress square under the integral using the exact coefficient identities.
  have hcoeff1 : γ_c ^ 2 / χ ^ 2 = β_c / β :=
    fsGammaC_sq_div_fsChi_sq_eq hlam hα hstor ha₀ hcf
  have hcoeff2 : 2 * γ_c / χ ^ 2 = 2 * lam :=
    two_mul_fsGammaC_div_fsChi_sq_eq hlam hα hstor ha₀ hcf
  have hfrac_sq :
      ∫ τ in (0 : ℝ)..t, ‖fractureStressRate χ γ_c (dpc₂ τ) (duN₂ τ)‖ ^ 2 =
        (β_c / β) * (∫ τ in (0 : ℝ)..t, ‖dpc₂ τ‖ ^ 2) -
          2 * lam * (∫ τ in (0 : ℝ)..t, ⟪dpc₂ τ, duN₂ τ⟫_ℝ) +
          (1 / χ ^ 2) * (∫ τ in (0 : ℝ)..t, ‖duN₂ τ‖ ^ 2) := by
    have hfun : (fun τ ↦ ‖fractureStressRate χ γ_c (dpc₂ τ) (duN₂ τ)‖ ^ 2) =
        fun τ ↦ (β_c / β) * ‖dpc₂ τ‖ ^ 2 - 2 * lam * ⟪dpc₂ τ, duN₂ τ⟫_ℝ +
          (1 / χ ^ 2) * ‖duN₂ τ‖ ^ 2 := by
      ext τ
      rw [norm_sq_fractureStressRate hχ.ne', hcoeff1, hcoeff2]
    rw [hfun,
      intervalIntegral.integral_add
        ((hi_dpc₂.const_mul (β_c / β)).sub (hi_frac_elast.const_mul (2 * lam)))
        (hi_duN₂.const_mul (1 / χ ^ 2)),
      intervalIntegral.integral_sub
        (hi_dpc₂.const_mul (β_c / β)) (hi_frac_elast.const_mul (2 * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  -- Apply Young's inequality to the fracture cross-term integral.
  have hyoung_frac :
      (2 / β) * (∫ τ in (0 : ℝ)..t, ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) ≤
        (β_c / β) * (∫ τ in (0 : ℝ)..t, ‖dpc₂ τ‖ ^ 2) +
          (χ ^ 2 / (β_c * β)) *
            (∫ τ in (0 : ℝ)..t, ‖fractureStressRate χ γ_c (dpc₁ τ) (duN₁ τ)‖ ^ 2) := by
    have hmono :
        ∫ τ in (0 : ℝ)..t, ((2 / β) * ⟪γ_c • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) ≤
          ∫ τ in (0 : ℝ)..t,
            ((β_c / β) * ‖dpc₂ τ‖ ^ 2 +
              (χ ^ 2 / (β_c * β)) * ‖fractureStressRate χ γ_c (dpc₁ τ) (duN₁ τ)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on ht
        (hi_frac_cross.const_mul (2 / β))
        ((hi_dpc₂.const_mul (β_c / β)).add (hi_dσf₁.const_mul (χ ^ 2 / (β_c * β))))
        (fun τ _ ↦ ?_)
      rw [← smul_fractureStressRate hχ.ne' γ_c (dpc₁ τ) (duN₁ τ)]
      exact fracture_young_pointwise hβ hβc _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (hi_dpc₂.const_mul (β_c / β)) (hi_dσf₁.const_mul (χ ^ 2 / (β_c * β))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  linarith

end LemmaOne

/-! ### 7. Non-Vacuity Witness on a `[Nontrivial]` Carrier -/

section Witness

/-- Non-vacuous active witness on the `[Nontrivial]` real Hilbert space `ℝ` showing that all
hypotheses of `Poromechanics.lemma1_girault_contact_estimate` are simultaneously satisfiable
with nonzero fields and positive parameters. -/
theorem exists_fixedStressFlow_witness :
    ∃ (invM α c_f φ₀ lam a₀ G D t : ℝ)
      (A_z : ℝ →L[ℝ] ℝ) (A_ζ : ℝ →L[ℝ] ℝ)
      (dp₂ ddivU₂ divZ₂ dp₁ ddivU₁ z₂ dz₂ dpc₂ duN₂ dpc₁ duN₁
        divZeta₂ jumpZ₂ ζ₂ dζ₂ duT₂ : ℝ → ℝ)
      (epsNormSq contactPairing : ℝ → ℝ),
      0 < G ∧ 0 < lam ∧ 0 < α ∧ 0 < invM + c_f * φ₀ ∧ 0 < a₀ ∧ 0 < c_f ∧ 0 < t ∧
      (∀ u v, ⟪A_z u, v⟫_ℝ = ⟪u, A_z v⟫_ℝ) ∧
      (∀ u v, ⟪A_ζ u, v⟫_ℝ = ⟪u, A_ζ v⟫_ℝ) ∧
      z₂ 0 = 0 ∧ ζ₂ 0 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z₂ (dz₂ τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ζ₂ (dζ₂ τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        α ^ 2 * fsBeta invM α c_f φ₀ lam * ‖dp₂ τ‖ ^ 2 + ⟪divZ₂ τ, dp₂ τ⟫_ℝ =
          (α / lam) * ⟪volumetricStressRate α lam (dp₁ τ) (ddivU₁ τ), dp₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        ⟪A_z (dz₂ τ), z₂ τ⟫_ℝ = ⟪dp₂ τ, divZ₂ τ⟫_ℝ - ⟪dpc₂ τ, jumpZ₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        fsBetaC invM α c_f φ₀ lam a₀ * ‖dpc₂ τ‖ ^ 2 +
            (1 / 12) * ⟪divZeta₂ τ, dpc₂ τ⟫_ℝ - ⟪jumpZ₂ τ, dpc₂ τ⟫_ℝ =
          ⟪fsGammaC invM α c_f φ₀ lam a₀ • dpc₁ τ - duN₁ τ, dpc₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        ⟪A_ζ (dζ₂ τ), ζ₂ τ⟫_ℝ = ⟪dpc₂ τ, divZeta₂ τ⟫_ℝ) ∧
      (∀ τ ∈ Icc (0 : ℝ) t,
        2 * G * epsNormSq τ + lam * ‖ddivU₂ τ‖ ^ 2 - α * ⟪dp₂ τ, ddivU₂ τ⟫_ℝ -
          ⟪dpc₂ τ, duN₂ τ⟫_ℝ - contactPairing τ = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, D * (‖duN₂ τ‖ ^ 2 + ‖duT₂ τ‖ ^ 2) ≤ epsNormSq τ) ∧
      dp₂ t ≠ 0 ∧ z₂ t ≠ 0 := by
  -- Parameters: invM = 1, α = 1, c_f = 1, φ₀ = 1, lam = 1, a₀ = 1, G = 1, D = 1, t = 1.
  -- Here β = 3, γ_c = 1/2, β_c = 3/2.
  -- Choose linear Darcy fluxes z₂(τ) = τ, ζ₂(τ) = τ (dz₂ = dζ₂ = 1) with A_z = A_ζ = id,
  -- constant pressures dp₂ = 1, dpc₂ = 1, divZeta₂(τ) = τ, jumpZ₂ = 0, divZ₂(τ) = τ,
  -- dp₁(τ) = 3 + τ, ddivU₁ = 0, dpc₁(τ) = 3 + τ/6, duN₁ = 0,
  -- ddivU₂ = 0, duN₂ = 0, duT₂ = 0, epsNormSq = 0, contactPairing = 0.
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1, 1,
    ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    (fun _ ↦ 1), (fun _ ↦ 0), (fun τ ↦ τ), (fun τ ↦ 3 + τ), (fun _ ↦ 0),
    (fun τ ↦ τ), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 0), (fun τ ↦ 3 + τ / 6), (fun _ ↦ 0),
    (fun τ ↦ τ), (fun _ ↦ 0), (fun τ ↦ τ), (fun _ ↦ 1), (fun _ ↦ 0),
    (fun _ ↦ 0), (fun _ ↦ 0), ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u v; simp [mul_comm]
  · intro u v; simp [mul_comm]
  · intro τ _; exact hasDerivAt_id τ
  · intro τ _; exact hasDerivAt_id τ
  · intro τ _
    simp only [fsBeta_eq, volumetricStressRate_def, Real.norm_eq_abs, abs_one,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  · intro τ _
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    ring
  · intro τ _
    simp only [fsBetaC_eq, fsGammaC_eq, Real.norm_eq_abs, abs_one,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  · intro τ _
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
  · intro τ _
    simp only [Real.norm_eq_abs, abs_zero, RCLike.inner_apply, conj_trivial]
    ring
  · intro τ _
    simp only [Real.norm_eq_abs, abs_zero]
    norm_num

end Witness

end Papers.arxiv_2501_07441.Poromechanics
