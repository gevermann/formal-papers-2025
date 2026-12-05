module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.Model

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.Variance

/-!
# GLM Replica-Symmetric Free Energy and Nonlinear Collapse Equation

This module formalizes Section 4.1–4.2 (`main.tex:278–299`) of George, Veiga, and Macris
(`arXiv:2502.04339v1`):

- Prior free-energy term `glmPsiSmall` (`ψ(r)`) with exact Gaussian evaluation
  `glmPsiSmall_eq : ψ(r) = r(m² + ρ)/2 - (1/2) log(1 + rρ)` (`main.tex:287, 292`).
- Channel free-energy term `glmPsiBig` (`Ψ(q)`, `main.tex:290` with repaired minus sign) and its
  universal upper bound `glmPsiBig_le`.
- Replica-symmetric potential `glmReplicaPot` (`f_RS(q, r) = ψ(r) + β⁻¹ Ψ(q) - r q / 2`),
  closed-form inner optimization over `r ≥ 0` on `q ∈ [0, ρ + m²)`, and
  `EReal`-guarded minimax free energy `glmFreeEnergy` (`f^*(t)`, `main.tex:279`) with reduction
  `glmFreeEnergy_eq_sSup_Ico`.
- Nonlinear collapse time equation `nonlinearCollapseTimeEq` (`\label{eq:TC}`, `main.tex:298`).

## Source correspondence

- `main.tex` (Section 4.1–4.2, lines 278–299).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal

namespace Papers.arxiv_2502_04339

section GLMReplicaPotential

private theorem integral_gaussianReal_sq' (m : ℝ) {v : ℝ≥0} :
    ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal m v = m ^ 2 + (v : ℝ) := by
  have hvar : (v : ℝ) = (∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal m v) - m ^ 2 := by
    simpa [ProbabilityTheory.variance_fun_id_gaussianReal,
      ProbabilityTheory.integral_id_gaussianReal] using
      ProbabilityTheory.variance_eq_sub (ProbabilityTheory.memLp_id_gaussianReal (μ := m) 2)
  linarith

/-- Prior free-energy term `ψ(r)` of the GLM replica-symmetric potential (`main.tex:287`, with
bound integration variable `w`). -/
@[expose] def glmPsiSmall (ρ m r : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.log
    (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal m ρ.toNNReal w *
      Real.exp (r * w * p.1 + Real.sqrt r * w * p.2 - r * w ^ 2 / 2))
    ∂((ProbabilityTheory.gaussianReal m ρ.toNNReal).prod (ProbabilityTheory.gaussianReal 0 1))

/-- Unfolding lemma for `glmPsiSmall`. -/
theorem glmPsiSmall_def (ρ m r : ℝ) :
    glmPsiSmall ρ m r =
      ∫ p : ℝ × ℝ, Real.log
        (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal m ρ.toNNReal w *
          Real.exp (r * w * p.1 + Real.sqrt r * w * p.2 - r * w ^ 2 / 2))
        ∂((ProbabilityTheory.gaussianReal m ρ.toNNReal).prod
          (ProbabilityTheory.gaussianReal 0 1)) := rfl

/-- Exact evaluation `ψ(r) = r(m² + ρ)/2 - (1/2) log(1 + rρ)` for `ρ > 0` and `r ≥ 0`
(`main.tex:292`). -/
theorem glmPsiSmall_eq {ρ m r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) :
    glmPsiSmall ρ m r = r * (m ^ 2 + ρ) / 2 - (1 / 2 : ℝ) * Real.log (1 + r * ρ) := by
  have hρnn : (ρ.toNNReal : ℝ) = ρ := Real.coe_toNNReal ρ hρ.le
  have h1rρ : 0 < 1 + r * ρ := by nlinarith [mul_nonneg hr hρ.le]
  let a : ℝ := (1 + r * ρ) / (2 * ρ)
  have ha : 0 < a := by positivity
  have hinner : ∀ x0 z0 : ℝ,
      Real.log (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal m ρ.toNNReal w *
        Real.exp (r * w * x0 + Real.sqrt r * w * z0 - r * w ^ 2 / 2)) =
      -(1 / 2 : ℝ) * Real.log (1 + r * ρ) +
        ((m / ρ + r * x0 + Real.sqrt r * z0) ^ 2 / (4 * a) - m ^ 2 / (2 * ρ)) := fun x0 z0 ↦ by
    let b : ℝ := m / ρ + r * x0 + Real.sqrt r * z0
    let c : ℝ := -(m ^ 2 / (2 * ρ))
    have hpt : ∀ w : ℝ, ProbabilityTheory.gaussianPDFReal m ρ.toNNReal w *
          Real.exp (r * w * x0 + Real.sqrt r * w * z0 - r * w ^ 2 / 2) =
        ((Real.sqrt (2 * Real.pi * ρ))⁻¹ * Real.exp (b ^ 2 / (4 * a) + c)) *
          Real.exp (-a * (w - b / (2 * a)) ^ 2) := fun w ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def, hρnn,
        mul_assoc _ (Real.exp _), ← Real.exp_add, mul_assoc _ (Real.exp _), ← Real.exp_add]
      congr 2; dsimp only [a, b, c]; field_simp [hρ.ne', ha.ne']; ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-a * w ^ 2))
      (b / (2 * a)), integral_gaussian]
    have hcoeff : (Real.sqrt (2 * Real.pi * ρ))⁻¹ * Real.sqrt (Real.pi / a) =
        (Real.sqrt (1 + r * ρ))⁻¹ := by
      have hpa : Real.pi / a = (2 * Real.pi * ρ) / (1 + r * ρ) := by
        dsimp only [a]; field_simp [hρ.ne', h1rρ.ne']
      rw [hpa, Real.sqrt_div (by positivity)]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi * ρ)]
    rw [mul_right_comm, hcoeff,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr h1rρ)) (Real.exp_pos _).ne',
      Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow h1rρ, Real.log_exp]
    dsimp only [c, b]; ring
  rw [glmPsiSmall_def]; simp_rw [hinner]
  let μ1 := ProbabilityTheory.gaussianReal m ρ.toNNReal
  let μ2 := ProbabilityTheory.gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ1.prod μ2
  have hmem1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 P :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
  have hmem2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 P :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ p.1) P := hmem1.integrable one_le_two
  have hi2 : Integrable (fun p : ℝ × ℝ ↦ p.2) P := hmem2.integrable one_le_two
  have hi1sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P :=
    (memLp_two_iff_integrable_sq hmem1.aestronglyMeasurable).mp hmem1
  have hi2sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P :=
    (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).mp hmem2
  have hi12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P :=
    ((ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two).mul_prod
      ((ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two)
  let c0 := -(1 / 2 : ℝ) * Real.log (1 + r * ρ) - m ^ 2 / (2 * ρ) + (m / ρ) ^ 2 / (4 * a)
  let c1 := 2 * (m / ρ) * r / (4 * a)
  let c2 := 2 * (m / ρ) * Real.sqrt r / (4 * a)
  let c12 := 2 * r * Real.sqrt r / (4 * a)
  let c11 := r ^ 2 / (4 * a)
  let c22 := (Real.sqrt r) ^ 2 / (4 * a)
  have hs4 : Integrable (fun p : ℝ × ℝ ↦ c11 * p.1 ^ 2 + c22 * p.2 ^ 2) P :=
    (hi1sq.const_mul c11).add (hi2sq.const_mul c22)
  have hs3 : Integrable (fun p : ℝ × ℝ ↦
      c12 * (p.1 * p.2) + (c11 * p.1 ^ 2 + c22 * p.2 ^ 2)) P := (hi12.const_mul c12).add hs4
  have hs2 : Integrable (fun p : ℝ × ℝ ↦
      c2 * p.2 + (c12 * (p.1 * p.2) + (c11 * p.1 ^ 2 + c22 * p.2 ^ 2))) P :=
    (hi2.const_mul c2).add hs3
  have hs1 : Integrable (fun p : ℝ × ℝ ↦
      c1 * p.1 + (c2 * p.2 + (c12 * (p.1 * p.2) + (c11 * p.1 ^ 2 + c22 * p.2 ^ 2)))) P :=
    (hi1.const_mul c1).add hs2
  have hsq_lin : (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + r * ρ) +
      ((m / ρ + r * p.1 + Real.sqrt r * p.2) ^ 2 / (4 * a) - m ^ 2 / (2 * ρ))) =
      fun p : ℝ × ℝ ↦
        c0 + (c1 * p.1 + (c2 * p.2 + (c12 * (p.1 * p.2) + (c11 * p.1 ^ 2 + c22 * p.2 ^ 2)))) := by
    ext p; dsimp only [c0, c1, c2, c12, c11, c22]; ring
  change ∫ p : ℝ × ℝ, _ ∂P = _
  rw [hsq_lin, integral_add (integrable_const c0) hs1, integral_add (hi1.const_mul c1) hs2,
    integral_add (hi2.const_mul c2) hs3, integral_add (hi12.const_mul c12) hs4,
    integral_add (hi1sq.const_mul c11) (hi2sq.const_mul c22)]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
  have hm1 : ∫ p : ℝ × ℝ, p.1 ∂P = m := by
    simpa [P, μ1, μ2, probReal_univ, ProbabilityTheory.integral_id_gaussianReal] using
      integral_fun_fst (μ := μ1) (ν := μ2) (fun x : ℝ ↦ x)
  have hm2 : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
    simpa [P, μ1, μ2, probReal_univ, ProbabilityTheory.integral_id_gaussianReal] using
      integral_fun_snd (μ := μ1) (ν := μ2) (fun x : ℝ ↦ x)
  have hm12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = 0 := by
    simpa [P, μ1, μ2, ProbabilityTheory.integral_id_gaussianReal] using
      integral_prod_mul (μ := μ1) (ν := μ2) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
  have hm1sq : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = m ^ 2 + ρ := by
    dsimp only [P, μ1, μ2]
    rw [integral_fun_fst (fun x : ℝ ↦ x ^ 2), probReal_univ, one_smul,
      integral_gaussianReal_sq', hρnn]
  have hm2sq : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
    dsimp only [P, μ1, μ2]
    rw [integral_fun_snd (fun x : ℝ ↦ x ^ 2), probReal_univ, one_smul, integral_gaussianReal_sq']
    simp
  change c0 + (c1 * (∫ p, p.1 ∂P) + (c2 * (∫ p, p.2 ∂P) + (c12 * (∫ p, p.1 * p.2 ∂P) +
    (c11 * (∫ p, p.1 ^ 2 ∂P) + c22 * (∫ p, p.2 ^ 2 ∂P))))) = _
  rw [hm1, hm2, hm12, hm1sq, hm2sq]
  dsimp only [c0, c1, c2, c12, c11, c22, a]; rw [Real.sq_sqrt hr]
  field_simp [hρ.ne', ha.ne', h1rρ.ne']; ring

/-- Value `ψ(0) = 0` for `ρ > 0`. -/
theorem glmPsiSmall_zero {ρ m : ℝ} (hρ : 0 < ρ) : glmPsiSmall ρ m 0 = 0 := by
  rw [glmPsiSmall_eq hρ le_rfl]; simp

/-- Derivative `ψ'(r) = (m² + ρ)/2 - ρ / (2(1 + rρ))` for `ρ > 0` and `r > 0`. -/
theorem hasDerivAt_glmPsiSmall {ρ m r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    HasDerivAt (glmPsiSmall ρ m) ((m ^ 2 + ρ) / 2 - ρ / (2 * (1 + r * ρ))) r := by
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((eventually_gt_nhds hr).mono fun s hs ↦ glmPsiSmall_eq hρ hs.le)
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (m ^ 2 + ρ) / 2) ((m ^ 2 + ρ) / 2) r := by
    simpa using ((hasDerivAt_id r).mul_const (m ^ 2 + ρ)).div_const 2
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * ρ) ρ r := by
    convert (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).mul_const ρ) using 1
    · ext s; simp
    · ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + s * ρ))
      (ρ / (2 * (1 + r * ρ))) r := by
    convert (hlin.log (by positivity)).const_mul (1 / 2 : ℝ) using 1; field_simp
  exact h1.sub h2

/-- Channel free-energy term `Ψ(q)` of the GLM replica-symmetric potential (`main.tex:290`, with
repaired minus sign in the Gaussian kernel exponent). -/
@[expose] def glmPsiBig (φ : ℝ → ℝ) (ρ m t q : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ × ℝ,
    let y0 := ouSignalScale t * φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
      Real.sqrt (ouNoiseVar t) * p.2.2
    Real.log (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 w *
      ((2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((y0 - ouSignalScale t *
          φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
            (2 * ouNoiseVar t)))))
    ∂((ProbabilityTheory.gaussianReal 0 1).prod
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)))

/-- Unfolding lemma for `glmPsiBig`. -/
theorem glmPsiBig_def (φ : ℝ → ℝ) (ρ m t q : ℝ) :
    glmPsiBig φ ρ m t q =
      ∫ p : ℝ × ℝ × ℝ,
        let y0 := ouSignalScale t * φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
          Real.sqrt (ouNoiseVar t) * p.2.2
        Real.log (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 w *
          ((2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((y0 - ouSignalScale t *
              φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
                (2 * ouNoiseVar t)))))
        ∂((ProbabilityTheory.gaussianReal 0 1).prod
          ((ProbabilityTheory.gaussianReal 0 1).prod
            (ProbabilityTheory.gaussianReal 0 1))) := rfl

/-- Universal upper bound `Ψ(q) ≤ max 0 (-(1 / 2) log (2π h_t))` for `t > 0`. -/
theorem glmPsiBig_le (φ : ℝ → ℝ) (ρ m : ℝ) {t : ℝ} (ht : 0 < t) (q : ℝ) :
    glmPsiBig φ ρ m t q ≤ max 0 (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t)) := by
  have hh := ouNoiseVar_pos ht
  let P := (ProbabilityTheory.gaussianReal 0 1).prod
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦
    let y0 := ouSignalScale t * φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
      Real.sqrt (ouNoiseVar t) * p.2.2
    Real.log (∫ w : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 w *
      ((2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((y0 - ouSignalScale t *
          φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
            (2 * ouNoiseVar t)))))
  by_cases hInt : Integrable F P
  · have hpt : ∀ p : ℝ × ℝ × ℝ,
        F p ≤ max 0 (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t)) := fun p ↦ by
      let y0 := ouSignalScale t * φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
        Real.sqrt (ouNoiseVar t) * p.2.2
      let g : ℝ → ℝ := fun w ↦ ProbabilityTheory.gaussianPDFReal 0 1 w *
        ((2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((y0 - ouSignalScale t *
            φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
              (2 * ouNoiseVar t))))
      change Real.log (∫ w, g w) ≤ _
      by_cases hg_int : Integrable g volume
      · by_cases hg_pos : 0 < ∫ w, g w
        · have hg_le : ∀ w : ℝ, g w ≤ (2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) *
              ProbabilityTheory.gaussianPDFReal 0 1 w := fun w ↦ by
            have hexp : Real.exp (-((y0 - ouSignalScale t *
                φ (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
                  (2 * ouNoiseVar t))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            calc g w ≤ ProbabilityTheory.gaussianPDFReal 0 1 w *
                  ((2 * Real.pi * ouNoiseVar t) ^ (-(1 / 2 : ℝ)) * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
                    (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 w)
              _ = _ := by ring
          have hint_u := integral_mono hg_int
            ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul _) hg_le
          rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
            mul_one] at hint_u
          have hlog_le := Real.log_le_log hg_pos hint_u
          rw [Real.log_rpow (by positivity)] at hlog_le
          exact hlog_le.trans (le_max_right _ _)
        · have hg_nn : 0 ≤ ∫ w, g w := integral_nonneg fun w ↦ mul_nonneg
            (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 w) (by positivity)
          rw [le_antisymm (not_lt.mp hg_pos) hg_nn, Real.log_zero]; exact le_max_left _ _
      · rw [integral_undef hg_int, Real.log_zero]; exact le_max_left _ _
    simpa [glmPsiBig_def, F, P, integral_const, probReal_univ] using
      integral_mono hInt (integrable_const _) hpt
  · rw [glmPsiBig_def, integral_undef hInt]; exact le_max_left _ _

/-- Replica-symmetric potential `f_RS(q, r) = ψ(r) + β⁻¹ Ψ(q) - r q / 2` (`\label{FRS}`,
`main.tex:284`). -/
@[expose] def glmReplicaPot (φ : ℝ → ℝ) (β ρ m t q r : ℝ) : ℝ :=
  glmPsiSmall ρ m r + β⁻¹ * glmPsiBig φ ρ m t q - r * q / 2

/-- Unfolding lemma for `glmReplicaPot`. -/
theorem glmReplicaPot_def (φ : ℝ → ℝ) (β ρ m t q r : ℝ) :
    glmReplicaPot φ β ρ m t q r =
      glmPsiSmall ρ m r + β⁻¹ * glmPsiBig φ ρ m t q - r * q / 2 := rfl

/-- GLM optimal free energy `f^*(t) = sup_{q ∈ [0, ρ + m²]} inf_{r ≥ 0} f_RS(q, r)`
(`main.tex:279`), evaluated in `EReal` so the endpoint `q = ρ + m²` (where `inf_{r ≥ 0} = -∞`)
is handled without `Real.sInf` totalization artifacts. -/
@[expose] def glmFreeEnergy (φ : ℝ → ℝ) (β ρ m t : ℝ) : ℝ :=
  (sSup ((fun q ↦ sInf ((fun r ↦ (glmReplicaPot φ β ρ m t q r : EReal)) '' Set.Ici 0)) ''
    Set.Icc 0 (ρ + m ^ 2))).toReal

/-- Unfolding lemma for `glmFreeEnergy`. -/
theorem glmFreeEnergy_def (φ : ℝ → ℝ) (β ρ m t : ℝ) :
    glmFreeEnergy φ β ρ m t =
      (sSup ((fun q ↦ sInf ((fun r ↦ (glmReplicaPot φ β ρ m t q r : EReal)) '' Set.Ici 0)) ''
        Set.Icc 0 (ρ + m ^ 2))).toReal := rfl

/-- Explicit expression for `f_RS(q, r)` when `ρ > 0` and `r ≥ 0`. -/
theorem glmReplicaPot_eq_of_nonneg (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    glmReplicaPot φ β ρ m t q r =
      r * (m ^ 2 + ρ - q) / 2 - (1 / 2 : ℝ) * Real.log (1 + r * ρ) +
        β⁻¹ * glmPsiBig φ ρ m t q := by
  rw [glmReplicaPot_def, glmPsiSmall_eq hρ hr]; ring

private theorem glmReplicaPot_isLeast_of_le (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t : ℝ) {q : ℝ} (hq : q ≤ m ^ 2) :
    IsLeast ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0)
      (β⁻¹ * glmPsiBig φ ρ m t q) := by
  refine ⟨⟨0, le_rfl, ?_⟩, ?_⟩
  · dsimp only; rw [glmReplicaPot_eq_of_nonneg φ β hρ m t q le_rfl]; simp
  · rintro _ ⟨r, hr, rfl⟩
    dsimp only; rw [glmReplicaPot_eq_of_nonneg φ β hρ m t q hr]
    have h1r : 0 < 1 + r * ρ := by nlinarith [mul_nonneg hr hρ.le]
    have hlog := Real.log_le_sub_one_of_pos h1r
    have h1 : r * ρ ≤ r * (m ^ 2 + ρ - q) := mul_le_mul_of_nonneg_left (by linarith) hr
    linarith

private theorem glmReplicaPot_isLeast_of_lt (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t : ℝ) {q : ℝ} (hq1 : m ^ 2 < q) (hq2 : q < ρ + m ^ 2) :
    let Δ := ρ + m ^ 2 - q
    IsLeast ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0)
      ((1 / 2 : ℝ) * (1 - Δ / ρ + Real.log (Δ / ρ)) + β⁻¹ * glmPsiBig φ ρ m t q) := by
  intro Δ
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hΔ_lt : Δ < ρ := by dsimp [Δ]; linarith
  let rStar := (ρ - Δ) / (ρ * Δ)
  have hrStar : 0 ≤ rStar := div_nonneg (sub_nonneg.mpr hΔ_lt.le) (by positivity)
  have h1rStar : 1 + rStar * ρ = ρ / Δ := by
    dsimp [rStar]; field_simp [hρ.ne', hΔ.ne']; ring
  refine ⟨⟨rStar, hrStar, ?_⟩, ?_⟩
  · dsimp only; rw [glmReplicaPot_eq_of_nonneg φ β hρ m t q hrStar, h1rStar]
    have hlog : -(1 / 2 * Real.log (ρ / Δ)) = 1 / 2 * Real.log (Δ / ρ) := by
      rw [← inv_div Δ ρ, Real.log_inv]; ring
    have hm_eq : m ^ 2 + ρ - q = Δ := by dsimp [Δ]; ring
    have hlin : rStar * Δ / 2 = (1 / 2 : ℝ) * (1 - Δ / ρ) := by
      dsimp [rStar]; field_simp [hρ.ne', hΔ.ne']
    rw [hm_eq]; linarith [hlin, hlog]
  · rintro _ ⟨r, hr, rfl⟩
    dsimp only; rw [glmReplicaPot_eq_of_nonneg φ β hρ m t q hr]
    have h1r : 0 < 1 + r * ρ := by nlinarith [mul_nonneg hr hρ.le]
    let u := Δ * (1 + r * ρ) / ρ
    have hu : 0 < u := div_pos (mul_pos hΔ h1r) hρ
    have hlog_u := Real.log_le_sub_one_of_pos hu
    have hlog_prod : Real.log u = Real.log (Δ / ρ) + Real.log (1 + r * ρ) := by
      rw [show u = (Δ / ρ) * (1 + r * ρ) by dsimp [u]; ring,
        Real.log_mul (div_pos hΔ hρ).ne' h1r.ne']
    have hm_eq : m ^ 2 + ρ - q = Δ := by dsimp [Δ]; ring
    have hdiff : r * Δ / 2 - (1 / 2 : ℝ) * Real.log (1 + r * ρ) -
        (1 / 2 : ℝ) * (1 - Δ / ρ + Real.log (Δ / ρ)) =
        (1 / 2 : ℝ) * ((u - 1) - Real.log u) := by
      rw [hlog_prod]; dsimp [u]; field_simp [hρ.ne']; ring
    rw [hm_eq]; linarith

/-- When `q ≤ m²`, the inner infimum over `r ≥ 0` is attained at `r = 0` and equals
`β⁻¹ Ψ(q)`. -/
theorem glmReplicaPot_sInf_eq_zero_of_le (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t : ℝ) {q : ℝ} (hq : q ≤ m ^ 2) :
    sInf ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0) =
      β⁻¹ * glmPsiBig φ ρ m t q :=
  (glmReplicaPot_isLeast_of_le φ β hρ m t hq).csInf_eq

/-- When `m² < q < ρ + m²`, the inner infimum over `r ≥ 0` is uniquely attained at
`r_* = (q - m²) / (ρ (ρ + m² - q))`. -/
theorem glmReplicaPot_sInf_eq_of_lt (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t : ℝ) {q : ℝ} (hq1 : m ^ 2 < q) (hq2 : q < ρ + m ^ 2) :
    let Δ := ρ + m ^ 2 - q
    sInf ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0) =
      (1 / 2 : ℝ) * (1 - Δ / ρ + Real.log (Δ / ρ)) + β⁻¹ * glmPsiBig φ ρ m t q :=
  (glmReplicaPot_isLeast_of_lt φ β hρ m t hq1 hq2).csInf_eq

/-- At the right boundary `q = ρ + m²`, the `EReal` infimum over `r ≥ 0` is `⊥` (since
`f_RS(ρ + m², r) → -∞` as `r → +∞`). -/
theorem glmReplicaPot_ereal_sInf_at_endpoint (φ : ℝ → ℝ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m t : ℝ) :
    sInf ((fun r ↦ (glmReplicaPot φ β ρ m t (ρ + m ^ 2) r : EReal)) '' Set.Ici 0) = ⊥ := by
  rw [sInf_eq_bot]; intro y hy
  induction y using EReal.rec with
  | bot => exact absurd hy (not_lt_of_ge bot_le)
  | top =>
    exact ⟨(glmReplicaPot φ β ρ m t (ρ + m ^ 2) 0 : EReal), ⟨0, le_rfl, rfl⟩,
      EReal.coe_lt_top _⟩
  | coe M =>
    let K := β⁻¹ * glmPsiBig φ ρ m t (ρ + m ^ 2)
    let r := Real.exp (2 * (|M| + |K| + 1)) / ρ
    have hr : 0 ≤ r := by dsimp [r]; positivity
    refine ⟨(glmReplicaPot φ β ρ m t (ρ + m ^ 2) r : EReal), ⟨r, hr, rfl⟩,
      EReal.coe_lt_coe_iff.mpr ?_⟩
    rw [glmReplicaPot_eq_of_nonneg φ β hρ m t (ρ + m ^ 2) hr]
    have h1rρ : 1 + r * ρ = 1 + Real.exp (2 * (|M| + |K| + 1)) := by
      dsimp [r]; field_simp [hρ.ne']
    have hlog : 2 * (|M| + |K| + 1) ≤ Real.log (1 + r * ρ) := by
      rw [h1rρ]
      exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by linarith))
    have hm0 : m ^ 2 + ρ - (ρ + m ^ 2) = 0 := by ring
    rw [hm0, mul_zero, zero_div, zero_sub]
    dsimp only [K] at hlog ⊢
    linarith [neg_abs_le M, le_abs_self (β⁻¹ * glmPsiBig φ ρ m t (ρ + m ^ 2))]

/-- Exact reduction of `glmFreeEnergy` to a `Real.sSup` of `Real.sInf` over the half-open
interval `q ∈ [0, ρ + m²)` for `β > 0`, `ρ > 0`, `t > 0`. -/
theorem glmFreeEnergy_eq_sSup_Ico {φ : ℝ → ℝ} {β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 < t) :
    glmFreeEnergy φ β ρ m t =
      sSup ((fun q ↦ sInf ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0)) ''
        Set.Ico 0 (ρ + m ^ 2)) := by
  let g : ℝ → EReal := fun q ↦
    sInf ((fun r ↦ (glmReplicaPot φ β ρ m t q r : EReal)) '' Set.Ici 0)
  let h : ℝ → ℝ := fun q ↦
    sInf ((fun r ↦ glmReplicaPot φ β ρ m t q r) '' Set.Ici 0)
  have h_attained : ∀ q : ℝ, q < ρ + m ^ 2 →
      ∃ r₀ : ℝ, 0 ≤ r₀ ∧ glmReplicaPot φ β ρ m t q r₀ = h q ∧
        ∀ r : ℝ, 0 ≤ r → h q ≤ glmReplicaPot φ β ρ m t q r := fun q hq ↦ by
    by_cases hqm : q ≤ m ^ 2
    · obtain ⟨r₀, hr₀, hr₀_eq⟩ := (glmReplicaPot_isLeast_of_le φ β hρ m t hqm).1
      have hl := glmReplicaPot_isLeast_of_le φ β hρ m t hqm
      exact ⟨r₀, hr₀, hr₀_eq.trans hl.csInf_eq.symm,
        fun r hr ↦ hl.csInf_eq.le.trans (hl.2 ⟨r, hr, rfl⟩)⟩
    · push Not at hqm
      obtain ⟨r₀, hr₀, hr₀_eq⟩ := (glmReplicaPot_isLeast_of_lt φ β hρ m t hqm hq).1
      have hl := glmReplicaPot_isLeast_of_lt φ β hρ m t hqm hq
      exact ⟨r₀, hr₀, hr₀_eq.trans hl.csInf_eq.symm,
        fun r hr ↦ hl.csInf_eq.le.trans (hl.2 ⟨r, hr, rfl⟩)⟩
  have hg_eq : ∀ q : ℝ, q < ρ + m ^ 2 → g q = (h q : EReal) := fun q hq ↦ by
    obtain ⟨r₀, hr₀, hr₀_eq, hmin⟩ := h_attained q hq
    refine le_antisymm ((sInf_le (s := (fun r ↦ (glmReplicaPot φ β ρ m t q r : EReal)) ''
        Set.Ici 0) ⟨r₀, hr₀, rfl⟩).trans_eq (congrArg Real.toEReal hr₀_eq))
      (le_sInf ?_)
    rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmin r hr)
  have hbdd : BddAbove (h '' Set.Ico 0 (ρ + m ^ 2)) := by
    refine ⟨β⁻¹ * max 0 (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t)), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, _, _, hmin⟩ := h_attained q hq.2
    have h0 := hmin 0 le_rfl
    rw [glmReplicaPot_eq_of_nonneg φ β hρ m t q le_rfl] at h0
    simp only [zero_mul, zero_div, add_zero, Real.log_one, mul_zero, sub_zero, zero_add] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (glmPsiBig_le φ ρ m ht q) (inv_nonneg.mpr hβ.le))
  have hne : (h '' Set.Ico 0 (ρ + m ^ 2)).Nonempty := ⟨h 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  let S : ℝ := sSup (h '' Set.Ico 0 (ρ + m ^ 2))
  have hsup_ereal : sSup (g '' Set.Icc 0 (ρ + m ^ 2)) = (S : EReal) := by
    refine le_antisymm (sSup_le ?_) (le_sSup_iff.mpr fun b hb ↦ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
      · exact (glmReplicaPot_ereal_sInf_at_endpoint φ β hρ m t).le.trans bot_le
      · rw [hg_eq q hq_lt]
        exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨q, ⟨hq.1, hq_lt⟩, rfl⟩)
    · have hb0 := hb ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
      rw [hg_eq 0 (by positivity)] at hb0
      induction b using EReal.rec with
      | bot => exact absurd hb0 (not_le_of_gt (EReal.bot_lt_coe _))
      | top => exact le_top
      | coe B =>
        refine EReal.coe_le_coe_iff.mpr (csSup_le hne fun _ ⟨q, hq, hqq⟩ ↦ hqq ▸ ?_)
        have hqb := hb ⟨q, ⟨hq.1, hq.2.le⟩, rfl⟩
        rw [hg_eq q hq.2] at hqb; exact EReal.coe_le_coe_iff.mp hqb
  rw [glmFreeEnergy_def]; change (sSup (g '' Set.Icc 0 (ρ + m ^ 2))).toReal = S
  rw [hsup_ereal, EReal.toReal_coe]

/-- Nonlinear collapse time equation `\alpha + \frac{1}{2} \log(2\pi h_{t_C}) +
\beta f^*(t_C) = -\frac{1}{2}` (`\label{eq:TC}`, `main.tex:298`). -/
@[expose] def nonlinearCollapseTimeEq (φ : ℝ → ℝ) (α β ρ m t : ℝ) : Prop :=
  α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
    β * glmFreeEnergy φ β ρ m t = -(1 / 2 : ℝ)

/-- Simplification lemma for `nonlinearCollapseTimeEq`. -/
@[simp]
theorem nonlinearCollapseTimeEq_iff (φ : ℝ → ℝ) (α β ρ m t : ℝ) :
    nonlinearCollapseTimeEq φ α β ρ m t ↔
      α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        β * glmFreeEnergy φ β ρ m t = -(1 / 2 : ℝ) := Iff.rfl

end GLMReplicaPotential

end Papers.arxiv_2502_04339
