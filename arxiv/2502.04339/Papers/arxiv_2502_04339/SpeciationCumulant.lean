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

public import Papers.arxiv_2502_04339.SpeciationKernels

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Small-`a_t` Cumulant Expansion for Manifold Diffusion Models

This module formalizes the second-order Taylor expansion of the cumulant generating potential
`g_±(x)` around `a = 0` in Section 3 (`\label{sec:Stime}`, `main.tex:141–149`) of George, Veiga,
and Macris (`arXiv:2502.04339v1`), repaired with the exact `h^{-2}` scaling and off-diagonal
`x_j x_l` covariance factors:

- `cumulantTiltParam` and `cumulantPotentialParam` parameterizing the tilt
  `(a / h) ⟨Φ(ξ), x⟩ - (a² / (2 h)) ‖Φ(ξ)‖²` and its log-moment-generating function.
- `integral_latentComponentDensity_mul`: Gaussian change of variables `ξ = μ + √ρ z` from Lebesgue
  density `latentComponentDensity ρ μ` to `N(0, I_p)`.
- `hasDerivAt_cumulantPotentialParam_zero`, `hasDerivAt_deriv_cumulantPotentialParam_zero`, and
  `iteratedDeriv_two_cumulantPotentialParam_zero`: exact first and second derivatives at `a = 0`
  under `0 < ρ`, `0 < h`, and bounded measurable `φ`.

## Source correspondence

- `main.tex` (Section 3, lines 141–149).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix

namespace Papers.arxiv_2502_04339

/-! ### Second-Order Small-`a_t` Cumulant Expansion -/

section CumulantExpansion

/-- Parameterized linear-plus-quadratic exponential tilt
`(a / h) ⟨Φ(ξ), x⟩ - (a² / (2 h)) ‖Φ(ξ)‖²` (`main.tex:138`). -/
@[expose] def cumulantTiltParam {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (h a : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) : ℝ :=
  (a / h) * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) -
    (a ^ 2 / (2 * h)) * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2)

/-- Pointwise unfolding lemma for `cumulantTiltParam`. -/
theorem cumulantTiltParam_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (h a : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    cumulantTiltParam F φ h a x ξ =
      (a / h) * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) -
        (a ^ 2 / (2 * h)) * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2) := rfl

/-- Parameterized cumulant potential `log ∫ q_μ(ξ) exp(cumulantTiltParam F φ h a x ξ) dξ`. -/
@[expose] def cumulantPotentialParam {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.log
    (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Real.exp (cumulantTiltParam F φ h a x ξ))

/-- Pointwise unfolding lemma for `cumulantPotentialParam`. -/
theorem cumulantPotentialParam_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) :
    cumulantPotentialParam F φ ρ μ h a x =
      Real.log
        (∫ ξ : Fin p → ℝ,
          latentComponentDensity ρ μ ξ * Real.exp (cumulantTiltParam F φ h a x ξ)) := rfl

@[simp]
theorem cumulantTiltParam_ou {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    cumulantTiltParam F φ (ouNoiseVar t) (ouSignalScale t) x ξ = cumulantTilt F φ t x ξ := by
  rw [cumulantTiltParam_apply, cumulantTilt_def]

@[simp]
theorem cumulantPotentialParam_ou {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    cumulantPotentialParam F φ ρ μ (ouNoiseVar t) (ouSignalScale t) x =
      cumulantPotential F φ ρ μ t x := by
  simp_rw [cumulantPotentialParam_apply, cumulantPotential_def, cumulantTiltParam_ou]

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {K : ℝ}
    (hb : ∀ ω, |f ω| ≤ K) : Integrable f μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb ω)

private lemma integrable_prod_gaussianPDFReal {k : ℕ} (ν : Fin k → ℝ) (v : ℝ≥0) :
    Integrable (fun w : Fin k → ℝ ↦ ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (ν i) v (w i))
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
  induction k with
  | zero => rw [Measure.pi_of_empty _ default]; exact integrable_dirac (by simp)
  | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
      convert (ProbabilityTheory.integrable_gaussianPDFReal (ν 0) v).mul_prod
        (ih fun i ↦ ν i.succ) using 1
      ext q; simp [Fin.prod_univ_succ]

private lemma integrable_latentComponentDensity {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) :
    Integrable (latentComponentDensity ρ μ) volume := by
  rw [show latentComponentDensity ρ μ = fun ξ : Fin p → ℝ ↦
      ∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i) ⟨ρ, hρ.le⟩ (ξ i) from funext fun ξ ↦ by
    rw [latentComponentDensity_def, gaussianVecDensity_eq_prod_gaussianPDFReal μ hρ ξ],
    MeasureTheory.volume_pi]
  exact integrable_prod_gaussianPDFReal μ _

private lemma measurable_latentComponentDensity {p : ℕ} (ρ : ℝ) (μ : Fin p → ℝ) :
    Measurable (latentComponentDensity ρ μ) := by
  change Measurable fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ
  simp only [latentComponentDensity_def, gaussianVecDensity_def]; fun_prop

private lemma latentComponentDensity_nonneg {p : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (μ : Fin p → ℝ)
    (ξ : Fin p → ℝ) : 0 ≤ latentComponentDensity ρ μ ξ := by
  rw [latentComponentDensity_def, gaussianVecDensity_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

private lemma integral_prod_gaussianPDFReal_mul {p : ℕ} (μ : Fin p → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {g : (Fin p → ℝ) → ℝ} (hg : Measurable g) {K : ℝ} (hgb : ∀ ξ, |g ξ| ≤ K) :
    (∫ ξ : Fin p → ℝ, (∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i) v (ξ i)) * g ξ) =
      ∫ ξ : Fin p → ℝ, g ξ
        ∂(Measure.pi fun i : Fin p ↦ ProbabilityTheory.gaussianReal (μ i) v) := by
  induction p with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, MeasureTheory.volume_pi,
        Measure.pi_of_empty _ default,
        integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
  | succ p ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0
      have he (a : ℝ) (w : Fin p → ℝ) : e.symm (a, w) = Fin.cons a w :=
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons a w
      have hvol_int : Integrable (fun q : ℝ × (Fin p → ℝ) ↦
          (∏ i : Fin (p + 1), ProbabilityTheory.gaussianPDFReal (μ i) v (e.symm q i)) *
            g (e.symm q)) ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin p ↦ volume)) := by
        have hmeas : Measurable (fun q : ℝ × (Fin p → ℝ) ↦
            (∏ i : Fin (p + 1), ProbabilityTheory.gaussianPDFReal (μ i) v (e.symm q i)) *
              g (e.symm q)) :=
          ((Finset.measurable_prod _ fun i _ ↦
            (ProbabilityTheory.measurable_gaussianPDFReal (μ i) v).comp
              ((measurable_pi_apply i).comp e.symm.measurable)).mul (hg.comp e.symm.measurable))
        refine (((ProbabilityTheory.integrable_gaussianPDFReal (μ 0) v).mul_prod
            (integrable_prod_gaussianPDFReal (fun i ↦ μ i.succ) v)).const_mul K).mono'
          hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, he, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hnn : 0 ≤ ProbabilityTheory.gaussianPDFReal (μ 0) v q.1 *
            ∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i.succ) v (q.2 i) :=
          mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
            (Finset.prod_nonneg fun i _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
        rw [abs_of_nonneg hnn, mul_comm K]; exact mul_le_mul_of_nonneg_left (hgb _) hnn
      rw [MeasureTheory.volume_pi,
        TauCeti.integral_pi_succ (fun _ : Fin (p + 1) ↦ (volume : Measure ℝ)) _,
        integral_prod_symm _ hvol_int]
      have hinner (w : Fin p → ℝ) :
          (∫ a : ℝ, (∏ i : Fin (p + 1), ProbabilityTheory.gaussianPDFReal (μ i) v
              (e.symm (a, w) i)) * g (e.symm (a, w))) =
            (∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i.succ) v (w i)) *
              ∫ a : ℝ, g (e.symm (a, w)) ∂(ProbabilityTheory.gaussianReal (μ 0) v) := by
        rw [show (fun a : ℝ ↦ (∏ i : Fin (p + 1), ProbabilityTheory.gaussianPDFReal (μ i) v
              (e.symm (a, w) i)) * g (e.symm (a, w))) = fun a : ℝ ↦
            (∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i.succ) v (w i)) *
              (ProbabilityTheory.gaussianPDFReal (μ 0) v a • g (e.symm (a, w))) from
            funext fun a ↦ by
              rw [he, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
              ring,
          integral_const_mul, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
      simp_rw [hinner]
      have hmeas_outer : Measurable fun w : Fin p → ℝ ↦
          ∫ a : ℝ, g (e.symm (a, w)) ∂(ProbabilityTheory.gaussianReal (μ 0) v) :=
        ((hg.comp e.symm.measurable).stronglyMeasurable.integral_prod_left').measurable
      have hbdd_outer (w : Fin p → ℝ) :
          |∫ a : ℝ, g (e.symm (a, w)) ∂(ProbabilityTheory.gaussianReal (μ 0) v)| ≤ K := by
        have hinta := integrable_of_abs_le (ProbabilityTheory.gaussianReal (μ 0) v)
          (hg.comp (e.symm.measurable.comp (measurable_id.prodMk (measurable_const (a := w)))))
          fun _ ↦ hgb _
        exact abs_integral_le_integral_abs.trans
          ((integral_mono hinta.abs (integrable_const K) fun _ ↦ hgb _).trans (by simp))
      rw [← MeasureTheory.volume_pi, ih (fun i ↦ μ i.succ) hmeas_outer hbdd_outer,
        TauCeti.integral_pi_succ (fun i : Fin (p + 1) ↦ ProbabilityTheory.gaussianReal (μ i) v) g,
        integral_prod_symm (fun q : ℝ × (Fin p → ℝ) ↦ g (e.symm q))
          (integrable_of_abs_le _ (hg.comp e.symm.measurable) fun _ ↦ hgb _)]
      rfl

/-- Change of variables from Lebesgue density `latentComponentDensity ρ μ` on `ℝ^p` to standard
Gaussian product measure `N(0, I_p)` via `ξ = μ + √ρ z`. -/
theorem integral_latentComponentDensity_mul {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {g : (Fin p → ℝ) → ℝ} (hg : Measurable g) {K : ℝ} (hgb : ∀ ξ, |g ξ| ≤ K) :
    (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * g ξ) =
      ∫ z : Fin p → ℝ, g (fun i ↦ μ i + Real.sqrt ρ * z i)
        ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) := by
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hv : v ≠ 0 := fun h ↦ hρ.ne' (congrArg NNReal.toReal h)
  rw [show (fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ * g ξ) = fun ξ : Fin p → ℝ ↦
      (∏ i : Fin p, ProbabilityTheory.gaussianPDFReal (μ i) v (ξ i)) * g ξ from funext fun ξ ↦ by
    rw [latentComponentDensity_def, gaussianVecDensity_eq_prod_gaussianPDFReal μ hρ ξ],
    integral_prod_gaussianPDFReal_mul μ hv hg hgb]
  have hmap : (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1).map
      (fun (z : Fin p → ℝ) i ↦ μ i + Real.sqrt ρ * z i) =
      Measure.pi fun i : Fin p ↦ ProbabilityTheory.gaussianReal (μ i) v := by
    rw [Measure.pi_map_pi (f := fun i u ↦ μ i + Real.sqrt ρ * u) fun _ ↦ by fun_prop]
    congr 1; ext i; rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 2; ext; exact Real.sq_sqrt hρ.le
  have hmeas_shift : Measurable (fun (z : Fin p → ℝ) (i : Fin p) ↦ μ i + Real.sqrt ρ * z i) :=
    Measurable.of_eval fun _ ↦ by fun_prop
  rw [← hmap, integral_map hmeas_shift.aemeasurable (by rw [hmap]; exact hg.aestronglyMeasurable)]

private lemma manifoldEmbed_shift_eq {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ z : Fin p → ℝ) (j : Fin d) :
    manifoldEmbed F φ (fun i ↦ μ i + Real.sqrt ρ * z i) j =
      φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) := by
  rw [manifoldEmbed_apply, rowProj_apply, lambdaCenter_apply, rowProj_apply]
  congr 1; simp only [Matrix.mulVec, dotProduct, mul_add, sum_add_distrib]
  have hscale : (∑ i : Fin p, F j i * (Real.sqrt ρ * z i)) / Real.sqrt p =
      Real.sqrt ρ * ((∑ i : Fin p, F j i * z i) / Real.sqrt p) := by
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [add_div, hscale, add_comm]

private lemma integrable_manifoldEmbed_shift {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C)
    (ρ : ℝ) (μ : Fin p → ℝ) (j : Fin d) :
    Integrable (fun z : Fin p → ℝ ↦ φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j))
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) :=
  integrable_of_abs_le _ (hφm.comp (by fun_prop)) fun _ ↦ (hφb _).trans (le_max_left C 0)

private lemma integrable_manifoldEmbed_shift_mul {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C)
    (ρ : ℝ) (μ : Fin p → ℝ) (j l : Fin d) :
    Integrable (fun z : Fin p → ℝ ↦
      φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) *
        φ (Real.sqrt ρ * rowProj F l z + lambdaCenter F μ l))
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) :=
  integrable_of_abs_le _ ((hφm.comp (by fun_prop)).mul (hφm.comp (by fun_prop)))
    (K := max C 0 ^ 2) fun _ ↦ by
    rw [abs_mul, sq (max C 0)]
    exact mul_le_mul ((hφb _).trans (le_max_left C 0)) ((hφb _).trans (le_max_left C 0))
      (abs_nonneg _) (le_max_right C 0)

private lemma tiltZ_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) (h : ℝ) (x : Fin d → ℝ) :
    (∫ ξ : Fin p → ℝ,
        latentComponentDensity ρ μ ξ * Real.exp (cumulantTiltParam F φ h 0 x ξ)) = 1 := by
  rw [show (fun ξ : Fin p → ℝ ↦
        latentComponentDensity ρ μ ξ * Real.exp (cumulantTiltParam F φ h 0 x ξ)) =
      fun ξ ↦ latentComponentDensity ρ μ ξ * (1 : ℝ) from
    funext fun ξ ↦ by simp [cumulantTiltParam_apply],
    integral_latentComponentDensity_mul hρ μ measurable_const (K := 1) fun _ ↦ by norm_num]
  simp

/-- Under `0 < ρ`, `cumulantPotentialParam` vanishes at `a = 0`. -/
theorem cumulantPotentialParam_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) (h : ℝ) (x : Fin d → ℝ) :
    cumulantPotentialParam F φ ρ μ h 0 x = 0 := by
  rw [cumulantPotentialParam_apply, tiltZ_zero F φ hρ μ h x, Real.log_one]

private def tiltA {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (h : ℝ)
    (x : Fin d → ℝ) (ξ : Fin p → ℝ) : ℝ :=
  (1 / h) * ∑ j : Fin d, manifoldEmbed F φ ξ j * x j

private def tiltB {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (h : ℝ)
    (ξ : Fin p → ℝ) : ℝ :=
  (1 / h) * ∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2

private lemma measurable_tiltA {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (h : ℝ) (x : Fin d → ℝ) : Measurable (tiltA F φ h x) :=
  Measurable.const_mul
    (Finset.measurable_sum _ fun _ _ ↦ (hφm.comp (by fun_prop)).mul measurable_const) _

private lemma measurable_tiltB {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (h : ℝ) : Measurable (tiltB F φ h) :=
  Measurable.const_mul (Finset.measurable_sum _ fun _ _ ↦ (hφm.comp (by fun_prop)).pow_const 2) _

private lemma abs_tiltA_le {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} {C : ℝ}
    (hφb : ∀ u, |φ u| ≤ C) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    |tiltA F φ h x ξ| ≤ h⁻¹ * ∑ j : Fin d, max C 0 * |x j| := by
  rw [tiltA, one_div, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
    (inv_pos.mpr hh).le
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hφb _).trans (le_max_left C 0)) (abs_nonneg _)

private lemma abs_tiltB_le {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} {C : ℝ}
    (hφb : ∀ u, |φ u| ≤ C) {h : ℝ} (hh : 0 < h) (ξ : Fin p → ℝ) :
    |tiltB F φ h ξ| ≤ h⁻¹ * (d : ℝ) * max C 0 ^ 2 := by
  rw [tiltB, one_div, abs_mul, abs_of_pos (inv_pos.mpr hh), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (inv_pos.mpr hh).le
  calc ∑ j : Fin d, |manifoldEmbed F φ ξ j ^ 2|
      = ∑ j : Fin d, |manifoldEmbed F φ ξ j| ^ 2 := by simp_rw [abs_pow]
    _ ≤ ∑ _j : Fin d, max C 0 ^ 2 :=
        sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) ((hφb _).trans (le_max_left C 0)) 2
    _ = (d : ℝ) * max C 0 ^ 2 := by simp

private lemma cumulantTiltParam_eq_tiltAB {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (h a : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    cumulantTiltParam F φ h a x ξ = a * tiltA F φ h x ξ - (a ^ 2 / 2) * tiltB F φ h ξ := by
  simp only [cumulantTiltParam_apply, tiltA, tiltB]; ring

private lemma hasDerivAt_cumulantTiltParam {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (h a : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    HasDerivAt (fun t ↦ cumulantTiltParam F φ h t x ξ)
      (tiltA F φ h x ξ - a * tiltB F φ h ξ) a := by
  rw [show (fun t ↦ cumulantTiltParam F φ h t x ξ) =
    fun t ↦ t * tiltA F φ h x ξ - (t ^ 2 / 2) * tiltB F φ h ξ from
    funext (cumulantTiltParam_eq_tiltAB F φ h · x ξ)]
  convert ((hasDerivAt_id a).mul_const (tiltA F φ h x ξ)).fun_sub
    (((hasDerivAt_pow 2 a).div_const 2).mul_const (tiltB F φ h ξ)) using 1
  · simp
  · ring

private lemma abs_le_add_one_of_mem_ball {a a₀ : ℝ} (ha : a ∈ Metric.ball a₀ 1) :
    |a| ≤ |a₀| + 1 := by
  have h1 : |a - a₀| < 1 := Metric.mem_ball.mp ha; linarith [abs_sub_abs_le_abs_sub a a₀]

private lemma hasDerivAt_integral_density_mul_ball {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {F F' : ℝ → (Fin p → ℝ) → ℝ} (a₀ M : ℝ)
    (hFm : ∀ a, Measurable (F a)) (hF'm : Measurable (F' a₀))
    (hFb0 : ∀ ξ, |F a₀ ξ| ≤ M)
    (hFb : ∀ ξ, ∀ a ∈ Metric.ball a₀ 1, |F' a ξ| ≤ M)
    (hdiff : ∀ ξ, ∀ a ∈ Metric.ball a₀ 1, HasDerivAt (fun t ↦ F t ξ) (F' a ξ) a) :
    HasDerivAt (fun a ↦ ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * F a ξ)
      (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * F' a₀ ξ) a₀ := by
  have hq := integrable_latentComponentDensity hρ μ
  have hqm := measurable_latentComponentDensity ρ μ
  have hqnn := latentComponentDensity_nonneg hρ.le μ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a₀ zero_lt_one)
    (Filter.Eventually.of_forall fun a ↦ (hqm.mul (hFm a)).aestronglyMeasurable)
    ((hq.const_mul M).mono' (hqm.mul (hFm a₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hqnn ξ), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hFb0 ξ) (hqnn ξ)))
    (hqm.mul hF'm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ a ha ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqnn ξ), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hFb ξ a ha) (hqnn ξ))
    (hq.const_mul M)
    (Filter.Eventually.of_forall fun ξ a ha ↦ (hdiff ξ a ha).const_mul _)).2

private lemma cumulantPotentialParam_deriv_aux {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    let Z : ℝ → ℝ := fun a ↦
      ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Real.exp (cumulantTiltParam F φ h a x ξ)
    let Z₁ : ℝ → ℝ := fun a ↦
      ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        ((tiltA F φ h x ξ - a * tiltB F φ h ξ) * Real.exp (cumulantTiltParam F φ h a x ξ))
    let Z₂ : ℝ → ℝ := fun a ↦
      ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        ((-tiltB F φ h ξ + (tiltA F φ h x ξ - a * tiltB F φ h ξ) ^ 2) *
          Real.exp (cumulantTiltParam F φ h a x ξ))
    (∀ a, 0 < Z a) ∧ (∀ a, HasDerivAt Z (Z₁ a) a) ∧ (∀ a, HasDerivAt Z₁ (Z₂ a) a) := by
  intro Z Z₁ Z₂
  set K_A : ℝ := h⁻¹ * ∑ j : Fin d, max C 0 * |x j|
  set K_B : ℝ := h⁻¹ * (d : ℝ) * max C 0 ^ 2
  have hKA : 0 ≤ K_A := by positivity
  have hKB : 0 ≤ K_B := by positivity
  have hAb := abs_tiltA_le F hφb hh x
  have hBb := abs_tiltB_le F hφb hh
  have hmA := measurable_tiltA F hφm h x
  have hmB := measurable_tiltB F hφm h
  have hmT : ∀ a : ℝ, Measurable fun ξ : Fin p → ℝ ↦ cumulantTiltParam F φ h a x ξ := fun a ↦ by
    rw [show (fun ξ ↦ cumulantTiltParam F φ h a x ξ) =
      fun ξ ↦ a * tiltA F φ h x ξ - (a ^ 2 / 2) * tiltB F φ h ξ from
      funext (cumulantTiltParam_eq_tiltAB F φ h a x)]
    exact (hmA.const_mul a).sub (hmB.const_mul (a ^ 2 / 2))
  have hTb : ∀ a ξ, |cumulantTiltParam F φ h a x ξ| ≤ |a| * K_A + (a ^ 2 / 2) * K_B :=
    fun a ξ ↦ by
      rw [cumulantTiltParam_eq_tiltAB]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hAb ξ) (abs_nonneg a)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hBb ξ) (by positivity)
  have hpos : ∀ a, 0 < Z a := fun a ↦ by
    set K : ℝ := |a| * K_A + (a ^ 2 / 2) * K_B
    have hbdd : ∀ ξ, |Real.exp (cumulantTiltParam F φ h a x ξ)| ≤ Real.exp K := fun ξ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hTb a ξ))
    rw [show Z a = ∫ z : Fin p → ℝ,
        Real.exp (cumulantTiltParam F φ h a x (fun i ↦ μ i + Real.sqrt ρ * z i))
        ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) from
      integral_latentComponentDensity_mul hρ μ (Real.measurable_exp.comp (hmT a)) hbdd]
    have hshift_m : Measurable fun z : Fin p → ℝ ↦ fun i : Fin p ↦ μ i + Real.sqrt ρ * z i :=
      Measurable.of_eval fun _ ↦ by fun_prop
    have hint := integrable_of_abs_le
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1)
      ((Real.measurable_exp.comp (hmT a)).comp hshift_m) fun _ ↦ hbdd _
    have hmono := integral_mono (integrable_const (Real.exp (-K))) hint
      fun z ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (hTb a _))
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (Real.exp_pos (-K)) hmono
  have hball_exp : ∀ a₀ a : ℝ, a ∈ Metric.ball a₀ 1 → ∀ ξ,
      Real.exp (cumulantTiltParam F φ h a x ξ) ≤
        Real.exp ((|a₀| + 1) * K_A + ((|a₀| + 1) ^ 2 / 2) * K_B) := fun a₀ a ha ξ ↦ by
    have haR : |a| ≤ |a₀| + 1 := abs_le_add_one_of_mem_ball ha
    have ha2 : a ^ 2 ≤ (|a₀| + 1) ^ 2 := by
      simpa [sq, abs_mul_self] using mul_self_le_mul_self (abs_nonneg a) haR
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((hTb a ξ).trans (add_le_add ?_ ?_)))
    · exact mul_le_mul_of_nonneg_right haR hKA
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha2 zero_le_two) hKB
  have hball_d : ∀ a₀ a : ℝ, a ∈ Metric.ball a₀ 1 → ∀ ξ,
      |tiltA F φ h x ξ - a * tiltB F φ h ξ| ≤ K_A + (|a₀| + 1) * K_B := fun a₀ a ha ξ ↦ by
    refine (abs_sub _ _).trans (add_le_add (hAb ξ) ?_); rw [abs_mul]
    exact mul_le_mul (abs_le_add_one_of_mem_ball ha) (hBb ξ) (abs_nonneg _) (by positivity)
  have hderiv1 : ∀ a₀, HasDerivAt Z (Z₁ a₀) a₀ := fun a₀ ↦ by
    set R : ℝ := |a₀| + 1
    set M_exp : ℝ := Real.exp (R * K_A + (R ^ 2 / 2) * K_B)
    set M_d : ℝ := K_A + R * K_B
    refine hasDerivAt_integral_density_mul_ball
      (F := fun a ξ ↦ Real.exp (cumulantTiltParam F φ h a x ξ))
      (F' := fun a ξ ↦ (tiltA F φ h x ξ - a * tiltB F φ h ξ) *
        Real.exp (cumulantTiltParam F φ h a x ξ))
      hρ μ a₀ (max M_exp (M_d * M_exp))
      (fun a ↦ Real.measurable_exp.comp (hmT a))
      ((hmA.sub (hmB.const_mul a₀)).mul (Real.measurable_exp.comp (hmT a₀)))
      (fun ξ ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact
        (hball_exp a₀ a₀ (Metric.mem_ball_self zero_lt_one) ξ).trans (le_max_left _ _))
      (fun ξ a ha ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact
        (mul_le_mul (hball_d a₀ a ha ξ) (hball_exp a₀ a ha ξ) (Real.exp_pos _).le
          (by positivity)).trans (le_max_right _ _))
      (fun ξ a _ ↦ by convert (hasDerivAt_cumulantTiltParam F φ h a x ξ).exp using 1; ring)
  have hderiv2 : ∀ a₀, HasDerivAt Z₁ (Z₂ a₀) a₀ := fun a₀ ↦ by
    set R : ℝ := |a₀| + 1
    set M_exp : ℝ := Real.exp (R * K_A + (R ^ 2 / 2) * K_B)
    set M_d : ℝ := K_A + R * K_B
    set M_2 : ℝ := K_B + M_d ^ 2
    refine hasDerivAt_integral_density_mul_ball
      (F := fun a ξ ↦ (tiltA F φ h x ξ - a * tiltB F φ h ξ) *
        Real.exp (cumulantTiltParam F φ h a x ξ))
      (F' := fun a ξ ↦ (-tiltB F φ h ξ + (tiltA F φ h x ξ - a * tiltB F φ h ξ) ^ 2) *
        Real.exp (cumulantTiltParam F φ h a x ξ))
      hρ μ a₀ (max (M_d * M_exp) (M_2 * M_exp))
      (fun a ↦ (hmA.sub (hmB.const_mul a)).mul (Real.measurable_exp.comp (hmT a)))
      ((hmB.neg.add ((hmA.sub (hmB.const_mul a₀)).pow_const 2)).mul
        (Real.measurable_exp.comp (hmT a₀)))
      (fun ξ ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact
        (mul_le_mul (hball_d a₀ a₀ (Metric.mem_ball_self zero_lt_one) ξ)
          (hball_exp a₀ a₀ (Metric.mem_ball_self zero_lt_one) ξ)
          (Real.exp_pos _).le (by positivity)).trans (le_max_left _ _))
      (fun ξ a ha ↦ by
        have hd2 : |-tiltB F φ h ξ + (tiltA F φ h x ξ - a * tiltB F φ h ξ) ^ 2| ≤ M_2 := by
          refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_pow]
          exact add_le_add (hBb ξ) (pow_le_pow_left₀ (abs_nonneg _) (hball_d a₀ a ha ξ) 2)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hd2 (hball_exp a₀ a ha ξ) (Real.exp_pos _).le
          (by positivity)).trans (le_max_right _ _))
      (fun ξ a _ ↦ by
        have hlin' : HasDerivAt (fun t ↦ tiltA F φ h x ξ - t * tiltB F φ h ξ)
            (-tiltB F φ h ξ) a := by
          convert ((hasDerivAt_id a).mul_const (tiltB F φ h ξ)).const_sub (tiltA F φ h x ξ)
            using 1
          · ext t; simp
          · ring
        convert hlin'.fun_mul (hasDerivAt_cumulantTiltParam F φ h a x ξ).exp using 1; simp; ring)
  exact ⟨hpos, hderiv1, hderiv2⟩

private lemma tiltZ1_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        ((tiltA F φ h x ξ - 0 * tiltB F φ h ξ) * Real.exp (cumulantTiltParam F φ h 0 x ξ))) =
      (1 / h) * ∑ j : Fin d, x j * zetaFirst F φ ρ μ j := by
  rw [show (fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ *
      ((tiltA F φ h x ξ - 0 * tiltB F φ h ξ) * Real.exp (cumulantTiltParam F φ h 0 x ξ))) =
      fun ξ ↦ latentComponentDensity ρ μ ξ * tiltA F φ h x ξ from funext fun ξ ↦ by
    simp [cumulantTiltParam_apply],
    integral_latentComponentDensity_mul hρ μ (measurable_tiltA F hφm h x)
      (abs_tiltA_le F hφb hh x),
    show (fun z : Fin p → ℝ ↦ tiltA F φ h x (fun i ↦ μ i + Real.sqrt ρ * z i)) =
      fun z ↦ (1 / h) * ∑ j : Fin d, x j * φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) from
    funext fun z ↦ by
      simp only [tiltA]; congr 1
      exact sum_congr rfl fun j _ ↦ by rw [manifoldEmbed_shift_eq, mul_comm],
    integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (integrable_manifoldEmbed_shift F hφm hφb ρ μ j).const_mul (x j)]
  congr 1; exact sum_congr rfl fun j _ ↦ by rw [integral_const_mul, zetaFirst_apply]

/-- **First-order cumulant derivative at `a = 0`**: under `0 < ρ`, `0 < h`, and bounded
measurable `φ`, `∂_a cumulantPotentialParam|_{a=0} = h⁻¹ ∑_j x_j ζ_j` (`main.tex:142`). -/
theorem hasDerivAt_cumulantPotentialParam_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    HasDerivAt (fun a ↦ cumulantPotentialParam F φ ρ μ h a x)
      ((1 / h) * ∑ j : Fin d, x j * zetaFirst F φ ρ μ j) 0 := by
  obtain ⟨hpos, hderiv1, _⟩ := cumulantPotentialParam_deriv_aux F hφm hφb hρ μ hh x
  simp only [cumulantPotentialParam_apply]
  convert (hderiv1 0).log (hpos 0).ne' using 1; dsimp only
  rw [tiltZ_zero F φ hρ μ h x, tiltZ1_zero F hφm hφb hρ μ hh x, div_one]

/-- **Second-order cumulant derivative at `a = 0`** (`main.tex:142–143`, repaired with `h⁻²` and
`x_j x_l` in the off-diagonal covariance sum), expressed as `HasDerivAt` of the first derivative. -/
theorem hasDerivAt_deriv_cumulantPotentialParam_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    HasDerivAt (deriv (fun a ↦ cumulantPotentialParam F φ ρ μ h a x))
      ((h ^ 2)⁻¹ *
        (∑ j : Fin d, ((x j ^ 2 - h) * zetaSecond F φ ρ μ j j -
            x j ^ 2 * zetaFirst F φ ρ μ j ^ 2) +
          ∑ j : Fin d, ∑ l ∈ univ.erase j,
            x j * x l * (zetaSecond F φ ρ μ j l -
              zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l))) 0 := by
  obtain ⟨hpos, hderiv1, hderiv2⟩ := cumulantPotentialParam_deriv_aux F hφm hφb hρ μ hh x
  have hder_eq : deriv (fun a ↦ cumulantPotentialParam F φ ρ μ h a x) = fun a ↦
      (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        ((tiltA F φ h x ξ - a * tiltB F φ h ξ) * Real.exp (cumulantTiltParam F φ h a x ξ))) /
      (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        Real.exp (cumulantTiltParam F φ h a x ξ)) :=
    funext fun a ↦ ((hderiv1 a).log (hpos a).ne').deriv
  set K_A : ℝ := h⁻¹ * ∑ j : Fin d, max C 0 * |x j|
  set K_B : ℝ := h⁻¹ * (d : ℝ) * max C 0 ^ 2
  have hZ20 : (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
        ((-tiltB F φ h ξ + (tiltA F φ h x ξ - 0 * tiltB F φ h ξ) ^ 2) *
          Real.exp (cumulantTiltParam F φ h 0 x ξ))) =
      (h ^ 2)⁻¹ * (∑ j : Fin d, ∑ l : Fin d, x j * x l * zetaSecond F φ ρ μ j l) -
        h⁻¹ * ∑ j : Fin d, zetaSecond F φ ρ μ j j := by
    have hcomb_meas : Measurable fun ξ : Fin p → ℝ ↦ -tiltB F φ h ξ + tiltA F φ h x ξ ^ 2 :=
      (measurable_tiltB F hφm h).neg.add ((measurable_tiltA F hφm h x).pow_const 2)
    have hcomb_bdd : ∀ ξ, |-tiltB F φ h ξ + tiltA F φ h x ξ ^ 2| ≤ K_B + K_A ^ 2 := fun ξ ↦ by
      refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_pow]
      exact add_le_add (abs_tiltB_le F hφb hh ξ)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_tiltA_le F hφb hh x ξ) 2)
    rw [show (fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ *
        ((-tiltB F φ h ξ + (tiltA F φ h x ξ - 0 * tiltB F φ h ξ) ^ 2) *
          Real.exp (cumulantTiltParam F φ h 0 x ξ))) =
        fun ξ ↦ latentComponentDensity ρ μ ξ * (-tiltB F φ h ξ + tiltA F φ h x ξ ^ 2) from
      funext fun ξ ↦ by simp [cumulantTiltParam_apply],
      integral_latentComponentDensity_mul hρ μ hcomb_meas hcomb_bdd]
    have hshift_m : Measurable fun z : Fin p → ℝ ↦ fun i : Fin p ↦ μ i + Real.sqrt ρ * z i :=
      Measurable.of_eval fun _ ↦ by fun_prop
    have hIntB := integrable_of_abs_le
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1)
      ((measurable_tiltB F hφm h).comp hshift_m) fun _ ↦ abs_tiltB_le F hφb hh _
    have hIntA2 := integrable_of_abs_le
      (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1)
      (((measurable_tiltA F hφm h x).pow_const 2).comp hshift_m) fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tiltA_le F hφb hh x _) 2
    rw [show (fun z : Fin p → ℝ ↦ -tiltB F φ h (fun i ↦ μ i + Real.sqrt ρ * z i) +
        tiltA F φ h x (fun i ↦ μ i + Real.sqrt ρ * z i) ^ 2) =
        fun z ↦ tiltA F φ h x (fun i ↦ μ i + Real.sqrt ρ * z i) ^ 2 -
          tiltB F φ h (fun i ↦ μ i + Real.sqrt ρ * z i) from funext fun z ↦ by ring,
      integral_sub
        (f := fun z : Fin p → ℝ ↦ tiltA F φ h x (fun i ↦ μ i + Real.sqrt ρ * z i) ^ 2)
        (g := fun z : Fin p → ℝ ↦ tiltB F φ h (fun i ↦ μ i + Real.sqrt ρ * z i)) hIntA2 hIntB,
      show (fun z : Fin p → ℝ ↦ tiltA F φ h x (fun i ↦ μ i + Real.sqrt ρ * z i) ^ 2) =
        fun z ↦ (h ^ 2)⁻¹ * ∑ j : Fin d, ∑ l : Fin d, (x j * x l) *
          (φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) *
            φ (Real.sqrt ρ * rowProj F l z + lambdaCenter F μ l)) from funext fun z ↦ by
        simp only [tiltA, one_div, mul_pow, inv_pow, sq (∑ j : Fin d, _), sum_mul_sum]
        congr 1; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by
          rw [manifoldEmbed_shift_eq, manifoldEmbed_shift_eq]; ring,
      show (fun z : Fin p → ℝ ↦ tiltB F φ h (fun i ↦ μ i + Real.sqrt ρ * z i)) =
        fun z ↦ h⁻¹ * ∑ j : Fin d,
          φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) *
            φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) from funext fun z ↦ by
        simp only [tiltB, one_div]; congr 1
        exact sum_congr rfl fun j _ ↦ by rw [manifoldEmbed_shift_eq, sq],
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        (integrable_manifoldEmbed_shift_mul F hφm hφb ρ μ j l).const_mul (x j * x l),
      integral_finsetSum _ fun j _ ↦ integrable_manifoldEmbed_shift_mul F hφm hφb ρ μ j j]
    congr 2; exact sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ fun l _ ↦
        (integrable_manifoldEmbed_shift_mul F hφm hφb ρ μ j l).const_mul (x j * x l)]
      exact sum_congr rfl fun l _ ↦ by rw [integral_const_mul, zetaSecond_apply]
  rw [hder_eq]; convert (hderiv2 0).div (hderiv1 0) (hpos 0).ne' using 1; dsimp only
  rw [tiltZ_zero F φ hρ μ h x, tiltZ1_zero F hφm hφb hρ μ hh x, hZ20]
  have hsq_first : ((1 / h) * ∑ j : Fin d, x j * zetaFirst F φ ρ μ j) ^ 2 =
      (h ^ 2)⁻¹ * ∑ j : Fin d, ∑ l : Fin d,
        x j * x l * (zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l) := by
    rw [mul_pow, one_div, inv_pow, sq (∑ j : Fin d, _), sum_mul_sum]
    congr 1; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring
  have hsplit : ∀ f : Fin d → Fin d → ℝ,
      (∑ j : Fin d, ∑ l : Fin d, f j l) =
        (∑ j : Fin d, f j j) + (∑ j : Fin d, ∑ l ∈ univ.erase j, f j l) := fun f ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ (add_sum_erase univ (f j) (mem_univ j)).symm
  simp only [one_pow, div_one, mul_one, ← sq]
  rw [hsq_first, hsplit (fun j l ↦ x j * x l * zetaSecond F φ ρ μ j l),
    hsplit (fun j l ↦ x j * x l * (zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l))]
  have h_off : (∑ j : Fin d, ∑ l ∈ univ.erase j, x j * x l * zetaSecond F φ ρ μ j l) -
      (∑ j : Fin d, ∑ l ∈ univ.erase j,
        x j * x l * (zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l)) =
      ∑ j : Fin d, ∑ l ∈ univ.erase j,
        x j * x l * (zetaSecond F φ ρ μ j l - zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ ↦ by ring
  have h_diag : (h ^ 2)⁻¹ * (∑ j : Fin d, x j * x j * zetaSecond F φ ρ μ j j) -
      h⁻¹ * (∑ j : Fin d, zetaSecond F φ ρ μ j j) -
      (h ^ 2)⁻¹ * (∑ j : Fin d, x j * x j * (zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ j)) =
      (h ^ 2)⁻¹ * ∑ j : Fin d,
        ((x j ^ 2 - h) * zetaSecond F φ ρ μ j j - x j ^ 2 * zetaFirst F φ ρ μ j ^ 2) := by
    rw [show h⁻¹ = (h ^ 2)⁻¹ * h by field_simp [hh.ne'], mul_assoc ((h ^ 2)⁻¹) h _]
    simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [mul_add, ← h_diag, ← h_off]; ring

/-- **Second-order cumulant derivative at `a = 0`** expressed as `iteratedDeriv 2`
(`main.tex:142–143`, repaired). -/
theorem iteratedDeriv_two_cumulantPotentialParam_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    iteratedDeriv 2 (fun a ↦ cumulantPotentialParam F φ ρ μ h a x) 0 =
      (h ^ 2)⁻¹ *
        (∑ j : Fin d, ((x j ^ 2 - h) * zetaSecond F φ ρ μ j j -
            x j ^ 2 * zetaFirst F φ ρ μ j ^ 2) +
          ∑ j : Fin d, ∑ l ∈ univ.erase j,
            x j * x l * (zetaSecond F φ ρ μ j l -
              zetaFirst F φ ρ μ j * zetaFirst F φ ρ μ l)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_cumulantPotentialParam_zero F hφm hφb hρ μ hh x).deriv

end CumulantExpansion

end Papers.arxiv_2502_04339
