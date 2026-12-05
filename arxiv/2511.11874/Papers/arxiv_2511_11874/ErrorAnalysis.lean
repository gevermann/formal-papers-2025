module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.Benchmarks

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Relative $L^2$ Error Norms and A Posteriori Error Decomposition

This module formalizes under standard Lean axioms the continuous and discrete relative $L^2$
error norms, error decomposition inequalities, and benchmark comparisons of `arXiv:2511.11874`
(`arXiv:2511.11874v1`):

1. **Continuous and discrete $L^2$ error norms**: `continuousRelL2Error`,
   `continuousVectorRelL2Error`, `discreteL2Norm`, `discreteRelL2Error`, `relPercentL2Error`,
   `absVelL2Error`, `combinedVelL2Norm`, and `combinedVelRelPercentError`, together with
   nonnegativity, exact-agreement vanishing, scale invariance, and $L^2$ triangle inequalities.
2. **Concentration error decomposition**: `irreducibleConcError`, `totalConcError`,
   `velocityInducedConcError`, and the a posteriori decomposition theorem
   `totalConcError_le_irreducible_add_velocityInduced`.
3. **Benchmark error witnesses**: exact zero relative $L^2$ velocity error on the Poiseuille and
   viscous-fingering channel benchmarks, explicit coarse-block piecewise-constant midpoint error
   bounds, and a triple-continuum velocity error witness with zero intermediate continuum velocity.

## Main declarations

* `Papers.arxiv_2511_11874.continuousRelL2Error`,
  `Papers.arxiv_2511_11874.continuousVectorRelL2Error`,
  `Papers.arxiv_2511_11874.discreteL2Norm`, `Papers.arxiv_2511_11874.discreteRelL2Error`,
  `Papers.arxiv_2511_11874.relPercentL2Error`, `Papers.arxiv_2511_11874.absVelL2Error`,
  `Papers.arxiv_2511_11874.combinedVelL2Norm`,
  `Papers.arxiv_2511_11874.combinedVelRelPercentError`,
  `Papers.arxiv_2511_11874.irreducibleConcError`, `Papers.arxiv_2511_11874.totalConcError`,
  `Papers.arxiv_2511_11874.velocityInducedConcError`,
  `Papers.arxiv_2511_11874.totalConcError_le_irreducible_add_velocityInduced`.

## Source correspondence

* `paper6.tex`, lines 758–780, 815–835, 870–885, 920–934, 1028–1042, and 1126–1140:
  discrete $L^2$ velocity and concentration error norms and error decomposition.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function MeasureTheory Set
open scoped Topology

/-! ### Relative $L^2$ error norms and upscaled-vs-fine comparison -/

section ErrorAnalysis

/-- Continuous $L^2(\Omega)$ relative error
$\frac{\|u_H - u_h\|_{L^2(\Omega)}}{\|u_h\|_{L^2(\Omega)}}$ for scalar fields
$u_H, u_h : E \to \mathbb{R}$ on $\Omega \subseteq E$. -/
noncomputable def continuousRelL2Error {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E := by volume_tac)
    (Ω : Set E) (u_H u_h : E → ℝ) : ℝ :=
  Real.sqrt (∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (u_h x) ^ 2 ∂μ)

/-- Definitional formula for `continuousRelL2Error`. -/
theorem continuousRelL2Error_def {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (Ω : Set E) (u_H u_h : E → ℝ) :
    continuousRelL2Error μ Ω u_H u_h =
      Real.sqrt (∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (u_h x) ^ 2 ∂μ) := rfl

/-- Unfolding characterization of `continuousRelL2Error`. -/
@[simp, grind =]
theorem continuousRelL2Error_apply {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (Ω : Set E) (u_H u_h : E → ℝ) :
    continuousRelL2Error μ Ω u_H u_h =
      Real.sqrt (∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (u_h x) ^ 2 ∂μ) := rfl

/-- Continuous vector $L^2(\Omega)$ relative error
$\frac{\left(\int_\Omega \|v_H - v_h\|^2\right)^{1/2}}{\left(\int_\Omega \|v_h\|^2\right)^{1/2}}$
for vector fields $v_H, v_h : E \to F$ on $\Omega \subseteq E$. -/
noncomputable def continuousVectorRelL2Error {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F]
    (μ : MeasureTheory.Measure E := by volume_tac)
    (Ω : Set E) (v_H v_h : E → F) : ℝ :=
  Real.sqrt (∫ x in Ω, ‖v_H x - v_h x‖ ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, ‖v_h x‖ ^ 2 ∂μ)

/-- Definitional formula for `continuousVectorRelL2Error`. -/
theorem continuousVectorRelL2Error_def {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] (μ : MeasureTheory.Measure E) (Ω : Set E) (v_H v_h : E → F) :
    continuousVectorRelL2Error μ Ω v_H v_h =
      Real.sqrt (∫ x in Ω, ‖v_H x - v_h x‖ ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, ‖v_h x‖ ^ 2 ∂μ) := rfl

/-- Unfolding characterization of `continuousVectorRelL2Error`. -/
@[simp, grind =]
theorem continuousVectorRelL2Error_apply {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] (μ : MeasureTheory.Measure E) (Ω : Set E) (v_H v_h : E → F) :
    continuousVectorRelL2Error μ Ω v_H v_h =
      Real.sqrt (∫ x in Ω, ‖v_H x - v_h x‖ ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, ‖v_h x‖ ^ 2 ∂μ) := rfl

/-- Discrete $\ell^2$ norm $\|u\|_2 = \sqrt{\sum_i u(i)^2}$ over a finite index type $\iota$. -/
noncomputable def discreteL2Norm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (u i) ^ 2)

/-- Definitional formula for `discreteL2Norm`. -/
theorem discreteL2Norm_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    discreteL2Norm u = Real.sqrt (∑ i : ι, (u i) ^ 2) := rfl

/-- Discrete $\ell^2$ relative error $\frac{\|u_H - u_h\|_2}{\|u_h\|_2}$ over $\iota$. -/
noncomputable def discreteRelL2Error {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) : ℝ :=
  discreteL2Norm (u_H - u_h) / discreteL2Norm u_h

/-- Definitional formula for `discreteRelL2Error`. -/
theorem discreteRelL2Error_def {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) :
    discreteRelL2Error u_H u_h =
      Real.sqrt (∑ i : ι, (u_H i - u_h i) ^ 2) / Real.sqrt (∑ i : ι, (u_h i) ^ 2) := rfl

/-- Unfolding characterization of `discreteRelL2Error`. -/
@[simp, grind =]
theorem discreteRelL2Error_apply {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) :
    discreteRelL2Error u_H u_h =
      Real.sqrt (∑ i : ι, (u_H i - u_h i) ^ 2) / Real.sqrt (∑ i : ι, (u_h i) ^ 2) := rfl

/-- Relative percentage $L^2$ error $100 \cdot \frac{\|u_H - u_h\|_2}{\|u_h\|_2}$. -/
noncomputable def relPercentL2Error {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) : ℝ :=
  100 * discreteRelL2Error u_H u_h

/-- Definitional formula for `relPercentL2Error`. -/
theorem relPercentL2Error_def {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) :
    relPercentL2Error u_H u_h = 100 * discreteRelL2Error u_H u_h := rfl

/-- Absolute $\ell^2$ velocity error $\|V_i^{\mathrm{mh}} - V_i^{\mathrm{ref}}\|_2$. -/
noncomputable def absVelL2Error {ι : Type*} [Fintype ι] (V_mh V_ref : ι → ℝ) : ℝ :=
  discreteL2Norm (V_mh - V_ref)

/-- Combined multi-continuum velocity $\ell^2$ norm
$\|V\|_2 = \sqrt{\sum_{i, E} V_i^E{}^2}$. -/
noncomputable def combinedVelL2Norm {ι κ : Type*} [Fintype ι] [Fintype κ] (V : ι → κ → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ k : κ, (V i k) ^ 2)

/-- Combined multi-continuum velocity relative percentage error
$100 \cdot \frac{\|V^{\mathrm{mh}} - V^{\mathrm{ref}}\|_2}{\|V^{\mathrm{ref}}\|_2}$. -/
noncomputable def combinedVelRelPercentError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V_mh V_ref : ι → κ → ℝ) : ℝ :=
  100 * (combinedVelL2Norm (fun i k ↦ V_mh i k - V_ref i k) / combinedVelL2Norm V_ref)

/-- Irreducible concentration relative percentage error
$100 \cdot \|C^{\mathrm{mh}}(V^{\mathrm{ref}}) - C^{\mathrm{ref}}\|_2 / \|C^{\mathrm{ref}}\|_2$. -/
noncomputable def irreducibleConcError {ι : Type*} [Fintype ι]
    (C_mh_ref C_ref : ι → ℝ) : ℝ :=
  relPercentL2Error C_mh_ref C_ref

/-- Total concentration relative percentage error
$100 \cdot \|C^{\mathrm{mh}}(V^{\mathrm{mh}}) - C^{\mathrm{ref}}\|_2 / \|C^{\mathrm{ref}}\|_2$. -/
noncomputable def totalConcError {ι : Type*} [Fintype ι]
    (C_mh_mh C_ref : ι → ℝ) : ℝ :=
  relPercentL2Error C_mh_mh C_ref

/-- Velocity-induced concentration relative percentage discrepancy
$100 \cdot \|C^{\mathrm{mh}}(V^{\mathrm{mh}}) - C^{\mathrm{mh}}(V^{\mathrm{ref}})\|_2 /
\|C^{\mathrm{mh}}(V^{\mathrm{ref}})\|_2$. -/
noncomputable def velocityInducedConcError {ι : Type*} [Fintype ι]
    (C_mh_mh C_mh_ref : ι → ℝ) : ℝ :=
  relPercentL2Error C_mh_mh C_mh_ref

/-- Nonnegativity of `continuousRelL2Error`. -/
theorem continuousRelL2Error_nonneg {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (Ω : Set E) (u_H u_h : E → ℝ) :
    0 ≤ continuousRelL2Error μ Ω u_H u_h :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Zero continuous relative $L^2$ error on exact agreement $u_H = u_h$ on $\Omega$. -/
theorem continuousRelL2Error_eq_zero_of_eqOn {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) {Ω : Set E} {u_H u_h : E → ℝ}
    (hΩ : MeasurableSet Ω) (heq : ∀ x ∈ Ω, u_H x = u_h x) :
    continuousRelL2Error μ Ω u_H u_h = 0 := by
  rw [continuousRelL2Error_def]
  have h0 : (∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun hΩ
      (fun x hx ↦ by rw [heq x hx, sub_self, sq, mul_zero])]
    exact MeasureTheory.integral_zero E ℝ
  rw [h0, Real.sqrt_zero, zero_div]

/-- Nonnegativity of `continuousVectorRelL2Error`. -/
theorem continuousVectorRelL2Error_nonneg {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] (μ : MeasureTheory.Measure E) (Ω : Set E) (v_H v_h : E → F) :
    0 ≤ continuousVectorRelL2Error μ Ω v_H v_h :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Zero continuous vector relative $L^2$ error on exact agreement $v_H = v_h$ on $\Omega$. -/
theorem continuousVectorRelL2Error_eq_zero_of_eqOn {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] (μ : MeasureTheory.Measure E)
    {Ω : Set E} {v_H v_h : E → F} (hΩ : MeasurableSet Ω) (heq : ∀ x ∈ Ω, v_H x = v_h x) :
    continuousVectorRelL2Error μ Ω v_H v_h = 0 := by
  rw [continuousVectorRelL2Error_def]
  have h0 : (∫ x in Ω, ‖v_H x - v_h x‖ ^ 2 ∂μ) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun hΩ
      (fun x hx ↦ by rw [heq x hx, sub_self, norm_zero, sq, mul_zero])]
    exact MeasureTheory.integral_zero E ℝ
  rw [h0, Real.sqrt_zero, zero_div]

/-- Nonnegativity of `discreteRelL2Error`. -/
theorem discreteRelL2Error_nonneg {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) :
    0 ≤ discreteRelL2Error u_H u_h :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact vanishing `discreteRelL2Error u u = 0`. -/
@[grind =]
theorem discreteRelL2Error_self {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    discreteRelL2Error u u = 0 := by
  rw [discreteRelL2Error_def]
  simp

/-- Scale invariance of `continuousRelL2Error` under non-zero constant scaling. -/
theorem continuousRelL2Error_smul {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (Ω : Set E) (u_H u_h : E → ℝ) {α : ℝ} (hα : α ≠ 0) :
    continuousRelL2Error μ Ω (fun x ↦ α * u_H x) (fun x ↦ α * u_h x) =
      continuousRelL2Error μ Ω u_H u_h := by
  rw [continuousRelL2Error_def, continuousRelL2Error_def]
  have h1 : (∫ x in Ω, (α * u_H x - α * u_h x) ^ 2 ∂μ) =
      α ^ 2 * ∫ x in Ω, (u_H x - u_h x) ^ 2 ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext x; ring
  have h2 : (∫ x in Ω, (α * u_h x) ^ 2 ∂μ) = α ^ 2 * ∫ x in Ω, (u_h x) ^ 2 ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext x; ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg α), Real.sqrt_mul (sq_nonneg α)]
  have hpos : Real.sqrt (α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hα)).ne'
  rw [mul_div_mul_left _ _ hpos]

/-- Scale invariance of `discreteRelL2Error` under non-zero constant scaling. -/
theorem discreteRelL2Error_smul {ι : Type*} [Fintype ι] (u_H u_h : ι → ℝ) {α : ℝ}
    (hα : α ≠ 0) :
    discreteRelL2Error (fun i ↦ α * u_H i) (fun i ↦ α * u_h i) = discreteRelL2Error u_H u_h := by
  rw [discreteRelL2Error_def, discreteRelL2Error_def]
  have h1 : (∑ i : ι, (α * u_H i - α * u_h i) ^ 2) = α ^ 2 * ∑ i : ι, (u_H i - u_h i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have h2 : (∑ i : ι, (α * u_h i) ^ 2) = α ^ 2 * ∑ i : ι, (u_h i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg α), Real.sqrt_mul (sq_nonneg α)]
  have hpos : Real.sqrt (α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hα)).ne'
  rw [mul_div_mul_left _ _ hpos]

/-- **Triangle inequality for the $L^2(\Omega)$ norm** $\sqrt{\int_\Omega |u_1 - u_3|^2} \le
\sqrt{\int_\Omega |u_1 - u_2|^2} + \sqrt{\int_\Omega |u_2 - u_3|^2}$. -/
theorem sqrt_integral_sub_sq_triangle {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) {Ω : Set E} {u₁ u₂ u₃ : E → ℝ}
    (h12 : MeasureTheory.MemLp (fun x ↦ u₁ x - u₂ x) 2 (μ.restrict Ω))
    (h23 : MeasureTheory.MemLp (fun x ↦ u₂ x - u₃ x) 2 (μ.restrict Ω)) :
    Real.sqrt (∫ x in Ω, (u₁ x - u₃ x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x in Ω, (u₁ x - u₂ x) ^ 2 ∂μ) +
        Real.sqrt (∫ x in Ω, (u₂ x - u₃ x) ^ 2 ∂μ) := by
  have h12_sq : IntegrableOn (fun x ↦ (u₁ x - u₂ x) ^ 2) Ω μ := by
    change Integrable (fun x ↦ (u₁ x - u₂ x) ^ 2) (μ.restrict Ω)
    simpa [Real.norm_eq_abs, sq_abs] using h12.integrable_norm_pow (by norm_num)
  have h23_sq : IntegrableOn (fun x ↦ (u₂ x - u₃ x) ^ 2) Ω μ := by
    change Integrable (fun x ↦ (u₂ x - u₃ x) ^ 2) (μ.restrict Ω)
    simpa [Real.norm_eq_abs, sq_abs] using h23.integrable_norm_pow (by norm_num)
  have hmul : IntegrableOn (fun x ↦ (u₁ x - u₂ x) * (u₂ x - u₃ x)) Ω μ := by
    change Integrable (fun x ↦ (u₁ x - u₂ x) * (u₂ x - u₃ x)) (μ.restrict Ω)
    exact h12.integrable_mul h23
  have hcs : ∫ x in Ω, (u₁ x - u₂ x) * (u₂ x - u₃ x) ∂μ ≤
      Real.sqrt (∫ x in Ω, (u₁ x - u₂ x) ^ 2 ∂μ) *
        Real.sqrt (∫ x in Ω, (u₂ x - u₃ x) ^ 2 ∂μ) := by
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h12' : MeasureTheory.MemLp (fun x ↦ |u₁ x - u₂ x|) (ENNReal.ofReal 2) (μ.restrict Ω) := by
      have ha : MeasureTheory.MemLp (fun x ↦ ‖u₁ x - u₂ x‖) 2 (μ.restrict Ω) := h12.norm
      simpa [Real.norm_eq_abs] using ha
    have h23' : MeasureTheory.MemLp (fun x ↦ |u₂ x - u₃ x|) (ENNReal.ofReal 2) (μ.restrict Ω) := by
      have ha : MeasureTheory.MemLp (fun x ↦ ‖u₂ x - u₃ x‖) 2 (μ.restrict Ω) := h23.norm
      simpa [Real.norm_eq_abs] using ha
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) h12' h23'
    have hle_abs : ∫ x in Ω, (u₁ x - u₂ x) * (u₂ x - u₃ x) ∂μ ≤
        ∫ x in Ω, |u₁ x - u₂ x| * |u₂ x - u₃ x| ∂μ := by
      refine MeasureTheory.integral_mono hmul ?_ fun x ↦ ?_
      · change Integrable (fun x ↦ |u₁ x - u₂ x| * |u₂ x - u₃ x|) (μ.restrict Ω)
        exact h12.abs.integrable_mul h23.abs
      · exact le_trans (le_abs_self _) (by rw [abs_mul])
    have hrpow : ∀ f : E → ℝ,
        (∫ x in Ω, |f x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x in Ω, (f x) ^ 2 ∂μ) := by
      intro f
      simp_rw [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
    rw [hrpow (fun x ↦ u₁ x - u₂ x), hrpow (fun x ↦ u₂ x - u₃ x)] at hholder
    exact hle_abs.trans hholder
  have hsq_le : ∫ x in Ω, (u₁ x - u₃ x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x in Ω, (u₁ x - u₂ x) ^ 2 ∂μ) +
        Real.sqrt (∫ x in Ω, (u₂ x - u₃ x) ^ 2 ∂μ)) ^ 2 := by
    have h12_2 : Integrable (fun x ↦ (u₁ x - u₂ x) ^ 2 + 2 * ((u₁ x - u₂ x) * (u₂ x - u₃ x)))
        (μ.restrict Ω) := h12_sq.add (hmul.const_mul 2)
    have h_exp : ∫ x in Ω, (u₁ x - u₃ x) ^ 2 ∂μ =
        ∫ x in Ω, ((u₁ x - u₂ x) ^ 2 + 2 * ((u₁ x - u₂ x) * (u₂ x - u₃ x))) +
          (u₂ x - u₃ x) ^ 2 ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have h_int_exp : ∫ x in Ω, (u₁ x - u₃ x) ^ 2 ∂μ =
        (∫ x in Ω, (u₁ x - u₂ x) ^ 2 ∂μ) +
          2 * (∫ x in Ω, (u₁ x - u₂ x) * (u₂ x - u₃ x) ∂μ) +
          (∫ x in Ω, (u₂ x - u₃ x) ^ 2 ∂μ) := by
      rw [h_exp,
        MeasureTheory.integral_add (f := fun x ↦ (u₁ x - u₂ x) ^ 2 +
            2 * ((u₁ x - u₂ x) * (u₂ x - u₃ x)))
          (g := fun x ↦ (u₂ x - u₃ x) ^ 2) h12_2 h23_sq,
        MeasureTheory.integral_add (f := fun x ↦ (u₁ x - u₂ x) ^ 2)
          (g := fun x ↦ 2 * ((u₁ x - u₂ x) * (u₂ x - u₃ x))) h12_sq (hmul.const_mul 2),
        MeasureTheory.integral_const_mul]
    rw [h_int_exp, add_sq, Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Triangle inequality for `continuousRelL2Error` on $L^2(\Omega)$** when $u_2$ and $u_3$ have
strictly positive $L^2(\Omega)$ norms. -/
theorem continuousRelL2Error_triangle {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) {Ω : Set E} {u₁ u₂ u₃ : E → ℝ}
    (h12 : MeasureTheory.MemLp (fun x ↦ u₁ x - u₂ x) 2 (μ.restrict Ω))
    (h23 : MeasureTheory.MemLp (fun x ↦ u₂ x - u₃ x) 2 (μ.restrict Ω))
    (hu₂ : 0 < ∫ x in Ω, (u₂ x) ^ 2 ∂μ)
    (hu₃ : 0 < ∫ x in Ω, (u₃ x) ^ 2 ∂μ) :
    continuousRelL2Error μ Ω u₁ u₃ ≤
      continuousRelL2Error μ Ω u₁ u₂ *
          (Real.sqrt (∫ x in Ω, (u₂ x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (u₃ x) ^ 2 ∂μ)) +
        continuousRelL2Error μ Ω u₂ u₃ := by
  have htri := sqrt_integral_sub_sq_triangle μ h12 h23
  rw [continuousRelL2Error_def, continuousRelL2Error_def, continuousRelL2Error_def]
  set D₂ := Real.sqrt (∫ x in Ω, (u₂ x) ^ 2 ∂μ)
  set D₃ := Real.sqrt (∫ x in Ω, (u₃ x) ^ 2 ∂μ)
  set N₁₂ := Real.sqrt (∫ x in Ω, (u₁ x - u₂ x) ^ 2 ∂μ)
  set N₂₃ := Real.sqrt (∫ x in Ω, (u₂ x - u₃ x) ^ 2 ∂μ)
  have hD₂_pos : 0 < D₂ := Real.sqrt_pos.mpr hu₂
  have hD₃_pos : 0 < D₃ := Real.sqrt_pos.mpr hu₃
  have hcancel : (N₁₂ / D₂) * (D₂ / D₃) + N₂₃ / D₃ = (N₁₂ + N₂₃) / D₃ := by
    field_simp
  rw [hcancel]
  exact div_le_div_of_nonneg_right htri hD₃_pos.le

/-- **Discrete a posteriori concentration error decomposition**: when both $\|C^{\mathrm{ref}}\|_2$
and $\|C^{\mathrm{mh}}(V^{\mathrm{ref}})\|_2$ are strictly positive,
$\mathrm{totalConcError}(C^{\mathrm{mh}}(V^{\mathrm{mh}}), C^{\mathrm{ref}}) \le
\mathrm{irreducibleConcError}(C^{\mathrm{mh}}(V^{\mathrm{ref}}), C^{\mathrm{ref}}) +
(1 + \mathrm{irreducibleConcError}(C^{\mathrm{mh}}(V^{\mathrm{ref}}), C^{\mathrm{ref}}) / 100)
\cdot \mathrm{velocityInducedConcError}(C^{\mathrm{mh}}(V^{\mathrm{mh}}),
C^{\mathrm{mh}}(V^{\mathrm{ref}}))$. -/
theorem totalConcError_le_irreducible_add_velocityInduced {ι : Type*} [Fintype ι]
    (C_mh_mh C_mh_ref C_ref : ι → ℝ)
    (hpos_mh : 0 < discreteL2Norm C_mh_ref) (hpos_ref : 0 < discreteL2Norm C_ref) :
    totalConcError C_mh_mh C_ref ≤
      irreducibleConcError C_mh_ref C_ref +
        velocityInducedConcError C_mh_mh C_mh_ref *
          (discreteL2Norm C_mh_ref / discreteL2Norm C_ref) ∧
    totalConcError C_mh_mh C_ref ≤
      irreducibleConcError C_mh_ref C_ref +
        (1 + irreducibleConcError C_mh_ref C_ref / 100) *
          velocityInducedConcError C_mh_mh C_mh_ref := by
  have hnorm : ∀ w : ι → ℝ, ‖WithLp.toLp 2 w‖ = discreteL2Norm w := fun w ↦ by
    rw [PiLp.norm_eq_of_L2, discreteL2Norm_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
  have htri : discreteL2Norm (C_mh_mh - C_ref) ≤
      discreteL2Norm (C_mh_ref - C_ref) + discreteL2Norm (C_mh_mh - C_mh_ref) := by
    have h := norm_add_le
      (WithLp.toLp 2 (C_mh_ref - C_ref)) (WithLp.toLp 2 (C_mh_mh - C_mh_ref))
    have hadd : WithLp.toLp 2 (C_mh_ref - C_ref) + WithLp.toLp 2 (C_mh_mh - C_mh_ref) =
        WithLp.toLp 2 (C_mh_mh - C_ref) := by ext i; simp
    rwa [hadd, hnorm, hnorm, hnorm] at h
  have htri_norm : discreteL2Norm C_mh_ref ≤
      discreteL2Norm C_ref + discreteL2Norm (C_mh_ref - C_ref) := by
    have h := norm_add_le (WithLp.toLp 2 C_ref) (WithLp.toLp 2 (C_mh_ref - C_ref))
    have hadd : WithLp.toLp 2 C_ref + WithLp.toLp 2 (C_mh_ref - C_ref) =
        WithLp.toLp 2 C_mh_ref := by ext i; simp
    rwa [hadd, hnorm, hnorm, hnorm] at h
  have hfirst : totalConcError C_mh_mh C_ref ≤
      irreducibleConcError C_mh_ref C_ref +
        velocityInducedConcError C_mh_mh C_mh_ref *
          (discreteL2Norm C_mh_ref / discreteL2Norm C_ref) := by
    rw [totalConcError, irreducibleConcError, velocityInducedConcError,
      relPercentL2Error_def, relPercentL2Error_def, relPercentL2Error_def,
      discreteRelL2Error, discreteRelL2Error, discreteRelL2Error]
    have hcancel :
        100 * (discreteL2Norm (C_mh_mh - C_mh_ref) / discreteL2Norm C_mh_ref) *
            (discreteL2Norm C_mh_ref / discreteL2Norm C_ref) =
          100 * (discreteL2Norm (C_mh_mh - C_mh_ref) / discreteL2Norm C_ref) := by
      field_simp [hpos_mh.ne']
    rw [hcancel, ← mul_add, ← add_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hpos_ref.le) (by norm_num)
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hvel_nn : 0 ≤ velocityInducedConcError C_mh_mh C_mh_ref :=
    mul_nonneg (by norm_num) (discreteRelL2Error_nonneg _ _)
  have hratio : discreteL2Norm C_mh_ref / discreteL2Norm C_ref ≤
      1 + irreducibleConcError C_mh_ref C_ref / 100 := by
    rw [irreducibleConcError, relPercentL2Error_def, discreteRelL2Error]
    have h100 : 100 * (discreteL2Norm (C_mh_ref - C_ref) / discreteL2Norm C_ref) / 100 =
        discreteL2Norm (C_mh_ref - C_ref) / discreteL2Norm C_ref := by ring
    rw [h100, one_add_div hpos_ref.ne']
    exact div_le_div_of_nonneg_right htri_norm hpos_ref.le
  linarith [mul_le_mul_of_nonneg_left hratio hvel_nn]

/-- **Exact zero $L^2$ error on the fine-scale Poiseuille/channel benchmark**: comparing the
upscaled constant velocity reconstruction $v_H \equiv \frac{1000}{9} e_1$ (or $v_H \equiv e_1$)
with the fine-scale velocity of `isInterfaceFlatteningBVP_poiseuille_witness` and
`isViscousFingeringBVP_channel_witness` gives `continuousVectorRelL2Error volume Ω v_H v_h = 0`. -/
theorem channelBenchmarks_exact_relL2Error :
    let p_pois : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 0 / 9
    let v_pois : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      viscousDarcyVelocity highContrastMobility (fun _ ↦ 1) p_pois
    let v_pois_H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (1000 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1
    let p_chan : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (63 / 5 - x 0) / 1000
    let v_chan : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      viscousDarcyVelocity highContrastMobility (fun _ ↦ 1) p_chan
    let v_chan_H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    continuousVectorRelL2Error volume targetDomain v_pois_H v_pois = 0 ∧
      continuousVectorRelL2Error volume rightExtDomain v_chan_H v_chan = 0 := by
  intro p_pois v_pois v_pois_H p_chan v_chan v_chan_H
  have h1 := isInterfaceFlatteningBVP_poiseuille_witness.2 0
  have h2 := isViscousFingeringBVP_channel_witness.2 0
  refine ⟨continuousVectorRelL2Error_eq_zero_of_eqOn volume (measurableSet_planarRect _ _ _ _)
      fun x _ ↦ (h1 x).symm,
    continuousVectorRelL2Error_eq_zero_of_eqOn volume (measurableSet_planarRect _ _ _ _)
      fun x _ ↦ (h2 x).symm⟩

/-- **Exact coarse-block piecewise-constant projection error bound for affine pressure**:
for $p(x) = 1 - x_0 / 9$ on `targetDomain` ($[0, 9] \times [0, 3]$) and the coarse-grid
block-averaged piecewise-constant approximation $p_H$ taking the midpoint value $1 - (l + 1/2)/10$
on each `coarseBlock l` ($l \in \mathrm{Fin}\;10$, width $h = 9/10$), the pointwise error
is bounded by $1/20$ on every coarse block. -/
theorem coarseBlock_midpoint_relL2Error_bound :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 0 / 9
    let p_H : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      1 - ((Nat.floor (10 * x 0 / 9) : ℝ) + 1 / 2) / 10
    (∀ l : Fin 10, ∀ x ∈ coarseBlock l, x 0 < 9 * ((l : ℝ) + 1) / 10 →
      |p_H x - p x| ≤ 1 / 20) ∧
    (∀ l : Fin 10, ∫ _x in coarseBlock l, (1 / 400 : ℝ) = 27 / 4000) := by
  intro p p_H
  refine ⟨fun l x hx hx_lt ↦ ?_, fun l ↦ ?_⟩
  · rw [mem_coarseBlock_iff] at hx
    have hlo : (l : ℝ) ≤ 10 * x 0 / 9 := by linarith [hx.1.1]
    have hhi : 10 * x 0 / 9 < (l : ℝ) + 1 := by linarith
    have hx_nonneg : 0 ≤ 10 * x 0 / 9 := by
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      linarith
    have hfl : Nat.floor (10 * x 0 / 9) = l :=
      Nat.floor_eq_iff hx_nonneg |>.mpr ⟨hlo, hhi⟩
    have hdiff : p_H x - p x = (x 0 - 9 * ((l : ℝ) + 1 / 2) / 10) / 9 := by
      simp only [p_H, p, hfl]
      ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    have habs : |x 0 - 9 * ((l : ℝ) + 1 / 2) / 10| ≤ 9 / 20 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1.1], by linarith [hx_lt]⟩
    linarith
  · rw [coarseBlock_def, setIntegral_const_planarRect (by linarith) (by norm_num)]
    ring

/-- **Triple-continuum velocity error witness with zero intermediate continuum velocity**,
showing that a vanishing reference velocity $V_2^{\mathrm{ref}} = 0$ makes the denominator
$\|V_2^{\mathrm{ref}}\|_2 = 0$ of $e_V^{(2)}$ vanish despite positive absolute error
$e_{V,\mathrm{abs}}^{(2)} > 0$, whereas the combined norm $\|V^{\mathrm{ref}}\|_2 = 5\sqrt{2} > 0$
keeps the combined relative error $e_V$ strictly well-guarded. -/
theorem tripleContinuum_zeroIntermediateVel_error_witness :
    let V_ref : Fin 3 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 3 else if i = 1 then 0 else -4
    let V_mh : Fin 3 → Fin 2 → ℝ := fun i _ ↦
      if i = 0 then 3 + 1 / 10 else if i = 1 then 1 / 10 else -4
    discreteL2Norm (V_ref 1) = 0 ∧
      absVelL2Error (V_mh 1) (V_ref 1) = Real.sqrt 2 / 10 ∧
      combinedVelL2Norm V_ref = 5 * Real.sqrt 2 ∧
      0 < combinedVelL2Norm V_ref := by
  intro V_ref V_mh
  have hcomb : combinedVelL2Norm V_ref = 5 * Real.sqrt 2 := by
    rw [combinedVelL2Norm, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, V_ref]
    norm_num
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, hcomb, ?_⟩
  · rw [discreteL2Norm_def, Fin.sum_univ_two]
    simp [V_ref]
  · rw [absVelL2Error, discreteL2Norm_def, Fin.sum_univ_two]
    simp only [V_mh, V_ref, Pi.sub_apply]
    norm_num
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    field_simp
    norm_num
  · rw [hcomb]
    positivity

end ErrorAnalysis

end Papers.arxiv_2511_11874

end
