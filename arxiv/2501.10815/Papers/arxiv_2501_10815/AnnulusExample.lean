module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2501_10815.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform Distribution on a Planar Annulus: Zero Correlation vs. Predictive Dependence

This module formalizes the analytical planar annulus example from Assunção et al.
(`arXiv:2501.10815v1`, Section 4 and Appendix), modeling a random vector $(X, Y)$ uniformly
distributed on the planar annulus
$$A(r_1, r_2) = \{(x, y) \in \mathbb{R}^2 : r_1^2 \le x^2 + y^2 \le r_2^2\}$$
for $0 < r_1 < r_2$ (covering both $r_1 = \sqrt{3/4}, r_2 = 1$ in the text and $r_1 = 3/4,
r_2 = 1$ in Figure 2).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `annulusSet`, `annulusArea`, `volume_annulusSet`, `annulusArea_pos`:
  planar annulus set, area $\pi (r_2^2 - r_1^2)$, positivity, and Lebesgue measure computation via
  `EuclideanSpace ℝ (Fin 2)` and `InnerProductSpace.volume_ball`.
- `annulusPDF`, `annulusMeasure`, `isProbabilityMeasure_annulusMeasure`,
  `hasBivariatePDF_annulus`:
  uniform joint density $f_{XY}(x, y) = \mathbf{1}_{A(r_1, r_2)}(x, y) / (\pi (r_2^2 - r_1^2))$,
  probability measure instance, `ProbabilityTheory.HasBivariatePDF`, and coordinate/reflection
  symmetries.
- `memLp_fst_annulus`, `memLp_snd_annulus`, `integral_fst_annulus`, `integral_snd_annulus`,
  `integral_mul_annulus`, `pearsonCorr_annulus_eq_zero`:
  finite second moments, vanishing first and mixed moments by reflection symmetry, and zero
  Pearson correlation $\rho(X, Y) = 0$.
- `not_indepFun_annulus`, `annulusSlice`, `integral_annulusPDF_slice`,
  `integral_condPDF_annulus_sq`, `condPredRate_annulus`, `marginalPredRateY_annulus_pos`,
  `marginalPredRateY_lt_condPredRate_annulus`, `predep_annulus_pos_and_lt_one`,
  `predepSwap_annulus_eq_predep`, `predepENN_annulus`, `annulus_text_example`,
  `annulus_figure_example`:
  failure of independence, vertical slice measures, exact conditional prediction rate
  $S_{Y \mid X} = \frac{2 r_2}{\pi (r_2^2 - r_1^2)} < \infty$, strict positivity of $S_Y$,
  strict inequality $S_Y < S_{Y \mid X}$, symmetric PREDEP $\alpha_{X \mid Y} = \alpha_{Y \mid X}
  \in (0, 1)$, extended-real `predepENN` agreement, and concrete evaluations at
  $(r_1, r_2) = (\sqrt{3/4}, 1)$ and $(3/4, 1)$.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`, Section 4
  `\label{sec:properties}` and Appendix Section C "Some analytical cases",
  `\label{fig:normalidade}`).
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

section AnnulusGeometry

/-- The planar annulus $\{(x, y) \in \mathbb{R}^2 : r_1^2 \le x^2 + y^2 \le r_2^2\}$. -/
def annulusSet (r₁ r₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r₂ ^ 2}

/-- Definitional unfolding of `annulusSet`. -/
lemma annulusSet_def (r₁ r₂ : ℝ) :
    annulusSet r₁ r₂ = {p | r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r₂ ^ 2} := by rfl

/-- Membership characterization for `annulusSet`. -/
@[simp, grind =]
lemma mem_annulusSet (r₁ r₂ : ℝ) (p : ℝ × ℝ) :
    p ∈ annulusSet r₁ r₂ ↔ r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r₂ ^ 2 := by rfl

/-- Area $\pi (r_2^2 - r_1^2)$ of the planar annulus with inner radius $r_1$ and outer radius
$r_2$. -/
noncomputable def annulusArea (r₁ r₂ : ℝ) : ℝ := π * (r₂ ^ 2 - r₁ ^ 2)

/-- Definitional unfolding of `annulusArea`. -/
lemma annulusArea_def (r₁ r₂ : ℝ) : annulusArea r₁ r₂ = π * (r₂ ^ 2 - r₁ ^ 2) := by rfl

/-- For $0 \le r_1 < r_2$, the annulus area $\pi (r_2^2 - r_1^2)$ is strictly positive. -/
theorem annulusArea_pos {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    0 < annulusArea r₁ r₂ := by
  rw [annulusArea_def]; exact mul_pos pi_pos (sub_pos.mpr (by nlinarith))

private lemma isClosed_annulusSet (r₁ r₂ : ℝ) : IsClosed (annulusSet r₁ r₂) := by
  have h : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

private lemma measurableSet_annulusSet (r₁ r₂ : ℝ) : MeasurableSet (annulusSet r₁ r₂) :=
  (isClosed_annulusSet r₁ r₂).measurableSet

private lemma volume_ball_euclideanFinTwo (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [InnerProductSpace.volume_ball]
  have h2 : ((2 : ℕ) / 2 + 1 : ℝ) = (1 : ℕ) + 1 := by norm_num
  simp only [finrank_euclideanSpace_fin, h2, Gamma_nat_eq_factorial, Nat.factorial_one,
    sq_sqrt pi_nonneg, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  norm_num; rw [mul_comm]

/-- For $0 \le r_1 < r_2$, the planar Lebesgue measure of `annulusSet r₁ r₂` equals
`ENNReal.ofReal (annulusArea r₁ r₂)`. -/
theorem volume_annulusSet {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    (volume : Measure (ℝ × ℝ)) (annulusSet r₁ r₂) = ENNReal.ofReal (annulusArea r₁ r₂) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ)
  have hpre : e ⁻¹' annulusSet r₁ r₂ =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
    ext z
    simp only [mem_preimage, mem_annulusSet, mem_sdiff, Metric.mem_closedBall, dist_zero_right,
      Metric.mem_ball, not_lt]
    rw [← show ‖z‖ ^ 2 = (e z).1 ^ 2 + (e z).2 ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl,
      sq_le_sq₀ hr₁ (norm_nonneg z), sq_le_sq₀ (norm_nonneg z) (hr₁.trans hr₁₂.le), and_comm]
  rw [← ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_piFinTwo fun _ ↦ ℝ)).measure_preimage
      (measurableSet_annulusSet r₁ r₂).nullMeasurableSet, hpre,
    measure_sdiff
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁₂.le))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball,
    volume_ball_euclideanFinTwo r₂ (hr₁.trans hr₁₂.le), volume_ball_euclideanFinTwo r₁ hr₁,
    ← ENNReal.ofReal_sub _ (mul_nonneg pi_nonneg (sq_nonneg r₁)), ← mul_sub, annulusArea_def]

end AnnulusGeometry

section AnnulusDensityAndMeasure

/-- Uniform joint probability density on the planar annulus `annulusSet r₁ r₂`, equal to
`(annulusArea r₁ r₂)⁻¹` inside the annulus and `0` outside. -/
noncomputable def annulusPDF (r₁ r₂ : ℝ) (x y : ℝ) : ℝ := by
  classical exact if (x, y) ∈ annulusSet r₁ r₂ then (annulusArea r₁ r₂)⁻¹ else 0

/-- Function-level unfolding of `annulusPDF`. -/
lemma annulusPDF_def (r₁ r₂ : ℝ) :
    annulusPDF r₁ r₂ = fun x y ↦ by
      classical exact if (x, y) ∈ annulusSet r₁ r₂ then (annulusArea r₁ r₂)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `annulusPDF`. -/
@[simp, grind =]
lemma annulusPDF_apply (r₁ r₂ x y : ℝ) :
    annulusPDF r₁ r₂ x y = by
      classical exact if (x, y) ∈ annulusSet r₁ r₂ then (annulusArea r₁ r₂)⁻¹ else 0 := by rfl

private lemma annulusPDF_of_mem {r₁ r₂ x y : ℝ} (h : (x, y) ∈ annulusSet r₁ r₂) :
    annulusPDF r₁ r₂ x y = (annulusArea r₁ r₂)⁻¹ := by
  classical rw [annulusPDF_apply]; exact ite_eq_left h

private lemma annulusPDF_of_notMem {r₁ r₂ x y : ℝ} (h : (x, y) ∉ annulusSet r₁ r₂) :
    annulusPDF r₁ r₂ x y = 0 := by
  classical rw [annulusPDF_apply]; exact ite_eq_right h

private lemma annulusPDF_eq_of_mem_iff {r₁ r₂ x₁ y₁ x₂ y₂ : ℝ}
    (h : (x₁, y₁) ∈ annulusSet r₁ r₂ ↔ (x₂, y₂) ∈ annulusSet r₁ r₂) :
    annulusPDF r₁ r₂ x₁ y₁ = annulusPDF r₁ r₂ x₂ y₂ := by
  by_cases hm : (x₁, y₁) ∈ annulusSet r₁ r₂
  · rw [annulusPDF_of_mem hm, annulusPDF_of_mem (h.mp hm)]
  · rw [annulusPDF_of_notMem hm, annulusPDF_of_notMem (mt h.mpr hm)]

/-- Uniform probability measure on the planar annulus `annulusSet r₁ r₂` with respect to planar
Lebesgue measure. -/
noncomputable def annulusMeasure (r₁ r₂ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (annulusPDF r₁ r₂ p.1 p.2))

/-- Definitional unfolding of `annulusMeasure`. -/
lemma annulusMeasure_def (r₁ r₂ : ℝ) :
    annulusMeasure r₁ r₂ =
      volume.withDensity (fun p ↦ ENNReal.ofReal (annulusPDF r₁ r₂ p.1 p.2)) := by rfl

/-- Coordinate-swap symmetry of `annulusPDF`. -/
theorem annulusPDF_swap (r₁ r₂ x y : ℝ) : annulusPDF r₁ r₂ x y = annulusPDF r₁ r₂ y x := by
  exact annulusPDF_eq_of_mem_iff (by simp [add_comm])

/-- Horizontal reflection symmetry $f(-x, y) = f(x, y)$ of `annulusPDF`. -/
theorem annulusPDF_neg_left (r₁ r₂ x y : ℝ) : annulusPDF r₁ r₂ (-x) y = annulusPDF r₁ r₂ x y := by
  exact annulusPDF_eq_of_mem_iff (by simp)

/-- Vertical reflection symmetry $f(x, -y) = f(x, y)$ of `annulusPDF`. -/
theorem annulusPDF_neg_right (r₁ r₂ x y : ℝ) : annulusPDF r₁ r₂ x (-y) = annulusPDF r₁ r₂ x y := by
  exact annulusPDF_eq_of_mem_iff (by simp)

private lemma measurable_uncurry_annulusPDF (r₁ r₂ : ℝ) :
    Measurable (Function.uncurry (annulusPDF r₁ r₂)) := by
  have heq : Function.uncurry (annulusPDF r₁ r₂) =
      (annulusSet r₁ r₂).indicator (fun _ ↦ (annulusArea r₁ r₂)⁻¹) := by
    ext ⟨x, y⟩; by_cases h : (x, y) ∈ annulusSet r₁ r₂ <;> simp [h]
  rw [heq]; exact measurable_const.indicator (measurableSet_annulusSet r₁ r₂)

private lemma annulusPDF_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (x y : ℝ) :
    0 ≤ annulusPDF r₁ r₂ x y := by
  by_cases h : (x, y) ∈ annulusSet r₁ r₂
  · rw [annulusPDF_of_mem h]; exact inv_nonneg.mpr (annulusArea_pos hr₁ hr₁₂).le
  · rw [annulusPDF_of_notMem h]

/-- For $0 < r_1 < r_2$, `annulusMeasure r₁ r₂` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_annulusMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    IsProbabilityMeasure (annulusMeasure r₁ r₂) := by
  refine ⟨?_⟩
  have hind : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (annulusPDF r₁ r₂ p.1 p.2)) =
      (annulusSet r₁ r₂).indicator (fun _ ↦ ENNReal.ofReal (annulusArea r₁ r₂)⁻¹) := by
    ext ⟨x, y⟩; by_cases h : (x, y) ∈ annulusSet r₁ r₂ <;> simp [h]
  have harea := annulusArea_pos hr₁.le hr₁₂
  rw [annulusMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hind,
    lintegral_indicator (measurableSet_annulusSet r₁ r₂), setLIntegral_const,
    volume_annulusSet hr₁.le hr₁₂, ← ENNReal.ofReal_mul (inv_nonneg.mpr harea.le),
    inv_mul_cancel₀ harea.ne', ENNReal.ofReal_one]

/-- For $0 < r_1 < r_2$, the coordinate projections on $(\mathbb{R}^2, \mathrm{annulusMeasure}\,
r_1\, r_2)$ satisfy `ProbabilityTheory.HasBivariatePDF` with density `annulusPDF r₁ r₂`. -/
theorem hasBivariatePDF_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    HasBivariatePDF Prod.fst Prod.snd (annulusMeasure r₁ r₂) (annulusPDF r₁ r₂) := by
  rw [hasBivariatePDF_iff, Measure.map_id', annulusMeasure_def]
  exact ⟨measurable_fst, measurable_snd, measurable_uncurry_annulusPDF r₁ r₂,
    annulusPDF_nonneg hr₁.le hr₁₂, rfl⟩

end AnnulusDensityAndMeasure

section MomentsAndCorrelation

private lemma measure_compl_annulusSet (r₁ r₂ : ℝ) :
    annulusMeasure r₁ r₂ (annulusSet r₁ r₂)ᶜ = 0 := by
  rw [annulusMeasure_def, withDensity_apply _ (measurableSet_annulusSet r₁ r₂).compl,
    setLIntegral_congr_fun (measurableSet_annulusSet r₁ r₂).compl
      (fun p hp ↦ by rw [annulusPDF_of_notMem hp, ENNReal.ofReal_zero]), lintegral_zero]

private lemma ae_mem_annulusSet (r₁ r₂ : ℝ) :
    ∀ᵐ p ∂(annulusMeasure r₁ r₂), p ∈ annulusSet r₁ r₂ :=
  ae_iff.mpr (measure_compl_annulusSet r₁ r₂)

private lemma memLp_coord_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (hf_le : ∀ p : ℝ × ℝ, f p ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    MemLp f 2 (annulusMeasure r₁ r₂) := by
  have hprob := isProbabilityMeasure_annulusMeasure hr₁ hr₁₂
  refine MemLp.of_bound hf_meas.aestronglyMeasurable r₂ ?_
  filter_upwards [ae_mem_annulusSet r₁ r₂] with p hp
  rw [mem_annulusSet] at hp
  simpa [Real.norm_eq_abs, abs_le] using
    abs_le_of_sq_le_sq' ((hf_le p).trans hp.2) (hr₁.trans hr₁₂).le

/-- For $0 < r_1 < r_2$, the first coordinate projection is square-integrable under
`annulusMeasure r₁ r₂`. -/
theorem memLp_fst_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    MemLp Prod.fst 2 (annulusMeasure r₁ r₂) := by
  exact memLp_coord_annulus hr₁ hr₁₂ measurable_fst fun p ↦ le_add_of_nonneg_right (sq_nonneg p.2)

/-- For $0 < r_1 < r_2$, the second coordinate projection is square-integrable under
`annulusMeasure r₁ r₂`. -/
theorem memLp_snd_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    MemLp Prod.snd 2 (annulusMeasure r₁ r₂) := by
  exact memLp_coord_annulus hr₁ hr₁₂ measurable_snd fun p ↦ le_add_of_nonneg_left (sq_nonneg p.1)

private def negFstEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.neg.prodMk measurable_snd
  measurable_invFun := measurable_fst.neg.prodMk measurable_snd

private lemma measurePreserving_annulusMeasure (r₁ r₂ : ℝ) (T : ℝ × ℝ ≃ᵐ ℝ × ℝ)
    (hT_vol : MeasurePreserving T volume volume)
    (hT_pdf : ∀ p, annulusPDF r₁ r₂ (T p).1 (T p).2 = annulusPDF r₁ r₂ p.1 p.2) :
    MeasurePreserving T (annulusMeasure r₁ r₂) (annulusMeasure r₁ r₂) := by
  refine ⟨T.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply T.measurable hs, annulusMeasure_def,
    withDensity_apply _ (T.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (T.measurable hs), ← lintegral_indicator hs]
  have hind : (T ⁻¹' s).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (annulusPDF r₁ r₂ p.1 p.2)) =
      (s.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (annulusPDF r₁ r₂ q.1 q.2))) ∘ T := by
    ext p; by_cases hp : T p ∈ s
    · rw [Function.comp_apply, indicator_of_mem (show p ∈ T ⁻¹' s from hp), indicator_of_mem hp,
        hT_pdf p]
    · rw [Function.comp_apply, indicator_of_notMem (show p ∉ T ⁻¹' s from hp),
        indicator_of_notMem hp]
  exact hind ▸
    hT_vol.lintegral_comp ((measurable_uncurry_annulusPDF r₁ r₂).ennreal_ofReal.indicator hs)

private lemma measurePreserving_negFstEquiv_annulus (r₁ r₂ : ℝ) :
    MeasurePreserving negFstEquiv (annulusMeasure r₁ r₂) (annulusMeasure r₁ r₂) :=
  measurePreserving_annulusMeasure r₁ r₂ negFstEquiv
    ((Measure.volume_eq_prod (α := ℝ) (β := ℝ)).symm ▸
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _))
    fun p ↦ annulusPDF_neg_left r₁ r₂ p.1 p.2

private lemma measurePreserving_swap_annulus (r₁ r₂ : ℝ) :
    MeasurePreserving MeasurableEquiv.prodComm (annulusMeasure r₁ r₂) (annulusMeasure r₁ r₂) :=
  measurePreserving_annulusMeasure r₁ r₂ MeasurableEquiv.prodComm
    ⟨measurable_swap, by rw [Measure.volume_eq_prod]; exact Measure.prod_swap⟩
    fun p ↦ annulusPDF_swap r₁ r₂ p.2 p.1

private lemma integral_eq_zero_of_measurePreserving_neg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : ∀ p, f (T p) = -f p) : ∫ p, f p ∂μ = 0 := by
  have heq : ∫ p, f p ∂μ = ∫ p, f (T p) ∂μ := (hT.integral_comp' (g := f)).symm
  simp_rw [hf, integral_neg] at heq; linarith

/-- By horizontal reflection symmetry $(x, y) \mapsto (-x, y)$, the expectation of the first
coordinate under `annulusMeasure r₁ r₂` is zero. -/
theorem integral_fst_annulus (r₁ r₂ : ℝ) : ∫ p, p.1 ∂(annulusMeasure r₁ r₂) = 0 := by
  exact integral_eq_zero_of_measurePreserving_neg negFstEquiv
    (measurePreserving_negFstEquiv_annulus r₁ r₂) fun _ ↦ rfl

/-- By coordinate-swap and reflection symmetry, the expectation of the second coordinate under
`annulusMeasure r₁ r₂` is zero. -/
theorem integral_snd_annulus (r₁ r₂ : ℝ) : ∫ p, p.2 ∂(annulusMeasure r₁ r₂) = 0 := by
  rw [show (∫ p, p.2 ∂(annulusMeasure r₁ r₂)) =
      ∫ p, (MeasurableEquiv.prodComm p).1 ∂(annulusMeasure r₁ r₂) from rfl,
    (measurePreserving_swap_annulus r₁ r₂).integral_comp' (g := Prod.fst), integral_fst_annulus]

/-- By reflection symmetry $(x, y) \mapsto (-x, y)$, the mixed second moment $\mathbb{E}[XY]$
under `annulusMeasure r₁ r₂` is zero. -/
theorem integral_mul_annulus (r₁ r₂ : ℝ) : ∫ p, p.1 * p.2 ∂(annulusMeasure r₁ r₂) = 0 := by
  exact integral_eq_zero_of_measurePreserving_neg negFstEquiv
    (measurePreserving_negFstEquiv_annulus r₁ r₂) fun p ↦ neg_mul p.1 p.2

/-- For $0 < r_1 < r_2$, the coordinate projections on $(\mathbb{R}^2, \mathrm{annulusMeasure}\,
r_1\, r_2)$ have zero Pearson correlation. -/
theorem pearsonCorr_annulus_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    pearsonCorr Prod.fst Prod.snd (annulusMeasure r₁ r₂) = 0 := by
  have hprob := isProbabilityMeasure_annulusMeasure hr₁ hr₁₂
  rw [pearsonCorr_def,
    covariance_eq_sub (memLp_fst_annulus hr₁ hr₁₂) (memLp_snd_annulus hr₁ hr₁₂),
    show (∫ p : ℝ × ℝ, (Prod.fst * Prod.snd : ℝ × ℝ → ℝ) p ∂(annulusMeasure r₁ r₂)) = 0 from
      integral_mul_annulus r₁ r₂,
    integral_fst_annulus, integral_snd_annulus]
  simp

end MomentsAndCorrelation

section NonIndependenceAndCondPredictionRate

private lemma annulusMeasure_fst_Ioo_pos {r₁ r₂ u : ℝ} (hr₁ : 0 < r₁)
    (hu1 : r₁ < u) (hu2 : u < r₂) :
    0 < annulusMeasure r₁ r₂ ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioo u r₂) := by
  let a₂ : ℝ := (u + r₂) / 2
  have ha₂_gt : u < a₂ := by dsimp [a₂]; linarith
  have ha₂_lt : a₂ < r₂ := by dsimp [a₂]; linarith
  have hb₂_pos : 0 < √(r₂ ^ 2 - a₂ ^ 2) :=
    sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq' (by linarith) ha₂_lt))
  let R : Set (ℝ × ℝ) := Ioo u a₂ ×ˢ Ioo 0 (√(r₂ ^ 2 - a₂ ^ 2))
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : R ⊆ annulusSet r₁ r₂ := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    dsimp only at hx1 hx2 hy1 hy2; rw [mem_annulusSet]; dsimp only
    have hy_sq : y ^ 2 < r₂ ^ 2 - a₂ ^ 2 :=
      (sq_lt_sq' (by linarith) hy2).trans_eq (sq_sqrt (sub_nonneg.mpr (by nlinarith)))
    exact ⟨by nlinarith, by linarith [sq_lt_sq' (by linarith) hx2]⟩
  suffices 0 < annulusMeasure r₁ r₂ R from
    lt_of_lt_of_le this (measure_mono fun p hp ↦ ⟨hp.1.1, hp.1.2.trans ha₂_lt⟩)
  rw [annulusMeasure_def, withDensity_apply _ hR_meas,
    setLIntegral_congr_fun hR_meas (fun p hp ↦ by rw [annulusPDF_of_mem (hsub hp)]),
    setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo]
  exact ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (annulusArea_pos hr₁.le (hu1.trans hu2)))).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha₂_gt)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb₂_pos)).ne').ne'

/-- For $0 < r_1 < r_2$, the coordinate projections are not independent under
`annulusMeasure r₁ r₂`: the outer corner rectangle $(r_1', r_2] \times (y_0, r_2]$ with
$r_1' = (r_1 + r_2)/2$ and $y_0 = \sqrt{r_2^2 - (r_1')^2}$ lies outside the annulus and has zero
joint measure, while both marginal intervals have strictly positive measure. -/
theorem not_indepFun_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ¬ IndepFun Prod.fst Prod.snd (annulusMeasure r₁ r₂) := by
  intro hindep
  let r₁' : ℝ := (r₁ + r₂) / 2
  have hr₁_lt : r₁ < r₁' := by dsimp [r₁']; linarith
  have hr₁'_lt : r₁' < r₂ := by dsimp [r₁']; linarith
  have hrem_pos : 0 < r₂ ^ 2 - r₁' ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hr₁'_lt)
  let y₀ : ℝ := √(r₂ ^ 2 - r₁' ^ 2)
  have hy₀_pos : 0 < y₀ := sqrt_pos.mpr hrem_pos
  have hy₀_sq : y₀ ^ 2 = r₂ ^ 2 - r₁' ^ 2 := sq_sqrt hrem_pos.le
  have hy₀_lt : y₀ < r₂ := by nlinarith [hr₁.trans hr₁₂, sq_pos_of_pos (hr₁.trans hr₁_lt)]
  have hcorner_zero :
      annulusMeasure r₁ r₂ (Prod.fst ⁻¹' Ioc r₁' r₂ ∩ Prod.snd ⁻¹' Ioc y₀ r₂) = 0 := by
    refine measure_mono_null (fun p ⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩ ↦ ?_) (measure_compl_annulusSet r₁ r₂)
    rw [mem_compl_iff, mem_annulusSet, not_and, not_le]
    intro _; linarith [sq_lt_sq' (by linarith) hp1, sq_lt_sq' (by linarith) hp2]
  have hfst_pos : 0 < annulusMeasure r₁ r₂ (Prod.fst ⁻¹' Ioc r₁' r₂) :=
    lt_of_lt_of_le (annulusMeasure_fst_Ioo_pos hr₁ hr₁_lt hr₁'_lt)
      (measure_mono (preimage_mono Ioo_subset_Ioc_self))
  have hsnd_pos : 0 < annulusMeasure r₁ r₂ (Prod.snd ⁻¹' Ioc y₀ r₂) := by
    let u : ℝ := max r₁' y₀
    have hswap : annulusMeasure r₁ r₂ ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioo u r₂) =
        annulusMeasure r₁ r₂ ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioo u r₂) :=
      (measurePreserving_swap_annulus r₁ r₂).measure_preimage
        (measurableSet_Ioo.preimage measurable_fst).nullMeasurableSet
    exact lt_of_lt_of_le (hswap ▸ annulusMeasure_fst_Ioo_pos hr₁
      (hr₁_lt.trans_le (le_max_left _ _)) (max_lt hr₁'_lt hy₀_lt))
      (measure_mono (preimage_mono ((Ioo_subset_Ioo_left (le_max_right _ _)).trans
        Ioo_subset_Ioc_self)))
  have heq := hindep.measure_inter_preimage_eq_mul (Ioc r₁' r₂) (Ioc y₀ r₂)
    measurableSet_Ioc measurableSet_Ioc
  rw [hcorner_zero] at heq
  exact (ENNReal.mul_pos hfst_pos.ne' hsnd_pos.ne').ne' heq.symm

/-- Vertical slice $\{y \in \mathbb{R} : (x, y) \in A(r_1, r_2)\}$ of the planar annulus at
horizontal coordinate $x$. -/
def annulusSlice (r₁ r₂ x : ℝ) : Set ℝ := {y | (x, y) ∈ annulusSet r₁ r₂}

/-- Definitional unfolding of `annulusSlice`. -/
lemma annulusSlice_def (r₁ r₂ x : ℝ) :
    annulusSlice r₁ r₂ x = {y | (x, y) ∈ annulusSet r₁ r₂} := by rfl

/-- Membership characterization for `annulusSlice`. -/
@[simp, grind =]
lemma mem_annulusSlice (r₁ r₂ x y : ℝ) :
    y ∈ annulusSlice r₁ r₂ x ↔ (x, y) ∈ annulusSet r₁ r₂ := by rfl

private lemma measurableSet_annulusSlice (r₁ r₂ x : ℝ) : MeasurableSet (annulusSlice r₁ r₂ x) :=
  ((isClosed_annulusSet r₁ r₂).preimage (continuous_const.prodMk continuous_id)).measurableSet

/-- For every $x \in \mathbb{R}$, the vertical annulus slice has finite Lebesgue measure. -/
theorem volume_annulusSlice_lt_top (r₁ r₂ x : ℝ) : volume (annulusSlice r₁ r₂ x) < ⊤ := by
  have hsub : annulusSlice r₁ r₂ x ⊆ Icc (-|r₂|) |r₂| := fun y hy ↦ by
    rw [mem_annulusSlice, mem_annulusSet] at hy
    exact abs_le_of_sq_le_sq' (by rw [sq_abs]; nlinarith [sq_nonneg x]) (abs_nonneg r₂)
  exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- For $0 < r_1 < r_2$ and $x \in (-r_2, r_2)$, the vertical annulus slice has strictly positive
Lebesgue measure. -/
theorem volumeReal_annulusSlice_pos {r₁ r₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hx : x ∈ Ioo (-r₂) r₂) : 0 < volume.real (annulusSlice r₁ r₂ x) := by
  have hrem_pos : 0 < r₂ ^ 2 - x ^ 2 := sub_pos.mpr (sq_lt_sq' hx.1 hx.2)
  let lo : ℝ := √(max 0 (r₁ ^ 2 - x ^ 2))
  let hi : ℝ := √(r₂ ^ 2 - x ^ 2)
  have hlo_lt_hi : lo < hi := sqrt_lt_sqrt (le_max_left _ _) (max_lt hrem_pos (by nlinarith))
  have hsub : Ioo lo hi ⊆ annulusSlice r₁ r₂ x := fun y ⟨hy1, hy2⟩ ↦ by
    have hlo_nn : 0 ≤ lo := sqrt_nonneg _
    have h1 : max 0 (r₁ ^ 2 - x ^ 2) < y ^ 2 :=
      (sq_sqrt (le_max_left _ _)).symm.trans_lt (sq_lt_sq' (by linarith) hy1)
    have h2 : y ^ 2 < r₂ ^ 2 - x ^ 2 :=
      (sq_lt_sq' (by linarith) hy2).trans_eq (sq_sqrt hrem_pos.le)
    exact ⟨by linarith [le_max_right 0 (r₁ ^ 2 - x ^ 2)], by linarith⟩
  have hvol_pos : 0 < volume (annulusSlice r₁ r₂ x) :=
    lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt_hi))
      (measure_mono hsub)
  exact ENNReal.toReal_pos hvol_pos.ne' (volume_annulusSlice_lt_top r₁ r₂ x).ne

private lemma annulusPDF_slice_eq_indicator (r₁ r₂ x : ℝ) :
    annulusPDF r₁ r₂ x = (annulusSlice r₁ r₂ x).indicator (fun _ ↦ (annulusArea r₁ r₂)⁻¹) := by
  ext y; by_cases hy : y ∈ annulusSlice r₁ r₂ x
  · rw [indicator_of_mem hy, annulusPDF_of_mem ((mem_annulusSlice r₁ r₂ x y).mp hy)]
  · rw [indicator_of_notMem hy,
      annulusPDF_of_notMem (fun hm ↦ hy ((mem_annulusSlice r₁ r₂ x y).mpr hm))]

/-- For every $x \in \mathbb{R}$, the vertical slice integral of `annulusPDF r₁ r₂ x` equals
`volume.real (annulusSlice r₁ r₂ x) / annulusArea r₁ r₂`. -/
theorem integral_annulusPDF_slice (r₁ r₂ x : ℝ) :
    (∫ y, annulusPDF r₁ r₂ x y) = volume.real (annulusSlice r₁ r₂ x) / annulusArea r₁ r₂ := by
  rw [annulusPDF_slice_eq_indicator, integral_indicator (measurableSet_annulusSlice r₁ r₂ x),
    setIntegral_const, smul_eq_mul, div_eq_mul_inv]

/-- For $0 < r_1 < r_2$ and $x \in (-r_2, r_2)$, the marginal density of $X$ at $x$ is strictly
positive. -/
theorem integral_annulusPDF_slice_pos {r₁ r₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hx : x ∈ Ioo (-r₂) r₂) : 0 < ∫ y, annulusPDF r₁ r₂ x y := by
  rw [integral_annulusPDF_slice]
  exact div_pos (volumeReal_annulusSlice_pos hr₁ hr₁₂ hx) (annulusArea_pos hr₁.le hr₁₂)

private lemma integrable_annulusPDF_slice (r₁ r₂ x : ℝ) : Integrable (annulusPDF r₁ r₂ x) volume :=
  annulusPDF_slice_eq_indicator r₁ r₂ x ▸
    (integrableOn_const (volume_annulusSlice_lt_top r₁ r₂ x).ne).integrable_indicator
      (measurableSet_annulusSlice r₁ r₂ x)

private lemma condPDF_annulus_sq_eq_indicator {r₁ r₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hx : x ∈ Ioo (-r₂) r₂) :
    (fun y ↦ condPDF (annulusPDF r₁ r₂) x y ^ 2) =
      (annulusSlice r₁ r₂ x).indicator (fun _ ↦ (volume.real (annulusSlice r₁ r₂ x))⁻¹ ^ 2) := by
  set L : ℝ := volume.real (annulusSlice r₁ r₂ x)
  set A : ℝ := annulusArea r₁ r₂
  have hL : 0 < L := volumeReal_annulusSlice_pos hr₁ hr₁₂ hx
  have hA : 0 < A := annulusArea_pos hr₁.le hr₁₂
  have hne : ∫ t, annulusPDF r₁ r₂ x t ≠ 0 := (integral_annulusPDF_slice_pos hr₁ hr₁₂ hx).ne'
  ext y
  rw [condPDF_of_integrable_of_integral_ne_zero (integrable_annulusPDF_slice r₁ r₂ x) hne,
    integral_annulusPDF_slice]
  by_cases hy : y ∈ annulusSlice r₁ r₂ x
  · rw [indicator_of_mem hy, annulusPDF_of_mem ((mem_annulusSlice r₁ r₂ x y).mp hy),
      show A⁻¹ / (L / A) = L⁻¹ by field_simp]
  · rw [indicator_of_notMem hy,
      annulusPDF_of_notMem (fun hm ↦ hy ((mem_annulusSlice r₁ r₂ x y).mpr hm)),
      zero_div, sq, mul_zero]

/-- For $0 < r_1 < r_2$ and $x \in (-r_2, r_2)$, the conditional density `condPDF (annulusPDF r₁ r₂)
x` has $L^2$ integral `(volume.real (annulusSlice r₁ r₂ x))⁻¹`. -/
theorem integral_condPDF_annulus_sq {r₁ r₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hx : x ∈ Ioo (-r₂) r₂) :
    (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) = (volume.real (annulusSlice r₁ r₂ x))⁻¹ := by
  have hL : 0 < volume.real (annulusSlice r₁ r₂ x) := volumeReal_annulusSlice_pos hr₁ hr₁₂ hx
  rw [condPDF_annulus_sq_eq_indicator hr₁ hr₁₂ hx,
    integral_indicator (measurableSet_annulusSlice r₁ r₂ x), setIntegral_const, smul_eq_mul]
  field_simp

private lemma integral_annulusPDF_slice_eq_zero_of_notMem {r₁ r₂ x : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hx : x ∉ Ioo (-r₂) r₂) :
    ∫ y, annulusPDF r₁ r₂ x y = 0 := by
  have hx_ge : r₂ ^ 2 ≤ x ^ 2 := by
    rcases not_and_or.mp hx with h | h <;> nlinarith [not_lt.mp h, hr₁.trans hr₁₂]
  have hsub : annulusSlice r₁ r₂ x ⊆ ({0} : Set ℝ) := fun y hy ↦ by
    rw [mem_annulusSlice, mem_annulusSet] at hy; simp [show y = 0 by nlinarith]
  rw [integral_annulusPDF_slice, show volume.real (annulusSlice r₁ r₂ x) = 0 by
    rw [Measure.real_def, measure_mono_null hsub volume_singleton, ENNReal.toReal_zero], zero_div]

private lemma condPredictionRate_integrand_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (fun x : ℝ ↦ (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y)) =
      (Ioo (-r₂) r₂).indicator (fun _ ↦ (annulusArea r₁ r₂)⁻¹) := by
  ext x
  by_cases hx : x ∈ Ioo (-r₂) r₂
  · rw [indicator_of_mem hx, integral_condPDF_annulus_sq hr₁ hr₁₂ hx, integral_annulusPDF_slice]
    have hL := (volumeReal_annulusSlice_pos hr₁ hr₁₂ hx).ne'; field_simp
  · rw [indicator_of_notMem hx, integral_annulusPDF_slice_eq_zero_of_notMem hr₁ hr₁₂ hx, mul_zero]

/-- Exact set-integral representation of the conditional prediction rate $S_{Y \mid X}$ on the
planar annulus over $(-r_2, r_2)$. -/
theorem integral_condPredictionRate_annulus_eq_setIntegral {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (∫ x, (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y)) =
      ∫ _x in Ioo (-r₂) r₂, (annulusArea r₁ r₂)⁻¹ := by
  rw [condPredictionRate_integrand_eq hr₁ hr₁₂, integral_indicator measurableSet_Ioo]

/-- Exact evaluation of the conditional prediction rate $S_{Y \mid X} = \frac{2 r_2}{\pi (r_2^2 -
r_1^2)}$ on the planar annulus for $0 < r_1 < r_2$. -/
theorem integral_condPredictionRate_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (∫ x, (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y)) =
      2 * r₂ / annulusArea r₁ r₂ := by
  rw [integral_condPredictionRate_annulus_eq_setIntegral hr₁ hr₁₂, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, div_eq_mul_inv]; ring

/-- Finiteness of the extended-real conditional prediction rate integral on the planar annulus for
$0 < r_1 < r_2$. -/
theorem lintegral_condPredictionRate_annulus_lt_top {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (∫⁻ x, ENNReal.ofReal
      ((∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y))) < ⊤ := by
  have hint : Integrable
      (fun x : ℝ ↦ (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y))
      volume := by
    rw [condPredictionRate_integrand_eq hr₁ hr₁₂]
    refine (integrableOn_const ?_).integrable_indicator measurableSet_Ioo
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hnn : ∀ x : ℝ,
      0 ≤ (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) * (∫ y, annulusPDF r₁ r₂ x y) := fun x ↦ by
    rw [congr_fun (condPredictionRate_integrand_eq hr₁ hr₁₂) x]
    exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (annulusArea_pos hr₁.le hr₁₂).le) x
  exact (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm ▸
    ENNReal.ofReal_lt_top

private lemma marginal_annulus_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : ℝ) :
    (∫ x, annulusPDF r₁ r₂ x y) ≤ 2 * r₂ / annulusArea r₁ r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  simp_rw [annulusPDF_swap r₁ r₂ _ y]
  rw [integral_annulusPDF_slice]
  refine div_le_div_of_nonneg_right ?_ (annulusArea_pos hr₁.le hr₁₂).le
  have hsub : annulusSlice r₁ r₂ y ⊆ Icc (-r₂) r₂ := fun x hx ↦ by
    rw [mem_annulusSlice, mem_annulusSet] at hx
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y]) hr₂.le
  have hvol : volume (annulusSlice r₁ r₂ y) ≤ ENNReal.ofReal (2 * r₂) :=
    (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hvol

private lemma integrable_marginal_sq_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    Integrable (fun y ↦ (∫ x, annulusPDF r₁ r₂ x y) ^ 2) volume := by
  have hprob := isProbabilityMeasure_annulusMeasure hr₁ hr₁₂
  have hbiv := hasBivariatePDF_annulus hr₁ hr₁₂
  refine (hbiv.integrable_marginal_snd.const_mul (2 * r₂ / annulusArea r₁ r₂)).mono'
    (hbiv.integrable_marginal_snd.aestronglyMeasurable.pow 2) ?_
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (marginal_annulus_le hr₁ hr₁₂ y)
      (integral_nonneg fun x ↦ annulusPDF_nonneg hr₁.le hr₁₂ x y)

/-- Strict inequality $S_Y < S_{Y \mid X}$ on the planar annulus for $0 < r_1 < r_2$, showing that
the unconditional prediction rate $\int f_Y(y)^2\,dy$ is strictly smaller than the conditional
prediction rate $2 r_2 / \mathrm{annulusArea}(r_1, r_2)$. -/
theorem integral_marginal_sq_lt_condPredictionRate {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (∫ y, (∫ x, annulusPDF r₁ r₂ x y) ^ 2) < 2 * r₂ / annulusArea r₁ r₂ := by
  have hprob := isProbabilityMeasure_annulusMeasure hr₁ hr₁₂
  have hbiv := hasBivariatePDF_annulus hr₁ hr₁₂
  have hA := annulusArea_pos hr₁.le hr₁₂
  let M : ℝ := max (2 * r₂ - 2 * √(r₁ ^ 2 / 2)) (2 * √(r₂ ^ 2 - r₁ ^ 2 / 2))
  have hM_lt : M < 2 * r₂ := by
    have hs1 : 0 < √(r₁ ^ 2 / 2) := sqrt_pos.mpr (by positivity)
    have hs2 : √(r₂ ^ 2 - r₁ ^ 2 / 2) < r₂ := by
      nth_rw 2 [← sqrt_sq (hr₁.trans hr₁₂).le]; exact sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact max_lt (by linarith) (by linarith)
  have hslice_le : ∀ y : ℝ, volume.real (annulusSlice r₁ r₂ y) ≤ M := by
    intro y
    by_cases hy : y ^ 2 ≤ r₁ ^ 2 / 2
    · let gap : ℝ := √(r₁ ^ 2 / 2)
      have hgap_le : gap ≤ r₂ :=
        (sqrt_le_sqrt (by nlinarith)).trans_eq (sqrt_sq (hr₁.trans hr₁₂).le)
      have hsub1 : annulusSlice r₁ r₂ y ⊆ Icc (-r₂) r₂ \ Ioo (-gap) gap := fun x hx ↦ by
        rw [mem_annulusSlice, mem_annulusSet] at hx
        refine ⟨abs_le_of_sq_le_sq' (by nlinarith) (hr₁.trans hr₁₂).le, fun ⟨h1, h2⟩ ↦ ?_⟩
        have hsq := sq_lt_sq' h1 h2; rw [sq_sqrt (by positivity)] at hsq; linarith
      have hvol := measure_mono (μ := volume) hsub1
      have hIoo : Ioo (-gap) gap ⊆ Icc (-r₂) r₂ := fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [measure_sdiff hIoo measurableSet_Ioo.nullMeasurableSet
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
        Real.volume_Icc, Real.volume_Ioo,
        ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (by linarith [sqrt_nonneg (r₁ ^ 2 / 2)]))] at hvol
      exact ((ENNReal.toReal_le_of_le_ofReal (by linarith) hvol).trans_eq (by ring)).trans
        (le_max_left _ _)
    · let b : ℝ := √(r₂ ^ 2 - r₁ ^ 2 / 2)
      have hsub2 : annulusSlice r₁ r₂ y ⊆ Icc (-b) b := fun x hx ↦ by
        rw [mem_annulusSlice, mem_annulusSet] at hx
        exact abs_le_of_sq_le_sq' (by rw [sq_sqrt (by nlinarith)]; linarith [not_le.mp hy])
          (sqrt_nonneg _)
      have hvol : volume (annulusSlice r₁ r₂ y) ≤ ENNReal.ofReal (2 * b) :=
        (measure_mono (μ := volume) hsub2).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
      exact (ENNReal.toReal_le_of_le_ofReal (by linarith [sqrt_nonneg (r₂ ^ 2 - r₁ ^ 2 / 2)])
        hvol).trans (le_max_right _ _)
  have hf_eq : ∀ y, (∫ x, annulusPDF r₁ r₂ x y) =
      volume.real (annulusSlice r₁ r₂ y) / annulusArea r₁ r₂ := fun y ↦ by
    simp_rw [annulusPDF_swap r₁ r₂ _ y]; exact integral_annulusPDF_slice r₁ r₂ y
  have hf_nn : ∀ y, 0 ≤ ∫ x, annulusPDF r₁ r₂ x y :=
    fun y ↦ integral_nonneg fun x ↦ annulusPDF_nonneg hr₁.le hr₁₂ x y
  have hf_le : ∀ y, (∫ x, annulusPDF r₁ r₂ x y) ≤ M / annulusArea r₁ r₂ :=
    fun y ↦ (hf_eq y).symm ▸ div_le_div_of_nonneg_right (hslice_le y) hA.le
  have hint_mono : (∫ y, (∫ x, annulusPDF r₁ r₂ x y) ^ 2) ≤ (M / annulusArea r₁ r₂) * 1 := by
    refine (integral_mono (integrable_marginal_sq_annulus hr₁ hr₁₂)
      (hbiv.integrable_marginal_snd.const_mul _) fun y ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hf_le y) (hf_nn y)).trans_eq ?_
    rw [integral_const_mul]; simp_rw [annulusPDF_swap r₁ r₂ _ _]
    rw [hbiv.iterated_integral_eq_one]
  exact (hint_mono.trans_eq (mul_one _)).trans_lt (div_lt_div_of_pos_right hM_lt hA)

/-- Exact conditional prediction rate `condPredRate (annulusPDF r₁ r₂) = 2 * r₂ / annulusArea r₁ r₂`
for $0 < r_1 < r_2$. -/
theorem condPredRate_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    condPredRate (annulusPDF r₁ r₂) = 2 * r₂ / annulusArea r₁ r₂ := by
  rw [condPredRate_eq_integral]
  exact integral_condPredictionRate_annulus hr₁ hr₁₂

/-- For $0 < r_1 < r_2$, the marginal prediction rate `marginalPredRateY (annulusPDF r₁ r₂)` is
strictly positive. -/
theorem marginalPredRateY_annulus_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    0 < marginalPredRateY (annulusPDF r₁ r₂) := by
  let a : ℝ := (r₁ + r₂) / 2
  have ha1 : r₁ < a := by dsimp [a]; linarith
  have ha2 : a < r₂ := by dsimp [a]; linarith
  have hb_sq_pos : 0 < r₂ ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) ha2)
  let b : ℝ := √(r₂ ^ 2 - a ^ 2)
  have hb_pos : 0 < b := sqrt_pos.mpr hb_sq_pos
  have hA_pos : 0 < annulusArea r₁ r₂ := annulusArea_pos hr₁.le hr₁₂
  let c : ℝ := (a - r₁) / annulusArea r₁ r₂
  have hc_pos : 0 < c := div_pos (sub_pos.mpr ha1) hA_pos
  have hlow : ∀ y ∈ Ioo 0 b, c ^ 2 ≤ (∫ x, annulusPDF r₁ r₂ x y) ^ 2 := by
    intro y ⟨hy0, hyb⟩
    have hsub : Ioo r₁ a ⊆ annulusSlice r₁ r₂ y := by
      intro x ⟨hx1, hx2⟩
      rw [mem_annulusSlice, mem_annulusSet]
      have hy_sq : y ^ 2 < r₂ ^ 2 - a ^ 2 :=
        (sq_lt_sq' (by linarith) hyb).trans_eq (sq_sqrt hb_sq_pos.le)
      have hx_sq1 : r₁ ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hx1
      have hx_sq2 : x ^ 2 < a ^ 2 := sq_lt_sq' (by linarith) hx2
      exact ⟨by nlinarith [sq_nonneg x], by linarith⟩
    have hvol_le : a - r₁ ≤ volume.real (annulusSlice r₁ r₂ y) := by
      have hm : (volume (Ioo r₁ a)).toReal ≤ (volume (annulusSlice r₁ r₂ y)).toReal :=
        ENNReal.toReal_mono (volume_annulusSlice_lt_top r₁ r₂ y).ne (measure_mono hsub)
      rwa [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr ha1).le, ← Measure.real_def] at hm
    have hf_le : c ≤ ∫ x, annulusPDF r₁ r₂ x y := by
      simp_rw [annulusPDF_swap r₁ r₂ _ y]
      rw [integral_annulusPDF_slice]
      exact div_le_div_of_nonneg_right hvol_le hA_pos.le
    exact pow_le_pow_left₀ hc_pos.le hf_le 2
  have hint_sq := integrable_marginal_sq_annulus hr₁ hr₁₂
  have hset_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioo 0 b) volume := by
    refine integrableOn_const ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  rw [marginalPredRateY_eq_integral]
  calc
    0 < b * c ^ 2 := mul_pos hb_pos (sq_pos_of_pos hc_pos)
    _ = ∫ _y in Ioo 0 b, c ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hb_pos.le, sub_zero, smul_eq_mul]
    _ ≤ ∫ y in Ioo 0 b, (∫ x, annulusPDF r₁ r₂ x y) ^ 2 :=
      setIntegral_mono_on hset_int hint_sq.integrableOn measurableSet_Ioo hlow
    _ ≤ ∫ y, (∫ x, annulusPDF r₁ r₂ x y) ^ 2 :=
      setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Strict inequality `marginalPredRateY (annulusPDF r₁ r₂) < condPredRate (annulusPDF r₁ r₂)`
for $0 < r_1 < r_2$. -/
theorem marginalPredRateY_lt_condPredRate_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    marginalPredRateY (annulusPDF r₁ r₂) < condPredRate (annulusPDF r₁ r₂) := by
  rw [marginalPredRateY_eq_integral, condPredRate_annulus hr₁ hr₁₂]
  exact integral_marginal_sq_lt_condPredictionRate hr₁ hr₁₂

/-- For $0 < r_1 < r_2$, the predictive dependence `predep (annulusPDF r₁ r₂)` lies strictly in
$(0, 1)$. -/
theorem predep_annulus_pos_and_lt_one {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    0 < predep (annulusPDF r₁ r₂) ∧ predep (annulusPDF r₁ r₂) < 1 := by
  have hm_pos := marginalPredRateY_annulus_pos hr₁ hr₁₂
  have hlt := marginalPredRateY_lt_condPredRate_annulus hr₁ hr₁₂
  have hc_pos : 0 < condPredRate (annulusPDF r₁ r₂) := hm_pos.trans hlt
  refine ⟨?_, ?_⟩
  · rw [predep_def]
    exact div_pos (sub_pos.mpr hlt) hc_pos
  · rw [predep_eq_one_sub hc_pos.ne']
    linarith [div_pos hm_pos hc_pos]

/-- Symmetry of predictive dependence on the planar annulus: `predepSwap = predep`. -/
theorem predepSwap_annulus_eq_predep (r₁ r₂ : ℝ) :
    predepSwap (annulusPDF r₁ r₂) = predep (annulusPDF r₁ r₂) := by
  rw [predepSwap_def]
  congr 1
  ext y x
  exact annulusPDF_swap r₁ r₂ x y

/-- For $0 < r_1 < r_2$, the extended-real predictive dependence `predepENN (annulusPDF r₁ r₂)`
agrees with `ENNReal.ofReal (predep (annulusPDF r₁ r₂))`. -/
theorem predepENN_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    predepENN (annulusPDF r₁ r₂) = ENNReal.ofReal (predep (annulusPDF r₁ r₂)) := by
  have hint_ym : Integrable (fun y ↦ marginalDensityY (annulusPDF r₁ r₂) y ^ 2) volume := by
    simpa only [marginalDensityY_apply] using integrable_marginal_sq_annulus hr₁ hr₁₂
  have hint_y : ∀ x, Integrable (fun y ↦ condPDF (annulusPDF r₁ r₂) x y ^ 2) volume := fun x ↦ by
    by_cases hx : x ∈ Ioo (-r₂) r₂
    · rw [condPDF_annulus_sq_eq_indicator hr₁ hr₁₂ hx]
      exact (integrableOn_const (volume_annulusSlice_lt_top r₁ r₂ x).ne).integrable_indicator
        (measurableSet_annulusSlice r₁ r₂ x)
    · have hz := integral_annulusPDF_slice_eq_zero_of_notMem hr₁ hr₁₂ hx
      have h0 : (fun y ↦ condPDF (annulusPDF r₁ r₂) x y ^ 2) = 0 := by
        ext y; rw [condPDF_of_integral_eq_zero hz, sq, mul_zero]; rfl
      rw [h0]; exact integrable_zero _ _ _
  have hint_x : Integrable
      (fun x ↦ (∫ y, condPDF (annulusPDF r₁ r₂) x y ^ 2) *
        marginalDensityX (annulusPDF r₁ r₂) x) volume := by
    simp only [marginalDensityX_apply]
    rw [condPredictionRate_integrand_eq hr₁ hr₁₂]
    refine (integrableOn_const ?_).integrable_indicator measurableSet_Ioo
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hc_pos : 0 < condPredRate (annulusPDF r₁ r₂) :=
    (marginalPredRateY_annulus_pos hr₁ hr₁₂).trans
      (marginalPredRateY_lt_condPredRate_annulus hr₁ hr₁₂)
  exact predepENN_eq_ofReal_predep (annulusPDF_nonneg hr₁.le hr₁₂) hint_ym hint_y hint_x hc_pos

/-- Concrete annulus evaluation at $r_1 = \sqrt{3/4}$ and $r_2 = 1$: the annulus area is $\pi / 4$,
Pearson correlation vanishes, independence fails, the conditional prediction rate is $8 / \pi$,
and symmetric predictive dependence `predep` lies strictly in $(0, 1)$. -/
theorem annulus_text_example :
    annulusArea (√(3 / 4)) 1 = π / 4 ∧
      pearsonCorr Prod.fst Prod.snd (annulusMeasure (√(3 / 4)) 1) = 0 ∧
      ¬ IndepFun Prod.fst Prod.snd (annulusMeasure (√(3 / 4)) 1) ∧
      condPredRate (annulusPDF (√(3 / 4)) 1) = 8 / π ∧
      0 < predep (annulusPDF (√(3 / 4)) 1) ∧
      predep (annulusPDF (√(3 / 4)) 1) < 1 ∧
      predepSwap (annulusPDF (√(3 / 4)) 1) = predep (annulusPDF (√(3 / 4)) 1) := by
  have hr₁ : 0 < √(3 / 4) := sqrt_pos.mpr (by norm_num)
  have hr₁₂ : √(3 / 4) < 1 := (sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq sqrt_one
  have harea : annulusArea (√(3 / 4)) 1 = π / 4 := by
    rw [annulusArea_def, one_pow, sq_sqrt (by norm_num)]; ring
  have hp := predep_annulus_pos_and_lt_one hr₁ hr₁₂
  exact ⟨harea, pearsonCorr_annulus_eq_zero hr₁ hr₁₂, not_indepFun_annulus hr₁ hr₁₂,
    by rw [condPredRate_annulus hr₁ hr₁₂, harea]; ring,
    hp.1, hp.2, predepSwap_annulus_eq_predep _ _⟩

/-- Concrete annulus evaluation at $r_1 = 3/4$ and $r_2 = 1$: the annulus area is $7 \pi / 16$,
Pearson correlation vanishes, independence fails, the conditional prediction rate is $32 / (7 \pi)$,
and symmetric predictive dependence `predep` lies strictly in $(0, 1)$. -/
theorem annulus_figure_example :
    annulusArea (3 / 4) 1 = 7 * π / 16 ∧
      pearsonCorr Prod.fst Prod.snd (annulusMeasure (3 / 4) 1) = 0 ∧
      ¬ IndepFun Prod.fst Prod.snd (annulusMeasure (3 / 4) 1) ∧
      condPredRate (annulusPDF (3 / 4) 1) = 32 / (7 * π) ∧
      0 < predep (annulusPDF (3 / 4) 1) ∧
      predep (annulusPDF (3 / 4) 1) < 1 ∧
      predepSwap (annulusPDF (3 / 4) 1) = predep (annulusPDF (3 / 4) 1) := by
  have hr₁ : (0 : ℝ) < 3 / 4 := by norm_num
  have hr₁₂ : (3 / 4 : ℝ) < 1 := by norm_num
  have harea : annulusArea (3 / 4) 1 = 7 * π / 16 := by rw [annulusArea_def]; ring
  have hp := predep_annulus_pos_and_lt_one hr₁ hr₁₂
  exact ⟨harea, pearsonCorr_annulus_eq_zero hr₁ hr₁₂, not_indepFun_annulus hr₁ hr₁₂,
    by rw [condPredRate_annulus hr₁ hr₁₂, harea]; ring,
    hp.1, hp.2, predepSwap_annulus_eq_predep _ _⟩

end NonIndependenceAndCondPredictionRate

end Papers.arxiv_2501_10815

end
