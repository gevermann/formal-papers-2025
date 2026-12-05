module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClosedFormSemigroup
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2511_03347.AveragingEffective
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Slow-Fast Gibbs Measures, Isometric Lift, and 2D Dirichlet Form

This module formalizes the 2D Gibbs measure $\mu$, the marginal Gibbs measure $\mu_\infty$, the
frozen conditional slice measure $\mu^x$, the isometric lift $\Phi_n \colon L^2(\mu_\infty) \to
L^2(\mu)$, and the weighted 2D slow-fast Dirichlet form $(E_n, D(E_n))$ (with completeness and
density of $C_c^\infty(\mathbb{R}^2)$) from Section 4.3 of Ayala,
Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms.

## Main declarations

* **Gibbs measures and isometric projection**: `gibbs2DMeasure`, `marginalGibbsMeasure`,
  `conditionalSliceMeasure`, `isFiniteMeasure_gibbs2DMeasure`,
  `isProbabilityMeasure_gibbs2DMeasure`, `measurePreserving_fst_gibbs2D`,
  `isFiniteMeasure_marginalGibbsMeasure`, `isProbabilityMeasure_marginalGibbsMeasure`,
  `isProbabilityMeasure_conditionalSliceMeasure`, `liftEmbedding`, `liftEmbedding_ae_eq`,
  `liftEmbedding_ae_eq_volume`.
* **Weighted 2D Dirichlet form**: `slowFastDirichletForm`,
  `mem_slowFastDirichletForm_domain_iff`, `slowFastDirichletForm_bilinear_eq`,
  `contDiff_hasCompactSupport_mem_slowFastDirichletForm_domain`,
  `dense_slowFastDirichletForm_domain`.

## Source correspondence

Corresponds to `main.tex` lines `788-884` (§4.3), continuing into `AveragingMoscoConvergence`.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 4.3.1: Gibbs Measures, Disintegration, and Isometric Projection -/

/-- Two-dimensional Gibbs measure $\mu(dx\,dy) = Z_V^{-1} \exp(-V(x, y))\,dx\,dy$. -/
noncomputable def gibbs2DMeasure (V : ℝ → ℝ → ℝ) (Z_V : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)))

/-- Definitional equality for `gibbs2DMeasure`. -/
theorem gibbs2DMeasure_def (V : ℝ → ℝ → ℝ) (Z_V : ℝ) :
    gibbs2DMeasure V Z_V =
      volume.withDensity (fun p ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) := by rfl

/-- Marginal Gibbs measure $\mu_\infty(dx) = Z_V^{-1} Z_V(x)\,dx$. -/
noncomputable def marginalGibbsMeasure (V : ℝ → ℝ → ℝ) (Z_V : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x))

/-- Definitional equality for `marginalGibbsMeasure`. -/
theorem marginalGibbsMeasure_def (V : ℝ → ℝ → ℝ) (Z_V : ℝ) :
    marginalGibbsMeasure V Z_V =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x)) := by rfl

/-- Frozen conditional Gibbs slice measure $\mu^x(dy) = Z_V(x)^{-1} \exp(-V(x, y))\,dy$. -/
noncomputable def conditionalSliceMeasure (V : ℝ → ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun y ↦ ENNReal.ofReal ((marginalPartitionZ V x)⁻¹ * Real.exp (-V x y)))

/-- Definitional equality for `conditionalSliceMeasure`. -/
theorem conditionalSliceMeasure_def (V : ℝ → ℝ → ℝ) (x : ℝ) :
    conditionalSliceMeasure V x = volume.withDensity
      (fun y ↦ ENNReal.ofReal ((marginalPartitionZ V x)⁻¹ * Real.exp (-V x y))) := by rfl

private lemma integrable_exp_neg_of_confining {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-V p.1 p.2)) volume := by
  simpa using (isSlowFastConfining_iff V).mp hV |>.2.1 1 one_pos

private lemma measurable_gibbs2DDensity (V : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
  (ENNReal.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg))).measurable

private lemma measurable_marginalPartitionZ {V : ℝ → ℝ → ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) :
    Measurable (marginalPartitionZ V) := by
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-V p.1 p.2)) :=
    (Real.continuous_exp.comp hV_cont.neg).stronglyMeasurable
  exact by simpa [marginalPartitionZ_def] using
    (hsm.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private lemma measurable_marginalGibbsDensity {V : ℝ → ℝ → ℝ} (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) :
    Measurable (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x)) :=
  (measurable_const.mul (measurable_marginalPartitionZ hV_cont)).ennreal_ofReal

private lemma measurable_conditionalSliceDensity {V : ℝ → ℝ → ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (x : ℝ) :
    Measurable (fun y ↦ ENNReal.ofReal ((marginalPartitionZ V x)⁻¹ * Real.exp (-V x y))) :=
  (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
    (hV_cont.comp (continuous_const.prodMk continuous_id)).neg))).measurable

private lemma isLocallyFiniteMeasure_gibbs2DMeasure {V : ℝ → ℝ → ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (Z_V : ℝ) :
    IsLocallyFiniteMeasure (gibbs2DMeasure V Z_V) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨q, _, hqmax⟩ := (isCompact_closedBall p 1).exists_isMaxOn
    ⟨p, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).continuousOn
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, ?_⟩
  rw [gibbs2DMeasure_def, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  have hle : ∫⁻ x in Metric.ball p 1,
      ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x.1 x.2)) ∂volume ≤
      ∫⁻ _ in Metric.ball p 1, ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V q.1 q.2)) ∂volume :=
    setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
      (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hqmax (Metric.ball_subset_closedBall hx)))
  rw [setLIntegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

/-- Under `IsSlowFastConfining V`, `gibbs2DMeasure V Z_V` is a finite measure. -/
theorem isFiniteMeasure_gibbs2DMeasure {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V) (Z_V : ℝ) :
    IsFiniteMeasure (gibbs2DMeasure V Z_V) := by
  constructor
  rw [gibbs2DMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := (integrable_exp_neg_of_confining hV).const_mul |Z_V⁻¹|
  have hle : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) ∂volume) ≤
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|Z_V⁻¹| * Real.exp (-V p.1 p.2)) ∂volume := by
    refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- When normalized by $Z_V = \int_{\mathbb{R}^2} \exp(-V(x, y))\,dx\,dy$, `gibbs2DMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_gibbs2DMeasure {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V) :
    IsProbabilityMeasure (gibbs2DMeasure V (∫ p : ℝ × ℝ, Real.exp (-V p.1 p.2))) := by
  let Z_V : ℝ := ∫ p : ℝ × ℝ, Real.exp (-V p.1 p.2)
  have hZ : 0 < Z_V := by simpa [Z_V] using hV.globalPartitionZ_pos (β := 1) one_pos
  have hint := integrable_exp_neg_of_confining hV
  constructor
  rw [gibbs2DMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul Z_V⁻¹)
      (ae_of_all _ fun p ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Projection onto the slow coordinate `Prod.fst` is measure-preserving from `gibbs2DMeasure` to
`marginalGibbsMeasure`. -/
theorem measurePreserving_fst_gibbs2D {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V) (Z_V : ℝ) :
    MeasurePreserving Prod.fst (gibbs2DMeasure V Z_V) (marginalGibbsMeasure V Z_V) := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  refine ⟨measurable_fst, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_fst hs, gibbs2DMeasure_def, marginalGibbsMeasure_def,
    withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [hvol]
  have hind : (fun p : ℝ × ℝ ↦ (Prod.fst ⁻¹' s).indicator
      (fun q ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V q.1 q.2))) p) =
      fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) := by
    ext p
    by_cases hp : p.1 ∈ s <;> simp [hp]
  have hm : Measurable (fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
      ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
    ((measurable_one.indicator hs).comp measurable_fst).mul
      (measurable_gibbs2DDensity V Z_V hV_cont)
  rw [hind, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, one_mul]
    by_cases hZ : 0 < Z_V
    · have hint : Integrable (fun y : ℝ ↦ Z_V⁻¹ * Real.exp (-V x y)) volume :=
        (((isSlowFastConfining_iff V).mp hV).2.2 x).const_mul Z_V⁻¹
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
        integral_const_mul, marginalPartitionZ_apply]
    · have hle : Z_V⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hZ)
      have h0 : ∀ y, ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x y)) = 0 := fun y ↦
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le)
      have h0' : ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hle
          (marginalPartitionZ_nonneg V x))
      simp only [h0, lintegral_zero, h0']
  · simp [hx]

/-- Under `IsSlowFastConfining V`, `marginalGibbsMeasure V Z_V` is a finite measure. -/
theorem isFiniteMeasure_marginalGibbsMeasure {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    (Z_V : ℝ) : IsFiniteMeasure (marginalGibbsMeasure V Z_V) := by
  have := isFiniteMeasure_gibbs2DMeasure hV Z_V
  rw [← (measurePreserving_fst_gibbs2D hV Z_V).map_eq]
  infer_instance

/-- When normalized by $Z_V = \int_{\mathbb{R}^2} \exp(-V(x, y))\,dx\,dy$,
`marginalGibbsMeasure` is a probability measure. -/
theorem isProbabilityMeasure_marginalGibbsMeasure {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V) :
    IsProbabilityMeasure (marginalGibbsMeasure V (∫ p : ℝ × ℝ, Real.exp (-V p.1 p.2))) := by
  have := isProbabilityMeasure_gibbs2DMeasure hV
  rw [← (measurePreserving_fst_gibbs2D hV _).map_eq]
  infer_instance

/-- Under `IsSlowFastConfining V`, each frozen fast slice `conditionalSliceMeasure V x` is a
probability measure. -/
theorem isProbabilityMeasure_conditionalSliceMeasure {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    (x : ℝ) : IsProbabilityMeasure (conditionalSliceMeasure V x) := by
  have hZ := hV.marginalPartitionZ_pos x
  have hint := ((isSlowFastConfining_iff V).mp hV).2.2 x
  constructor
  rw [conditionalSliceMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (marginalPartitionZ V x)⁻¹)
      (ae_of_all _ fun y ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
    integral_const_mul, ← marginalPartitionZ_apply V x, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- `gibbs2DMeasure V Z_V` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem gibbs2DMeasure_absolutelyContinuous_volume (V : ℝ → ℝ → ℝ) (Z_V : ℝ) :
    gibbs2DMeasure V Z_V ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- For continuous $V$ and $Z_V > 0$, Lebesgue `volume` is absolutely continuous with respect to
`gibbs2DMeasure V Z_V`. -/
theorem volume_absolutelyContinuous_gibbs2DMeasure {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    (volume : Measure (ℝ × ℝ)) ≪ gibbs2DMeasure V Z_V := by
  rw [gibbs2DMeasure_def]
  refine withDensity_absolutelyContinuous' (measurable_gibbs2DDensity V Z_V hV_cont).aemeasurable ?_
  exact ae_of_all _ fun p ↦ (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ)
    (Real.exp_pos _))).ne'

/-- `marginalGibbsMeasure V Z_V` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem marginalGibbsMeasure_absolutelyContinuous_volume (V : ℝ → ℝ → ℝ) (Z_V : ℝ) :
    marginalGibbsMeasure V Z_V ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Under `IsSlowFastConfining V` and $Z_V > 0$, Lebesgue `volume` is absolutely continuous with
respect to `marginalGibbsMeasure V Z_V`. -/
theorem volume_absolutelyContinuous_marginalGibbsMeasure {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) :
    (volume : Measure ℝ) ≪ marginalGibbsMeasure V Z_V := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  rw [marginalGibbsMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_marginalGibbsDensity Z_V hV_cont).aemeasurable ?_
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ)
    (hV.marginalPartitionZ_pos x))).ne'

/-- `conditionalSliceMeasure V x` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem conditionalSliceMeasure_absolutelyContinuous_volume (V : ℝ → ℝ → ℝ) (x : ℝ) :
    conditionalSliceMeasure V x ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Under `IsSlowFastConfining V`, Lebesgue `volume` is absolutely continuous with respect to
`conditionalSliceMeasure V x`. -/
theorem volume_absolutelyContinuous_conditionalSliceMeasure {V : ℝ → ℝ → ℝ}
    (hV : IsSlowFastConfining V) (x : ℝ) :
    (volume : Measure ℝ) ≪ conditionalSliceMeasure V x := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  have hZ := hV.marginalPartitionZ_pos x
  rw [conditionalSliceMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_conditionalSliceDensity hV_cont x).aemeasurable ?_
  exact ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ)
    (Real.exp_pos _))).ne'

/-- Isometric pullback embedding $\Phi_n \colon L^2(\mathbb{R}, \mu_\infty) \to
L^2(\mathbb{R}^2, \mu)$, $(\Phi_n f)(x, y) = f(x)$. -/
noncomputable def liftEmbedding (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V) :
    Lp ℝ 2 (marginalGibbsMeasure V Z_V) →ₗᵢ[ℝ] Lp ℝ 2 (gibbs2DMeasure V Z_V) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_gibbs2D hV Z_V)

/-- Definitional equality for `liftEmbedding`. -/
theorem liftEmbedding_def (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V) :
    liftEmbedding V Z_V hV =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
        (measurePreserving_fst_gibbs2D hV Z_V) := by rfl

/-- Almost-everywhere evaluation of `liftEmbedding` with respect to `gibbs2DMeasure`. -/
theorem liftEmbedding_ae_eq (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V)
    (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :
    (liftEmbedding V Z_V hV f : ℝ × ℝ → ℝ) =ᵐ[gibbs2DMeasure V Z_V] fun p ↦ f p.1 := by
  rw [liftEmbedding_def]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_fst_gibbs2D hV Z_V)

/-- Almost-everywhere evaluation of `liftEmbedding` with respect to Lebesgue `volume`. -/
theorem liftEmbedding_ae_eq_volume {V : ℝ → ℝ → ℝ} {Z_V : ℝ} (hV : IsSlowFastConfining V)
    (hZ : 0 < Z_V) (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :
    (liftEmbedding V Z_V hV f : ℝ × ℝ → ℝ) =ᵐ[volume] fun p ↦ f p.1 :=
  (volume_absolutelyContinuous_gibbs2DMeasure ((isSlowFastConfining_iff V).mp hV).1.continuous
    hZ).ae_eq (liftEmbedding_ae_eq V Z_V hV f)

/-! ### Section 4.3.2: Weighted Sobolev Dirichlet Forms, Completeness, and Density -/

private lemma iSup_ball_nat_eq_top (E : Type*) [NormedAddCommGroup E] :
    (⨆ R : ℕ, (⟨Metric.ball (0 : E) ((R : ℝ) + 1), Metric.isOpen_ball⟩ : Opens E)) = ⊤ := by
  apply SetLike.coe_injective
  rw [Opens.coe_iSup, Opens.coe_top, eq_univ_iff_forall]
  intro x
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨R, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩

private lemma locallyIntegrable_of_forall_ball {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {f : E → ℝ}
    (hball : ∀ R : ℕ, IntegrableOn f (Metric.ball (0 : E) ((R : ℝ) + 1)) volume) :
    LocallyIntegrable f volume := by
  intro x
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.ball (0 : E) ((R : ℝ) + 1) :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
  exact ⟨Metric.ball (0 : E) ((R : ℝ) + 1), Metric.isOpen_ball.mem_nhds hx, hball R⟩

private lemma measure_restrict_ball_le_smul_withDensity {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B)
    {c : ℝ} (hc : 0 < c) (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x) :
    volume.restrict B ≤ (ENNReal.ofReal c)⁻¹ • (volume.withDensity w) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'),
    ← lintegral_indicator_one (hs.inter hBm), ← lintegral_indicator hs]
  refine lintegral_mono_ae ?_
  have hw' := ae_imp_of_ae_restrict hw
  filter_upwards [hw'] with x hx
  by_cases hxs : x ∈ s
  · by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem (Set.mem_inter hxs hxB),
        Set.indicator_of_mem hxs, Pi.one_apply]
      rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hx hxB) _
    · simp [hxs, hxB]
  · simp [hxs]

private lemma memLp_restrict_and_tendsto_lintegral_enorm_sub {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B)
    (hBfin : volume B < ⊤) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x) :
    (∀ u : E → ℝ, MemLp u 2 (volume.withDensity w) →
      IntegrableOn u B volume ∧
      ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤
        ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w)) := by
  intro u hu
  have hmeas_le := measure_restrict_ball_le_smul_withDensity hBm hc hw
  have hc_ne_top : (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hu2 : MemLp u 2 (volume.restrict B) :=
    (hu.smul_measure hc_ne_top).mono_measure hmeas_le
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin⟩
  have hu1 : MemLp u 1 (volume.restrict B) := hu2.mono_exponent one_le_two
  refine ⟨memLp_one_iff_integrable.mp hu1, ?_⟩
  have h1 : ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤ eLpNorm u 1 (volume.restrict B) :=
    lintegral_eNorm_le_eLpNorm_one
  have h2 : eLpNorm u 1 (volume.restrict B) ≤
      eLpNorm u 2 (volume.restrict B) * (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hu2.aestronglyMeasurable
  have h3 : (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) = (volume B) ^ (1 / 2 : ℝ) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; norm_num
  rw [h3] at h2
  have h4 : eLpNorm u 2 (volume.restrict B) ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w) := by
    have hm := eLpNorm_mono_measure u hmeas_le (p := 2)
    have hs := eLpNorm_smul_measure_le (ENNReal.ofReal c)⁻¹ u 2 (volume.withDensity w)
    have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, smul_eq_mul] at hs
    exact hm.trans hs
  calc ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤ eLpNorm u 1 (volume.restrict B) := h1
    _ ≤ eLpNorm u 2 (volume.restrict B) * (volume B) ^ (1 / 2 : ℝ) := h2
    _ ≤ (((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w)) *
          (volume B) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w) := by ring

private lemma tendsto_lintegral_enorm_sub_of_tendsto_lp {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B)
    (hBfin : volume B < ⊤) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x)
    {u : ℕ → E → ℝ} {u₀ : E → ℝ}
    (hu : ∀ k, MemLp (u k - u₀) 2 (volume.withDensity w))
    (hlim : Tendsto (fun k ↦ eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in B, ‖u k x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
  let K : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)
  have hle : ∀ k, ∫⁻ x in B, ‖u k x - u₀ x‖ₑ ∂volume ≤
      K * eLpNorm (u k - u₀) 2 (volume.withDensity w) := fun k ↦
    (memLp_restrict_and_tendsto_lintegral_enorm_sub hBm hBfin hc hw (u k - u₀) (hu k)).2
  have hK : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne
  have hK0 : Tendsto (fun k ↦ K * eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK0 (fun _ ↦ by positivity) hle

private lemma hasWeakLineDerivOn_of_contDiff_hasCompactSupport_2D {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (_hφc : HasCompactSupport φ) (v : ℝ × ℝ) :
    HasWeakLineDerivOn volume ⊤ φ (fun p ↦ lineDeriv ℝ φ p v) v := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hdiff : ∀ p ∈ ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)),
      HasLineDerivAt ℝ φ (lineDeriv ℝ φ p v) p v := fun p _ ↦
    ((hφ.differentiable (by simp) p).lineDifferentiableAt).hasLineDerivAt
  have hcont : Continuous (fun p ↦ lineDeriv ℝ φ p v) := by
    have heq : (fun p ↦ lineDeriv ℝ φ p v) = fun p ↦ fderiv ℝ φ p v :=
      funext fun p ↦ ((hφ.differentiable (by simp) p).lineDeriv_eq_fderiv)
    rw [heq]
    exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hφ.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hcont.locallyIntegrable.locallyIntegrableOn _) hdiff

private lemma hasCompactSupport_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφc : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ φ x v) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦ ?_
  by_contra hnot
  exact hx (TauCeti.lineDeriv_of_notMem_tsupport hnot v)

private lemma hasWeakLineDerivOn_of_contDiff_hasCompactSupport_1D {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    HasWeakLineDerivOn volume ⊤ φ (deriv φ) 1 := by
  have hdiff : ∀ x ∈ ((⊤ : Opens ℝ) : Set ℝ), HasLineDerivAt ℝ φ (deriv φ x) x 1 := fun x _ ↦ by
    rw [← TauCeti.lineDeriv_one (f := φ) (x := x)]
    exact ((hφ.differentiable (by simp) x).lineDifferentiableAt).hasLineDerivAt
  have hcont : Continuous (deriv φ) := by
    have heq : deriv φ = fun x ↦ fderiv ℝ φ x 1 :=
      funext fun x ↦ (TauCeti.lineDeriv_one (f := φ) (x := x)).symm.trans
        ((hφ.differentiable (by simp) x).lineDeriv_eq_fderiv)
    rw [heq]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hφ.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hcont.locallyIntegrable.locallyIntegrableOn _) hdiff

private noncomputable def slowFastSubmodule (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    Submodule ℝ (Lp ℝ 2 (gibbs2DMeasure V Z_V)) where
  carrier := {F : Lp ℝ 2 (gibbs2DMeasure V Z_V) | ∃ dxF dyF : ℝ × ℝ → ℝ,
    HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0) ∧
    HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1) ∧
    MemLp (fun p ↦ σ₁ p.1 p.2 * dxF p) 2 (gibbs2DMeasure V Z_V) ∧
    MemLp (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p) 2 (gibbs2DMeasure V Z_V)}
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · exact hasWeakLineDerivOn_zero.congr_ae (ae_restrict_of_ae
        ((volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_zero ℝ 2 (gibbs2DMeasure V Z_V)).symm))
    · exact hasWeakLineDerivOn_zero.congr_ae (ae_restrict_of_ae
        ((volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_zero ℝ 2 (gibbs2DMeasure V Z_V)).symm))
    · simp
    · simp
  add_mem' := by
    rintro F G ⟨dxF, dyF, hFx, hFy, hmxF, hmyF⟩ ⟨dxG, dyG, hGx, hGy, hmxG, hmyG⟩
    have hae : (F : ℝ × ℝ → ℝ) + (G : ℝ × ℝ → ℝ) =ᵐ[volume] ((F + G : Lp ℝ 2 _) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_add F G).symm
    refine ⟨dxF + dxG, dyF + dyG, (hFx.add hGx).congr_ae (ae_restrict_of_ae hae),
      (hFy.add hGy).congr_ae (ae_restrict_of_ae hae), ?_, ?_⟩
    · have heq : (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * (dxF + dxG) p) =
          (fun p ↦ σ₁ p.1 p.2 * dxF p) + (fun p ↦ σ₁ p.1 p.2 * dxG p) :=
        funext fun p ↦ by simp [mul_add]
      rw [heq]; exact hmxF.add hmxG
    · have heq : (fun p : ℝ × ℝ ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * (dyF + dyG) p) =
          (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p) +
            (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyG p) :=
        funext fun p ↦ by simp [mul_add]
      rw [heq]; exact hmyF.add hmyG
  smul_mem' := by
    rintro c F ⟨dxF, dyF, hFx, hFy, hmxF, hmyF⟩
    have hae : c • (F : ℝ × ℝ → ℝ) =ᵐ[volume] ((c • F : Lp ℝ 2 _) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_smul c F).symm
    refine ⟨c • dxF, c • dyF, (hFx.const_smul c).congr_ae (ae_restrict_of_ae hae),
      (hFy.const_smul c).congr_ae (ae_restrict_of_ae hae), ?_, ?_⟩
    · have heq : (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * (c • dxF) p) =
          c • (fun p ↦ σ₁ p.1 p.2 * dxF p) := funext fun p ↦ by simp [smul_eq_mul]; ring
      rw [heq]; exact hmxF.const_smul c
    · have heq : (fun p : ℝ × ℝ ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * (c • dyF) p) =
          c • (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p) :=
        funext fun p ↦ by simp [smul_eq_mul]; ring
      rw [heq]; exact hmyF.const_smul c

private lemma slowFastSubmodule_eq_ae_deriv {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    {F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ} {dxF dyF : ℝ × ℝ → ℝ}
    (hFx : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0))
    (hFy : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1)) :
    (F.2.choose =ᵐ[volume] dxF ∧ F.2.choose_spec.choose =ᵐ[volume] dyF) := by
  have hx0 := F.2.choose_spec.choose_spec.1.ae_eq hFx
  have hy0 := F.2.choose_spec.choose_spec.2.1.ae_eq hFy
  simp only [Opens.coe_top, Measure.restrict_univ] at hx0 hy0
  exact ⟨hx0, hy0⟩

private noncomputable def slowFastGradXFun (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : Lp ℝ 2 (gibbs2DMeasure V Z_V) :=
  F.2.choose_spec.choose_spec.2.2.1.toLp _

private lemma slowFastGradXFun_ae {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) {dxF : ℝ × ℝ → ℝ}
    (hFx : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0)) :
    (slowFastGradXFun n V σ₁ σ₂ Z_V hV_cont hZ F : ℝ × ℝ → ℝ) =ᵐ[volume]
      fun p ↦ σ₁ p.1 p.2 * dxF p := by
  have huniq := F.2.choose_spec.choose_spec.1.ae_eq hFx
  simp only [Opens.coe_top, Measure.restrict_univ] at huniq
  have hcoe := (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
    F.2.choose_spec.choose_spec.2.2.1.coeFn_toLp
  filter_upwards [hcoe, huniq] with p hp hdx
  change (F.2.choose_spec.choose_spec.2.2.1.toLp _ : ℝ × ℝ → ℝ) p = _ at hp
  rw [slowFastGradXFun, hp, hdx]

private noncomputable def slowFastGradX (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ] Lp ℝ 2 (gibbs2DMeasure V Z_V) where
  toFun := slowFastGradXFun n V σ₁ σ₂ Z_V hV_cont hZ
  map_add' F G := by
    have hFx := F.2.choose_spec.choose_spec.1
    have hGx := G.2.choose_spec.choose_spec.1
    have hae0 : (F.1 : ℝ × ℝ → ℝ) + (G.1 : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((F.1 + G.1 : Lp ℝ 2 (gibbs2DMeasure V Z_V)) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_add F.1 G.1).symm
    have hae : (F : ℝ × ℝ → ℝ) + (G : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((F + G : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : ℝ × ℝ → ℝ) := by
      simpa only [Submodule.coe_add] using hae0
    have hadd := (hFx.add hGx).congr_ae (ae_restrict_of_ae hae)
    have hFG := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradXFun_ae (F + G) hadd)
    have hF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradXFun_ae F hFx)
    have hG := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradXFun_ae G hGx)
    apply Lp.ext
    filter_upwards [hFG,
      Lp.coeFn_add (slowFastGradXFun n V σ₁ σ₂ Z_V hV_cont hZ F)
        (slowFastGradXFun n V σ₁ σ₂ Z_V hV_cont hZ G),
      hF, hG] with p hpFG haddLp hpF hpG
    rw [hpFG, haddLp]
    simp only [Pi.add_apply, hpF, hpG, mul_add]
  map_smul' c F := by
    have hFx := F.2.choose_spec.choose_spec.1
    have hae0 : c • (F.1 : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((c • F.1 : Lp ℝ 2 (gibbs2DMeasure V Z_V)) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_smul c F.1).symm
    have hae : c • (F : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((c • F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : ℝ × ℝ → ℝ) := by
      simpa only [Submodule.coe_smul] using hae0
    have hsm := (hFx.const_smul c).congr_ae (ae_restrict_of_ae hae)
    have hcF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradXFun_ae (c • F) hsm)
    have hF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradXFun_ae F hFx)
    apply Lp.ext
    filter_upwards [hcF, Lp.coeFn_smul c (slowFastGradXFun n V σ₁ σ₂ Z_V hV_cont hZ F),
      hF] with p hpcF hsmLp hpF
    rw [RingHom.id_apply, hpcF, hsmLp]
    simp only [Pi.smul_apply, smul_eq_mul, hpF]
    ring

private noncomputable def slowFastGradYFun (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : Lp ℝ 2 (gibbs2DMeasure V Z_V) :=
  F.2.choose_spec.choose_spec.2.2.2.toLp _

private lemma slowFastGradYFun_ae {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) {dyF : ℝ × ℝ → ℝ}
    (hFy : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1)) :
    (slowFastGradYFun n V σ₁ σ₂ Z_V hV_cont hZ F : ℝ × ℝ → ℝ) =ᵐ[volume]
      fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p := by
  have huniq := F.2.choose_spec.choose_spec.2.1.ae_eq hFy
  simp only [Opens.coe_top, Measure.restrict_univ] at huniq
  have hcoe := (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
    F.2.choose_spec.choose_spec.2.2.2.coeFn_toLp
  filter_upwards [hcoe, huniq] with p hp hdy
  change (F.2.choose_spec.choose_spec.2.2.2.toLp _ : ℝ × ℝ → ℝ) p = _ at hp
  rw [slowFastGradYFun, hp, hdy]

private noncomputable def slowFastGradY (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ] Lp ℝ 2 (gibbs2DMeasure V Z_V) where
  toFun := slowFastGradYFun n V σ₁ σ₂ Z_V hV_cont hZ
  map_add' F G := by
    have hFy := F.2.choose_spec.choose_spec.2.1
    have hGy := G.2.choose_spec.choose_spec.2.1
    have hae0 : (F.1 : ℝ × ℝ → ℝ) + (G.1 : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((F.1 + G.1 : Lp ℝ 2 (gibbs2DMeasure V Z_V)) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_add F.1 G.1).symm
    have hae : (F : ℝ × ℝ → ℝ) + (G : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((F + G : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : ℝ × ℝ → ℝ) := by
      simpa only [Submodule.coe_add] using hae0
    have hadd := (hFy.add hGy).congr_ae (ae_restrict_of_ae hae)
    have hFG := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradYFun_ae (F + G) hadd)
    have hF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradYFun_ae F hFy)
    have hG := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradYFun_ae G hGy)
    apply Lp.ext
    filter_upwards [hFG,
      Lp.coeFn_add (slowFastGradYFun n V σ₁ σ₂ Z_V hV_cont hZ F)
        (slowFastGradYFun n V σ₁ σ₂ Z_V hV_cont hZ G),
      hF, hG] with p hpFG haddLp hpF hpG
    rw [hpFG, haddLp]
    simp only [Pi.add_apply, hpF, hpG, mul_add]
  map_smul' c F := by
    have hFy := F.2.choose_spec.choose_spec.2.1
    have hae0 : c • (F.1 : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((c • F.1 : Lp ℝ 2 (gibbs2DMeasure V Z_V)) : ℝ × ℝ → ℝ) :=
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq (Lp.coeFn_smul c F.1).symm
    have hae : c • (F : ℝ × ℝ → ℝ) =ᵐ[volume]
        ((c • F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) : ℝ × ℝ → ℝ) := by
      simpa only [Submodule.coe_smul] using hae0
    have hsm := (hFy.const_smul c).congr_ae (ae_restrict_of_ae hae)
    have hcF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradYFun_ae (c • F) hsm)
    have hF := (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq (slowFastGradYFun_ae F hFy)
    apply Lp.ext
    filter_upwards [hcF, Lp.coeFn_smul c (slowFastGradYFun n V σ₁ σ₂ Z_V hV_cont hZ F),
      hF] with p hpcF hsmLp hpF
    rw [RingHom.id_apply, hpcF, hsmLp]
    simp only [Pi.smul_apply, smul_eq_mul, hpF]
    ring

private lemma slowFastGradX_eq_toLp {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) {dxF : ℝ × ℝ → ℝ}
    (hFx : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0)) :
    (slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F : ℝ × ℝ → ℝ) =ᵐ[volume]
      fun p ↦ σ₁ p.1 p.2 * dxF p :=
  slowFastGradXFun_ae F hFx

private lemma slowFastGradY_eq_toLp {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    (F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ) {dyF : ℝ × ℝ → ℝ}
    (hFy : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1)) :
    (slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F : ℝ × ℝ → ℝ) =ᵐ[volume]
      fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p :=
  slowFastGradYFun_ae F hFy

private noncomputable def slowFastBilin (n : ℕ) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ]
      slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F G ↦
      ⟪slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F,
        slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ G⟫_ℝ +
      ⟪slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F,
        slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ G⟫_ℝ)
    (fun F₁ F₂ G ↦ by simp only [map_add, inner_add_left]; ring)
    (fun c F G ↦ by simp only [map_smul, real_inner_smul_left]; ring)
    (fun F G₁ G₂ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun c F G ↦ by simp only [map_smul, real_inner_smul_right]; ring)

private lemma slowFast_weakLineDeriv_limit {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    {w : ℝ × ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ p, 0 < w p) (v : ℝ × ℝ)
    {u : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {f₀ : Lp ℝ 2 (gibbs2DMeasure V Z_V)}
    (hu : Tendsto u atTop (𝓝 f₀)) {du : ℕ → ℝ × ℝ → ℝ}
    (hdu_weak : ∀ m, HasWeakLineDerivOn volume ⊤ (u m : ℝ × ℝ → ℝ) (du m) v)
    {gSeq : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {g₀ : Lp ℝ 2 (gibbs2DMeasure V Z_V)}
    (hg : Tendsto gSeq atTop (𝓝 g₀))
    (hg_eq : ∀ m, (gSeq m : ℝ × ℝ → ℝ) =ᵐ[volume] fun p ↦ w p * du m p) :
    HasWeakLineDerivOn volume ⊤ (f₀ : ℝ × ℝ → ℝ) (fun p ↦ g₀ p * (w p)⁻¹) v := by
  let d₀ : ℝ × ℝ → ℝ := fun p ↦ g₀ p * (w p)⁻¹
  have hd_meas : AEStronglyMeasurable d₀ volume :=
    ((Lp.aestronglyMeasurable g₀).mono_ac
      (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ)).mul
        (hw_cont.inv₀ fun p ↦ (hw_pos p).ne').aestronglyMeasurable
  have hball : ∀ R : ℕ,
      HasWeakLineDerivOn volume ⟨Metric.ball 0 ((R : ℝ) + 1), Metric.isOpen_ball⟩
        (f₀ : ℝ × ℝ → ℝ) d₀ v := fun R ↦ by
    have hK := isCompact_closedBall (0 : ℝ × ℝ) ((R : ℝ) + 1)
    have hne : (Metric.closedBall (0 : ℝ × ℝ) ((R : ℝ) + 1)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨pV, _, hpVmin⟩ := hK.exists_isMinOn hne
      (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).continuousOn
    obtain ⟨pw, _, hpwmin⟩ := hK.exists_isMinOn hne hw_cont.continuousOn
    let cV : ℝ := Z_V⁻¹ * Real.exp (-V pV.1 pV.2)
    let cw : ℝ := w pw
    have hcV : 0 < cV := mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
    have hcw : 0 < cw := hw_pos pw
    let B : Set (ℝ × ℝ) := Metric.ball 0 ((R : ℝ) + 1)
    have hw_meas : ∀ᵐ p ∂(volume.restrict B),
        ENNReal.ofReal cV ≤ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun p hp ↦
        ENNReal.ofReal_le_ofReal (hpVmin (Metric.ball_subset_closedBall hp))
    have hBfin : volume B < ⊤ := measure_ball_lt_top
    have hf₀_loc : LocallyIntegrableOn (f₀ : ℝ × ℝ → ℝ)
        (⟨B, Metric.isOpen_ball⟩ : Opens (ℝ × ℝ)) volume :=
      ((memLp_restrict_and_tendsto_lintegral_enorm_sub Metric.isOpen_ball.measurableSet hBfin hcV
        hw_meas f₀ (Lp.memLp f₀)).1).locallyIntegrableOn
    have hd_mem : MemLp d₀ 2 (volume.restrict B) := by
      have hg2 : MemLp g₀ 2 (volume.restrict B) := by
        have hle := measure_restrict_ball_le_smul_withDensity Metric.isOpen_ball.measurableSet
          hcV hw_meas
        exact ((Lp.memLp g₀).smul_measure
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne')).mono_measure
          (by simpa [gibbs2DMeasure_def] using hle)
      refine ((hg2.const_mul cw⁻¹).mono hd_meas.restrict ?_)
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
      have hpw_le : cw ≤ w p := hpwmin (Metric.ball_subset_closedBall hp)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hw_pos p), mul_comm,
        Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hcw)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcw hpw_le) (abs_nonneg _)
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin⟩
    have hd_loc : LocallyIntegrableOn d₀ (⟨B, Metric.isOpen_ball⟩ : Opens (ℝ × ℝ)) volume :=
      IntegrableOn.locallyIntegrableOn
        (memLp_one_iff_integrable.mp (hd_mem.mono_exponent one_le_two))
    have hlim_f : Tendsto (fun m ↦ ∫⁻ p in B, ‖(u m : ℝ × ℝ → ℝ) p - f₀ p‖ₑ ∂volume)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun m ↦ eLpNorm ((u m : ℝ × ℝ → ℝ) - (f₀ : ℝ × ℝ → ℝ)) 2
          (gibbs2DMeasure V Z_V)) atTop (𝓝 0) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu
        simpa using hu
      refine tendsto_lintegral_enorm_sub_of_tendsto_lp Metric.isOpen_ball.measurableSet hBfin hcV
        hw_meas (fun m ↦ (Lp.memLp (u m)).sub (Lp.memLp f₀)) ?_
      simpa [gibbs2DMeasure_def] using ht
    have hlim_d : Tendsto (fun m ↦ ∫⁻ p in B, ‖du m p - d₀ p‖ₑ ∂volume) atTop (𝓝 0) := by
      have ht_g : Tendsto (fun m ↦ eLpNorm ((gSeq m : ℝ × ℝ → ℝ) - (g₀ : ℝ × ℝ → ℝ)) 2
          (gibbs2DMeasure V Z_V)) atTop (𝓝 0) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
        simpa using hg
      have ht_B := tendsto_lintegral_enorm_sub_of_tendsto_lp Metric.isOpen_ball.measurableSet hBfin
        hcV hw_meas (fun m ↦ (Lp.memLp (gSeq m)).sub (Lp.memLp g₀))
        (by simpa [gibbs2DMeasure_def] using ht_g)
      have hmono : ∀ m, ∫⁻ p in B, ‖du m p - d₀ p‖ₑ ∂volume ≤
          ENNReal.ofReal cw⁻¹ * ∫⁻ p in B, ‖(gSeq m : ℝ × ℝ → ℝ) p - g₀ p‖ₑ ∂volume := fun m ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet ?_
        filter_upwards [hg_eq m] with p hcp hpB
        have hpw_le : cw ≤ w p := hpwmin (Metric.ball_subset_closedBall hpB)
        have heq : du m p - d₀ p = (w p)⁻¹ * ((gSeq m : ℝ × ℝ → ℝ) p - g₀ p) := by
          dsimp [d₀]
          rw [hcp]
          field_simp [(hw_pos p).ne']
        rw [heq, eNorm_mul, ← ofReal_norm ((w p)⁻¹), Real.norm_eq_abs, abs_inv,
          abs_of_pos (hw_pos p)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hcw hpw_le)) _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ by positivity) hmono
      simpa [mul_zero] using ENNReal.Tendsto.const_mul ht_B (Or.inr ENNReal.ofReal_ne_top)
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hf₀_loc hd_loc
      (fun m ↦ (hdu_weak m).mono (le_top)) hlim_f hlim_d
  rw [← iSup_ball_nat_eq_top (ℝ × ℝ), TauCeti.hasWeakLineDerivOn_iSup_iff]
  exact hball

private lemma slowFast_complete_aux {n : ℕ} (hn : 0 < n) {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (u : ℕ → slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      ‖(u m : Lp ℝ 2 (gibbs2DMeasure V Z_V)) - (u k : Lp ℝ 2 (gibbs2DMeasure V Z_V))‖ ^ 2 +
        slowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ (u m - u k) (u m - u k) < ε) :
    ∃ u₀ : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ,
      Tendsto (fun m ↦ (u m : Lp ℝ 2 (gibbs2DMeasure V Z_V))) atTop
        (𝓝 (u₀ : Lp ℝ 2 (gibbs2DMeasure V Z_V))) ∧
      Tendsto (fun m ↦ slowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ (u m - u₀) (u m - u₀))
        atTop (𝓝 0) := by
  let gxSeq : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V) := fun m ↦
    slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ (u m)
  let gySeq : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V) := fun m ↦
    slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ (u m)
  have hbilin_sq : ∀ F : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ,
      slowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ F F =
        ‖slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F‖ ^ 2 +
        ‖slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F‖ ^ 2 := fun F ↦ by
    change ⟪_, _⟫_ℝ + ⟪_, _⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcu : CauchySeq (fun m ↦ (u m : Lp ℝ 2 (gibbs2DMeasure V Z_V))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    have hnn := add_nonneg (sq_nonneg ‖slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ (u m - u k)‖)
      (sq_nonneg ‖slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ (u m - u k)‖)
    rw [hbilin_sq] at hlt
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by linarith)
  have hcgx : CauchySeq gxSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    rw [hbilin_sq] at hlt
    simp only [map_sub] at hlt
    rw [dist_eq_norm]
    have h1 := sq_nonneg ‖(u m : Lp ℝ 2 (gibbs2DMeasure V Z_V)) - (u k : Lp ℝ 2 _)‖
    have h2 := sq_nonneg ‖gySeq m - gySeq k‖
    exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by dsimp [gxSeq, gySeq] at *; linarith)
  have hcgy : CauchySeq gySeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    rw [hbilin_sq] at hlt
    simp only [map_sub] at hlt
    rw [dist_eq_norm]
    have h1 := sq_nonneg ‖(u m : Lp ℝ 2 (gibbs2DMeasure V Z_V)) - (u k : Lp ℝ 2 _)‖
    have h2 := sq_nonneg ‖gxSeq m - gxSeq k‖
    exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by dsimp [gxSeq, gySeq] at *; linarith)
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcu
  obtain ⟨gx₀, hgx₀⟩ := cauchySeq_tendsto_of_complete hcgx
  obtain ⟨gy₀, hgy₀⟩ := cauchySeq_tendsto_of_complete hcgy
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let dx₀ : ℝ × ℝ → ℝ := fun p ↦ gx₀ p * (σ₁ p.1 p.2)⁻¹
  let dy₀ : ℝ × ℝ → ℝ := fun p ↦ gy₀ p * (Real.sqrt (n : ℝ) * σ₂ p.1 p.2)⁻¹
  have hweak_x : HasWeakLineDerivOn volume ⊤ (f₀ : ℝ × ℝ → ℝ) dx₀ (1, 0) :=
    slowFast_weakLineDeriv_limit hV_cont hZ hσ₁_cont (fun p ↦ hσ₁_pos p.1 p.2) (1, 0)
      hf₀ (fun m ↦ (u m).2.choose_spec.choose_spec.1) hgx₀
      (fun m ↦ slowFastGradX_eq_toLp (u m) (u m).2.choose_spec.choose_spec.1)
  have hweak_y : HasWeakLineDerivOn volume ⊤ (f₀ : ℝ × ℝ → ℝ) dy₀ (0, 1) :=
    slowFast_weakLineDeriv_limit hV_cont hZ (continuous_const.mul hσ₂_cont)
      (fun p ↦ mul_pos hsqrt_pos (hσ₂_pos p.1 p.2)) (0, 1)
      hf₀ (fun m ↦ (u m).2.choose_spec.choose_spec.2.1) hgy₀
      (fun m ↦ slowFastGradY_eq_toLp (u m) (u m).2.choose_spec.choose_spec.2.1)
  have hmem_x : MemLp (fun p ↦ σ₁ p.1 p.2 * dx₀ p) 2 (gibbs2DMeasure V Z_V) := by
    refine (Lp.memLp gx₀).ae_eq (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [dx₀]; field_simp [(hσ₁_pos p.1 p.2).ne']
  have hmem_y : MemLp (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dy₀ p) 2
      (gibbs2DMeasure V Z_V) := by
    refine (Lp.memLp gy₀).ae_eq (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [dy₀]; field_simp [hsqrt_pos.ne', (hσ₂_pos p.1 p.2).ne']
  let u₀ : slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ :=
    ⟨f₀, ⟨dx₀, dy₀, hweak_x, hweak_y, hmem_x, hmem_y⟩⟩
  refine ⟨u₀, hf₀, ?_⟩
  have hgx_u₀ : slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ u₀ = gx₀ := by
    apply Lp.ext
    filter_upwards [(gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradX_eq_toLp u₀ hweak_x)] with p hp
    rw [hp]
    dsimp [dx₀]; field_simp [(hσ₁_pos p.1 p.2).ne']
  have hgy_u₀ : slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ u₀ = gy₀ := by
    apply Lp.ext
    filter_upwards [(gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (slowFastGradY_eq_toLp u₀ hweak_y)] with p hp
    rw [hp]
    dsimp [dy₀]; field_simp [hsqrt_pos.ne', (hσ₂_pos p.1 p.2).ne']
  have h1 : Tendsto (fun m ↦ ‖slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ (u m - u₀)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [map_sub, hgx_u₀]
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hgx₀).pow 2)
  have h2 : Tendsto (fun m ↦ ‖slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ (u m - u₀)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [map_sub, hgy_u₀]
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hgy₀).pow 2)
  have h12 := h1.add h2
  rw [zero_add] at h12
  exact h12.congr fun m ↦ Eq.symm (by rw [hbilin_sq])

/-- Weighted 2D Dirichlet form $(E_n, D(E_n))$ on $L^2(\mathbb{R}^2, \mu)$ associated with the
anisotropic diffusion matrix $M_n(x, y) = \mathrm{diag}(\sigma_1^2, n\,\sigma_2^2)$ (`eq.Mn`). -/
noncomputable def slowFastDirichletForm (n : ℕ) (hn : 0 < n) (V σ₁ σ₂ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y) :
    Variational.ClosedQuadraticForm (Lp ℝ 2 (gibbs2DMeasure V Z_V)) where
  domain := slowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ
  bilinear := slowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ
  symm F G := by
    change ⟪_, _⟫_ℝ + ⟪_, _⟫_ℝ = ⟪_, _⟫_ℝ + ⟪_, _⟫_ℝ
    rw [real_inner_comm, real_inner_comm (slowFastGradY _ _ _ _ _ _ _ G)]
  nonneg F := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  complete := slowFast_complete_aux hn hV_cont hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos

/-- Membership characterization for `(slowFastDirichletForm ...).domain`. -/
theorem mem_slowFastDirichletForm_domain_iff {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    {hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)} {hσ₁_pos : ∀ x y, 0 < σ₁ x y}
    {hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)} {hσ₂_pos : ∀ x y, 0 < σ₂ x y}
    (F : Lp ℝ 2 (gibbs2DMeasure V Z_V)) :
    F ∈ (slowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₁_pos
        hσ₂_cont hσ₂_pos).domain ↔
      ∃ dxF dyF : ℝ × ℝ → ℝ,
        HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0) ∧
        HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1) ∧
        MemLp (fun p ↦ σ₁ p.1 p.2 * dxF p) 2 (gibbs2DMeasure V Z_V) ∧
        MemLp (fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p) 2 (gibbs2DMeasure V Z_V) := by
  rfl

/-- Explicit integral representation of the bilinear form of `slowFastDirichletForm`:
$E_n(F, G) = \int_{\mathbb{R}^2} (\sigma_1^2\,\partial_x F\,\partial_x G +
n\,\sigma_2^2\,\partial_y F\,\partial_y G)\,d\mu$. -/
theorem slowFastDirichletForm_bilinear_eq {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)} {hZ : 0 < Z_V}
    {hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)} {hσ₁_pos : ∀ x y, 0 < σ₁ x y}
    {hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)} {hσ₂_pos : ∀ x y, 0 < σ₂ x y}
    {F G : (slowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₁_pos
      hσ₂_cont hσ₂_pos).domain}
    {dxF dyF dxG dyG : ℝ × ℝ → ℝ}
    (hFx : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dxF (1, 0))
    (hFy : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) dyF (0, 1))
    (hGx : HasWeakLineDerivOn volume ⊤ (G : ℝ × ℝ → ℝ) dxG (1, 0))
    (hGy : HasWeakLineDerivOn volume ⊤ (G : ℝ × ℝ → ℝ) dyG (0, 1)) :
    (slowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₁_pos
        hσ₂_cont hσ₂_pos).bilinear F G =
      ∫ p : ℝ × ℝ, (σ₁ p.1 p.2 ^ 2 * (dxF p * dxG p) +
        (n : ℝ) * σ₂ p.1 p.2 ^ 2 * (dyF p * dyG p)) ∂(gibbs2DMeasure V Z_V) := by
  change ⟪slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F,
      slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ G⟫_ℝ +
    ⟪slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F,
      slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ G⟫_ℝ = _
  have hcomm : ∀ a b : Lp ℝ 2 (gibbs2DMeasure V Z_V),
      ⟪a, b⟫_ℝ = ∫ p : ℝ × ℝ, a p * b p ∂(gibbs2DMeasure V Z_V) := fun a b ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcomm, hcomm]
  have h1 : (fun p : ℝ × ℝ ↦ (slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F p) *
      (slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ G p)) =ᵐ[gibbs2DMeasure V Z_V]
      fun p ↦ σ₁ p.1 p.2 ^ 2 * (dxF p * dxG p) := by
    filter_upwards [(gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (slowFastGradX_eq_toLp F hFx),
      (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (slowFastGradX_eq_toLp G hGx)] with p h1p h2p
    rw [h1p, h2p]; ring
  have h2 : (fun p : ℝ × ℝ ↦ (slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F p) *
      (slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ G p)) =ᵐ[gibbs2DMeasure V Z_V]
      fun p ↦ (n : ℝ) * σ₂ p.1 p.2 ^ 2 * (dyF p * dyG p) := by
    filter_upwards [(gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (slowFastGradY_eq_toLp F hFy),
      (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (slowFastGradY_eq_toLp G hGy)] with p h1p h2p
    rw [h1p, h2p]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyF p) *
          (Real.sqrt (n : ℝ) * σ₂ p.1 p.2 * dyG p)
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * σ₂ p.1 p.2 ^ 2 * (dyF p * dyG p) := by ring
      _ = (n : ℝ) * σ₂ p.1 p.2 ^ 2 * (dyF p * dyG p) := by rw [hsq]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ (slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ F p) *
      (slowFastGradX n V σ₁ σ₂ Z_V hV_cont hZ G p)) (gibbs2DMeasure V Z_V) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ (slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ F p) *
      (slowFastGradY n V σ₁ σ₂ Z_V hV_cont hZ G p)) (gibbs2DMeasure V Z_V) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

/-- Every compactly supported smooth function on $\mathbb{R}^2$ belongs to
`(slowFastDirichletForm ...).domain`. -/
theorem contDiff_hasCompactSupport_mem_slowFastDirichletForm_domain {n : ℕ} {hn : 0 < n}
    {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ} {hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)}
    {hZ : 0 < Z_V} {hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)}
    {hσ₁_pos : ∀ x y, 0 < σ₁ x y}
    {hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)} {hσ₂_pos : ∀ x y, 0 < σ₂ x y}
    {F : Lp ℝ 2 (gibbs2DMeasure V Z_V)} {g : ℝ × ℝ → ℝ}
    (hg : F =ᵐ[gibbs2DMeasure V Z_V] g) (hgc : HasCompactSupport g) (hgd : ContDiff ℝ ∞ g) :
    F ∈ (slowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₁_pos
      hσ₂_cont hσ₂_pos).domain := by
  rw [mem_slowFastDirichletForm_domain_iff]
  have : IsLocallyFiniteMeasure (gibbs2DMeasure V Z_V) :=
    isLocallyFiniteMeasure_gibbs2DMeasure hV_cont Z_V
  have hae : g =ᵐ[volume] (F : ℝ × ℝ → ℝ) :=
    (volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq hg.symm
  have hdx : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) (fun p ↦ lineDeriv ℝ g p (1, 0)) (1, 0) :=
    (hasWeakLineDerivOn_of_contDiff_hasCompactSupport_2D hgd hgc (1, 0)).congr_ae
      (ae_restrict_of_ae hae)
  have hdy : HasWeakLineDerivOn volume ⊤ (F : ℝ × ℝ → ℝ) (fun p ↦ lineDeriv ℝ g p (0, 1)) (0, 1) :=
    (hasWeakLineDerivOn_of_contDiff_hasCompactSupport_2D hgd hgc (0, 1)).congr_ae
      (ae_restrict_of_ae hae)
  have hcont_d : ∀ v : ℝ × ℝ, Continuous (fun p ↦ lineDeriv ℝ g p v) := fun v ↦ by
    have heq : (fun p ↦ lineDeriv ℝ g p v) = fun p ↦ fderiv ℝ g p v :=
      funext fun p ↦ (hgd.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [heq]; exact (hgd.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨_, _, hdx, hdy, ?_, ?_⟩
  · exact (hσ₁_cont.mul (hcont_d (1, 0))).memLp_of_hasCompactSupport
      ((hasCompactSupport_lineDeriv hgc (1, 0)).mul_left)
  · exact ((continuous_const.mul hσ₂_cont).mul (hcont_d (0, 1))).memLp_of_hasCompactSupport
      ((hasCompactSupport_lineDeriv hgc (0, 1)).mul_left)

/-- The domain of `slowFastDirichletForm` is dense in $L^2(\mathbb{R}^2, \mu)$. -/
theorem dense_slowFastDirichletForm_domain {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) {hZ : 0 < Z_V}
    {hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)} {hσ₁_pos : ∀ x y, 0 < σ₁ x y}
    {hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)} {hσ₂_pos : ∀ x y, 0 < σ₂ x y} :
    Dense ((slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
      hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).domain : Set (Lp ℝ 2 (gibbs2DMeasure V Z_V))) := by
  have := isFiniteMeasure_gibbs2DMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top).mono ?_
  rintro F ⟨g, hg, hgc, hgd⟩
  exact contDiff_hasCompactSupport_mem_slowFastDirichletForm_domain hg hgc hgd

end Papers.arxiv_2511_03347
end
