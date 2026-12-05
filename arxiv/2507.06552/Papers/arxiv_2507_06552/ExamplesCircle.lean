module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2507_06552.Discrepancies

/-!
# Measure-Theoretic Unit-Circle Setup and Example 1

This module formalizes the shared unit-circle probability infrastructure and Example 1 from
Section 3.4 (`sec/4exp.tex`, lines 13–66) and Appendix F (`sec/Apdx.tex`, lines 211–243, Table 2)
of Dong, Liu, and Mao (`arXiv:2507.06552v1`) directly on genuine probability measures on
`EuclideanSpace ℝ (Fin 2)` and binary labels `Fin 2`, wired to `aggregateClassifierMeas`,
`measureOptimalSampleWiseRisk`, `ptluMeas`, `InformationTheory.fDiv`, `TauCeti.wassersteinEDist`,
`measureHDeltaHDiv`, `measureYDiscrepancy`, and `MeasureHasMarginalTransferExponent` under standard
Lean axioms. Example 2 lives in `Papers.arxiv_2507_06552.Example2Circle`.

## Main declarations

- `Papers.arxiv_2507_06552.uniformCircleIntervalMeasure`,
  `Papers.arxiv_2507_06552.unitCircleDegEuc`,
  `Papers.arxiv_2507_06552.planarRotatedSepEuc`: uniform arc angle measures, unit-circle
  embedding into `EuclideanSpace ℝ (Fin 2)`, and clockwise-rotated linear separators.
- Example 1 (`ex1SourceMeas`, `ex1Target1Meas`, `ex1Target2Meas`, `ex1PostZero`, `ex1PriorAngle`,
  `ex1PosteriorMeas`, `ex1HypClass`): full $\{f^c : c \in [0, 360]\}$ hypothesis class,
  antipodal target-vs-source risk symmetry `ex1_target1_targetRisk_eq_source`, sample-wise risks
  $0$ and $1/4$, PTLU $0$ and $\frac{1}{2\ln 2}$ bits ($1/2$ nat), optimal overall risks
  $R^{1*}_\infty = 0$ and $R^{2*}_\infty = 1/8$, infinite $f$-divergences, Euclidean $W_1$
  ordering $W_1(p, q^2) \le 4/\pi < \sqrt{2} \le W_1(p, q^1)$, $d_{\mathcal{H}\Delta\mathcal{H}}$,
  $d_{\mathcal{Y}}$, and marginal transfer exponent.

## Source correspondence

- Section 3.4 (`sec/4exp.tex:13-66`) and Appendix F (`sec/Apdx.tex:211-243`, Table 2).

## Formalization Notes

- In Example 1 (`sec/4exp.tex:61`), the prose prints the optimal prediction on $\Omega(q^1)$ as
  $1$ rather than $0$ ($f^0(x)$ on $(90, 180)$); Appendix F (`sec/Apdx.tex:223-226`) gives the
  consistent value $f^c(x) = 0$.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### Section 1: Uniform Arc Measures, Unit Circle Embedding, and Rotated Separators -/

/-- Uniform probability measure on a closed real interval `[a, b]` (normalized by `b - a`). -/
def uniformCircleIntervalMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)
/-- Definitional unfolding of `uniformCircleIntervalMeasure`. -/
theorem uniformCircleIntervalMeasure_def (a b : ℝ) :
    uniformCircleIntervalMeasure a b =
      (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) := by rfl

/-- When `a < b`, `uniformCircleIntervalMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_uniformCircleIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformCircleIntervalMeasure a b) :=
  ⟨by
    have hne0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    rw [uniformCircleIntervalMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top]⟩

/-- Bochner integral against `uniformCircleIntervalMeasure a b` equals `(b - a)⁻¹` times the
interval integral over `a..b`. -/
theorem integral_uniformCircleIntervalMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(uniformCircleIntervalMeasure a b) = (b - a)⁻¹ * ∫ θ in a..b, f θ := by
  rw [uniformCircleIntervalMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Real-valued measure of a measurable predicate under `uniformCircleIntervalMeasure a b`. -/
theorem uniformCircleIntervalMeasure_real {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    [DecidablePred P] (hs : MeasurableSet {θ : ℝ | P θ}) :
    (uniformCircleIntervalMeasure a b).real {θ : ℝ | P θ} =
      (b - a)⁻¹ * ∫ θ in a..b, if P θ then (1 : ℝ) else 0 := by
  have hind : {θ : ℝ | P θ}.indicator (fun _ : ℝ ↦ (1 : ℝ)) =
      fun θ ↦ if P θ then (1 : ℝ) else 0 := by ext θ; simp [Set.indicator]
  rw [← integral_uniformCircleIntervalMeasure hab, ← hind,
    MeasureTheory.integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
private theorem uniformCircleIntervalMeasure_map_neg (a b : ℝ) :
    (uniformCircleIntervalMeasure a b).map Neg.neg = uniformCircleIntervalMeasure (-b) (-a) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, uniformCircleIntervalMeasure_def,
    uniformCircleIntervalMeasure_def, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
  have hpre : (Neg.neg ⁻¹' s) ∩ Icc a b = ((-1 : ℝ) * ·) ⁻¹' (s ∩ Icc (-b) (-a)) := by
    ext θ; simp only [mem_inter_iff, mem_preimage, mem_Icc, neg_one_mul]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hneg : volume (((-1 : ℝ) * ·) ⁻¹' (s ∩ Icc (-b) (-a))) = volume (s ∩ Icc (-b) (-a)) := by
    rw [Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
  rw [hpre, hneg]; congr 2; ring_nf
/-- Bounded measurable functions are integrable under mapped `uniformCircleIntervalMeasure a b`.
-/
theorem uniformCircleIntervalMeasure_map_circle_integrable {a b : ℝ} (hab : a < b)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable f ((uniformCircleIntervalMeasure a b).map φ) := by
  let _ := isProbabilityMeasure_uniformCircleIntervalMeasure hab
  let _ : IsProbabilityMeasure ((uniformCircleIntervalMeasure a b).map φ) := inferInstance
  exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (.of_forall hb)

/-- Unit-circle embedding `θ ↦ (cos(θ π / 180), sin(θ π / 180))` in `EuclideanSpace ℝ (Fin 2)`.
-/
def unitCircleDegEuc (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (θ * Real.pi / 180), Real.sin (θ * Real.pi / 180)]
/-- Definitional unfolding of `unitCircleDegEuc`. -/
theorem unitCircleDegEuc_def (θ : ℝ) :
    unitCircleDegEuc θ =
      WithLp.toLp 2 ![Real.cos (θ * Real.pi / 180), Real.sin (θ * Real.pi / 180)] := by rfl

/-- First coordinate of `unitCircleDegEuc θ`. -/
@[simp] theorem unitCircleDegEuc_apply_zero (θ : ℝ) :
    unitCircleDegEuc θ 0 = Real.cos (θ * Real.pi / 180) := by simp [unitCircleDegEuc_def]

/-- Second coordinate of `unitCircleDegEuc θ`. -/
@[simp] theorem unitCircleDegEuc_apply_one (θ : ℝ) :
    unitCircleDegEuc θ 1 = Real.sin (θ * Real.pi / 180) := by simp [unitCircleDegEuc_def]

/-- Continuity of `unitCircleDegEuc`. -/
@[fun_prop] theorem continuous_unitCircleDegEuc : Continuous unitCircleDegEuc := by
  rw [show unitCircleDegEuc = fun θ : ℝ ↦
      WithLp.toLp 2 ![Real.cos (θ * Real.pi / 180), Real.sin (θ * Real.pi / 180)] from
    funext unitCircleDegEuc_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- Borel measurability of `unitCircleDegEuc`. -/
@[fun_prop] theorem measurable_unitCircleDegEuc : Measurable unitCircleDegEuc :=
  continuous_unitCircleDegEuc.measurable

/-- Squared Euclidean norm of `unitCircleDegEuc θ` is `1`. -/
theorem unitCircleDegEuc_norm_sq (θ : ℝ) : ‖unitCircleDegEuc θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, unitCircleDegEuc_apply_zero,
    unitCircleDegEuc_apply_one]
  exact Real.cos_sq_add_sin_sq (θ * Real.pi / 180)

/-- Euclidean norm of `unitCircleDegEuc θ` is `1`. -/
theorem unitCircleDegEuc_norm (θ : ℝ) : ‖unitCircleDegEuc θ‖ = 1 := by
  nlinarith [norm_nonneg (unitCircleDegEuc θ), unitCircleDegEuc_norm_sq θ]

/-- Planar linear separator `f^c : EuclideanSpace ℝ (Fin 2) → Fin 2` rotated clockwise by `c°`
from the upward vertical axis, labeling its clockwise side as `1`. -/
def planarRotatedSepEuc (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 :=
  if 0 ≤ x 0 * Real.cos (c * Real.pi / 180) - x 1 * Real.sin (c * Real.pi / 180) then 1 else 0
/-- Definitional unfolding of `planarRotatedSepEuc`. -/
theorem planarRotatedSepEuc_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotatedSepEuc c x =
      if 0 ≤ x 0 * Real.cos (c * Real.pi / 180) - x 1 * Real.sin (c * Real.pi / 180)
      then 1 else 0 := by rfl
private theorem measurable_planarRotatedSepEuc_uncurry :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarRotatedSepEuc p.1 p.2) := by
  have hc (i : Fin 2) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      p.2 0 * Real.cos (p.1 * Real.pi / 180) - p.2 1 * Real.sin (p.1 * Real.pi / 180)) := by
    have := hc 0; have := hc 1; fun_prop
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarRotatedSepEuc p.1 p.2) =
      fun p ↦ if 0 ≤ p.2 0 * Real.cos (p.1 * Real.pi / 180) -
          p.2 1 * Real.sin (p.1 * Real.pi / 180) then (1 : Fin 2) else 0 from
    funext fun p ↦ planarRotatedSepEuc_def p.1 p.2]
  exact Measurable.ite (measurableSet_le measurable_const hcont.measurable)
    measurable_const measurable_const
/-- Measurability of `planarRotatedSepEuc c` for each angle `c : ℝ`. -/
theorem measurable_planarRotatedSepEuc_eval (c : ℝ) :
    Measurable (planarRotatedSepEuc c) :=
  measurable_planarRotatedSepEuc_uncurry.comp (measurable_const.prodMk measurable_id)

/-- For every point `x` and label `y : Fin 2`, the fiber `{c | planarRotatedSepEuc c x = y}` is
measurable. -/
theorem measurableSet_planarRotatedSepEuc_fiber (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    MeasurableSet {c : ℝ | planarRotatedSepEuc c x = y} :=
  (measurableSet_singleton y).preimage
    (measurable_planarRotatedSepEuc_uncurry.comp (measurable_id.prodMk measurable_const))
private theorem measurable_aggregateClassifierMeas_planar (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (y : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (aggregateClassifierMeas μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber x y).toReal) := by
  simp_rw [aggregateClassifierMeas_toReal]
  exact (measurable_measure_prodMk_right
    ((measurableSet_singleton y).preimage measurable_planarRotatedSepEuc_uncurry)).ennreal_toReal
/-- Cosine nonnegativity characterization in degrees on `[-90, 270)`. -/
theorem cos_deg_nonneg_iff_le {α : ℝ} (hlo : -90 ≤ α) (hhi : α < 270) :
    0 ≤ Real.cos (α * Real.pi / 180) ↔ α ≤ 90 := by
  have hpi := Real.pi_pos
  refine ⟨fun hcos ↦ ?_, fun hle ↦ Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩⟩
  by_contra hgt; push Not at hgt
  have hpos := Real.cos_pos_of_mem_Ioo
    (x := Real.pi - α * Real.pi / 180) ⟨by nlinarith, by nlinarith⟩
  rw [Real.cos_pi_sub] at hpos; linarith
private theorem cos_deg_nonneg_iff_ge {α : ℝ} (hlo : -270 < α) (hhi : α ≤ 90) :
    0 ≤ Real.cos (α * Real.pi / 180) ↔ -90 ≤ α := by
  rw [← Real.cos_neg, show -(α * Real.pi / 180) = (-α) * Real.pi / 180 by ring,
    cos_deg_nonneg_iff_le (by linarith) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private theorem planarRotatedSepEuc_unitCircleDegEuc_cos (c θ : ℝ) :
    planarRotatedSepEuc c (unitCircleDegEuc θ) =
      if 0 ≤ Real.cos ((θ + c) * Real.pi / 180) then 1 else 0 := by
  rw [planarRotatedSepEuc_def, unitCircleDegEuc_apply_zero, unitCircleDegEuc_apply_one,
    show (θ + c) * Real.pi / 180 = θ * Real.pi / 180 + c * Real.pi / 180 by ring, Real.cos_add]

/-- Pullback of `planarRotatedSepEuc c` to the unit circle on `θ + c ∈ [-90, 270)`. -/
theorem planarRotatedSepEuc_unitCircleDegEuc_eq_ite {c θ : ℝ}
    (hlo : -90 ≤ θ + c) (hhi : θ + c < 270) :
    planarRotatedSepEuc c (unitCircleDegEuc θ) = if θ + c ≤ 90 then 1 else 0 := by
  rw [planarRotatedSepEuc_unitCircleDegEuc_cos]; simp only [cos_deg_nonneg_iff_le hlo hhi]

/-- Pullback of `planarRotatedSepEuc c` to the unit circle on `θ + c ∈ (90, 450]`. -/
theorem planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge {c θ : ℝ}
    (hlo : 90 < θ + c) (hhi : θ + c ≤ 450) :
    planarRotatedSepEuc c (unitCircleDegEuc θ) = if 270 ≤ θ + c then 1 else 0 := by
  rw [planarRotatedSepEuc_unitCircleDegEuc_cos,
    show (θ + c) * Real.pi / 180 = (θ + c - 360) * Real.pi / 180 + 2 * Real.pi by ring,
    Real.cos_add_two_pi]
  simp only [cos_deg_nonneg_iff_ge (α := θ + c - 360) (by linarith) (by linarith),
    show (-90 : ℝ) ≤ θ + c - 360 ↔ 270 ≤ θ + c from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
/-- Express `shannonEntropyBits` on `Fin 2` via `binEntropyBits` of the `0`-probability. -/
theorem shannonEntropyBits_fin2 (p : PMF (Fin 2)) :
    shannonEntropyBits p = binEntropyBits (p 0).toReal := by
  have hsum := sum_pmf_toReal p; rw [Fin.sum_univ_two] at hsum
  rw [shannonEntropyBits_def, binEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def,
    Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show (p 1).toReal = 1 - (p 0).toReal by linarith]
/-- Express the maximum class probability of a `PMF (Fin 2)` via `maxBinaryProb`. -/
theorem fin2_sup'_pmf (p : PMF (Fin 2)) :
    Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦ (p y).toReal) =
      maxBinaryProb (p 0).toReal := by
  have hsum := sum_pmf_toReal p; rw [Fin.sum_univ_two] at hsum
  rw [maxBinaryProb_def, show 1 - (p 0).toReal = (p 1).toReal by linarith]
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by fin_cases y <;> simp) (max_le
    (Finset.le_sup' (fun y : Fin 2 ↦ (p y).toReal) (Finset.mem_univ (0 : Fin 2)))
    (Finset.le_sup' (fun y : Fin 2 ↦ (p y).toReal) (Finset.mem_univ (1 : Fin 2))))
/-- Measurability of the optimal-classifier integrand for `planarRotatedSepEuc`. -/
theorem measurable_optimal_sup (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin 2 ↦ (aggregateClassifierMeas μ planarRotatedSepEuc
          measurableSet_planarRotatedSepEuc_fiber x y).toReal)) := by
  simp_rw [fin2_sup'_pmf]
  exact continuous_maxBinaryProb.measurable.comp (measurable_aggregateClassifierMeas_planar μ 0)
/-- Measurability of the PTLU integrand for `planarRotatedSepEuc`. -/
theorem measurable_ptlu_integrand (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      shannonEntropyBits (aggregateClassifierMeas μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber x)) := by
  simp_rw [shannonEntropyBits_fin2]
  exact continuous_binEntropyBits.measurable.comp (measurable_aggregateClassifierMeas_planar μ 0)
/-- Optimal sample-wise risk under a point-mass posterior `Measure.dirac c` vanishes. -/
theorem dirac_optimalSampleWiseRisk_eq_zero (c : ℝ)
    (q : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure q] :
    measureOptimalSampleWiseRisk (Measure.dirac c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber q = 0 := by
  rw [measureOptimalSampleWiseRisk_def]
  have hsup : ∀ x : EuclideanSpace ℝ (Fin 2),
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin 2 ↦ (aggregateClassifierMeas (Measure.dirac c) planarRotatedSepEuc
          measurableSet_planarRotatedSepEuc_fiber x y).toReal) = 1 := fun x ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
    · rw [aggregateClassifierMeas_toReal]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    · refine le_trans ?_ (Finset.le_sup' (fun y : Fin 2 ↦
        (aggregateClassifierMeas (Measure.dirac c) planarRotatedSepEuc
          measurableSet_planarRotatedSepEuc_fiber x y).toReal)
        (Finset.mem_univ (planarRotatedSepEuc c x)))
      rw [aggregateClassifierMeas_toReal, Measure.real,
        Measure.dirac_apply' _ (measurableSet_planarRotatedSepEuc_fiber x _)]; simp
  simp_rw [hsup]; rw [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, mul_one, sub_self]
/-- PTLU under a point-mass posterior `Measure.dirac c` vanishes. -/
theorem dirac_ptluMeas_eq_zero (c : ℝ)
    (q : Measure (EuclideanSpace ℝ (Fin 2))) :
    ptluMeas (Measure.dirac c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber q = 0 := by
  rw [ptluMeas_def]
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 2),
      shannonEntropyBits (aggregateClassifierMeas (Measure.dirac c) planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber x) = 0 := fun x ↦ by
    rw [shannonEntropyBits_fin2, aggregateClassifierMeas_toReal, Measure.real,
      Measure.dirac_apply' _ (measurableSet_planarRotatedSepEuc_fiber x 0)]
    by_cases h : planarRotatedSepEuc c x = 0 <;> simp [h]
  simp_rw [hzero]; exact MeasureTheory.integral_zero _ _
/-- Express `measureTargetRisk` on a uniform unit-circle arc as an interval integral. -/
theorem measureTargetRisk_map_circle {a b : ℝ} (hab : a < b) (c c' : ℝ) :
    measureTargetRisk ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') =
      (b - a)⁻¹ * ∫ θ in a..b,
        if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
            planarRotatedSepEuc c (unitCircleDegEuc θ) then (1 : ℝ) else 0 := by
  rw [measureTargetRisk_def, Measure.real]
  have hs : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 2) | planarRotatedSepEuc c' x ≠ planarRotatedSepEuc c x} :=
    ((measurable_planarRotatedSepEuc_eval c').prodMk (measurable_planarRotatedSepEuc_eval c))
      (.of_discrete (s := {p : Fin 2 × Fin 2 | p.1 ≠ p.2}))
  rw [Measure.map_apply measurable_unitCircleDegEuc hs]
  exact uniformCircleIntervalMeasure_real hab (measurable_unitCircleDegEuc hs)
/-- Zero disagreement risk on an arc where both separators always label points `1`. -/
theorem circle_arc_targetRisk_eq_zero_of_le {a b c c' : ℝ} (hab : a < b)
    (hlo : -90 ≤ a + c) (hlo' : -90 ≤ a + c') (hhi : b + c ≤ 90) (hhi' : b + c' ≤ 90) :
    measureTargetRisk ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') = 0 := by
  rw [measureTargetRisk_map_circle hab, integral_eq_zero_of_Ioo hab.le, mul_zero]
  intro θ hθ
  rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith [hθ.1]) (by linarith [hθ.2]),
    planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith [hθ.1]) (by linarith [hθ.2])]
  simp [show θ + c' ≤ 90 by linarith [hθ.2], show θ + c ≤ 90 by linarith [hθ.2]]
/-- Disagreement risk `|c - c'| / (b - a)` on an arc split cleanly by both boundaries. -/
theorem circle_arc_targetRisk_eq_of_split {a b c c' : ℝ} (hab : a < b)
    (hc : a + c ≤ 90 ∧ 90 ≤ b + c ∧ -90 ≤ a + c ∧ b + c < 270)
    (hc' : a + c' ≤ 90 ∧ 90 ≤ b + c' ∧ -90 ≤ a + c' ∧ b + c' < 270) :
    measureTargetRisk ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') = |c - c'| / (b - a) := by
  wlog hle : c ≤ c' generalizing c c'
  · push Not at hle; rw [measureTargetRisk_comm, this hc' hc hle.le, abs_sub_comm]
  rw [measureTargetRisk_map_circle hab]
  have hite : ∀ θ ∈ Set.Ioo a b,
      (if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
          planarRotatedSepEuc c (unitCircleDegEuc θ) then (1 : ℝ) else 0) =
        if (if θ + c' ≤ 90 then (1 : Fin 2) else 0) ≠ (if θ + c ≤ 90 then 1 else 0)
        then 1 else 0 := fun θ hθ ↦ by
    rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith [hθ.1, hc.2.2.1])
        (by linarith [hθ.2, hc.2.2.2]),
      planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith [hθ.1, hc'.2.2.1])
        (by linarith [hθ.2, hc'.2.2.2])]
  have hint : (∫ θ in a..b,
      if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
          planarRotatedSepEuc c (unitCircleDegEuc θ) then (1 : ℝ) else 0) =
      (90 - c) - (90 - c') := by
    apply integral_indicator_mid_of_Ioo (by linarith [hc'.2.1]) (by linarith)
      (by linarith [hc.2.1])
    · intro θ hθ; rw [hite θ ⟨hθ.1, by linarith [hθ.2, hc'.2.1]⟩]
      simp [show θ + c' ≤ 90 by linarith [hθ.2], show θ + c ≤ 90 by linarith [hθ.2, hle]]
    · intro θ hθ; rw [hite θ ⟨by linarith [hθ.1, hc'.2.1], by linarith [hθ.2, hc.2.1]⟩]
      simp [show θ + c ≤ 90 by linarith [hθ.2], show ¬ θ + c' ≤ 90 by linarith [hθ.1]]
    · intro θ hθ; rw [hite θ ⟨by linarith [hθ.1, hc.2.1], hθ.2⟩]
      simp [show ¬ θ + c' ≤ 90 by linarith [hθ.1, hle], show ¬ θ + c ≤ 90 by linarith [hθ.1]]
  rw [hint, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
/-- Real measure under `uniformCircleIntervalMeasure a b` of a set squeezed between `Ioo c d`
and `Icc c d`. -/
theorem uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc {a b c d : ℝ} {s : Set ℝ}
    (hab : a < b) (hcd : c ≤ d) (hlo : Set.Ioo c d ⊆ s ∩ Set.Icc a b)
    (hhi : s ∩ Set.Icc a b ⊆ Set.Icc c d) :
    (uniformCircleIntervalMeasure a b).real s = (d - c) / (b - a) := by
  have hvol : volume (s ∩ Set.Icc a b) = ENNReal.ofReal (d - c) :=
    le_antisymm ((measure_mono hhi).trans_eq Real.volume_Icc)
      ((Real.volume_Ioo.symm).trans_le (measure_mono hlo))
  rw [Measure.real, uniformCircleIntervalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc, hvol, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd),
    inv_mul_eq_div]
private theorem uniformCircleIntervalMeasure_real_eq_zero_of_disjoint {a b : ℝ} {s : Set ℝ}
    (hdisj : Disjoint s (Set.Icc a b)) : (uniformCircleIntervalMeasure a b).real s = 0 := by
  rw [Measure.real, uniformCircleIntervalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc, hdisj.inter_eq, measure_empty, mul_zero,
    ENNReal.toReal_zero]
/-- Pushforward of `uniformCircleIntervalMeasure a b` along `unitCircleDegEuc` is a probability
measure when `a < b`. -/
theorem isProbabilityMeasure_map_unitCircle {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) := by
  let _ := isProbabilityMeasure_uniformCircleIntervalMeasure hab
  exact ⟨by rw [Measure.map_apply measurable_unitCircleDegEuc MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
private theorem unitCircle_map_mem_eq_one {a b : ℝ} (hab : a < b)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s)
    (hmem : ∀ θ ∈ Set.Icc a b, unitCircleDegEuc θ ∈ s) :
    ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) s = 1 := by
  rw [Measure.map_apply measurable_unitCircleDegEuc hs, uniformCircleIntervalMeasure_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
    Set.inter_eq_right.mpr (fun θ hθ ↦ hmem θ hθ), Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top
/-- A measurable set disjoint from an arc has zero pushed-forward measure under
`unitCircleDegEuc`. -/
theorem unitCircle_map_mem_eq_zero {a b : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s)
    (hnot : ∀ θ ∈ Set.Icc a b, unitCircleDegEuc θ ∉ s) :
    ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) s = 0 := by
  rw [Measure.map_apply measurable_unitCircleDegEuc hs, uniformCircleIntervalMeasure_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
  have hempty : unitCircleDegEuc ⁻¹' s ∩ Set.Icc a b = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
      not_and]; exact fun h1 h2 ↦ hnot θ h2 h1
  rw [hempty, measure_empty, mul_zero]
/-- A measurable set containing an open arc `(a, b)` has real pushed-forward measure `1`. -/
theorem unitCircle_map_Ioo_real_eq_one {a b : ℝ} (hab : a < b)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s)
    (hmem : ∀ θ ∈ Set.Ioo a b, unitCircleDegEuc θ ∈ s) :
    ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc).real s = 1 := by
  rw [Measure.real, Measure.map_apply measurable_unitCircleDegEuc hs, ← Measure.real,
    ← div_self (sub_pos.mpr hab).ne']
  exact uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc hab hab.le
    (fun θ hθ ↦ ⟨hmem θ hθ, hθ.1.le, hθ.2.le⟩) (fun _ hθ ↦ hθ.2)
private theorem ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (hm : μ s = 1) : ∀ᵐ x ∂μ, x ∈ s := by
  rw [ae_iff]; change μ sᶜ = 0
  rw [measure_compl hs (measure_ne_top μ s), hm, measure_univ, tsub_self]
private theorem integral_map_unitCircle {a b : ℝ} (hab : a < b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) =
      (b - a)⁻¹ * ∫ θ in a..b, f (unitCircleDegEuc θ) := by
  rw [MeasureTheory.integral_map measurable_unitCircleDegEuc.aemeasurable hf.aestronglyMeasurable,
    integral_uniformCircleIntervalMeasure hab]
/-- Integral against a balanced `(1/2, 1/2)` mixture of two probability measures on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_half_add_half {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (h1 : Integrable f μ₁) (h2 : Integrable f μ₂) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) =
      (1 / 2 : ℝ) * (∫ x, f x ∂μ₁) + (1 / 2 : ℝ) * (∫ x, f x ∂μ₂) := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [MeasureTheory.integral_add_measure (h1.smul_measure hne) (h2.smul_measure hne),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure, smul_eq_mul,
    smul_eq_mul]; norm_num
/-- Target disagreement risk against a balanced `(1/2, 1/2)` mixture of finite measures. -/
theorem measureTargetRisk_half_add_half {X Y : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (f g : X → Y) :
    measureTargetRisk ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) f g =
      (1 / 2 : ℝ) * measureTargetRisk μ₁ f g + (1 / 2 : ℝ) * measureTargetRisk μ₂ f g := by
  rw [measureTargetRisk_def, measureTargetRisk_def, measureTargetRisk_def,
    measureReal_add_apply (ENNReal.mul_ne_top (by simp) (measure_ne_top μ₁ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top μ₂ _)),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
/-- Uniform norm bound `‖sup'_y μ^A(y | x)‖ ≤ 1` for `planarRotatedSepEuc`. -/
theorem norm_optimal_sup_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Finset.univ.sup' Finset.univ_nonempty
      (fun y : Fin 2 ↦ (aggregateClassifierMeas μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber x y).toReal)‖ ≤ 1 := by
  rw [fin2_sup'_pmf, Real.norm_eq_abs, abs_of_nonneg
    (le_trans ENNReal.toReal_nonneg (by rw [maxBinaryProb_def]; exact le_max_left _ _)),
    maxBinaryProb_def]
  have h1 : (aggregateClassifierMeas μ planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber x 0).toReal ≤ 1 := by
    rw [aggregateClassifierMeas_toReal]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact max_le h1 (by linarith [(ENNReal.toReal_nonneg : 0 ≤ (aggregateClassifierMeas μ
    planarRotatedSepEuc measurableSet_planarRotatedSepEuc_fiber x 0).toReal)])
/-- Uniform norm bound `‖mathscr{H}_2(μ^A(· | x))‖ ≤ 1` for `planarRotatedSepEuc`. -/
theorem norm_shannonEntropyBits_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖shannonEntropyBits (aggregateClassifierMeas μ planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber x)‖ ≤ 1 := by
  have hlog := Real.log_pos one_lt_two
  have hnn : 0 ≤ shannonEntropyBits (aggregateClassifierMeas μ planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber x) := by
    rw [shannonEntropyBits_def]
    exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg _) hlog.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, shannonEntropyBits_def, div_le_one hlog]
  simpa using InformationTheory.pmfShannonEntropyReal_le_log_card
    (aggregateClassifierMeas μ planarRotatedSepEuc measurableSet_planarRotatedSepEuc_fiber x)
/-- Express the integral of `sup'_y μ^A(y | x)` over a uniform circle arc via `maxBinaryProb`. -/
theorem circle_arc_optimal_sup_eq {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hagg : ∀ θ ∈ Set.Ioo a b,
      (aggregateClassifierMeas μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = f θ) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin 2 ↦ (aggregateClassifierMeas μ planarRotatedSepEuc
          measurableSet_planarRotatedSepEuc_fiber x y).toReal)
        ∂((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) =
      (b - a)⁻¹ * ∫ θ in a..b, maxBinaryProb (f θ) := by
  rw [integral_map_unitCircle hab (measurable_optimal_sup μ)]
  congr 1; exact integral_congr_Ioo hab.le fun θ hθ ↦ by rw [fin2_sup'_pmf, hagg θ hθ]
/-- Express `ptluMeas` over a uniform circle arc via `binEntropyBits`. -/
theorem circle_arc_ptlu_eq {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hagg : ∀ θ ∈ Set.Ioo a b,
      (aggregateClassifierMeas μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = f θ) :
    ptluMeas μ planarRotatedSepEuc measurableSet_planarRotatedSepEuc_fiber
        ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) =
      (b - a)⁻¹ * ∫ θ in a..b, binEntropyBits (f θ) := by
  rw [ptluMeas_def, integral_map_unitCircle hab (measurable_ptlu_integrand μ)]
  congr 1; exact integral_congr_Ioo hab.le fun θ hθ ↦ by rw [shannonEntropyBits_fin2, hagg θ hθ]
private theorem measureOptimalSampleWiseRisk_congr_measure {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ = ν)
    (q : Measure (EuclideanSpace ℝ (Fin 2))) :
    measureOptimalSampleWiseRisk μ planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber q =
      measureOptimalSampleWiseRisk ν planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber q := by
  simp only [measureOptimalSampleWiseRisk_def, aggregateClassifierMeas_toReal, Measure.real, h]

/-! ### Section 2: Example 1 — Unit-Circle Arcs and Classifier-Distribution Interaction -/

/-- Shared source distribution $p = \mathrm{Unif}([-90, 0])$ on the unit circle in Example 1. -/
def ex1SourceMeas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformCircleIntervalMeasure (-90) 0).map unitCircleDegEuc
/-- Definitional unfolding of `ex1SourceMeas`. -/
theorem ex1SourceMeas_def : ex1SourceMeas =
    (uniformCircleIntervalMeasure (-90) 0).map unitCircleDegEuc := by rfl

/-- First target distribution $q^1 = \mathrm{Unif}([90, 180])$ on the unit circle in Example 1. -/
def ex1Target1Meas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformCircleIntervalMeasure 90 180).map unitCircleDegEuc
/-- Definitional unfolding of `ex1Target1Meas`. -/
theorem ex1Target1Meas_def : ex1Target1Meas =
    (uniformCircleIntervalMeasure 90 180).map unitCircleDegEuc := by rfl

/-- Second target distribution $q^2 = \mathrm{Unif}([0, 90])$ on the unit circle in Example 1. -/
def ex1Target2Meas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformCircleIntervalMeasure 0 90).map unitCircleDegEuc
/-- Definitional unfolding of `ex1Target2Meas`. -/
theorem ex1Target2Meas_def : ex1Target2Meas =
    (uniformCircleIntervalMeasure 0 90).map unitCircleDegEuc := by rfl

/-- Consistent posterior $\rho(\cdot \mid p, q^i, f^0_p) = \mathrm{Unif}([0, 90])$ in Example 1.
-/
def ex1PostZero : Measure ℝ := uniformCircleIntervalMeasure 0 90
/-- Definitional unfolding of `ex1PostZero`. -/
theorem ex1PostZero_def : ex1PostZero = uniformCircleIntervalMeasure 0 90 := by rfl

/-- Full prior angle distribution $\mathrm{Unif}([0, 360])$ for $R^{1*}_\infty$ and
$R^{2*}_\infty$ in Example 1. -/
def ex1PriorAngle : Measure ℝ := uniformCircleIntervalMeasure 0 360
/-- Definitional unfolding of `ex1PriorAngle`. -/
theorem ex1PriorAngle_def : ex1PriorAngle = uniformCircleIntervalMeasure 0 360 := by rfl

/-- Full parameter-indexed posterior family $\rho(\cdot \mid p, q^i, f^c_p)$ for $c \in [0, 360]$
in Example 1 (`sec/Apdx.tex:214-219`). -/
def ex1PosteriorMeas (c : ℝ) : Measure ℝ :=
  if c ∈ Set.Icc (0 : ℝ) 90 then uniformCircleIntervalMeasure 0 90
  else if c ∈ Set.Icc (180 : ℝ) 270 then uniformCircleIntervalMeasure 180 270
  else Measure.dirac c
/-- Definitional unfolding of `ex1PosteriorMeas`. -/
theorem ex1PosteriorMeas_def (c : ℝ) : ex1PosteriorMeas c =
    if c ∈ Set.Icc (0 : ℝ) 90 then uniformCircleIntervalMeasure 0 90
    else if c ∈ Set.Icc (180 : ℝ) 270 then uniformCircleIntervalMeasure 180 270
    else Measure.dirac c := by rfl

/-- Hypothesis class $\mathcal{H} := \{f^c : c \in [0, 360]\}$ in Example 1 (`sec/4exp.tex:16`).
-/
def ex1HypClass : Set (EuclideanSpace ℝ (Fin 2) → Fin 2) :=
  {h : EuclideanSpace ℝ (Fin 2) → Fin 2 | ∃ c ∈ Set.Icc (0 : ℝ) 360, h = planarRotatedSepEuc c}
/-- Definitional unfolding of `ex1HypClass`. -/
theorem ex1HypClass_def : ex1HypClass =
    {h : EuclideanSpace ℝ (Fin 2) → Fin 2 |
      ∃ c ∈ Set.Icc (0 : ℝ) 360, h = planarRotatedSepEuc c} := by rfl
/-- `ex1SourceMeas` is a probability measure. -/
theorem isProbabilityMeasure_ex1SourceMeas : IsProbabilityMeasure ex1SourceMeas :=
  isProbabilityMeasure_map_unitCircle (by norm_num)
instance instIsProbabilityMeasureEx1SourceMeas : IsProbabilityMeasure ex1SourceMeas :=
  isProbabilityMeasure_ex1SourceMeas
/-- `ex1Target1Meas` is a probability measure. -/
theorem isProbabilityMeasure_ex1Target1Meas : IsProbabilityMeasure ex1Target1Meas :=
  isProbabilityMeasure_map_unitCircle (by norm_num)
instance instIsProbabilityMeasureEx1Target1Meas : IsProbabilityMeasure ex1Target1Meas :=
  isProbabilityMeasure_ex1Target1Meas
/-- `ex1Target2Meas` is a probability measure. -/
theorem isProbabilityMeasure_ex1Target2Meas : IsProbabilityMeasure ex1Target2Meas :=
  isProbabilityMeasure_map_unitCircle (by norm_num)
instance instIsProbabilityMeasureEx1Target2Meas : IsProbabilityMeasure ex1Target2Meas :=
  isProbabilityMeasure_ex1Target2Meas
/-- `ex1PostZero` is a probability measure. -/
theorem isProbabilityMeasure_ex1PostZero : IsProbabilityMeasure ex1PostZero :=
  isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (0 : ℝ) < 90)
instance instIsProbabilityMeasureEx1PostZero : IsProbabilityMeasure ex1PostZero :=
  isProbabilityMeasure_ex1PostZero
/-- `ex1PriorAngle` is a probability measure. -/
theorem isProbabilityMeasure_ex1PriorAngle : IsProbabilityMeasure ex1PriorAngle :=
  isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (0 : ℝ) < 360)
instance instIsProbabilityMeasureEx1PriorAngle : IsProbabilityMeasure ex1PriorAngle :=
  isProbabilityMeasure_ex1PriorAngle
/-- `ex1PosteriorMeas c` is a probability measure for every `c : ℝ`. -/
theorem isProbabilityMeasure_ex1PosteriorMeas (c : ℝ) :
    IsProbabilityMeasure (ex1PosteriorMeas c) := by
  rw [ex1PosteriorMeas_def]; split_ifs
  · exact isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (0 : ℝ) < 90)
  · exact isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (180 : ℝ) < 270)
  · infer_instance
instance instIsProbabilityMeasureEx1PosteriorMeas (c : ℝ) :
    IsProbabilityMeasure (ex1PosteriorMeas c) := isProbabilityMeasure_ex1PosteriorMeas c

private def ex1OppPost : Measure ℝ := uniformCircleIntervalMeasure 180 270
private instance instEx1OppPost : IsProbabilityMeasure ex1OppPost :=
  isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (180 : ℝ) < 270)

/-- Aggregated classifier $(\rho^1)^{\mathrm{A}}(\cdot \mid x^\theta)$ on $q^1$ ($\theta \in
(90, 180)$) assigns probability `1` to `0` and `0` to `1`. -/
theorem ex1_aggregate_pi1 {θ : ℝ} (hθ : θ ∈ Set.Ioo (90 : ℝ) 180) :
    (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = 1 ∧
      (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal = 0 := by
  have h1 : (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal = 0 := by
    rw [aggregateClassifierMeas_toReal, ex1PostZero_def]
    refine uniformCircleIntervalMeasure_real_eq_zero_of_disjoint (Set.disjoint_left.mpr ?_)
    intro c hc hcI
    rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite
      (by linarith [hθ.1, hcI.1]) (by linarith [hθ.2, hcI.2])] at hc
    simp [show ¬ θ + c ≤ 90 by linarith [hθ.1, hcI.1]] at hc
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
    measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ))
  rw [Fin.sum_univ_two, h1, add_zero] at hsum; exact ⟨hsum, h1⟩

/-- Aggregated classifier $(\rho^2)^{\mathrm{A}}(\cdot \mid x^\theta)$ on $q^2$ ($\theta \in
(0, 90)$) assigns probability $\theta/90$ to `0` and $1 - \theta/90$ to `1`. -/
theorem ex1_aggregate_pi2 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 90) :
    (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = θ / 90 ∧
      (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal = 1 - θ / 90 := by
  have h0 : (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = θ / 90 := by
    rw [aggregateClassifierMeas_toReal, ex1PostZero_def,
      show θ / 90 = (90 - (90 - θ)) / (90 - 0) by ring]
    refine uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc
      (by norm_num) (by linarith [hθ.1]) ?_ ?_
    · intro c ⟨hc1, hc2⟩; refine ⟨?_, by linarith [hθ.2], hc2.le⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite
        (by linarith [hθ.1, hθ.2, hc1]) (by linarith [hθ.2, hc2])]
      simp [show ¬ θ + c ≤ 90 by linarith]
    · rintro c ⟨hc, hc0, hc90⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite
        (by linarith [hθ.1, hc0]) (by linarith [hθ.2, hc90])] at hc
      by_cases hle : θ + c ≤ 90
      · simp [hle] at hc
      · exact ⟨by linarith, hc90⟩
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex1PostZero planarRotatedSepEuc
    measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ))
  rw [Fin.sum_univ_two, h0] at hsum; exact ⟨h0, by linarith⟩
/-- Optimal sample-wise risk $e^{1*}(p, q^1, f^0_p) = 0$ in Example 1. -/
theorem ex1_optimalSampleWiseRisk_pi1 :
    measureOptimalSampleWiseRisk ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target1Meas = 0 := by
  rw [measureOptimalSampleWiseRisk_def, ex1Target1Meas_def,
    circle_arc_optimal_sup_eq (by norm_num) ex1PostZero (fun _ ↦ 1)
      fun θ hθ ↦ (ex1_aggregate_pi1 hθ).1,
    maxBinaryProb_def, max_eq_left (by norm_num), intervalIntegral.integral_const]; norm_num

/-- Optimal sample-wise risk $e^{2*}(p, q^2, f^0_p) = 1/4$ (`0.25`) in Example 1. -/
theorem ex1_optimalSampleWiseRisk_pi2 :
    measureOptimalSampleWiseRisk ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas = 1 / 4 := by
  rw [measureOptimalSampleWiseRisk_def, ex1Target2Meas_def,
    circle_arc_optimal_sup_eq (by norm_num) ex1PostZero (fun θ ↦ θ / 90)
      fun θ hθ ↦ (ex1_aggregate_pi2 hθ).1,
    sub_zero, intervalIntegral.inv_mul_integral_comp_div, show (0 : ℝ) / 90 = 0 by norm_num,
    show (90 : ℝ) / 90 = 1 by norm_num, integral_maxBinaryProb_unit]; norm_num

/-- PTLU $U^1(p, q^1, f^0_p) = 0$ in Example 1. -/
theorem ex1_ptlu_pi1 :
    ptluMeas ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target1Meas = 0 := by
  rw [ex1Target1Meas_def, circle_arc_ptlu_eq (by norm_num) ex1PostZero (fun _ ↦ 1)
    fun θ hθ ↦ (ex1_aggregate_pi1 hθ).1, binEntropyBits_one, intervalIntegral.integral_zero,
    mul_zero]

/-- PTLU $U^2(p, q^2, f^0_p) = \frac{1}{2 \ln 2}$ (in bits) in Example 1. -/
theorem ex1_ptlu_pi2_bits :
    ptluMeas ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas = 1 / (2 * Real.log 2) := by
  rw [ex1Target2Meas_def, circle_arc_ptlu_eq (by norm_num) ex1PostZero (fun θ ↦ θ / 90)
    fun θ hθ ↦ (ex1_aggregate_pi2 hθ).1, sub_zero, intervalIntegral.inv_mul_integral_comp_div,
    show (0 : ℝ) / 90 = 0 by norm_num, show (90 : ℝ) / 90 = 1 by norm_num,
    integral_binEntropyBits_unit]

/-- PTLU $U^2(p, q^2, f^0_p) = 1/2$ (`0.5`, in nats) in Example 1. -/
theorem ex1_ptlu_pi2_nats :
    Real.log 2 * ptluMeas ex1PostZero planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas = 1 / 2 := by
  rw [ex1_ptlu_pi2_bits]; have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
private theorem ex1_optimalSampleWiseRisk_pi1_opp :
    measureOptimalSampleWiseRisk ex1OppPost planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target1Meas = 0 := by
  have hagg : ∀ θ ∈ Set.Ioo (90 : ℝ) 180,
      (aggregateClassifierMeas ex1OppPost planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = 0 := by
    intro θ hθ; rw [aggregateClassifierMeas_toReal, ex1OppPost]
    refine uniformCircleIntervalMeasure_real_eq_zero_of_disjoint (Set.disjoint_left.mpr ?_)
    intro c hc hcI
    rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge
      (by linarith [hθ.1, hcI.1]) (by linarith [hθ.2, hcI.2])] at hc
    simp [show 270 ≤ θ + c by linarith [hθ.1, hcI.1]] at hc
  rw [measureOptimalSampleWiseRisk_def, ex1Target1Meas_def,
    circle_arc_optimal_sup_eq (by norm_num) ex1OppPost (fun _ ↦ 0) hagg,
    maxBinaryProb_def, max_eq_right (by norm_num), intervalIntegral.integral_const]; norm_num
private theorem ex1_optimalSampleWiseRisk_pi2_opp :
    measureOptimalSampleWiseRisk ex1OppPost planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas = 1 / 4 := by
  have hagg : ∀ θ ∈ Set.Ioo (0 : ℝ) 90,
      (aggregateClassifierMeas ex1OppPost planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal = 1 - θ / 90 := by
    intro θ hθ; rw [aggregateClassifierMeas_toReal, ex1OppPost,
      show 1 - θ / 90 = ((270 - θ) - 180) / (270 - 180) by ring]
    refine uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc
      (by norm_num) (by linarith [hθ.2]) ?_ ?_
    · intro c ⟨hc1, hc2⟩; refine ⟨?_, hc1.le, by linarith [hθ.1]⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge
        (by linarith [hθ.1, hc1]) (by linarith [hθ.2, hθ.1, hc2])]
      simp [show ¬ 270 ≤ θ + c by linarith]
    · rintro c ⟨hc, hc180, hc270⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge
        (by linarith [hθ.1, hc180]) (by linarith [hθ.2, hc270])] at hc
      by_cases hle : 270 ≤ θ + c
      · simp [hle] at hc
      · exact ⟨hc180, by linarith⟩
  rw [measureOptimalSampleWiseRisk_def, ex1Target2Meas_def,
    circle_arc_optimal_sup_eq (by norm_num) ex1OppPost (fun θ ↦ 1 - θ / 90) hagg]
  simp_rw [maxBinaryProb_one_sub]
  rw [sub_zero, intervalIntegral.inv_mul_integral_comp_div, show (0 : ℝ) / 90 = 0 by norm_num,
    show (90 : ℝ) / 90 = 1 by norm_num, integral_maxBinaryProb_unit]; norm_num
/-- Optimal overall target domain risk $R^{1*}_\infty = 0$ in Example 1. -/
theorem ex1_optimalOverallRisk_pi1 :
    (∫ c, measureOptimalSampleWiseRisk (ex1PosteriorMeas c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target1Meas ∂ex1PriorAngle) = 0 := by
  have hzero : ∀ c : ℝ, measureOptimalSampleWiseRisk (ex1PosteriorMeas c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target1Meas = 0 := fun c ↦ by
    by_cases h1 : c ∈ Set.Icc (0 : ℝ) 90
    · rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c) (ν := ex1PostZero)
        (by rw [ex1PosteriorMeas_def, ex1PostZero_def]; simp [h1]), ex1_optimalSampleWiseRisk_pi1]
    · by_cases h2 : c ∈ Set.Icc (180 : ℝ) 270
      · rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c) (ν := ex1OppPost)
          (by rw [ex1PosteriorMeas_def, ex1OppPost]; simp [h1, h2]),
          ex1_optimalSampleWiseRisk_pi1_opp]
      · rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c)
          (ν := Measure.dirac c) (by rw [ex1PosteriorMeas_def]; simp [h1, h2]),
          dirac_optimalSampleWiseRisk_eq_zero]
  simp_rw [hzero]; exact MeasureTheory.integral_zero _ _

/-- Optimal overall target domain risk $R^{2*}_\infty = 1/8$ (`0.125`) in Example 1. -/
theorem ex1_optimalOverallRisk_pi2 :
    (∫ c, measureOptimalSampleWiseRisk (ex1PosteriorMeas c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas ∂ex1PriorAngle) = 1 / 8 := by
  rw [ex1PriorAngle_def, integral_uniformCircleIntervalMeasure (by norm_num : (0 : ℝ) < 360)]
  let r : ℝ → ℝ := fun c ↦ measureOptimalSampleWiseRisk (ex1PosteriorMeas c) planarRotatedSepEuc
    measurableSet_planarRotatedSepEuc_fiber ex1Target2Meas
  have hdr : ∀ c, c ∉ Set.Icc (0 : ℝ) 90 → c ∉ Set.Icc (180 : ℝ) 270 → r c = 0 := fun c h1 h2 ↦ by
    dsimp [r]; rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c)
      (ν := Measure.dirac c) (by rw [ex1PosteriorMeas_def]; simp [h1, h2]),
      dirac_optimalSampleWiseRisk_eq_zero]
  have hr1 : ∀ c ∈ Set.Ioo (0 : ℝ) 90, r c = 1 / 4 := fun c hc ↦ by
    dsimp [r]; rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c)
      (ν := ex1PostZero) (by rw [ex1PosteriorMeas_def, ex1PostZero_def]; simp [hc.1.le, hc.2.le]),
      ex1_optimalSampleWiseRisk_pi2]
  have hr2 : ∀ c ∈ Set.Ioo (90 : ℝ) 180, r c = 0 := fun c hc ↦
    hdr c (fun h ↦ by linarith [h.2, hc.1]) (fun h ↦ by linarith [h.1, hc.2])
  have hr3 : ∀ c ∈ Set.Ioo (180 : ℝ) 270, r c = 1 / 4 := fun c hc ↦ by
    have h1 : c ∉ Set.Icc (0 : ℝ) 90 := fun h ↦ by linarith [h.2, hc.1]
    dsimp [r]; rw [measureOptimalSampleWiseRisk_congr_measure (μ := ex1PosteriorMeas c)
      (ν := ex1OppPost) (by rw [ex1PosteriorMeas_def, ex1OppPost]; simp [h1, hc.1.le, hc.2.le]),
      ex1_optimalSampleWiseRisk_pi2_opp]
  have hr4 : ∀ c ∈ Set.Ioo (270 : ℝ) 360, r c = 0 := fun c hc ↦
    hdr c (fun h ↦ by linarith [h.2, hc.1]) (fun h ↦ by linarith [h.2, hc.1])
  have hi1 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (0 : ℝ) ≤ 90) hr1
  have hi2 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (90 : ℝ) ≤ 180) hr2
  have hi3 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (180 : ℝ) ≤ 270) hr3
  have hi4 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (270 : ℝ) ≤ 360) hr4
  change ((360 : ℝ) - 0)⁻¹ * (∫ c in (0 : ℝ)..360, r c) = 1 / 8
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4,
    ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    integral_congr_Ioo (by norm_num) hr1, integral_eq_zero_of_Ioo (by norm_num) hr2,
    integral_congr_Ioo (by norm_num) hr3, integral_eq_zero_of_Ioo (by norm_num) hr4,
    intervalIntegral.integral_const, intervalIntegral.integral_const]; norm_num
/-- Coordinate projections on `EuclideanSpace ℝ (Fin 2)` are measurable. -/
theorem measurable_coord (i : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
private theorem ex1_lowerHalf_source_pos_target_zero {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 180) :
    let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 < 0}
    ex1SourceMeas s ≠ 0 ∧ ((uniformCircleIntervalMeasure a b).map unitCircleDegEuc) s = 0 := by
  intro s
  have hs : MeasurableSet s := (measurableSet_le measurable_const (measurable_coord 0)).inter
    (measurableSet_lt (measurable_coord 1) measurable_const)
  refine ⟨?_, unitCircle_map_mem_eq_zero hs fun θ hθ hmem ↦ ?_⟩
  · have hreal : ex1SourceMeas.real s = 1 := by
      rw [ex1SourceMeas_def]
      refine unitCircle_map_Ioo_real_eq_one (by norm_num : (-90 : ℝ) < 0) hs fun θ hθ ↦ ⟨?_, ?_⟩
      · rw [unitCircleDegEuc_apply_zero]; exact (Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩).le
      · rw [unitCircleDegEuc_apply_one,
          show θ * Real.pi / 180 = -((-θ) * Real.pi / 180) by ring, Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi
          (by nlinarith [Real.pi_pos, hθ.2]) (by nlinarith [Real.pi_pos, hθ.1])
    intro hz; rw [Measure.real, hz, ENNReal.toReal_zero] at hreal; norm_num at hreal
  · have hsin : 0 ≤ Real.sin (θ * Real.pi / 180) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, ha, hθ.1]) (by nlinarith [Real.pi_pos, hb, hθ.2])
    have h1 := hmem.2; rw [unitCircleDegEuc_apply_one] at h1; linarith
/-- In Example 1, `InformationTheory.fDiv φ ex1SourceMeas ex1Target1Meas = ⊤` for any `φ`. -/
theorem ex1_fDiv_target1_eq_top (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex1SourceMeas ex1Target1Meas = ⊤ :=
  have h := ex1_lowerHalf_source_pos_target_zero (a := 90) (b := 180) (by norm_num) (by norm_num)
  fDiv_eq_top_of_pos_measure_zero φ h.1 h.2

/-- In Example 1, `InformationTheory.fDiv φ ex1SourceMeas ex1Target2Meas = ⊤` for any `φ`. -/
theorem ex1_fDiv_target2_eq_top (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex1SourceMeas ex1Target2Meas = ⊤ :=
  have h := ex1_lowerHalf_source_pos_target_zero (a := 0) (b := 90) (by norm_num) (by norm_num)
  fDiv_eq_top_of_pos_measure_zero φ h.1 h.2

/-- Euclidean $1$-Wasserstein lower bound $\sqrt{2} \le W_1(p, q^1)$ in Example 1. -/
theorem ex1_wasserstein_target1_ge_sqrt_two :
    ENNReal.ofReal (Real.sqrt 2) ≤ TauCeti.wassersteinEDist 1 ex1SourceMeas ex1Target1Meas := by
  have hpi := Real.pi_pos
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ ‖x‖ = 1}
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ ‖y‖ = 1}
  have hnorm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage measurable_norm
  have hS : MeasurableSet S := (measurableSet_le measurable_const (measurable_coord 0)).inter
    ((measurableSet_le (measurable_coord 1) measurable_const).inter hnorm)
  have hT₁ : MeasurableSet T₁ := (measurableSet_le (measurable_coord 0) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_coord 1)).inter hnorm)
  have hmS : ex1SourceMeas S = 1 := by
    refine unitCircle_map_mem_eq_one (by norm_num : (-90 : ℝ) < 0) hS fun θ hθ ↦
      ⟨?_, ?_, unitCircleDegEuc_norm θ⟩
    · rw [unitCircleDegEuc_apply_zero]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hpi, hθ.1], by nlinarith [hpi, hθ.2]⟩
    · rw [unitCircleDegEuc_apply_one, show θ * Real.pi / 180 = -((-θ) * Real.pi / 180) by ring,
        Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [hpi, hθ.2]) (by nlinarith [hpi, hθ.1])
  have hmT₁ : ex1Target1Meas T₁ = 1 := by
    refine unitCircle_map_mem_eq_one (by norm_num : (90 : ℝ) < 180) hT₁ fun θ hθ ↦
      ⟨?_, ?_, unitCircleDegEuc_norm θ⟩
    · rw [unitCircleDegEuc_apply_zero,
        show θ * Real.pi / 180 = Real.pi - (Real.pi - θ * Real.pi / 180) by ring,
        Real.cos_pi_sub, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hpi, hθ.2], by nlinarith [hpi, hθ.1]⟩
    · rw [unitCircleDegEuc_apply_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [hpi, hθ.1]) (by nlinarith [hpi, hθ.2])
  have haeS : ∀ᵐ z ∂π, z.1 ∈ S := ae_mem_of_measure_eq_one (hS.preimage measurable_fst)
    (by rw [← Measure.map_apply measurable_fst hS, ← Measure.fst, hπ.fst_eq, hmS])
  have haeT₁ : ∀ᵐ z ∂π, z.2 ∈ T₁ := ae_mem_of_measure_eq_one (hT₁.preimage measurable_snd)
    (by rw [← Measure.map_apply measurable_snd hT₁, ← Measure.snd, hπ.snd_eq, hmT₁])
  have hle : ∀ᵐ z ∂π, ENNReal.ofReal (Real.sqrt 2) ≤ edist z.1 z.2 := by
    filter_upwards [haeS, haeT₁] with z ⟨hx0, hx1, hxn⟩ ⟨hy0, hy1, hyn⟩
    have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → v 0 ^ 2 + v 1 ^ 2 = 1 := fun v hv ↦ by
      have h := congrArg (· ^ 2) hv
      rwa [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    have hxn2 := hsq z.1 hxn; have hyn2 := hsq z.2 hyn
    have hd2 : (2 : ℝ) ≤ dist z.1 z.2 ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]; nlinarith
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨dist_nonneg, hd2⟩)
  calc ENNReal.ofReal (Real.sqrt 2) = ∫⁻ _z, ENNReal.ofReal (Real.sqrt 2) ∂π := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ z, edist z.1 z.2 ∂π := lintegral_mono_ae hle
    _ ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          edist z.1 z.2) 1 π := by
        simpa only [eNorm_eq_self] using lintegral_eNorm_le_eLpNorm_one (μ := π)
          (f := fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2)
/-- Euclidean $1$-Wasserstein upper bound $W_1(p, q^2) \le 4 / \pi$ in Example 1. -/
theorem ex1_wasserstein_target2_le_four_div_pi :
    TauCeti.wassersteinEDist 1 ex1SourceMeas ex1Target2Meas ≤ ENNReal.ofReal (4 / Real.pi) := by
  have hpi := Real.pi_pos
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
  have hTm : Measurable T := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg)).measurable
  have hmap : ex1SourceMeas.map T = ex1Target2Meas := by
    have hcomp : T ∘ unitCircleDegEuc = unitCircleDegEuc ∘ Neg.neg := by
      ext θ i; fin_cases i <;> simp [T, neg_mul, neg_div]
    rw [ex1SourceMeas_def, Measure.map_map hTm measurable_unitCircleDegEuc, hcomp,
      ← Measure.map_map measurable_unitCircleDegEuc measurable_neg,
      uniformCircleIntervalMeasure_map_neg, neg_zero, neg_neg, ex1Target2Meas_def]
  refine hmap ▸ (TauCeti.wassersteinEDist_map_le measurable_edist hTm.aemeasurable 1).trans_eq ?_
  have hfm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ edist x (T x))
      ex1SourceMeas := (measurable_edist.comp (measurable_id.prodMk hTm)).aestronglyMeasurable
  have hdm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (dist x (T x))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_id.dist hTm)
  rw [eLpNorm_one_eq_lintegral_eNorm hfm, ex1SourceMeas_def]
  simp only [eNorm_eq_self, edist_dist]; rw [lintegral_map hdm measurable_unitCircleDegEuc]
  let g : ℝ → ℝ := fun θ ↦ 2 * |Real.sin (θ * Real.pi / 180)|
  have hg_eq : ∀ θ : ℝ, dist (unitCircleDegEuc θ) (T (unitCircleDegEuc θ)) = g θ := fun θ ↦ by
    have hsq : dist (unitCircleDegEuc θ) (T (unitCircleDegEuc θ)) ^ 2 = (g θ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [T, g, sub_neg_eq_add, mul_pow, sq_abs]; ring
    nlinarith [(dist_nonneg : 0 ≤ dist (unitCircleDegEuc θ) (T (unitCircleDegEuc θ))),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (Real.sin (θ * Real.pi / 180)))]
  simp_rw [hg_eq]
  have hgi : Integrable g (uniformCircleIntervalMeasure (-90) 0) := by
    let _ := isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (-90 : ℝ) < 0)
    have hgc : Continuous g := by dsimp [g]; fun_prop
    refine (integrable_const (2 : ℝ)).mono' hgc.measurable.aestronglyMeasurable
      (.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))]
    have hsin := Real.abs_sin_le_one (θ * Real.pi / 180); dsimp [g]; linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hgi
    (.of_forall fun θ ↦ mul_nonneg (by norm_num) (abs_nonneg _)),
    integral_uniformCircleIntervalMeasure (by norm_num : (-90 : ℝ) < 0)]
  have hint_eq : (∫ θ in (-90 : ℝ)..0, g θ) =
      ∫ θ in (-90 : ℝ)..0, (-2) * Real.sin (θ * Real.pi / 180) := by
    refine integral_congr_Ioo (by norm_num) fun θ hθ ↦ ?_
    have hsin_le : Real.sin (θ * Real.pi / 180) ≤ 0 := by
      rw [show θ * Real.pi / 180 = -((-θ) * Real.pi / 180) by ring, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [hpi, hθ.2]) (by nlinarith [hpi, hθ.1])
    dsimp [g]; rw [abs_of_nonpos hsin_le]; ring
  let F : ℝ → ℝ := fun θ ↦ (360 / Real.pi) * Real.cos (θ * Real.pi / 180)
  have hderiv : ∀ θ ∈ Set.uIcc (-90 : ℝ) 0,
      HasDerivAt F ((-2) * Real.sin (θ * Real.pi / 180)) θ := fun θ _ ↦ by
    have hd := ((Real.hasDerivAt_cos (θ * (Real.pi / 180))).comp θ
      ((hasDerivAt_id θ).mul_const (Real.pi / 180))).const_mul (360 / Real.pi)
    convert hd using 1
    · ext x; simp only [F, Function.comp_apply, id_eq]; ring_nf
    · simp only [mul_div_assoc]; field_simp [Real.pi_ne_zero]; ring
  have hint : (∫ θ in (-90 : ℝ)..0, (-2) * Real.sin (θ * Real.pi / 180)) = 360 / Real.pi := by
    have hc : Continuous (fun θ : ℝ ↦ (-2) * Real.sin (θ * Real.pi / 180)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable (-90) 0)]
    simp only [F, zero_mul, zero_div, Real.cos_zero, mul_one,
      show (-90 : ℝ) * Real.pi / 180 = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two, mul_zero, sub_zero]
  rw [hint_eq, hint]; congr 1; ring
/-- Strict Euclidean $1$-Wasserstein ordering $W_1(p, q^2) < W_1(p, q^1)$ in Example 1. -/
theorem ex1_wasserstein_target2_lt_target1 :
    TauCeti.wassersteinEDist 1 ex1SourceMeas ex1Target2Meas <
      TauCeti.wassersteinEDist 1 ex1SourceMeas ex1Target1Meas := by
  have hpi : 3 < Real.pi := by
    have hlt := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at hlt; linarith
  have hlt : 4 / Real.pi < Real.sqrt 2 := by
    have hsq : (4 / Real.pi) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, div_pow, div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]
  exact ex1_wasserstein_target2_le_four_div_pi.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr zero_lt_two)).mpr hlt |>.trans_le
      ex1_wasserstein_target1_ge_sqrt_two)

/-- Under `ex1SourceMeas`, every pair of classifiers with $c, c' \in [0, 90]$ has zero
disagreement risk. -/
theorem ex1_source_targetRisk_eq_zero {c c' : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 90) (hc' : c' ∈ Set.Icc (0 : ℝ) 90) :
    measureTargetRisk ex1SourceMeas (planarRotatedSepEuc c) (planarRotatedSepEuc c') = 0 :=
  circle_arc_targetRisk_eq_zero_of_le (by norm_num) (by linarith [hc.1]) (by linarith [hc'.1])
    (by linarith [hc.2]) (by linarith [hc'.2])

/-- Antipodal target-vs-source risk symmetry in Example 1 (`sec/4exp.tex:63`):
$R(f^{c'} \mid q^1, f^c) = R(f^{c'} \mid p, f^c)$ for all $c, c' \in \mathbb{R}$. -/
theorem ex1_target1_targetRisk_eq_source (c c' : ℝ) :
    measureTargetRisk ex1Target1Meas (planarRotatedSepEuc c) (planarRotatedSepEuc c') =
      measureTargetRisk ex1SourceMeas (planarRotatedSepEuc c) (planarRotatedSepEuc c') := by
  rw [ex1Target1Meas_def, ex1SourceMeas_def,
    measureTargetRisk_map_circle (by norm_num : (90 : ℝ) < 180),
    measureTargetRisk_map_circle (by norm_num : (-90 : ℝ) < 0)]
  have hinv : ((180 : ℝ) - 90)⁻¹ = ((0 : ℝ) - (-90))⁻¹ := by norm_num
  rw [hinv]; congr 1
  let F : ℝ → ℝ := fun θ ↦
    if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
        planarRotatedSepEuc c (unitCircleDegEuc θ) then 1 else 0
  have hshift : (∫ θ in (90 : ℝ)..180, F θ) = ∫ θ in (-90 : ℝ)..0, F (θ + 180) := by
    conv_lhs => rw [show (180 : ℝ) = 0 + 180 by norm_num, show (90 : ℝ) = -90 + 180 by norm_num]
    exact (intervalIntegral.integral_comp_add_right (a := -90) (b := 0) F 180).symm
  change (∫ θ in (90 : ℝ)..180, F θ) = ∫ θ in (-90 : ℝ)..0, F θ
  rw [hshift]
  refine intervalIntegral.integral_congr_ae ?_
  have hnull_cos : ∀ d : ℝ,
      volume {θ : ℝ | Real.cos ((θ + d) * Real.pi / 180) = 0} = 0 := fun d ↦ by
    have hsub : {θ : ℝ | Real.cos ((θ + d) * Real.pi / 180) = 0} ⊆
        Set.range (fun k : ℤ ↦ ((2 * (k : ℝ) + 1) * 90 - d)) := by
      intro θ hθ
      rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hθ
      obtain ⟨k, hk⟩ := hθ
      refine ⟨k, ?_⟩
      have hk' : ((2 * (k : ℝ) + 1) * Real.pi / 2) * (180 / Real.pi) =
          ((θ + d) * Real.pi / 180) * (180 / Real.pi) := by rw [hk]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp at hk'
      linarith
    exact Set.Countable.measure_zero ((Set.countable_range _).mono hsub) volume
  have hae1 : ∀ᵐ θ ∂volume, Real.cos ((θ + c) * Real.pi / 180) ≠ 0 :=
    ae_iff.mpr (by simpa using hnull_cos c)
  have hae2 : ∀ᵐ θ ∂volume, Real.cos ((θ + c') * Real.pi / 180) ≠ 0 :=
    ae_iff.mpr (by simpa using hnull_cos c')
  filter_upwards [hae1, hae2] with θ hc0 hc'0 _
  have hflip : ∀ d : ℝ, Real.cos ((θ + d) * Real.pi / 180) ≠ 0 →
      (0 ≤ Real.cos ((θ + 180 + d) * Real.pi / 180) ↔
        ¬ 0 ≤ Real.cos ((θ + d) * Real.pi / 180)) := fun d hd0 ↦ by
    rw [show (θ + 180 + d) * Real.pi / 180 = (θ + d) * Real.pi / 180 + Real.pi by ring,
      Real.cos_add_pi, neg_nonneg]
    exact ⟨fun hle hge ↦ hd0 (le_antisymm hle hge), fun hnot ↦ le_of_not_ge hnot⟩
  dsimp [F]
  simp only [planarRotatedSepEuc_unitCircleDegEuc_cos, hflip c' hc'0, hflip c hc0]
  by_cases h1 : 0 ≤ Real.cos ((θ + c') * Real.pi / 180) <;>
    by_cases h2 : 0 ≤ Real.cos ((θ + c) * Real.pi / 180) <;> simp [h1, h2]

/-- Source consistency characterization on $c \in [0, 360]$ in Example 1: $R(f^c \mid p, f^0) = 0$
if and only if $c \in [0, 90]$ or $c = 360$. -/
theorem ex1_source_consistent_at_zero_iff {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 360) :
    measureTargetRisk ex1SourceMeas (planarRotatedSepEuc 0) (planarRotatedSepEuc c) = 0 ↔
      c ∈ Set.Icc (0 : ℝ) 90 ∨ c = 360 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨le_rfl, by norm_num⟩
  constructor
  · intro hzero
    by_contra hnot
    simp only [not_or, Set.mem_Icc, not_and_or, not_le] at hnot
    have hc_gt : 90 < c := by
      rcases hnot.1 with hlt | hgt
      · linarith [hc.1]
      · exact hgt
    have hc_lt : c < 360 := lt_of_le_of_ne hc.2 hnot.2
    let a₁ : ℝ := max (-90) (90 - c)
    let b₁ : ℝ := min 0 (270 - c)
    have hab : a₁ < b₁ :=
      lt_min (max_lt (by norm_num) (by linarith)) (max_lt (by linarith) (by linarith))
    have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
        planarRotatedSepEuc c x ≠ planarRotatedSepEuc 0 x} :=
      ((measurable_planarRotatedSepEuc_eval c).prodMk
        (measurable_planarRotatedSepEuc_eval 0))
        (.of_discrete (s := {p : Fin 2 × Fin 2 | p.1 ≠ p.2}))
    have hsub : Set.Ioo a₁ b₁ ⊆
        (unitCircleDegEuc ⁻¹' {x | planarRotatedSepEuc c x ≠ planarRotatedSepEuc 0 x}) ∩
          Set.Icc (-90) 0 := by
      intro θ hθ
      have hθ90 : -90 < θ := (le_max_left (-90 : ℝ) (90 - c)).trans_lt hθ.1
      have hθ0 : θ < 0 := hθ.2.trans_le (min_le_left 0 (270 - c))
      have hθc_gt : 90 < θ + c := by linarith [le_max_right (-90 : ℝ) (90 - c), hθ.1]
      have hθc_lt : θ + c < 270 := by linarith [min_le_right (0 : ℝ) (270 - c), hθ.2]
      have hf0 : planarRotatedSepEuc 0 (unitCircleDegEuc θ) = 1 := by
        rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith) (by linarith)]
        split_ifs <;> [rfl; linarith]
      have hfc : planarRotatedSepEuc c (unitCircleDegEuc θ) = 0 := by
        rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite (by linarith) hθc_lt]
        split_ifs <;> [linarith; rfl]
      exact ⟨by simp [hf0, hfc], hθ90.le, hθ0.le⟩
    let _ := isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (-90 : ℝ) < 0)
    have hpos_int : 0 < (uniformCircleIntervalMeasure (-90) 0).real
        (unitCircleDegEuc ⁻¹' {x | planarRotatedSepEuc c x ≠ planarRotatedSepEuc 0 x}) := by
      have hlo : (b₁ - a₁) / (0 - (-90)) ≤ (uniformCircleIntervalMeasure (-90) 0).real
          (unitCircleDegEuc ⁻¹' {x | planarRotatedSepEuc c x ≠ planarRotatedSepEuc 0 x}) := by
        rw [← uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc
          (by norm_num : (-90 : ℝ) < 0) hab.le
          (Set.subset_inter (fun θ hθ ↦ hθ)
            (fun θ hθ ↦ ⟨((le_max_left (-90 : ℝ) _).trans_lt hθ.1).le,
              (hθ.2.trans_le (min_le_left 0 _)).le⟩))
          (fun _ hθ ↦ ⟨hθ.1.1.le, hθ.1.2.le⟩)]
        exact measureReal_mono fun θ hθ ↦ (hsub hθ).1
      linarith [div_pos (sub_pos.mpr hab) (by norm_num : (0 : ℝ) < 0 - (-90))]
    rw [measureTargetRisk_def, ex1SourceMeas_def, Measure.real,
      Measure.map_apply measurable_unitCircleDegEuc hs, ← Measure.real] at hzero
    linarith
  · rintro (hc90 | rfl)
    · exact ex1_source_targetRisk_eq_zero h0 hc90
    · have h360 : ∀ θ : ℝ,
          planarRotatedSepEuc 360 (unitCircleDegEuc θ) =
            planarRotatedSepEuc 0 (unitCircleDegEuc θ) := fun θ ↦ by
        simp only [planarRotatedSepEuc_unitCircleDegEuc_cos,
          show (θ + 360) * Real.pi / 180 = (θ + 0) * Real.pi / 180 + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      rw [ex1SourceMeas_def, measureTargetRisk_map_circle (by norm_num : (-90 : ℝ) < 0)]
      simp [h360]

/-- Under `ex1Target1Meas`, every pair of classifiers with $c, c' \in [0, 90]$ has zero
disagreement risk. -/
theorem ex1_target1_targetRisk_eq_zero {c c' : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 90) (hc' : c' ∈ Set.Icc (0 : ℝ) 90) :
    measureTargetRisk ex1Target1Meas (planarRotatedSepEuc c) (planarRotatedSepEuc c') = 0 := by
  rw [ex1_target1_targetRisk_eq_source, ex1_source_targetRisk_eq_zero hc hc']

/-- Under `ex1Target2Meas`, disagreement risk between $f^c$ and $f^{c'}$ for $c, c' \in [0, 90]$
equals $|c - c'| / 90$. -/
theorem ex1_target2_targetRisk_eq {c c' : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 90) (hc' : c' ∈ Set.Icc (0 : ℝ) 90) :
    measureTargetRisk ex1Target2Meas (planarRotatedSepEuc c) (planarRotatedSepEuc c') =
      |c - c'| / 90 := by
  have h := circle_arc_targetRisk_eq_of_split (a := 0) (b := 90) (c := c) (c' := c') (by norm_num)
    ⟨by linarith [hc.2], by linarith [hc.1], by linarith [hc.1], by linarith [hc.2]⟩
    ⟨by linarith [hc'.2], by linarith [hc'.1], by linarith [hc'.1], by linarith [hc'.2]⟩
  simpa [ex1Target2Meas_def] using h

/-- In Example 1, $d_{\mathcal{H}\Delta\mathcal{H}}(p \Vert q^1) = 0$ on the full `[0, 360]` class
`ex1HypClass`. -/
theorem ex1_hDeltaHDiv_pi1 :
    measureHDeltaHDiv ex1SourceMeas ex1Target1Meas ex1HypClass = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨le_rfl, by norm_num⟩
  rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
  exact sSup_eq_of_mem_of_le
    ⟨planarRotatedSepEuc 0, ⟨0, h0, rfl⟩, planarRotatedSepEuc 0, ⟨0, h0, rfl⟩,
      by rw [ex1_target1_targetRisk_eq_source]; norm_num⟩
    (by rintro v ⟨_, ⟨c, _, rfl⟩, _, ⟨c', _, rfl⟩, rfl⟩
        rw [ex1_target1_targetRisk_eq_source]; norm_num)

/-- In Example 1, $d_{\mathcal{H}\Delta\mathcal{H}}(p \Vert q^2) = 1$ on the full `[0, 360]` class
`ex1HypClass`. -/
theorem ex1_hDeltaHDiv_pi2 :
    measureHDeltaHDiv ex1SourceMeas ex1Target2Meas ex1HypClass = 1 := by
  have h0_90 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨le_rfl, by norm_num⟩
  have h90_90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨le_rfl, by norm_num⟩
  have h90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨by norm_num, by norm_num⟩
  rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
  refine sSup_eq_of_mem_of_le
    ⟨planarRotatedSepEuc 90, ⟨90, h90, rfl⟩, planarRotatedSepEuc 0, ⟨0, h0, rfl⟩,
      by rw [ex1_source_targetRisk_eq_zero h90_90 h0_90,
        ex1_target2_targetRisk_eq h90_90 h0_90]; norm_num⟩ ?_
  rintro v ⟨h, -, h', -, rfl⟩
  rw [abs_le]
  have hs0 := measureTargetRisk_nonneg ex1SourceMeas h h'
  have hs1 := measureTargetRisk_le_one ex1SourceMeas h h'
  have ht0 := measureTargetRisk_nonneg ex1Target2Meas h h'
  have ht1 := measureTargetRisk_le_one ex1Target2Meas h h'
  constructor <;> linarith

/-- In Example 1, $d_{\mathcal{Y}}(p \Vert q^1) = 0$ for ground truth $f^0$ on `ex1HypClass`. -/
theorem ex1_yDiscrepancy_pi1 :
    measureYDiscrepancy ex1SourceMeas ex1Target1Meas ex1HypClass (planarRotatedSepEuc 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨le_rfl, by norm_num⟩
  rw [measureYDiscrepancy_def, yDiscrepancy_def]
  exact sSup_eq_of_mem_of_le ⟨planarRotatedSepEuc 0, ⟨0, h0, rfl⟩,
      by rw [ex1_target1_targetRisk_eq_source]; norm_num⟩
    (by rintro v ⟨_, ⟨c, _, rfl⟩, rfl⟩
        rw [ex1_target1_targetRisk_eq_source]; norm_num)

/-- In Example 1, $d_{\mathcal{Y}}(p \Vert q^2) = 1$ for ground truth $f^0$ on `ex1HypClass`. -/
theorem ex1_yDiscrepancy_pi2 :
    measureYDiscrepancy ex1SourceMeas ex1Target2Meas ex1HypClass (planarRotatedSepEuc 0) = 1 := by
  have h0_90 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨le_rfl, by norm_num⟩
  have h90_90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨by norm_num, le_rfl⟩
  have h90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨by norm_num, by norm_num⟩
  rw [measureYDiscrepancy_def, yDiscrepancy_def]
  refine sSup_eq_of_mem_of_le ⟨planarRotatedSepEuc 90, ⟨90, h90, rfl⟩,
      by rw [ex1_source_targetRisk_eq_zero h90_90 h0_90,
        ex1_target2_targetRisk_eq h90_90 h0_90]; norm_num⟩ ?_
  rintro v ⟨h, -, rfl⟩
  rw [abs_le]
  have hs0 := measureTargetRisk_nonneg ex1SourceMeas h (planarRotatedSepEuc 0)
  have hs1 := measureTargetRisk_le_one ex1SourceMeas h (planarRotatedSepEuc 0)
  have ht0 := measureTargetRisk_nonneg ex1Target2Meas h (planarRotatedSepEuc 0)
  have ht1 := measureTargetRisk_le_one ex1Target2Meas h (planarRotatedSepEuc 0)
  constructor <;> linarith

/-- In Example 1, UDA instance $\pi^1$ admits marginal transfer exponent $\gamma = 1$ on the full
`[0, 360]` class `ex1HypClass`. -/
theorem ex1_hasMarginalTransferExponent_pi1 :
    MeasureHasMarginalTransferExponent ex1SourceMeas ex1Target1Meas
      ex1HypClass (planarRotatedSepEuc 0) 1 := by
  rw [measureHasMarginalTransferExponent_iff, ← hasMarginalTransferExponent_iff]
  refine hasMarginalTransferExponent_one_of_eq
    (measureTargetRisk ex1SourceMeas) (measureTargetRisk ex1Target1Meas)
    ex1HypClass (planarRotatedSepEuc 0) fun _ hmem ↦ ?_
  rcases hmem with ⟨c, _, h⟩; subst h
  rw [ex1_target1_targetRisk_eq_source]

/-- In Example 1, UDA instance $\pi^2$ admits no finite marginal transfer exponent $\gamma$. -/
theorem ex1_not_hasMarginalTransferExponent_pi2 (γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex1SourceMeas ex1Target2Meas
      ex1HypClass (planarRotatedSepEuc 0) γ := by
  have h0_90 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨le_rfl, by norm_num⟩
  have h90_90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 90 := ⟨by norm_num, le_rfl⟩
  have h90 : (90 : ℝ) ∈ Set.Icc (0 : ℝ) 360 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < measureTargetRisk ex1Target2Meas (planarRotatedSepEuc 90)
      (planarRotatedSepEuc 0) := by rw [ex1_target2_targetRisk_eq h90_90 h0_90]; norm_num
  have hn := not_hasMarginalTransferExponent_of_zero_source_pos_target
    (measureTargetRisk ex1SourceMeas) (measureTargetRisk ex1Target2Meas)
    ex1HypClass (planarRotatedSepEuc 0) (planarRotatedSepEuc 90) ⟨90, h90, rfl⟩
    (ex1_source_targetRisk_eq_zero h90_90 h0_90) hpos γ
  rwa [hasMarginalTransferExponent_iff, ← measureHasMarginalTransferExponent_iff] at hn

end Papers.arxiv_2507_06552

end
