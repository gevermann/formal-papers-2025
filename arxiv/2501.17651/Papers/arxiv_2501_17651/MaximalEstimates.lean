module

/-
Source paper attribution (adapted work):
Adapted from Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang,
"Self-improving properties of weighted norm inequalities on metric measure spaces",
arXiv:2501.17651 (v1), https://arxiv.org/abs/2501.17651 (Copyright © 2025 the authors),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties
per Section 5). Lean 4 formalization adapted by AI; no endorsement by the authors is implied.
See Papers/arxiv_2501_17651/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import Papers.arxiv_2501_17651.MuckenhouptWeights

/-!
# Weighted Maximal Function Estimates on Metric Measure Spaces

This module formalizes the weighted Hardy–Littlewood maximal function estimates of Kinnunen,
Lehrbäck, Vähäkangas, and Yang (`arXiv:2501.17651v1`), establishing the weighted uncentered maximal
operator $M^{*,w}$, the necessity of $w \in A_p$ (with sharp bound $[w]_{A_p} \le C_1$) from
weighted $L^p(w\,d\mu)$ boundedness of the uncentered maximal operator on nonnegative boundedly
supported $L^\infty$ test functions, the strong-type $(p, p)$ bound for $M^{*,w}$ under doubling
weights, and the quantitative weighted strong-type $(p, p)$ maximal inequality for $M^*$ when
$w \in A_p$.

## Main declarations

- `Papers.arxiv_2501_17651.weightedUncenteredMaximal`,
  `Papers.arxiv_2501_17651.weightedUncenteredMaximal_def`,
  `Papers.arxiv_2501_17651.weightedUncenteredMaximal_apply`,
  `Papers.arxiv_2501_17651.weightedUncenteredMaximal_one`,
  `Papers.arxiv_2501_17651.weightedUncenteredMaximal_eq_iSup`,
  `Papers.arxiv_2501_17651.setLAverage_le_weightedUncenteredMaximal`,
  `Papers.arxiv_2501_17651.weightedUncenteredMaximal_le`,
  `Papers.arxiv_2501_17651.measurable_weightedUncenteredMaximal`: the weighted uncentered maximal
  operator $M^{*,w} f$, its specialization $M^{*,1} f = M^* f$, open-ball average domination, and
  measurability.
- `Papers.arxiv_2501_17651.isMuckenhouptApWeight_of_boundedSupport_bound`: if
  $\int_X (M^* f)^p w\,d\mu \le C_1 \int_X f^p w\,d\mu$ holds for all nonnegative boundedly
  supported $f \in L^\infty(\mu)$, then $1 \le C_1$, $w \in A_p(\mu)$, and $[w]_{A_p} \le C_1$.
- `Papers.arxiv_2501_17651.doublingMaximalConst`,
  `Papers.arxiv_2501_17651.doublingMaximalConst_def`,
  `Papers.arxiv_2501_17651.doublingMaximalConst_pos`,
  `Papers.arxiv_2501_17651.doublingMaximalConst_mono_right`,
  `Papers.arxiv_2501_17651.lintegral_weightedUncenteredMaximal_rpow_le`,
  `Papers.arxiv_2501_17651.eLpNorm_weightedUncenteredMaximal_le`,
  `Papers.arxiv_2501_17651.MemLp.weightedUncenteredMaximal`: explicit strong-type $(p, p)$ constant
  $C(p, c_w)$ and $L^p(w\,d\mu)$ boundedness of $M^{*,w}$ for doubling weights.
- `Papers.arxiv_2501_17651.lernerMaximalConst`, `Papers.arxiv_2501_17651.lernerMaximalConst_def`,
  `Papers.arxiv_2501_17651.lernerMaximalConst_nonneg`,
  `Papers.arxiv_2501_17651.lernerMaximalConst_mono_right`,
  `Papers.arxiv_2501_17651.lernerMaximalConst_pos`,
  `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le`,
  `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_le_of_isMuckenhouptApWeight`,
  `Papers.arxiv_2501_17651.eLpNorm_uncenteredMaximalFunction_le_of_apCharacteristic_le`,
  `Papers.arxiv_2501_17651.MemLp.uncenteredMaximalFunction_of_isMuckenhouptApWeight`,
  `MemLp.toReal_uncenteredMaximalFunction_of_isMuckenhouptApWeight`: explicit
  quantitative constant $C(c_\mu, p, \kappa)$ (monotone in $\kappa$) and Lerner-type weighted
  strong-type $(p, p)$ maximal inequality for $w \in A_p(\mu)$.

## Source correspondence

- `arXiv:2501.17651v1`, Section 4 (`\label{s.max}`):
  - Lines 589–598 (`\label{def.non_centered_maximal}`):
    `Papers.arxiv_2501_17651.weightedUncenteredMaximal`,
    `Papers.arxiv_2501_17651.weightedUncenteredMaximal_one`,
    `Papers.arxiv_2501_17651.weightedUncenteredMaximal_eq_iSup`.
  - Lines 605–648 (`\label{l.Ap_easier}`, `\eqref{e.Bint}`):
    `Papers.arxiv_2501_17651.isMuckenhouptApWeight_of_boundedSupport_bound`.
  - Lines 657–664 (`\label{l.M_doubling_bdd}`): `Papers.arxiv_2501_17651.doublingMaximalConst`,
    `Papers.arxiv_2501_17651.eLpNorm_weightedUncenteredMaximal_le`,
    `Papers.arxiv_2501_17651.lintegral_weightedUncenteredMaximal_rpow_le`,
    `Papers.arxiv_2501_17651.MemLp.weightedUncenteredMaximal`.
  - Lines 670–727 (`\label{t.max_lerner}`): `Papers.arxiv_2501_17651.lernerMaximalConst`,
    `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le`,
    `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_le_of_isMuckenhouptApWeight`,
    `Papers.arxiv_2501_17651.MemLp.uncenteredMaximalFunction_of_isMuckenhouptApWeight`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17651

/-! ### 1. The Weighted Uncentered Maximal Operator -/

section WeightedMaximalOperator

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The *weighted uncentered Hardy–Littlewood maximal function* $M^{*,w} f(x)$ of `f : X → F` with
respect to a measure `μ` and real density `w : X → ℝ`, defined as
`TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w) f x`. -/
noncomputable def weightedUncenteredMaximal (μ : Measure X) (w : X → ℝ) (f : X → F) (x : X) :
    ℝ≥0∞ :=
  TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w) f x

/-- Definitional unfolding of `MeasureTheory.weightedUncenteredMaximal`. -/
theorem weightedUncenteredMaximal_def (μ : Measure X) (w : X → ℝ) (f : X → F) (x : X) :
    weightedUncenteredMaximal μ w f x =
      TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w) f x :=
  rfl

/-- Pointwise evaluation of `weightedUncenteredMaximal` via `TauCeti.uncenteredMaximalFunction`. -/
@[simp, grind =]
theorem weightedUncenteredMaximal_apply (μ : Measure X) (w : X → ℝ) (f : X → F) (x : X) :
    weightedUncenteredMaximal μ w f x =
      TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w) f x :=
  rfl

/-- When `w = fun _ ↦ 1`, the weighted uncentered maximal operator coincides with the unweighted
uncentered maximal operator `TauCeti.uncenteredMaximalFunction μ f`. -/
@[simp]
theorem weightedUncenteredMaximal_one (μ : Measure X) (f : X → F) :
    weightedUncenteredMaximal μ (fun _ ↦ 1) f = TauCeti.uncenteredMaximalFunction μ f := by
  ext x
  simp

/-- Explicit open-ball supremum representation of `weightedUncenteredMaximal`. -/
theorem weightedUncenteredMaximal_eq_iSup (μ : Measure X) (w : X → ℝ) (f : X → F) (x : X) :
    weightedUncenteredMaximal μ w f x =
      ⨆ (y : X) (r : ℝ) (_ : x ∈ Metric.ball y r),
        ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂metricWeightMeasure μ w := by
  rw [weightedUncenteredMaximal_def, TauCeti.uncenteredMaximalFunction_def]

/-- Every weighted open-ball average of `‖f‖ₑ` over a ball containing `x` is bounded above by
`weightedUncenteredMaximal μ w f x`. -/
theorem setLAverage_le_weightedUncenteredMaximal (μ : Measure X) (w : X → ℝ) (f : X → F)
    {x y : X} {r : ℝ} (hx : x ∈ Metric.ball y r) :
    ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂metricWeightMeasure μ w ≤
      weightedUncenteredMaximal μ w f x := by
  rw [weightedUncenteredMaximal_def]
  exact TauCeti.setLAverage_le_uncenteredMaximalFunction _ f hx

/-- Least-upper-bound principle for `weightedUncenteredMaximal` over open balls containing `x`. -/
theorem weightedUncenteredMaximal_le {μ : Measure X} {w : X → ℝ} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ y r, x ∈ Metric.ball y r →
      ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂metricWeightMeasure μ w ≤ a) :
    weightedUncenteredMaximal μ w f x ≤ a := by
  rw [weightedUncenteredMaximal_def]
  exact TauCeti.uncenteredMaximalFunction_le h

/-- On an opens-measurable pseudometric space, `weightedUncenteredMaximal μ w f` is measurable
without measurability or integrability assumptions on `w` or `f`. -/
@[fun_prop]
theorem measurable_weightedUncenteredMaximal [OpensMeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (f : X → F) :
    Measurable (weightedUncenteredMaximal μ w f) := by
  change Measurable (TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w) f)
  exact TauCeti.measurable_uncenteredMaximalFunction _ f

end WeightedMaximalOperator

/-! ### 2. Sufficient Bounded-Support Test Condition for $A_p$ Membership -/

section BoundedSupportToAp

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

/-- **Sufficient bounded-support maximal test condition for $w \in A_p$**: on a nonempty
opens-measurable pseudometric space carrying a Borel-regular metric measure `μ`, if `1 < p`, `w` is
a metric weight, and
`∫⁻ x, (M^* f x)^p d(w dμ) ≤ ENNReal.ofReal C₁ * ∫⁻ x, (f x)^p d(w dμ)` holds for every nonnegative
essentially bounded `f` (`MemLp f ⊤ μ`) with bounded support (`HasBoundedSupport f`), then
`1 ≤ C₁`, `IsMuckenhouptApWeight μ p w`, `apCharacteristic μ p w ≤ ENNReal.ofReal C₁`, and
`(apCharacteristic μ p w).toReal ≤ C₁`. -/
theorem isMuckenhouptApWeight_of_boundedSupport_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w)
    {C₁ : ℝ}
    (hbound : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → MemLp f ⊤ μ → HasBoundedSupport f →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂metricWeightMeasure μ w) :
    1 ≤ C₁ ∧ IsMuckenhouptApWeight μ p w ∧ apCharacteristic μ p w ≤ ENNReal.ofReal C₁ ∧
      (apCharacteristic μ p w).toReal ≤ C₁ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_neg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hp)
  have h1C₁ : 1 ≤ C₁ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let B₀ := Metric.ball x₀ 1
    let f₀ : X → ℝ := B₀.indicator (fun _ ↦ 1)
    have hB₀_0 : 0 < μ B₀ := IsBorelRegularMetricMeasure.measure_ball_pos μ x₀ zero_lt_one
    have hB₀_top : μ B₀ < ∞ := IsBorelRegularMetricMeasure.measure_ball_lt_top μ x₀ zero_lt_one
    have hwB₀_0 : 0 < metricWeightMeasure μ w B₀ :=
      hw.metricWeightMeasure_ball_pos x₀ zero_lt_one
    have hwB₀_top : metricWeightMeasure μ w B₀ < ∞ :=
      hw.metricWeightMeasure_ball_lt_top x₀ zero_lt_one
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hf₀_bdd : MemLp f₀ ⊤ μ :=
      memLp_top_of_bound
        (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable 1
        (.of_forall fun x ↦ by by_cases hx : x ∈ B₀ <;> simp [f₀, hx])
    have hf₀_supp : HasBoundedSupport f₀ := HasBoundedSupport.indicator_ball zero_lt_one
    have hf₀_rhs : ∫⁻ x, ENNReal.ofReal (f₀ x) ^ p ∂metricWeightMeasure μ w =
        metricWeightMeasure μ w B₀ := by
      have hfp : (fun x ↦ ENNReal.ofReal (f₀ x) ^ p) = B₀.indicator (fun _ ↦ 1) := by
        ext x; by_cases hx : x ∈ B₀ <;> simp [f₀, hx, ENNReal.zero_rpow_of_pos hp_pos]
      rw [hfp, lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_one]
    have hf₀_lhs : metricWeightMeasure μ w B₀ ≤
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f₀ x ^ p ∂metricWeightMeasure μ w := by
      have h1_le : ∀ x ∈ B₀, (1 : ℝ≥0∞) ≤ TauCeti.uncenteredMaximalFunction μ f₀ x ^ p := by
        intro x hx
        have havg : (1 : ℝ≥0∞) = ⨍⁻ y in B₀, ‖f₀ y‖ₑ ∂μ := by
          rw [setLAverage_eq]
          have hen : (fun y ↦ ‖f₀ y‖ₑ) = B₀.indicator (fun _ ↦ 1) := by
            ext y; by_cases hy : y ∈ B₀ <;> simp [f₀, hy]
          rw [hen, setLIntegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_one,
            inter_self, ENNReal.div_self hB₀_0.ne' hB₀_top.ne]
        calc (1 : ℝ≥0∞) = 1 ^ p := (ENNReal.one_rpow p).symm
          _ ≤ TauCeti.uncenteredMaximalFunction μ f₀ x ^ p :=
            ENNReal.rpow_le_rpow
              (havg.le.trans (TauCeti.setLAverage_le_uncenteredMaximalFunction μ f₀ hx)) hp_pos.le
      calc metricWeightMeasure μ w B₀
        _ = ∫⁻ _ in B₀, (1 : ℝ≥0∞) ∂metricWeightMeasure μ w := (setLIntegral_one B₀).symm
        _ ≤ ∫⁻ x in B₀, TauCeti.uncenteredMaximalFunction μ f₀ x ^ p ∂metricWeightMeasure μ w :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet h1_le
        _ ≤ ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f₀ x ^ p ∂metricWeightMeasure μ w :=
          setLIntegral_le_lintegral _ _
    have hmul : 1 * metricWeightMeasure μ w B₀ ≤
        ENNReal.ofReal C₁ * metricWeightMeasure μ w B₀ := by
      calc 1 * metricWeightMeasure μ w B₀
        _ = metricWeightMeasure μ w B₀ := one_mul _
        _ ≤ ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f₀ x ^ p ∂metricWeightMeasure μ w := hf₀_lhs
        _ ≤ ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (f₀ x) ^ p ∂metricWeightMeasure μ w :=
          hbound f₀ hf₀_nn hf₀_bdd hf₀_supp
        _ = ENNReal.ofReal C₁ * metricWeightMeasure μ w B₀ := by rw [hf₀_rhs]
    have hone_le_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C₁ :=
      (ENNReal.mul_le_mul_iff_left hwB₀_0.ne' hwB₀_top.ne).mp hmul
    have hC₁_pos : 0 < C₁ := ENNReal.ofReal_pos.mp (zero_lt_one.trans_le hone_le_enn)
    exact (ENNReal.ofReal_le_ofReal_iff hC₁_pos.le).mp (by simpa using hone_le_enn)
  have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans h1C₁
  have hstep_eps : ∀ (x₀ : X) {r : ℝ}, 0 < r → ∀ {ε : ℝ}, 0 < ε →
      (⨍⁻ y in Metric.ball x₀ r, ENNReal.ofReal (w y) ∂μ) *
        (⨍⁻ y in Metric.ball x₀ r,
          ENNReal.ofReal ((ε + max 0 (w y)) ^ (1 / (1 - p))) ∂μ) ^ (p - 1) ≤
        ENNReal.ofReal C₁ := by
    intro x₀ r hr ε hε
    let B := Metric.ball x₀ r
    have hB0 : 0 < μ B := IsBorelRegularMetricMeasure.measure_ball_pos μ x₀ hr
    have hBtop : μ B < ∞ := IsBorelRegularMetricMeasure.measure_ball_lt_top μ x₀ hr
    let g : X → ℝ := fun y ↦ (ε + max 0 (w y)) ^ (1 / (1 - p))
    let f : X → ℝ := B.indicator g
    have hg_meas : Measurable g :=
      (measurable_const.add (measurable_const.max hw.measurable)).pow_const _
    have hg_pos : ∀ y, 0 < g y := fun y ↦
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hε (le_max_left 0 (w y))) _
    have hg_le : ∀ y, g y ≤ ε ^ (1 / (1 - p)) := fun y ↦
      Real.rpow_le_rpow_of_nonpos hε
        (le_add_of_nonneg_right (le_max_left 0 (w y))) hexp_neg.le
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun y _ ↦ (hg_pos y).le) x
    have hf_meas : Measurable f := hg_meas.indicator Metric.isOpen_ball.measurableSet
    have hf_bdd : MemLp f ⊤ μ := by
      refine memLp_top_of_bound hf_meas.aestronglyMeasurable (ε ^ (1 / (1 - p)))
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn x)]
      by_cases hx : x ∈ B
      · simp only [f, indicator_of_mem hx]
        exact hg_le x
      · simp only [f, indicator_of_notMem hx]
        exact (Real.rpow_pos_of_pos hε _).le
    have hf_supp : HasBoundedSupport f := HasBoundedSupport.indicator_ball hr
    let A : ℝ≥0∞ := ⨍⁻ y in B, ENNReal.ofReal (g y) ∂μ
    have hA_pos : 0 < A := by
      dsimp [A]
      rw [setLAverage_eq]
      have hint_pos : 0 < ∫⁻ y in B, ENNReal.ofReal (g y) ∂μ := by
        rw [← withDensity_apply _ Metric.isOpen_ball.measurableSet]
        exact withDensity_ball_pos hg_meas.ennreal_ofReal.aemeasurable
          (.of_forall fun y ↦ ENNReal.ofReal_pos.mpr (hg_pos y)) hB0
      exact ENNReal.div_pos hint_pos.ne' hBtop.ne
    have hA_top : A < ∞ := by
      have hle_const : A ≤ ENNReal.ofReal (ε ^ (1 / (1 - p))) := by
        dsimp [A]
        rw [setLAverage_eq]
        refine (ENNReal.div_le_div_right
          (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y _ ↦
            ENNReal.ofReal_le_ofReal (hg_le y)) _).trans_eq ?_
        rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB0.ne' hBtop.ne]
      exact hle_const.trans_lt ENNReal.ofReal_lt_top
    have hA_le_M : ∀ x ∈ B, A ^ p ≤ TauCeti.uncenteredMaximalFunction μ f x ^ p := by
      intro x hx
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      have heq_B : A = ⨍⁻ y in B, ‖f y‖ₑ ∂μ := by
        refine laverage_congr
          ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy ↦ ?_)
        dsimp [f]
        rw [indicator_of_mem hy, Real.eNorm_eq_ofReal (hg_pos y).le]
      exact heq_B.le.trans (TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx)
    have hlhs : A ^ p * metricWeightMeasure μ w B ≤
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w := by
      calc A ^ p * metricWeightMeasure μ w B
        _ = ∫⁻ _ in B, A ^ p ∂metricWeightMeasure μ w := (setLIntegral_const B (A ^ p)).symm
        _ ≤ ∫⁻ x in B, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hA_le_M
        _ ≤ ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w :=
          setLIntegral_le_lintegral _ _
    have hrhs : ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂metricWeightMeasure μ w ≤ μ B * A := by
      rw [lintegral_metricWeightMeasure hw.measurable]
      have hpt : ∀ x, ENNReal.ofReal (w x) * ENNReal.ofReal (f x) ^ p ≤
          B.indicator (fun y ↦ ENNReal.ofReal (g y)) x := by
        intro x
        by_cases hx : x ∈ B
        · simp only [f, indicator_of_mem hx]
          let u : ℝ := ε + max 0 (w x)
          have hu_pos : 0 < u := add_pos_of_pos_of_nonneg hε (le_max_left 0 (w x))
          have hwu : w x ≤ u :=
            (le_max_right 0 (w x)).trans (le_add_of_nonneg_left hε.le)
          have hug : u * g x ^ p = g x := by
            dsimp [g]
            rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_one_add' hu_pos.le]
            · congr 1
              have h1p : 1 - p ≠ 0 := (sub_neg.mpr hp).ne
              field_simp [h1p]
              ring
            · have h1p : 1 - p < 0 := sub_neg.mpr hp
              have hsum : 1 + 1 / (1 - p) * p = 1 / (1 - p) := by
                field_simp [h1p.ne]
                ring
              rw [hsum]
              exact hexp_neg.ne
          calc ENNReal.ofReal (w x) * ENNReal.ofReal (g x) ^ p
            _ ≤ ENNReal.ofReal u * ENNReal.ofReal (g x) ^ p :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal hwu) _
            _ = ENNReal.ofReal (u * g x ^ p) := by
              rw [ENNReal.ofReal_rpow_of_pos (hg_pos x), ← ENNReal.ofReal_mul hu_pos.le]
            _ = ENNReal.ofReal (g x) := by rw [hug]
        · simp [f, hx, ENNReal.zero_rpow_of_pos hp_pos]
      calc ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (f x) ^ p ∂μ
        _ ≤ ∫⁻ x, B.indicator (fun y ↦ ENNReal.ofReal (g y)) x ∂μ := lintegral_mono hpt
        _ = ∫⁻ y in B, ENNReal.ofReal (g y) ∂μ :=
          lintegral_indicator Metric.isOpen_ball.measurableSet _
        _ = μ B * A := (measure_mul_setLAverage _ hBtop.ne).symm
    have hcomb : (μ B * A) * ((⨍⁻ y in B, ENNReal.ofReal (w y) ∂μ) * A ^ (p - 1)) ≤
        (μ B * A) * ENNReal.ofReal C₁ := by
      have hlhs_eq : (μ B * A) * ((⨍⁻ y in B, ENNReal.ofReal (w y) ∂μ) * A ^ (p - 1)) =
          A ^ p * metricWeightMeasure μ w B := by
        rw [metricWeightMeasure_apply μ w Metric.isOpen_ball.measurableSet,
          ← measure_mul_setLAverage (fun x ↦ ENNReal.ofReal (w x)) hBtop.ne,
          ← mul_rpow_sub_one_eq_rpow hA_pos.ne' hA_top.ne p]
        ring
      rw [hlhs_eq]
      exact hlhs.trans ((hbound f hf_nn hf_bdd hf_supp).trans
        (mul_le_mul_right hrhs _ |>.trans_eq (by ring)))
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.mul_pos hB0.ne' hA_pos.ne').ne'
      (ENNReal.mul_ne_top hBtop.ne hA_top.ne)).mp hcomb
  have hap_le : apCharacteristic μ p w ≤ ENNReal.ofReal C₁ := by
    refine apCharacteristic_le_iff.mpr fun x₀ {r} hr ↦ ?_
    let B := Metric.ball x₀ r
    have hBtop : μ B < ∞ := IsBorelRegularMetricMeasure.measure_ball_lt_top μ x₀ hr
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
    let u : ℕ → X → ℝ≥0∞ := fun n y ↦
      ENNReal.ofReal ((ε n + max 0 (w y)) ^ (1 / (1 - p)))
    have hu_meas : ∀ n, Measurable (u n) := fun n ↦
      ((measurable_const.add (measurable_const.max hw.measurable)).pow_const _).ennreal_ofReal
    have hu_mono : Monotone u := by
      intro m n hmn y
      dsimp [u]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (add_pos_of_pos_of_nonneg (hε_pos n) (le_max_left 0 (w y))) ?_ hexp_neg.le)
      dsimp [ε]
      gcongr
    have hu_iSup_ae : (fun y ↦ ⨆ n : ℕ, u n y) =ᵐ[μ.restrict B]
        fun y ↦ ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) := by
      filter_upwards [ae_restrict_of_ae hw.ae_pos] with y hy
      have htend_ε : Tendsto (fun n : ℕ ↦ ε n + max 0 (w y)) atTop (𝓝 (w y)) := by
        rw [max_eq_right hy.le]
        simpa [ε, zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add_const (w y)
      have htend_rpow : Tendsto (fun n : ℕ ↦ (ε n + max 0 (w y)) ^ (1 / (1 - p)))
          atTop (𝓝 ((w y) ^ (1 / (1 - p)))) :=
        (Real.continuousAt_rpow_const (w y) (1 / (1 - p)) (.inl hy.ne')).tendsto.comp htend_ε
      have htend_u : Tendsto (fun n : ℕ ↦ u n y) atTop
          (𝓝 (ENNReal.ofReal ((w y) ^ (1 / (1 - p))))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp htend_rpow
      rw [iSup_eq_of_tendsto (fun m n hmn ↦ hu_mono hmn y) htend_u,
        ENNReal.ofReal_rpow_of_pos hy]
      congr 1
      rw [one_div, one_div, ← inv_neg, neg_sub]
    have hlavg_iSup : ⨍⁻ y in B, ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) ∂μ =
        ⨆ n : ℕ, ⨍⁻ y in B, u n y ∂μ := by
      rw [← laverage_congr hu_iSup_ae, setLAverage_eq, lintegral_iSup hu_meas hu_mono,
        ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]
      exact iSup_congr fun n ↦ by rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    rw [hlavg_iSup, ENNReal.iSup_rpow_of_pos hp1, ENNReal.mul_iSup]
    exact iSup_le fun n ↦ hstep_eps x₀ hr (hε_pos n)
  have hAp : IsMuckenhouptApWeight μ p w := ⟨hw, hap_le.trans_lt ENNReal.ofReal_lt_top⟩
  have htoReal : (apCharacteristic μ p w).toReal ≤ C₁ := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hap_le
    rwa [ENNReal.toReal_ofReal hC₁_nn] at hle
  exact ⟨h1C₁, hAp, hap_le, htoReal⟩

end BoundedSupportToAp

/-! ### 3. Strong-Type $(p, p)$ Maximal Estimate for Doubling Weights -/

section DoublingMaximalBound

/-- Explicit strong-type $(p, p)$ operator norm bound `doublingMaximalConst p cw` for the weighted
uncentered maximal operator $M^{*,w}$ associated with a doubling weight of constant `cw`. -/
noncomputable def doublingMaximalConst (p cw : ℝ) : ℝ :=
  if 1 < p then (p * 2 ^ p / (p - 1) * max cw 0 ^ 12) ^ (1 / p) else 0

/-- Definitional unfolding of `MeasureTheory.doublingMaximalConst`. -/
theorem doublingMaximalConst_def (p cw : ℝ) :
    doublingMaximalConst p cw =
      if 1 < p then (p * 2 ^ p / (p - 1) * max cw 0 ^ 12) ^ (1 / p) else 0 :=
  rfl

/-- Strict positivity of `doublingMaximalConst p cw` for `1 < p` and `1 ≤ cw`. -/
theorem doublingMaximalConst_pos {p cw : ℝ} (hp : 1 < p) (hcw : 1 ≤ cw) :
    0 < doublingMaximalConst p cw := by
  rw [doublingMaximalConst_def, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcw_pos : 0 < max cw 0 := (zero_lt_one.trans_le hcw).trans_le (le_max_left cw 0)
  exact Real.rpow_pos_of_pos
    (mul_pos (div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos zero_lt_two p)) hp1)
      (pow_pos hcw_pos 12)) _

/-- Monotonicity of `doublingMaximalConst p` in the doubling constant `cw`. -/
theorem doublingMaximalConst_mono_right (p : ℝ) : Monotone (doublingMaximalConst p) := by
  intro cw₁ cw₂ hle
  rw [doublingMaximalConst_def, doublingMaximalConst_def]
  split_ifs with hp
  · have hp_pos : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    gcongr
  · exact le_rfl

section Theorem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- **Weighted strong-type $(p, p)$ lower Lebesgue integral inequality for doubling weights**: for
`1 < p`, a doubling weight `w` with constant `cw` (`IsDoublingWeightWith μ cw w`), and any
`f : X → ℝ` in `MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)`,
`∫⁻ x, (M^{*,w} f x)^p d(w dμ) ≤ ENNReal.ofReal (doublingMaximalConst p cw ^ p) *
∫⁻ x, ‖f x‖ₑ^p d(w dμ)`. -/
theorem lintegral_weightedUncenteredMaximal_rpow_le {p cw : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsDoublingWeightWith μ cw w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    ∫⁻ x, weightedUncenteredMaximal μ w f x ^ p ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (doublingMaximalConst p cw ^ p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdm : IsDoublingMetricMeasure (metricWeightMeasure μ w) :=
    hw.isDoublingMetricMeasure_metricWeightMeasure
  have : SeparableSpace X := IsDoublingMetricMeasure.toSeparableSpace (metricWeightMeasure μ w)
  have hD : IsDoublingMeasureWith (Real.toNNReal cw ^ 2) (metricWeightMeasure μ w) :=
    hw.isDoublingMeasureWith_metricWeightMeasure
  have hest := hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    hf.aestronglyMeasurable.eNorm hp
  have hlhs : (fun x ↦ weightedUncenteredMaximal μ w f x ^ p) =
      fun x ↦ TauCeti.uncenteredMaximalFunction (metricWeightMeasure μ w)
        (fun y ↦ ‖f y‖ₑ) x ^ p := by
    ext x
    rw [weightedUncenteredMaximal_apply, TauCeti.uncenteredMaximalFunction_enorm]
  have hconst : ENNReal.ofReal (p * 2 ^ p / (p - 1)) *
      ((Real.toNNReal cw ^ 2 : ℝ≥0) : ℝ≥0∞) ^ 6 =
      ENNReal.ofReal (doublingMaximalConst p cw ^ p) := by
    have hbase_nn : 0 ≤ p * 2 ^ p / (p - 1) * cw ^ 12 :=
      mul_nonneg (div_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg zero_le_two p)) hp1.le)
        (pow_nonneg hw.pos.le 12)
    have hpow_cw : ((Real.toNNReal cw ^ 2 : ℝ≥0) : ℝ≥0∞) ^ 6 = ENNReal.ofReal (cw ^ 12) := by
      rw [← ENNReal.coe_pow, ← pow_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
        Real.coe_toNNReal cw hw.pos.le]
    rw [doublingMaximalConst_def, ite_eq_left_iff.mpr fun h ↦ (h hp).elim, max_eq_left hw.pos.le,
      ← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      ENNReal.ofReal_mul
        (div_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg zero_le_two p)) hp1.le),
      hpow_cw]
  rwa [hlhs, ← hconst]

/-- **Weighted strong-type $(p, p)$ `eLpNorm` inequality for doubling weights**: under a
Borel-regular metric measure `μ` (with open sets measurable), for `1 < p`,
`hw : IsDoublingWeightWith μ cw w`, and every `f : X → ℝ` in
`MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)`,
`eLpNorm (weightedUncenteredMaximal μ w f) (ENNReal.ofReal p) (metricWeightMeasure μ w) ≤
ENNReal.ofReal (doublingMaximalConst p cw) *
eLpNorm f (ENNReal.ofReal p) (metricWeightMeasure μ w)`. -/
theorem eLpNorm_weightedUncenteredMaximal_le {p cw : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsDoublingWeightWith μ cw w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    eLpNorm (weightedUncenteredMaximal μ w f) (ENNReal.ofReal p) (metricWeightMeasure μ w) ≤
      ENNReal.ofReal (doublingMaximalConst p cw) *
        eLpNorm f (ENNReal.ofReal p) (metricWeightMeasure μ w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hC_pos : 0 < doublingMaximalConst p cw := doublingMaximalConst_pos hp hw.one_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (measurable_weightedUncenteredMaximal μ w f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable,
    htoReal]
  have hint := lintegral_weightedUncenteredMaximal_rpow_le hp hw hf
  calc (∫⁻ x, ‖weightedUncenteredMaximal μ w f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p)
    _ = (∫⁻ x, weightedUncenteredMaximal μ w f x ^ p ∂metricWeightMeasure μ w) ^ (1 / p) := by
        simp only [eNorm_eq_self]
    _ ≤ (ENNReal.ofReal (doublingMaximalConst p cw ^ p) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (doublingMaximalConst p cw) *
          (∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le p) (by positivity),
          ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- `MemLp` preservation for `weightedUncenteredMaximal` under a doubling weight (`1 < p`). -/
theorem MemLp.weightedUncenteredMaximal {p cw : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsDoublingWeightWith μ cw w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    MemLp (Papers.arxiv_2501_17651.weightedUncenteredMaximal μ w f) (ENNReal.ofReal p)
      (metricWeightMeasure μ w) :=
  memLp_iff.mpr ((eLpNorm_weightedUncenteredMaximal_le hp hw hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

end Theorem

end DoublingMaximalBound

/-! ### 4. Lerner-Type Weighted Strong-Type $(p, p)$ Maximal Theorem for $w \in A_p$ -/

section LernerWeightedMaximal

/-- Explicit quantitative strong-type $(p, p)$ constant `lernerMaximalConst cμ p κ` for the
weighted $L^p(w\,d\mu)$ inequality of the uncentered maximal operator on an open-ball doubling
space of constant `cμ` at $A_p$ characteristic bound `[w]_{A_p} ≤ κ`. -/
noncomputable def lernerMaximalConst (cμ p κ : ℝ) : ℝ :=
  ((muckenhouptMaximalBound (Real.toNNReal cμ ^ 2) p (Real.toNNReal κ) : ℝ≥0) : ℝ) ^ p

/-- Definitional unfolding of `MeasureTheory.lernerMaximalConst`. -/
theorem lernerMaximalConst_def (cμ p κ : ℝ) :
    lernerMaximalConst cμ p κ =
      ((muckenhouptMaximalBound (Real.toNNReal cμ ^ 2) p (Real.toNNReal κ) : ℝ≥0) : ℝ) ^ p :=
  rfl

/-- Nonnegativity of `lernerMaximalConst cμ p κ` for all real parameters. -/
theorem lernerMaximalConst_nonneg (cμ p κ : ℝ) : 0 ≤ lernerMaximalConst cμ p κ :=
  Real.rpow_nonneg (NNReal.coe_nonneg _) p

/-- Monotonicity of `lernerMaximalConst cμ p` in the $A_p$ bound parameter `κ : ℝ`. -/
theorem lernerMaximalConst_mono_right (cμ p : ℝ) : Monotone (lernerMaximalConst cμ p) := by
  intro κ₁ κ₂ hle
  rw [lernerMaximalConst_def, lernerMaximalConst_def]
  by_cases hp : 1 < p
  · exact Real.rpow_le_rpow (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr
        (muckenhouptMaximalBound_mono (Real.toNNReal cμ ^ 2) p (Real.toNNReal_mono hle)))
      (zero_lt_one.trans hp).le
  · simp only [muckenhouptMaximalBound_def, hp, ↓reduceIte, le_rfl]

/-- Strict positivity of `lernerMaximalConst cμ p κ` when `1 < cμ`, `1 < p`, and `1 ≤ κ`. -/
theorem lernerMaximalConst_pos {cμ p κ : ℝ} (hcμ : 1 < cμ) (hp : 1 < p) (hκ : 1 ≤ κ) :
    0 < lernerMaximalConst cμ p κ := by
  rw [lernerMaximalConst_def]
  have hD_pos : 0 < Real.toNNReal cμ ^ 2 :=
    pow_pos (Real.toNNReal_pos.mpr (zero_lt_one.trans hcμ)) 2
  have hκ_pos : 0 < Real.toNNReal κ := Real.toNNReal_pos.mpr (zero_lt_one.trans_le hκ)
  exact Real.rpow_pos_of_pos
    (NNReal.coe_pos.mpr (muckenhouptMaximalBound_pos hD_pos hp hκ_pos)) p

section Theorem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- **Quantitative weighted strong-type $(p, p)$ maximal inequality** (`[w]_{A_p} ≤ κ` form): on an
opens-measurable pseudometric space carrying an open-ball doubling Borel-regular metric measure `μ`
with constant `cμ`, if `1 < p` and `w ∈ A_p(μ)` with `(apCharacteristic μ p w).toReal ≤ κ`, then
for every `f : X → ℝ` in `MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)`,
`∫⁻ x, (M^* f x)^p d(w dμ) ≤ ENNReal.ofReal (lernerMaximalConst cμ p κ) *
∫⁻ x, ‖f x‖ₑ^p d(w dμ)`. -/
theorem lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {κ : ℝ} (hκ : (apCharacteristic μ p w).toReal ≤ κ)
    {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (lernerMaximalConst cμ p κ) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w := by
  have : SeparableSpace X := hdoub.separableSpace
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hκ_enn : muckenhouptConst μ p (fun x ↦ ENNReal.ofReal (w x)) ≤ Real.toNNReal κ := by
    rw [← apCharacteristic_def]
    calc apCharacteristic μ p w
      _ = ENNReal.ofReal (apCharacteristic μ p w).toReal :=
          (ENNReal.ofReal_toReal hw.apCharacteristic_ne_top).symm
      _ ≤ ENNReal.ofReal κ := ENNReal.ofReal_le_ofReal hκ
      _ = (Real.toNNReal κ : ℝ≥0∞) := rfl
  have hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ :=
    (hw.isMetricWeight.aestronglyMeasurable_metricWeightMeasure_iff.mp
      hf.aestronglyMeasurable).eNorm
  have hest := lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    hdoub.isDoublingMeasureWith IsBorelRegularMetricMeasure.ball_pos_and_lt_top hp
    hw.isMuckenhouptWeight hκ_enn hf_enorm
  rw [← metricWeightMeasure_def] at hest
  have hconst : (muckenhouptMaximalBound (Real.toNNReal cμ ^ 2) p (Real.toNNReal κ) : ℝ≥0∞) ^ p =
      ENNReal.ofReal (lernerMaximalConst cμ p κ) := by
    rw [lernerMaximalConst_def, ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp_pos.le,
      ENNReal.ofReal_coe_nnreal]
  rwa [hconst] at hest

/-- **Weighted strong-type $(p, p)$ maximal inequality for $w \in A_p$**: on an opens-measurable
pseudometric space carrying an open-ball doubling Borel-regular metric measure `μ` with constant
`cμ`, if `1 < p` and `w ∈ A_p(μ)`, then for every `f : X → ℝ` in
`MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)`,
`∫⁻ x, (M^* f x)^p d(w dμ) ≤
ENNReal.ofReal (lernerMaximalConst cμ p (apCharacteristic μ p w).toReal) *
∫⁻ x, ‖f x‖ₑ^p d(w dμ)`. -/
theorem lintegral_uncenteredMaximalFunction_rpow_le_of_isMuckenhouptApWeight {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (lernerMaximalConst cμ p (apCharacteristic μ p w).toReal) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w :=
  lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le hdoub hp hw le_rfl hf

/-- Quantitative `eLpNorm` form of the weighted strong-type $(p, p)$ maximal inequality for
`w ∈ A_p(μ)` with `(apCharacteristic μ p w).toReal ≤ κ`. -/
theorem eLpNorm_uncenteredMaximalFunction_le_of_apCharacteristic_le {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {κ : ℝ} (hκ : (apCharacteristic μ p w).toReal ≤ κ)
    {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ f) (ENNReal.ofReal p)
        (metricWeightMeasure μ w) ≤
      ENNReal.ofReal (lernerMaximalConst cμ p κ ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) (metricWeightMeasure μ w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (TauCeti.measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable,
    htoReal]
  have hint := lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le hdoub hp hw hκ hf
  calc (∫⁻ x, ‖TauCeti.uncenteredMaximalFunction μ f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p)
    _ = (∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w) ^ (1 / p) := by
        simp only [eNorm_eq_self]
    _ ≤ (ENNReal.ofReal (lernerMaximalConst cμ p κ) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (lernerMaximalConst cμ p κ ^ (1 / p)) *
          (∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (lernerMaximalConst_nonneg cμ p κ) (by positivity)]

/-- Weighted `MemLp` preservation (`ℝ≥0∞`-valued operator) for `TauCeti.uncenteredMaximalFunction`
when `w ∈ A_p(μ)` (`1 < p`). -/
theorem MemLp.uncenteredMaximalFunction_of_isMuckenhouptApWeight {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    MemLp (TauCeti.uncenteredMaximalFunction μ f) (ENNReal.ofReal p)
      (metricWeightMeasure μ w) :=
  memLp_iff.mpr ((eLpNorm_uncenteredMaximalFunction_le_of_apCharacteristic_le hdoub hp hw le_rfl
    hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

/-- Real-valued weighted `MemLp` preservation
(`x ↦ (TauCeti.uncenteredMaximalFunction μ f x).toReal`) when `w ∈ A_p(μ)` (`1 < p`). -/
theorem MemLp.toReal_uncenteredMaximalFunction_of_isMuckenhouptApWeight {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w)) :
    MemLp (fun x ↦ (TauCeti.uncenteredMaximalFunction μ f x).toReal) (ENNReal.ofReal p)
      (metricWeightMeasure μ w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hM_mem := MemLp.uncenteredMaximalFunction_of_isMuckenhouptApWeight hdoub hp hw hf
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (TauCeti.measurable_uncenteredMaximalFunction μ f).ennreal_toReal.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  have hle : ∫⁻ x, ‖(TauCeti.uncenteredMaximalFunction μ f x).toReal‖ₑ ^ p
      ∂metricWeightMeasure μ w ≤
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
      (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
      hp_pos.le
  have heLp := hM_mem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hM_mem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le] at heLp
  simp only [eNorm_eq_self] at heLp
  exact (ENNReal.rpow_le_rpow hle (by positivity)).trans_lt heLp

end Theorem

end LernerWeightedMaximal

end Papers.arxiv_2501_17651
