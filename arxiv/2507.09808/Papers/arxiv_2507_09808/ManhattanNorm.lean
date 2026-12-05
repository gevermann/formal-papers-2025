module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Objective
public import Mathlib.Data.Fin.Tuple.Sort
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Semicontinuity.Basic
/-!
# Manhattan Norm Emergency Response Problem and Grid Support Localization

Formalization of Section 7 ("Does the Choice of Norm Matter?") of Di Yu, Shane G. Henderson, and
Raghu Pasupathy, "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"
(`arXiv:2507.09808v1`, `CC BY 4.0`). All theorems are proved under standard Lean axioms.

## Main declarations
- `l1Norm`, `closedL1Ball`, `ohcaL1Objective`, `ohcaObjective_le_ohcaL1Objective`,
  `discreteIncidentMeasure`, `exists_optimal_ohcaL1Objective`,
  `influenceFunction_ohcaL1Objective_discrete_eq_radial_add_const`: Manhattan response norm,
  objective upper bound `J ≤ J₁`, discrete problem `P(L₁)`, and radial influence decomposition.
- `sortedCoordX`, `sortedCoordY`, `gridRectangle`, `rectVertices`, `gridVertices`,
  `not_strictConcaveOn_gridRectangle_l1Influence`, `concaveOn_gridRectangle_l1Influence`,
  `strict_concave_gridRectangle_l1Influence`, `minimizers_gridRectangle_subset_rectVertices`,
  `exists_mem_closedConvexHull_l1Norm_le`, `support_optimal_ohcaL1Objective_subset_gridVertices`:
  order-statistic grid rectangles, Lemma 3 counterexample and sharp non-diagonal strict concavity,
  Lemma 4 corner minimization, 2D `L₁` convex-hull domination, and unconditional Theorem 10.

## Source correspondence
- Section 7, `(eq:objL1)`–`(eq:L1bound)`, `P(L₁)` (`optL1`), `(eq:influenceL1)`: `l1Norm`,
  `closedL1Ball`, `ohcaL1Objective`, `ohcaObjective_le_ohcaL1Objective`, `demandSet`,
  `discreteIncidentMeasure`, `ohcaL1Objective_discreteIncidentMeasure`,
  `hasVonMisesDeriv_ohcaL1Objective_discrete`, `influenceFunction_ohcaL1Objective_discrete_eq`,
  `ballSupport_subset_influenceFunction_eq_zero_of_optimal_ohcaL1Objective`.
- Section 7, `(eq:rectangle)`, `(eq:defV)`, Lemmas 3–4, Theorem 10: `sortedCoordX`,
  `sortedCoordY`, `gridRectangle`, `rectVertices`, `gridVertices`,
  `strictConcaveOn_radial_closedL1Ball`, `not_strictConcaveOn_gridRectangle_l1Influence`,
  `concaveOn_gridRectangle_l1Influence`, `strict_concave_gridRectangle_l1Influence`,
  `minimizers_gridRectangle_subset_rectVertices`, `exists_mem_closedConvexHull_l1Norm_le`,
  `support_optimal_ohcaL1Objective_subset_gridVertices`.

## Formalization Notes
- **Diagonal counterexample to Lemma 3 (`lemma:piecewiseConcave`)**: For `n = 2`, `y₀ = (0, 0)`,
  `y₁ = (1, 1)`, `w = (1/2, 1/2)`, `b = 1`, `waalewijnDeathFunction`, and `μ = δ_{(0, 0)}`, the
  corners `(1, 0)` and `(0, 1)` of `[0, 1]²` give constant `h_μ` along the anti-diagonal
  (`not_strictConcaveOn_gridRectangle_l1Influence`). On each `S_{j,k}`, `h_μ` is concave
  (`concaveOn_gridRectangle_l1Influence`) and, for `b > 0`, strictly concave whenever
  `|x₁ 0 - x₂ 0| ≠ |x₁ 1 - x₂ 1|` (`strict_concave_gridRectangle_l1Influence`), yielding Lemma 4
  for `b > 0` (`minimizers_gridRectangle_subset_rectVertices`; sharp at `b = 0` by
  `not_minimizers_gridRectangle_subset_rectVertices_zero_mass`) and Theorem 10 unconditionally for
  all `b ≥ 0` (`support_optimal_ohcaL1Objective_subset_gridVertices`).
-/

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2507_09808

/-! ### Manhattan Norm, Closed Balls, and Objective Upper Bound -/
/-- The Manhattan (`L₁`) norm `‖x‖₁ = |x₀| + |x₁|` on `Plane2`. -/
def l1Norm (x : Plane2) : ℝ := |x 0| + |x 1|
theorem l1Norm_def (x : Plane2) : l1Norm x = |x 0| + |x 1| := by rfl
@[simp, grind =] theorem l1Norm_apply (x : Plane2) : l1Norm x = |x 0| + |x 1| := by rfl
theorem l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm_apply]
theorem l1Norm_neg (x : Plane2) : l1Norm (-x) = l1Norm x := by simp [l1Norm_apply]
theorem l1Norm_nonneg (x : Plane2) : 0 ≤ l1Norm x := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem l1Norm_sub_comm (x y : Plane2) : l1Norm (x - y) = l1Norm (y - x) := by
  simp only [l1Norm_apply, PiLp.sub_apply, abs_sub_comm]
theorem l1Norm_add_le (x y : Plane2) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_apply, PiLp.add_apply]
  linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
theorem continuous_l1Norm : Continuous l1Norm := (continuous_abs.comp
  (PiLp.continuous_apply 2 _ 0)).add (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
/-- Bridge identifying `l1Norm` with the canonical `PiLp 1` norm on `Fin 2 → ℝ`. -/
theorem l1Norm_eq_piLp_norm (x : Plane2) : l1Norm x = ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [l1Norm_apply, Real.norm_eq_abs]
/-- The Euclidean (`L₂`) norm on `Plane2` is bounded above by the Manhattan (`L₁`) norm. -/
theorem norm_le_l1Norm (x : Plane2) : ‖x‖ ≤ l1Norm x := by
  have hsq : ‖x‖ ^ 2 ≤ (l1Norm x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, l1Norm_apply]; simp only [Real.norm_eq_abs]
    nlinarith [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  nlinarith [norm_nonneg x, l1Norm_nonneg x]
/-- Closed Manhattan (`L₁`) ball `{y ∈ ℝ² | ‖y - x‖₁ ≤ t}` centered at `x` with radius `t`. -/
def closedL1Ball (x : Plane2) (t : ℝ) : Set Plane2 := {y | l1Norm (y - x) ≤ t}
theorem closedL1Ball_def (x : Plane2) (t : ℝ) :
    closedL1Ball x t = {y | l1Norm (y - x) ≤ t} := by rfl
@[simp, grind =] theorem mem_closedL1Ball_iff {x y : Plane2} {t : ℝ} :
    y ∈ closedL1Ball x t ↔ l1Norm (y - x) ≤ t := by rfl
theorem isClosed_closedL1Ball (x : Plane2) (t : ℝ) : IsClosed (closedL1Ball x t) :=
  isClosed_le (continuous_l1Norm.comp (continuous_id.sub continuous_const)) continuous_const
theorem measurableSet_closedL1Ball (x : Plane2) (t : ℝ) : MeasurableSet (closedL1Ball x t) :=
  (isClosed_closedL1Ball x t).measurableSet
theorem closedL1Ball_mono {x : Plane2} {s t : ℝ} (hst : s ≤ t) :
    closedL1Ball x s ⊆ closedL1Ball x t := fun _ hy ↦ hy.trans hst
/-- Every closed Manhattan ball is contained in the closed Euclidean ball of the same radius. -/
theorem closedL1Ball_subset_closedBall (x : Plane2) (t : ℝ) :
    closedL1Ball x t ⊆ Metric.closedBall x t := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_le_l1Norm (y - x)).trans hy
/-- Expected death probability objective `J₁(μ)` under the Manhattan (`L₁`) response norm. -/
noncomputable def ohcaL1Objective (S : Set Plane2) (η : Measure Plane2)
    (β : DeathFunction) (μ : Measure Plane2) : ℝ :=
  ∫ y in S, (∫ t, Real.exp (- μ.real (closedL1Ball y t)) ∂β.measure) ∂η
theorem ohcaL1Objective_def (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) : ohcaL1Objective S η β μ =
      ∫ y in S, (∫ t, Real.exp (- μ.real (closedL1Ball y t)) ∂β.measure) ∂η := by rfl
theorem measurable_measure_closedL1Ball (μ : Measure Plane2) [SFinite μ] :
    Measurable (fun q : Plane2 × ℝ ↦ μ (closedL1Ball q.1 q.2)) := by
  let K : Set ((Plane2 × ℝ) × Plane2) := {p | l1Norm (p.2 - p.1.1) ≤ p.1.2}
  have hKcl : IsClosed K :=
    isClosed_le (continuous_l1Norm.comp (continuous_snd.sub (continuous_fst.comp continuous_fst)))
      (continuous_snd.comp continuous_fst)
  have hfun_eq : (fun q : Plane2 × ℝ ↦ μ (closedL1Ball q.1 q.2)) =
      fun q : Plane2 × ℝ ↦ ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, x) ∂μ := by
    ext ⟨y, t⟩
    have heq : (fun x ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y, t), x)) =
        (closedL1Ball y t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext x; simp [K, Set.indicator]
    rw [heq, lintegral_indicator (measurableSet_closedL1Ball y t), setLIntegral_const, one_mul]
  rw [hfun_eq]; exact (measurable_const.indicator hKcl.measurableSet).lintegral_prod_right'
private lemma measurable_exp_neg_l1_1d (μ : Measure Plane2) (y : Plane2) :
    Measurable (fun t : ℝ ↦ Real.exp (- μ.real (closedL1Ball y t))) :=
  (Real.continuous_exp.comp continuous_neg).measurable.comp
    (Monotone.measurable fun _ _ hst ↦ measure_mono (closedL1Ball_mono hst)).ennreal_toReal
theorem integrable_exp_neg_measureReal_closedL1Ball (β : DeathFunction) (μ : Measure Plane2)
    (y : Plane2) : Integrable (fun t : ℝ ↦ Real.exp (- μ.real (closedL1Ball y t))) β.measure :=
  Integrable.of_bound (measurable_exp_neg_l1_1d μ y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr measureReal_nonneg)
private lemma integrable_mul_exp_neg_l1_1d (β : DeathFunction) (y : Plane2)
    (μ σ : Measure Plane2) [IsFiniteMeasure σ] : Integrable (fun t : ℝ ↦
      σ.real (closedL1Ball y t) * Real.exp (- μ.real (closedL1Ball y t))) β.measure := by
  have hm : Monotone (fun t : ℝ ↦ σ (closedL1Ball y t)) :=
    fun _ _ hst ↦ measure_mono (closedL1Ball_mono hst)
  refine Integrable.of_bound
    (hm.measurable.ennreal_toReal.mul (measurable_exp_neg_l1_1d μ y)).aestronglyMeasurable
    (σ.real univ) (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)]
  exact (mul_le_mul (measureReal_mono (subset_univ _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
    (Real.exp_pos _).le measureReal_nonneg).trans_eq (mul_one _)
theorem stronglyMeasurable_inner_ohcaL1Objective (β : DeathFunction) (μ : Measure Plane2)
    [SFinite μ] : StronglyMeasurable (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (closedL1Ball y t)) ∂β.measure) :=
  (((Real.continuous_exp.comp continuous_neg).measurable.comp
    (measurable_measure_closedL1Ball μ).ennreal_toReal).stronglyMeasurable).integral_prod_right'
private lemma integral_exp_neg_closedL1Ball_le_one (β : DeathFunction) (μ : Measure Plane2)
    (y : Plane2) : ∫ t, Real.exp (- μ.real (closedL1Ball y t)) ∂β.measure ≤ 1 := by
  have hbd := integral_mono (integrable_exp_neg_measureReal_closedL1Ball β μ y)
    (integrable_const (1 : ℝ)) fun _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
  rw [integral_const, smul_eq_mul, mul_one] at hbd; exact hbd.trans β.measureReal_univ_le_one
theorem integrableOn_inner_ohcaL1Objective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ : Measure Plane2) [SFinite μ] :
    IntegrableOn (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (closedL1Ball y t)) ∂β.measure) S η :=
  Integrable.of_bound (stronglyMeasurable_inner_ohcaL1Objective β μ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      exact integral_exp_neg_closedL1Ball_le_one β μ y)
theorem ohcaL1Objective_nonneg (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) : 0 ≤ ohcaL1Objective S η β μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The Manhattan objective `ohcaL1Objective` upper-bounds the Euclidean objective `ohcaObjective`
for every locally finite volunteer measure `μ` (including every finite volunteer measure). -/
theorem ohcaObjective_le_ohcaL1Objective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ : Measure Plane2) [IsLocallyFiniteMeasure μ] :
    ohcaObjective S η β μ ≤ ohcaL1Objective S η β μ := by
  refine integral_mono (integrableOn_inner_ohcaObjective S η β μ)
    (integrableOn_inner_ohcaL1Objective S η β μ) fun y ↦
    integral_mono (integrable_exp_neg_measureReal_closedBall β μ y)
      (integrable_exp_neg_measureReal_closedL1Ball β μ y) fun t ↦ ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have htop : μ (Metric.closedBall y t) < ⊤ := (isCompact_closedBall y t).measure_lt_top
  have hmono : μ (closedL1Ball y t) ≤ μ (Metric.closedBall y t) :=
    measure_mono (closedL1Ball_subset_closedBall y t)
  exact (ENNReal.toReal_le_toReal (hmono.trans_lt htop).ne htop.ne).mpr hmono

/-- Feasible-measure specialization of `J(μ) ≤ J₁(μ)` on `fixedMassMeasures (cvx S) b`. -/
theorem ohcaObjective_le_ohcaL1Objective_of_mem_fixedMassMeasures (S : Set Plane2)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ}
    {μ : Measure Plane2} (hμ : μ ∈ fixedMassMeasures (closedConvexHull S) b) :
    ohcaObjective S η β μ ≤ ohcaL1Objective S η β μ := by
  have : IsFiniteMeasure μ := hμ.1; exact ohcaObjective_le_ohcaL1Objective S η β μ

/-! ### Convexity, Weak* Semicontinuity, and Existence for the Manhattan Objective -/
/-- Convexity of `ohcaL1Objective` along convex combinations of finite volunteer measures. -/
theorem ohcaL1Objective_convexCombMeasure_le (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {μ₁ μ₂ : Measure Plane2}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ohcaL1Objective S η β (convexCombMeasure α μ₁ μ₂) ≤
      (1 - α) * ohcaL1Objective S η β μ₁ + α * ohcaL1Objective S η β μ₂ := by
  have : IsFiniteMeasure (convexCombMeasure α μ₁ μ₂) := ⟨by
    rw [convexCombMeasure_apply]; exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ univ),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ univ)⟩⟩
  have hpt : ∀ y t, Real.exp (- (convexCombMeasure α μ₁ μ₂).real (closedL1Ball y t)) ≤
      (1 - α) * Real.exp (- μ₁.real (closedL1Ball y t)) +
        α * Real.exp (- μ₂.real (closedL1Ball y t)) := fun y t ↦ by
    rw [convexCombMeasure_real_apply hα]
    simpa only [smul_eq_mul, mul_neg, ← neg_add] using convexOn_exp.2
      (mem_univ (- μ₁.real (closedL1Ball y t))) (mem_univ (- μ₂.real (closedL1Ball y t)))
      (sub_nonneg.mpr hα.2) hα.1 (by ring)
  have hinner : ∀ y,
      (∫ t, Real.exp (- (convexCombMeasure α μ₁ μ₂).real (closedL1Ball y t)) ∂β.measure) ≤
        (1 - α) * (∫ t, Real.exp (- μ₁.real (closedL1Ball y t)) ∂β.measure) +
          α * (∫ t, Real.exp (- μ₂.real (closedL1Ball y t)) ∂β.measure) := fun y ↦ by
    have hi1 := integrable_exp_neg_measureReal_closedL1Ball β μ₁ y
    have hi2 := integrable_exp_neg_measureReal_closedL1Ball β μ₂ y
    have hadd := integral_add (hi1.const_mul (1 - α)) (hi2.const_mul α)
    rw [integral_const_mul, integral_const_mul] at hadd
    exact (integral_mono (integrable_exp_neg_measureReal_closedL1Ball β _ y)
      ((hi1.const_mul (1 - α)).add (hi2.const_mul α)) (hpt y)).trans_eq hadd
  have ho1 := integrableOn_inner_ohcaL1Objective S η β μ₁
  have ho2 := integrableOn_inner_ohcaL1Objective S η β μ₂
  have hadd := integral_add (ho1.const_mul (1 - α)) (ho2.const_mul α)
  rw [integral_const_mul, integral_const_mul] at hadd
  exact (integral_mono (integrableOn_inner_ohcaL1Objective S η β _)
    ((ho1.const_mul (1 - α)).add (ho2.const_mul α)) hinner).trans_eq hadd
theorem ohcaL1Objective_isConvexOnMeasures (S : Set Plane2) (b : ℝ) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) :
    IsConvexOnMeasures (closedConvexHull S) b (ohcaL1Objective S η β) := by
  intro μ₁ h₁ μ₂ h₂ t ht
  have : IsFiniteMeasure μ₁ := h₁.1; have : IsFiniteMeasure μ₂ := h₂.1
  exact ohcaL1Objective_convexCombMeasure_le S η β ht
/-- Weak* lower semicontinuity of `ohcaL1Objective` on `FiniteMeasure Plane2`. -/
theorem lowerSemicontinuous_ohcaL1Objective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) : LowerSemicontinuous
      (fun μ : FiniteMeasure Plane2 ↦ ohcaL1Objective S η β (μ : Measure Plane2)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro c
  refine IsSeqClosed.isClosed fun μs μ hmem hlim ↦ ?_
  have hc_nn : 0 ≤ c := (ohcaL1Objective_nonneg S η β (μs 0 : Measure Plane2)).trans (hmem 0)
  have hpt : ∀ (y : Plane2) (t : ℝ),
      ENNReal.ofReal (Real.exp (- (μ : Measure Plane2).real (closedL1Ball y t))) ≤
        atTop.liminf (fun i ↦ ENNReal.ofReal
          (Real.exp (- (μs i : Measure Plane2).real (closedL1Ball y t)))) := fun y t ↦ by
    have hlimsup :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_closedL1Ball y t)
    have hbound : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (Real.exp (- ((μ : Measure Plane2).real (closedL1Ball y t) + ε))) ≤
          atTop.liminf (fun i ↦ ENNReal.ofReal
            (Real.exp (- (μs i : Measure Plane2).real (closedL1Ball y t)))) := fun ε hε ↦ by
      have hlt : (μ : Measure Plane2) (closedL1Ball y t) <
          ENNReal.ofReal ((μ : Measure Plane2).real (closedL1Ball y t) + ε) := by
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
      refine le_liminf_of_le (by isBoundedDefault)
        ((eventually_lt_of_limsup_lt (hlimsup.trans_lt hlt)).mono fun i hi ↦ ?_)
      have hreal : (μs i : Measure Plane2).real (closedL1Ball y t) ≤
          (μ : Measure Plane2).real (closedL1Ball y t) + ε := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
          0 ≤ (μ : Measure Plane2).real (closedL1Ball y t) + ε)]
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hi.le
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hreal))
    have hc : Continuous (fun ε : ℝ ↦
        Real.exp (- ((μ : Measure Plane2).real (closedL1Ball y t) + ε))) := by fun_prop
    exact le_of_tendsto ((ENNReal.tendsto_ofReal (by simpa using
      (hc.continuousAt (x := (0 : ℝ))).tendsto)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hε ↦ hbound _ (mem_Ioi.mp hε))
  have hinner_enn : ∀ y : Plane2,
      ENNReal.ofReal (∫ t, Real.exp (- (μ : Measure Plane2).real (closedL1Ball y t)) ∂β.measure) ≤
        atTop.liminf (fun i ↦ ENNReal.ofReal
          (∫ t, Real.exp (- (μs i : Measure Plane2).real (closedL1Ball y t)) ∂β.measure)) :=
    fun y ↦ by
      simp_rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_neg_measureReal_closedL1Ball β _ y)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact (lintegral_mono (hpt y)).trans (lintegral_liminf_le' fun _ ↦
        (ENNReal.continuous_ofReal.measurable.comp (measurable_exp_neg_l1_1d _ y)).aemeasurable)
  have houter_enn : ENNReal.ofReal (ohcaL1Objective S η β (μ : Measure Plane2)) ≤
      atTop.liminf (fun i ↦ ENNReal.ofReal (ohcaL1Objective S η β (μs i : Measure Plane2))) := by
    simp_rw [ohcaL1Objective_def, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_inner_ohcaL1Objective S η β _)
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact (lintegral_mono hinner_enn).trans (lintegral_liminf_le' fun _ ↦
      (ENNReal.continuous_ofReal.measurable.comp
        (stronglyMeasurable_inner_ohcaL1Objective β _).measurable).aemeasurable)
  exact (ENNReal.ofReal_le_ofReal_iff hc_nn).mp (houter_enn.trans (liminf_le_of_frequently_le
    (Frequently.of_forall fun n : ℕ ↦ ENNReal.ofReal_le_ofReal (hmem n)) (by isBoundedDefault)))
/-- Existence of an optimal volunteer measure minimizing `ohcaL1Objective` over
`fixedMassMeasures (closedConvexHull S) b` for any compact nonempty incident set `S`. -/
theorem exists_optimal_ohcaL1Objective {S : Set Plane2} (hSne : S.Nonempty) (hScmp : IsCompact S)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b) :
    ∃ μ_star ∈ fixedMassMeasures (closedConvexHull S) b,
      ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
        ohcaL1Objective S η β μ_star ≤ ohcaL1Objective S η β ν := by
  let bnn : ℝ≥0 := ⟨b, hb⟩
  have hK_ne : (feasibleFiniteMeasures S bnn).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hSne
    have hd := scaledDirac_mem_fixedMassMeasures hb (subset_closedConvexHull S hy₀)
    exact ⟨⟨scaledDirac b y₀, hd.1⟩,
      (toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn)).mp hd⟩
  obtain ⟨μ_star, hμ_mem, hμ_min⟩ :=
    ((lowerSemicontinuous_ohcaL1Objective S η β).lowerSemicontinuousOn _).exists_isMinOn
      hK_ne (isCompact_feasibleFiniteMeasures hScmp bnn)
  refine ⟨μ_star, (toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn)).mpr hμ_mem,
    fun ν hν ↦ ?_⟩
  let νf : FiniteMeasure Plane2 := ⟨ν, hν.1⟩
  exact hμ_min ((toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn) (μ := νf)).mp hν)

/-! ### Discrete Demand Problem and Manhattan Influence Function -/
/-- The finite set of demand locations `{y₀, …, y_{n-1}}` associated with `y : Fin n → Plane2`. -/
def demandSet {n : ℕ} (y : Fin n → Plane2) : Set Plane2 := Set.range y
theorem demandSet_def {n : ℕ} (y : Fin n → Plane2) : demandSet y = Set.range y := by rfl
@[simp, grind =] theorem mem_demandSet_iff {n : ℕ} {y : Fin n → Plane2} {z : Plane2} :
    z ∈ demandSet y ↔ ∃ i : Fin n, y i = z := by rfl
theorem apply_mem_demandSet {n : ℕ} (y : Fin n → Plane2) (i : Fin n) : y i ∈ demandSet y := ⟨i, rfl⟩
theorem isCompact_demandSet {n : ℕ} (y : Fin n → Plane2) : IsCompact (demandSet y) :=
  (Set.finite_range y).isCompact
theorem demandSet_nonempty {n : ℕ} (hn : 0 < n) (y : Fin n → Plane2) : (demandSet y).Nonempty :=
  ⟨y ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
/-- Discrete incident measure `η = ∑_{i=1}^n w_i δ_{y_i}` on `Plane2`. -/
noncomputable def discreteIncidentMeasure {n : ℕ} (y : Fin n → Plane2) (w : Fin n → ℝ) :
    Measure Plane2 := ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (y i)
theorem discreteIncidentMeasure_def {n : ℕ} (y : Fin n → Plane2) (w : Fin n → ℝ) :
    discreteIncidentMeasure y w = ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (y i) := by rfl
@[simp] theorem discreteIncidentMeasure_apply {n : ℕ} (y : Fin n → Plane2) (w : Fin n → ℝ)
    (A : Set Plane2) : discreteIncidentMeasure y w A =
      ∑ i : Fin n, ENNReal.ofReal (w i) * Measure.dirac (y i) A := by
  rw [discreteIncidentMeasure_def]
  have hcoe : ∀ s : Finset (Fin n),
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (y i)) A =
        ∑ i ∈ s, ENNReal.ofReal (w i) * Measure.dirac (y i) A := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]; rfl
  exact hcoe Finset.univ
/-- Every finite weighted sum `discreteIncidentMeasure y w` of Dirac masses is a finite measure. -/
instance instIsFiniteMeasureDiscreteIncidentMeasure {n : ℕ} (y : Fin n → Plane2) (w : Fin n → ℝ) :
    IsFiniteMeasure (discreteIncidentMeasure y w) :=
  ⟨by rw [discreteIncidentMeasure_apply]; exact ENNReal.sum_lt_top.mpr fun i _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (Measure.dirac (y i)) univ)⟩
/-- Probability weights place `discreteIncidentMeasure` in `fixedMassMeasures (demandSet y) 1`. -/
theorem discreteIncidentMeasure_mem_fixedMassMeasures {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    discreteIncidentMeasure y w ∈ fixedMassMeasures (demandSet y) 1 := by
  rw [mem_fixedMassMeasures_iff_univ_eq zero_le_one, ENNReal.ofReal_one]; refine ⟨?_, ?_⟩
  · rw [discreteIncidentMeasure_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hy : y i ∉ (demandSet y)ᶜ := notMem_compl_iff.mpr (apply_mem_demandSet y i)
    simp [Measure.dirac_apply' (y i) (isCompact_demandSet y).isClosed.isOpen_compl.measurableSet,
      hy]
  · rw [discreteIncidentMeasure_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg i, hw_sum, ENNReal.ofReal_one]
private lemma dirac_ae_const (z : Plane2) (g : Plane2 → ℝ) :
    (fun _ : Plane2 ↦ g z) =ᵐ[Measure.dirac z] g := by
  refine eventually_of_mem ?_ fun x hx ↦ by rw [mem_singleton_iff.mp hx]
  rw [mem_ae_iff, Measure.dirac_apply' z (measurableSet_singleton z).compl]; simp
/-- Exact finite-sum representation of `ohcaL1Objective` for discrete demand, without requiring
injectivity of `y : Fin n → Plane2`. -/
theorem ohcaL1Objective_discreteIncidentMeasure {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) (μ : Measure Plane2) :
    ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ =
      ∑ i : Fin n, w i * ∫ t, Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
  let g : Plane2 → ℝ := fun z ↦ ∫ t, Real.exp (- μ.real (closedL1Ball z t)) ∂β.measure
  have hdr : ∀ i : Fin n,
      (Measure.dirac (y i)).restrict (demandSet y) = Measure.dirac (y i) := fun i ↦ by
    ext A hA; rw [Measure.restrict_apply hA, Measure.dirac_apply' (y i) hA,
      Measure.dirac_apply' (y i) (hA.inter (isCompact_demandSet y).isClosed.measurableSet)]
    by_cases hyA : y i ∈ A <;> simp [hyA, apply_mem_demandSet y i]
  have hjoint : ∀ s : Finset (Fin n), Integrable g
        ((∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (y i)).restrict (demandSet y)) ∧
      ∫ z, g z ∂((∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (y i)).restrict (demandSet y)) =
        ∑ i ∈ s, w i * g (y i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, Measure.restrict_smul,
        hdr a]
      have hint_a : Integrable g (ENNReal.ofReal (w a) • Measure.dirac (y a)) :=
        ((integrable_const (g (y a))).congr (dirac_ae_const (y a) g)).smul_measure
          ENNReal.ofReal_ne_top
      refine ⟨hint_a.add_measure ih.1, ?_⟩
      rw [integral_add_measure hint_a ih.1, integral_smul_measure, ih.2,
        integral_congr_ae (dirac_ae_const (y a) g).symm, integral_const, Measure.real,
        Measure.dirac_apply_of_mem (mem_univ _), ENNReal.toReal_one, one_smul,
        smul_eq_mul, ENNReal.toReal_ofReal (hw a)]
  simpa only [ohcaL1Objective_def, discreteIncidentMeasure_def, g] using (hjoint Finset.univ).2
private lemma tendsto_sum_finset {ι α : Type*} {L : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) L (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {σ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) σ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) σ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {σ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) σ) :
    ∫ z, (∑ i ∈ s, f i z) ∂σ = ∑ i ∈ s, ∫ z, f i z ∂σ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) σ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hs), ih hs]
private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_sum_finset s fun i hi ↦ (hf i hi).continuousAt
private lemma abs_exp_mul_sub_one_div_le {s Δ M : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hΔ : |Δ| ≤ M) (hM : 0 ≤ M) : |(Real.exp (s * Δ) - 1) / s| ≤ M * Real.exp M := by
  rcases le_or_gt 0 Δ with h0 | h0
  · have hΔM : Δ ≤ M := (le_abs_self Δ).trans hΔ
    have hnn : 0 ≤ (Real.exp (s * Δ) - 1) / s :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs.1.le h0))) hs.1.le
    have h1 : 1 - s * Δ ≤ Real.exp (-(s * Δ)) := by linarith [Real.add_one_le_exp (-(s * Δ))]
    have h2 : (1 - s * Δ) * Real.exp (s * Δ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [abs_of_nonneg hnn]; exact ((div_le_iff₀ hs.1).mpr (by linarith)).trans
      (mul_le_mul hΔM (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (Real.exp_pos _).le hM)
  · have hnp : (Real.exp (s * Δ) - 1) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1.le h0.le)))
      hs.1.le
    have hlow : Δ ≤ (Real.exp (s * Δ) - 1) / s :=
      (le_div_iff₀ hs.1).mpr (by linarith [Real.add_one_le_exp (s * Δ)])
    rw [abs_of_nonpos hnp]; exact (neg_le_neg hlow).trans (((neg_le_abs Δ).trans hΔ).trans
      ((mul_one M).symm.le.trans (mul_le_mul_of_nonneg_left (Real.one_le_exp hM) hM)))
private lemma tendsto_inner_closedL1Ball_deriv (β : DeathFunction) (y₀ : Plane2)
    (μ ν : Measure Plane2) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun s : ℝ ↦
        ((∫ t, Real.exp (- (convexCombMeasure s μ ν).real (closedL1Ball y₀ t)) ∂β.measure) -
          ∫ t, Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure) / s) (𝓝[>] 0)
      (𝓝 (∫ t, (μ.real (closedL1Ball y₀ t) - ν.real (closedL1Ball y₀ t)) *
        Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure)) := by
  let M : ℝ := μ.real univ + ν.real univ
  have hM : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Real.exp (- (convexCombMeasure s μ ν).real (closedL1Ball y₀ t)) -
      Real.exp (- μ.real (closedL1Ball y₀ t))) / s
  let f : ℝ → ℝ := fun t ↦ (μ.real (closedL1Ball y₀ t) - ν.real (closedL1Ball y₀ t)) *
    Real.exp (- μ.real (closedL1Ball y₀ t))
  have htend : Tendsto (fun s : ℝ ↦ ∫ t, F s t ∂β.measure) (𝓝[>] 0)
      (𝓝 (∫ t, f t ∂β.measure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * Real.exp M) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _
      exact (((measurable_exp_neg_l1_1d (convexCombMeasure s μ ν) y₀).sub
        (measurable_exp_neg_l1_1d μ y₀)).div_const s).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      refine Filter.Eventually.of_forall fun t ↦ ?_
      let u := μ.real (closedL1Ball y₀ t); let v := ν.real (closedL1Ball y₀ t)
      have hrew : F s t = Real.exp (-u) * ((Real.exp (s * (u - v)) - 1) / s) := by
        dsimp only [F]
        rw [show - (convexCombMeasure s μ ν).real (closedL1Ball y₀ t) = -u + s * (u - v) by
          rw [convexCombMeasure_real_apply ⟨hs.1.le, hs.2.le⟩]; ring, Real.exp_add]; ring
      have hΔ : |u - v| ≤ M := by
        dsimp only [u, v, M]; rw [abs_le]
        constructor <;> linarith [measureReal_nonneg (μ := μ) (s := closedL1Ball y₀ t),
          measureReal_nonneg (μ := ν) (s := closedL1Ball y₀ t),
          measureReal_mono (μ := μ) (subset_univ (closedL1Ball y₀ t)),
          measureReal_mono (μ := ν) (subset_univ (closedL1Ball y₀ t))]
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
        (abs_exp_mul_sub_one_div_le hs hΔ hM) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      let u := μ.real (closedL1Ball y₀ t); let Δ := u - ν.real (closedL1Ball y₀ t)
      have hder : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Δ)) Δ 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const Δ).exp).congr_deriv (by simp)
      have hsl := (hder.tendsto_slope_zero_right).const_mul (Real.exp (-u))
      rw [show Real.exp (-u) * Δ = f t by dsimp [f, Δ, u]; ring] at hsl; refine hsl.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs; dsimp only [F]
      rw [show - (convexCombMeasure s μ ν).real (closedL1Ball y₀ t) = -u + s * Δ by
        rw [convexCombMeasure_real_apply ⟨hs.1.le, hs.2.le⟩]; dsimp [u, Δ]; ring, Real.exp_add]
      simp only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul]; ring
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _; dsimp only [F]
  rw [integral_div, integral_sub
    (integrable_exp_neg_measureReal_closedL1Ball β (convexCombMeasure s μ ν) y₀)
    (integrable_exp_neg_measureReal_closedL1Ball β μ y₀)]

/-- Directional differentiability of discrete `ohcaL1Objective` between finite measures. -/
theorem hasDirectionalDeriv_ohcaL1Objective_discrete {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction)
    (μ ν : Measure Plane2) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HasDirectionalDeriv (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) μ ν
      (∑ i : Fin n, w i * ∫ t,
        (μ.real (closedL1Ball (y i) t) - ν.real (closedL1Ball (y i) t)) *
          Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure) := by
  refine (tendsto_sum_finset Finset.univ fun i _ ↦
    (tendsto_inner_closedL1Ball_deriv β (y i) μ ν).const_mul (w i)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _
  rw [ohcaL1Objective_discreteIncidentMeasure y hw, ohcaL1Objective_discreteIncidentMeasure y hw,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integral_setIntegral_Ici_l1Norm_eq (β : DeathFunction) (y₀ : Plane2)
    (μ ν : Measure Plane2) [IsFiniteMeasure ν] :
    ∫ z, (∫ t in Set.Ici (l1Norm (z - y₀)),
        Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure) ∂ν =
      ∫ t, ν.real (closedL1Ball y₀ t) * Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (- μ.real (closedL1Ball y₀ t))
  let F : ℝ → Plane2 → ℝ := fun t z ↦ (closedL1Ball y₀ t).indicator (fun _ ↦ g t) z
  have hE_cl : IsClosed {p : ℝ × Plane2 | l1Norm (p.2 - y₀) ≤ p.1} :=
    isClosed_le (continuous_l1Norm.comp (continuous_snd.sub continuous_const)) continuous_fst
  have hF_meas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F =
        {p : ℝ × Plane2 | l1Norm (p.2 - y₀) ≤ p.1}.indicator (fun p ↦ g p.1) := by
      ext ⟨t, z⟩; simp [F, Set.indicator]
    rw [heq]; exact ((measurable_exp_neg_l1_1d μ y₀).comp measurable_fst).indicator
      hE_cl.measurableSet
  have hF_int : Integrable (Function.uncurry F) (β.measure.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ⟨t, z⟩ ↦ ?_)
    dsimp only [Function.uncurry, F, g]; by_cases hz : z ∈ closedL1Ball y₀ t
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
    · simp [indicator_of_notMem hz]
  have hswap := (integral_integral_swap hF_int).symm
  have hlhs : (∫ z, ∫ t, F t z ∂β.measure ∂ν) =
      ∫ z, (∫ t in Set.Ici (l1Norm (z - y₀)), g t ∂β.measure) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      have hind : (fun t ↦ F t z) = (Set.Ici (l1Norm (z - y₀))).indicator g := by
        ext t; simp [F, Set.indicator]
      dsimp only; rw [hind, integral_indicator measurableSet_Ici])
  have hrhs : (∫ t, ∫ z, F t z ∂ν ∂β.measure) =
      ∫ t, ν.real (closedL1Ball y₀ t) * g t ∂β.measure :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [F]
      rw [integral_indicator_const _ (measurableSet_closedL1Ball y₀ t), smul_eq_mul])
  rwa [hlhs, hrhs] at hswap
/-- Linear von Mises differentiability of discrete `ohcaL1Objective` on `fixedMassMeasures`. -/
theorem hasVonMisesDeriv_ohcaL1Objective_discrete (X : Set Plane2) (b : ℝ) {n : ℕ}
    (y : Fin n → Plane2) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) :
    HasVonMisesDeriv X b (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) := by
  intro μ hμ; have : IsFiniteMeasure μ := hμ.1
  let term : Fin n → Plane2 → ℝ := fun i z ↦ w i *
    ∫ t in Set.Ici (l1Norm (z - y i)), Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure
  have hterm_meas : ∀ i, Measurable (term i) := fun i ↦ by
    have hanti : Antitone (fun r : ℝ ↦ ∫ t in Set.Ici r,
        Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure) := fun _ _ hr ↦
      setIntegral_mono_set (integrable_exp_neg_measureReal_closedL1Ball β μ (y i)).integrableOn
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ ht ↦ hr.trans ht)
    exact measurable_const.mul (hanti.measurable.comp
      (continuous_l1Norm.comp (continuous_id.sub continuous_const)).measurable)
  have hterm_int : ∀ (σ : Measure Plane2) [IsFiniteMeasure σ] (i : Fin n),
      Integrable (term i) σ := fun σ _ i ↦ by
    refine Integrable.of_bound (hterm_meas i).aestronglyMeasurable (w i)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [term]
    have hle1 : ∫ t in Set.Ici (l1Norm (z - y i)),
        Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure ≤ 1 :=
      (setIntegral_le_integral (integrable_exp_neg_measureReal_closedL1Ball β μ (y i))
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans
        (integral_exp_neg_closedL1Ball_le_one β μ (y i))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le))]
    exact (mul_le_mul_of_nonneg_left hle1 (hw i)).trans_eq (mul_one _)
  let φ : Plane2 → ℝ := fun z ↦ - ∑ i : Fin n, term i z
  refine ⟨φ, Measurable.neg (Finset.measurable_sum Finset.univ fun i _ ↦ hterm_meas i),
    fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · have : IsFiniteMeasure ν := hν.1
    exact (integrable_sum_finset Finset.univ fun i _ ↦ hterm_int ν i).neg
  · have : IsFiniteMeasure ν := hν.1
    have hint_eq : ∀ (σ : Measure Plane2) [IsFiniteMeasure σ], ∫ z, φ z ∂σ =
        - ∑ i : Fin n, w i * ∫ t, σ.real (closedL1Ball (y i) t) *
          Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := fun σ _ ↦ by
      dsimp only [φ]; rw [integral_neg, integral_sum_finset Finset.univ fun i _ ↦ hterm_int σ i]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [term]; rw [integral_const_mul, integral_setIntegral_Ici_l1Norm_eq β (y i) μ σ]
    have hdiff : ∫ z, φ z ∂ν - ∫ z, φ z ∂μ = ∑ i : Fin n, w i * ∫ t,
        (μ.real (closedL1Ball (y i) t) - ν.real (closedL1Ball (y i) t)) *
          Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
      rw [hint_eq ν, hint_eq μ, neg_sub_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub, ← integral_sub (integrable_mul_exp_neg_l1_1d β (y i) μ μ)
        (integrable_mul_exp_neg_l1_1d β (y i) μ ν)]
      exact congrArg (w i * ·)
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring))
    rw [hdiff]; exact hasDirectionalDeriv_ohcaL1Objective_discrete y hw β μ ν
/-- Integral-difference representation of the Manhattan influence function `h_μ(x)`. -/
theorem influenceFunction_ohcaL1Objective_discrete_eq {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x =
      ∑ i : Fin n, w i * ∫ t,
        (μ.real (closedL1Ball (y i) t) - b * (Set.Ici (l1Norm (x - y i))).indicator 1 t) *
          Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
  classical
  have : IsFiniteMeasure (scaledDirac b x) :=
    (scaledDirac_mem_fixedMassMeasures hb (mem_univ x)).1
  rw [influenceFunction_def,
    (hasDirectionalDeriv_ohcaL1Objective_discrete y hw β μ (scaledDirac b x)).vonMisesDeriv_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
  dsimp only; rw [scaledDirac_real_apply b hb x (closedL1Ball (y i) t)]
  by_cases hxt : l1Norm (x - y i) ≤ t
  · have hmem : x ∈ closedL1Ball (y i) t := hxt
    rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
      Set.indicator_of_mem (show t ∈ Ici _ from hxt)]; simp
  · have hmem : x ∉ closedL1Ball (y i) t := hxt
    rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim,
      Set.indicator_of_notMem (show t ∉ Ici _ from hxt)]; simp
/-- Radial-plus-constant representation of the Manhattan influence function `h_μ(x)` using
`Set.Iio (l1Norm (x - y i))`. -/
theorem influenceFunction_ohcaL1Objective_discrete_eq_radial_add_const {n : ℕ}
    (y : Fin n → Plane2) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x =
      (∑ i : Fin n, ∫ t in Set.Iio (l1Norm (x - y i)),
        b * w i * Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure) +
      ∑ i : Fin n, w i * ∫ t, (μ.real (closedL1Ball (y i) t) - b) *
        Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
  rw [influenceFunction_ohcaL1Objective_discrete_eq y hw β hb μ x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : ℝ → ℝ := fun t ↦ Real.exp (- μ.real (closedL1Ball (y i) t))
  have hg_int : Integrable g β.measure := integrable_exp_neg_measureReal_closedL1Ball β μ (y i)
  have hm_int : Integrable (fun t ↦ (μ.real (closedL1Ball (y i) t) - b) * g t) β.measure :=
    ((integrable_mul_exp_neg_l1_1d β (y i) μ μ).sub (hg_int.const_mul b)).congr
      (Filter.Eventually.of_forall fun t ↦ by
        change μ.real (closedL1Ball (y i) t) * g t - b * g t = _; ring)
  have hi_int :=
    (hg_int.const_mul b).indicator (s := Set.Iio (l1Norm (x - y i))) measurableSet_Iio
  have hpt : (fun t : ℝ ↦ (μ.real (closedL1Ball (y i) t) -
        b * (Set.Ici (l1Norm (x - y i))).indicator 1 t) * g t) =
      fun t : ℝ ↦ (Set.Iio (l1Norm (x - y i))).indicator (fun s ↦ b * g s) t +
        (μ.real (closedL1Ball (y i) t) - b) * g t := by
    ext t; by_cases ht : l1Norm (x - y i) ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Ici _ from ht),
        Set.indicator_of_notMem (show t ∉ Iio _ from not_lt.mpr ht), Pi.one_apply]; ring
    · rw [Set.indicator_of_notMem (show t ∉ Ici _ from ht),
        Set.indicator_of_mem (show t ∈ Iio _ from lt_of_not_ge ht)]; ring
  change w i * ∫ t, (μ.real (closedL1Ball (y i) t) -
      b * (Set.Ici (l1Norm (x - y i))).indicator 1 t) * g t ∂β.measure = _
  rw [hpt, integral_add hi_int hm_int, integral_indicator measurableSet_Iio, mul_add]
  congr 1; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iio fun _ _ ↦ by ring
private noncomputable def l1RadialTerm {n : ℕ} (y : Fin n → Plane2) (w : Fin n → ℝ)
    (β : DeathFunction) (b : ℝ) (μ : Measure Plane2) (i : Fin n) (x : Plane2) : ℝ :=
  (b * w i) * ∫ t in Set.Iio (l1Norm (x - y i)),
    Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure
private lemma influence_eq_sum_l1RadialTerm_add {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x =
      (∑ i : Fin n, l1RadialTerm y w β b μ i x) +
      ∑ i : Fin n, w i * ∫ t, (μ.real (closedL1Ball (y i) t) - b) *
        Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
  rw [influenceFunction_ohcaL1Objective_discrete_eq_radial_add_const y hw β hb μ x]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp only [l1RadialTerm, mul_assoc,
    integral_const_mul]
private lemma measure_Iio_nonpos_eq_zero (β : DeathFunction) {s : ℝ} (hs : s ≤ 0) :
    β.measure (Set.Iio s) = 0 :=
  measure_mono_null (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hs)) (by
    rw [β.measure_Iic, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; simp)
private lemma restrict_Iio_eq_restrict_Icc (β : DeathFunction) {r : ℝ} (hr : 0 ≤ r) :
    β.measure.restrict (Set.Iio r) = β.measure.restrict (Set.Icc 0 r) := by
  have h1 : β.measure.restrict (Set.Iio r) = β.measure.restrict (Set.Ico 0 r) := by
    have hun : Set.Iio r = Set.Iio 0 ∪ Set.Ico 0 r := by
      ext t; simp only [mem_Iio, mem_union, mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge t 0).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.trans_le hr) And.right⟩
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hun, inter_union_distrib_left]
    exact le_antisymm ((measure_union_le _ _).trans_eq
      (by rw [measure_mono_null inter_subset_right (measure_Iio_nonpos_eq_zero β le_rfl),
        zero_add])) (measure_mono subset_union_right)
  have h2 : β.measure.restrict (Set.Icc 0 r) = β.measure.restrict (Set.Ico 0 r) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← Ico_union_right hr,
      inter_union_distrib_left]
    exact le_antisymm ((measure_union_le _ _).trans_eq
      (by rw [measure_mono_null inter_subset_right (β.measure_singleton r), add_zero]))
      (measure_mono subset_union_left)
  exact h1.trans h2.symm
/-- Radial-plus-constant representation of `h_μ(x)` over `Set.Icc 0 (l1Norm (x - y i))`. -/
theorem influenceFunction_ohcaL1Objective_discrete_eq_radial_Icc_add_const {n : ℕ}
    (y : Fin n → Plane2) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x =
      (∑ i : Fin n, ∫ t in Set.Icc 0 (l1Norm (x - y i)),
        b * w i * Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure) +
      ∑ i : Fin n, w i * ∫ t, (μ.real (closedL1Ball (y i) t) - b) *
        Real.exp (- μ.real (closedL1Ball (y i) t)) ∂β.measure := by
  rw [influenceFunction_ohcaL1Objective_discrete_eq_radial_add_const y hw β hb μ x]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [restrict_Iio_eq_restrict_Icc β (l1Norm_nonneg (x - y i))]
private lemma setIntegral_Iio_sub_eq_Ico {σ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g σ)
    {u v : ℝ} (huv : u ≤ v) :
    (∫ t in Set.Iio v, g t ∂σ) - ∫ t in Set.Iio u, g t ∂σ = ∫ t in Set.Ico u v, g t ∂σ := by
  have hdisj : Disjoint (Set.Iio u) (Set.Ico u v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
  rw [← Iio_union_Ico_eq_Iio huv,
    setIntegral_union hdisj measurableSet_Ico hg.integrableOn hg.integrableOn]; ring
private lemma continuous_radial_closedL1Ball (β : DeathFunction) (μ : Measure Plane2)
    (y₀ : Plane2) : Continuous (fun r : ℝ ↦
      ∫ t in Set.Iio r, Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (- μ.real (closedL1Ball y₀ t))
  let G : ℝ → ℝ := fun r ↦ ∫ t in Set.Iio r, g t ∂β.measure
  have hg_int : Integrable g β.measure := integrable_exp_neg_measureReal_closedL1Ball β μ y₀
  have hG_max : ∀ r : ℝ, G r = G (max r 0) := fun r ↦ by
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [max_eq_right hr0]
      have h0 : ∀ s ≤ (0 : ℝ), G s = 0 := fun s hs ↦ by
        dsimp [G]
        rw [Measure.restrict_eq_zero.mpr (measure_Iio_nonpos_eq_zero β hs), integral_zero_measure]
      rw [h0 r hr0, h0 0 le_rfl]
    · rw [max_eq_left hr0.le]
  have hG_lip : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → |G c - G a| ≤ β c - β a := fun {a c} ha hac ↦ by
    have hdiff : G c - G a = ∫ t in Set.Ico a c, g t ∂β.measure :=
      setIntegral_Iio_sub_eq_Ico hg_int hac
    have h1 : ∫ t in Set.Ico a c, g t ∂β.measure ≤ ∫ _ in Set.Ico a c, (1 : ℝ) ∂β.measure :=
      integral_mono hg_int.integrableOn (integrable_const (1 : ℝ)) fun _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, β.measure_Ico ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hac))] at h1
    rwa [hdiff, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have hβ_cont : Continuous (fun r : ℝ ↦ β (max r 0)) :=
    β.continuous.comp (continuous_id.max continuous_const)
  rw [show (fun r : ℝ ↦ ∫ t in Set.Iio r, Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure) = G
    from rfl, continuous_iff_continuousAt]
  intro r₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hβδ⟩ := Metric.continuousAt_iff.mp (hβ_cont.continuousAt (x := r₀)) ε hε
  refine ⟨δ, hδ, fun {r} hr ↦ ?_⟩; rw [Real.dist_eq, hG_max r, hG_max r₀]
  have hbd : |G (max r 0) - G (max r₀ 0)| ≤ |β (max r 0) - β (max r₀ 0)| := by
    rcases le_total (max r₀ 0) (max r 0) with hle | hle
    · exact (hG_lip (le_max_right _ _) hle).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (β (max r 0))]
      exact (hG_lip (le_max_right _ _) hle).trans (le_abs_self _)
  exact hbd.trans_lt (by simpa [Real.dist_eq] using hβδ hr)
/-- Continuity of the Manhattan influence function `x ↦ h_μ(x)` on `Plane2`. -/
theorem continuous_influenceFunction_ohcaL1Objective_discrete {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] : Continuous (influenceFunction
      (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ) := by
  rw [funext (influence_eq_sum_l1RadialTerm_add y hw β hb μ)]
  exact (continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
    ((continuous_radial_closedL1Ball β μ (y i)).comp
      (continuous_l1Norm.comp (continuous_id.sub continuous_const)))).add continuous_const
private lemma eq_zero_of_mem_fixedMassMeasures_zero {X : Set Plane2} {ν : Measure Plane2}
    (hν : ν ∈ fixedMassMeasures X 0) : ν = 0 := by
  have : IsFiniteMeasure ν := hν.1
  exact Measure.measure_univ_eq_zero.mp
    ((ENNReal.toReal_eq_zero_iff (ν univ)).mp hν.2.2 |>.resolve_right (measure_ne_top ν univ))
private lemma isOptimal_iff_influenceFunction_nonneg_aux {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hVM : HasVonMisesDeriv X b J) (hCvx : IsConvexOnMeasures X b J)
    {μ_star : Measure Plane2} (hμ_star : μ_star ∈ fixedMassMeasures X b) :
    (∀ ν ∈ fixedMassMeasures X b, J μ_star ≤ J ν) ↔
      ∀ x ∈ X, 0 ≤ influenceFunction J b μ_star x := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hμ0 : μ_star = 0 := eq_zero_of_mem_fixedMassMeasures_zero hμ_star
    refine ⟨fun _ x _ ↦ ?_, fun _ ν hν ↦ by rw [hμ0, eq_zero_of_mem_fixedMassMeasures_zero hν]⟩
    have hd0 : scaledDirac 0 x = 0 := by simp [scaledDirac_def]
    rw [hμ0, ← hd0, influenceFunction_scaledDirac_self]
  · refine ⟨fun hopt x hx ↦ ?_, fun hnonneg ν hν ↦ ?_⟩
    · have hν := scaledDirac_mem_fixedMassMeasures hb hx
      obtain ⟨_, _, _, hdir⟩ := hVM μ_star hμ_star; have hd := hdir (scaledDirac b x) hν
      rw [influenceFunction_def, hd.vonMisesDeriv_eq]; refine ge_of_tendsto hd ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact div_nonneg (sub_nonneg.mpr
        (hopt _ (convexCombMeasure_mem_fixedMassMeasures hμ_star hν ⟨ht.1.le, ht.2.le⟩))) ht.1.le
    · have : IsFiniteMeasure ν := hν.1
      obtain ⟨_, _, _, hdir⟩ := hVM μ_star hμ_star; have hd := hdir ν hν
      have hvm_nn : 0 ≤ vonMisesDeriv J μ_star ν := by
        rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb_pos hVM hμ_star hν]
        refine mul_nonneg (inv_nonneg.mpr hb) (integral_nonneg_of_ae ?_)
        filter_upwards [ae_iff.mpr hν.2.1] with x hx using hnonneg x hx
      have hvm_le : vonMisesDeriv J μ_star ν ≤ J ν - J μ_star := by
        rw [hd.vonMisesDeriv_eq]; refine le_of_tendsto hd ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [div_le_iff₀ ht.1]; linarith [hCvx μ_star hμ_star ν hν t ⟨ht.1.le, ht.2.le⟩]
      linarith
/-- First-order optimality characterization for the discrete Manhattan problem `P(L₁)`. -/
theorem ohcaL1Objective_optimal_iff_influenceFunction_nonneg {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    {μ_star : Measure Plane2}
    (hμ_star : μ_star ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b) :
    (∀ ν ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
        ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ_star ≤
          ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β ν) ↔
      ∀ x ∈ closedConvexHull (demandSet y), 0 ≤ influenceFunction
        (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ_star x :=
  isOptimal_iff_influenceFunction_nonneg_aux hb
    (hasVonMisesDeriv_ohcaL1Objective_discrete _ b y hw β)
    (ohcaL1Objective_isConvexOnMeasures _ b _ β) hμ_star
/-- Every point in `ballSupport (closedConvexHull (demandSet y)) μ_star` of an optimal measure
`μ_star` has zero Manhattan influence. -/
theorem ballSupport_subset_influenceFunction_eq_zero_of_optimal_ohcaL1Objective {n : ℕ}
    (y : Fin n → Plane2) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) {μ_star : Measure Plane2}
    (hμ_star : μ_star ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
      ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ_star ≤
        ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β ν) :
    ballSupport (closedConvexHull (demandSet y)) μ_star ⊆
      {x ∈ closedConvexHull (demandSet y) | influenceFunction
        (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ_star x = 0} := by
  let X := closedConvexHull (demandSet y)
  let J := ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β
  have : IsFiniteMeasure μ_star := hμ_star.1
  have hVM := hasVonMisesDeriv_ohcaL1Objective_discrete X b y hw β
  have hnn := (ohcaL1Objective_optimal_iff_influenceFunction_nonneg y hw β hb hμ_star).mp hopt
  have hzero_int : ∫ z, influenceFunction J b μ_star z ∂μ_star = 0 :=
    integral_influenceFunction_self hb hVM hμ_star
  have hint : Integrable (influenceFunction J b μ_star) μ_star :=
    integrable_influenceFunction hb hVM hμ_star hμ_star
  have hcont := continuous_influenceFunction_ohcaL1Objective_discrete y hw β hb μ_star
  intro x hx; obtain ⟨hxX, hxball⟩ := mem_ballSupport_iff.mp hx; refine ⟨hxX, ?_⟩
  by_contra hne
  have hpos : 0 < influenceFunction J b μ_star x := lt_of_le_of_ne (hnn x hxX) (Ne.symm hne)
  obtain ⟨ε, hε, hball_lt⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))
    (influenceFunction J b μ_star x / 2) (half_pos hpos)
  let B := Metric.ball x ε
  have hB_pos : 0 < μ_star.real B :=
    ENNReal.toReal_pos (hxball ε hε).ne' (measure_ne_top μ_star B)
  have hlow_B : (influenceFunction J b μ_star x / 2) * μ_star.real B ≤
      ∫ z in B, influenceFunction J b μ_star z ∂μ_star := by
    rw [show (influenceFunction J b μ_star x / 2) * μ_star.real B =
      ∫ _ in B, (influenceFunction J b μ_star x / 2) ∂μ_star by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrable_const _) hint.integrableOn
      Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
    have hd := hball_lt hz; rw [Real.dist_eq, abs_lt] at hd; linarith
  have hae_nn : 0 ≤ᵐ[μ_star] influenceFunction J b μ_star := by
    filter_upwards [ae_iff.mpr hμ_star.2.1] with z hz using hnn z hz
  have hle_tot : ∫ z in B, influenceFunction J b μ_star z ∂μ_star ≤
      ∫ z, influenceFunction J b μ_star z ∂μ_star := setIntegral_le_integral hint hae_nn
  linarith [mul_pos (half_pos hpos) hB_pos]
/-! ### Order-Statistic Grid Rectangles and Vertex Sets -/
/-- Order statistics `a_{(1)} ≤ ⋯ ≤ a_{(n)}` of the first coordinates of `y : Fin n → Plane2`. -/
noncomputable def sortedCoordX {n : ℕ} (y : Fin n → Plane2) : Fin n → ℝ :=
  (fun i ↦ y i 0) ∘ Tuple.sort (fun i ↦ y i 0)
/-- Order statistics `b_{(1)} ≤ ⋯ ≤ b_{(n)}` of the second coordinates of `y : Fin n → Plane2`. -/
noncomputable def sortedCoordY {n : ℕ} (y : Fin n → Plane2) : Fin n → ℝ :=
  (fun i ↦ y i 1) ∘ Tuple.sort (fun i ↦ y i 1)
theorem sortedCoordX_def {n : ℕ} (y : Fin n → Plane2) :
    sortedCoordX y = (fun i ↦ y i 0) ∘ Tuple.sort (fun i ↦ y i 0) := by rfl
@[simp, grind =] theorem sortedCoordX_apply {n : ℕ} (y : Fin n → Plane2) (j : Fin n) :
    sortedCoordX y j = y (Tuple.sort (fun i ↦ y i 0) j) 0 := by rfl
theorem sortedCoordY_def {n : ℕ} (y : Fin n → Plane2) :
    sortedCoordY y = (fun i ↦ y i 1) ∘ Tuple.sort (fun i ↦ y i 1) := by rfl
@[simp, grind =] theorem sortedCoordY_apply {n : ℕ} (y : Fin n → Plane2) (k : Fin n) :
    sortedCoordY y k = y (Tuple.sort (fun i ↦ y i 1) k) 1 := by rfl
theorem monotone_sortedCoordX {n : ℕ} (y : Fin n → Plane2) : Monotone (sortedCoordX y) :=
  Tuple.monotone_sort _
theorem monotone_sortedCoordY {n : ℕ} (y : Fin n → Plane2) : Monotone (sortedCoordY y) :=
  Tuple.monotone_sort _
theorem range_sortedCoordX {n : ℕ} (y : Fin n → Plane2) :
    Set.range (sortedCoordX y) = Set.range (fun i ↦ y i 0) := by
  ext r; exact ⟨fun ⟨_, hj⟩ ↦ ⟨_, hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨(Tuple.sort (fun s ↦ y s 0)).symm i, by simp [sortedCoordX_apply, hi]⟩⟩
theorem range_sortedCoordY {n : ℕ} (y : Fin n → Plane2) :
    Set.range (sortedCoordY y) = Set.range (fun i ↦ y i 1) := by
  ext r; exact ⟨fun ⟨_, hk⟩ ↦ ⟨_, hk⟩,
    fun ⟨i, hi⟩ ↦ ⟨(Tuple.sort (fun s ↦ y s 1)).symm i, by simp [sortedCoordY_apply, hi]⟩⟩
theorem coordX_le_or_ge_sortedCoordX {n : ℕ} (y : Fin n → Plane2) {j : ℕ} (hj : j + 1 < n)
    (i : Fin n) : y i 0 ≤ sortedCoordX y ⟨j, by omega⟩ ∨ sortedCoordX y ⟨j + 1, hj⟩ ≤ y i 0 := by
  let m : Fin n := (Tuple.sort (fun r ↦ y r 0)).symm i
  have hm_eq : sortedCoordX y m = y i 0 := by simp [sortedCoordX_apply, m]
  rcases lt_or_ge j m.val with hgt | hle
  · exact Or.inr (hm_eq ▸ monotone_sortedCoordX y (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)))
  · exact Or.inl (hm_eq ▸ monotone_sortedCoordX y (Fin.mk_le_mk.mpr hle))
theorem coordY_le_or_ge_sortedCoordY {n : ℕ} (y : Fin n → Plane2) {k : ℕ} (hk : k + 1 < n)
    (i : Fin n) : y i 1 ≤ sortedCoordY y ⟨k, by omega⟩ ∨ sortedCoordY y ⟨k + 1, hk⟩ ≤ y i 1 := by
  let m : Fin n := (Tuple.sort (fun r ↦ y r 1)).symm i
  have hm_eq : sortedCoordY y m = y i 1 := by simp [sortedCoordY_apply, m]
  rcases lt_or_ge k m.val with hgt | hle
  · exact Or.inr (hm_eq ▸ monotone_sortedCoordY y (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)))
  · exact Or.inl (hm_eq ▸ monotone_sortedCoordY y (Fin.mk_le_mk.mpr hle))
private lemma isClosed_and_convex_coordBox (a₁ a₂ b₁ b₂ : ℝ) :
    IsClosed {x : Plane2 | x 0 ∈ Set.Icc a₁ a₂ ∧ x 1 ∈ Set.Icc b₁ b₂} ∧
      Convex ℝ {x : Plane2 | x 0 ∈ Set.Icc a₁ a₂ ∧ x 1 ∈ Set.Icc b₁ b₂} := by
  let p₀ : Plane2 →ₗ[ℝ] ℝ :=
    { toFun := (· 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let p₁ : Plane2 →ₗ[ℝ] ℝ :=
    { toFun := (· 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨(isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)),
    ((convex_Icc a₁ a₂).linear_preimage p₀).inter ((convex_Icc b₁ b₂).linear_preimage p₁)⟩
/-- Elementary order-statistic grid rectangle `[a_{(j)}, a_{(j+1)}] × [b_{(k)}, b_{(k+1)}]`. -/
def gridRectangle {n : ℕ} (y : Fin n → Plane2) (j k : ℕ) (hj : j + 1 < n) (hk : k + 1 < n) :
    Set Plane2 :=
  {x : Plane2 | x 0 ∈ Set.Icc (sortedCoordX y ⟨j, by omega⟩) (sortedCoordX y ⟨j + 1, hj⟩) ∧
    x 1 ∈ Set.Icc (sortedCoordY y ⟨k, by omega⟩) (sortedCoordY y ⟨k + 1, hk⟩)}
theorem gridRectangle_def {n : ℕ} (y : Fin n → Plane2) (j k : ℕ) (hj : j + 1 < n)
    (hk : k + 1 < n) : gridRectangle y j k hj hk =
      {x : Plane2 | x 0 ∈ Set.Icc (sortedCoordX y ⟨j, by omega⟩) (sortedCoordX y ⟨j + 1, hj⟩) ∧
        x 1 ∈ Set.Icc (sortedCoordY y ⟨k, by omega⟩) (sortedCoordY y ⟨k + 1, hk⟩)} := by rfl
@[simp, grind =] theorem mem_gridRectangle_iff {n : ℕ} {y : Fin n → Plane2} {j k : ℕ}
    {hj : j + 1 < n} {hk : k + 1 < n} {x : Plane2} :
    x ∈ gridRectangle y j k hj hk ↔
      x 0 ∈ Set.Icc (sortedCoordX y ⟨j, by omega⟩) (sortedCoordX y ⟨j + 1, hj⟩) ∧
        x 1 ∈ Set.Icc (sortedCoordY y ⟨k, by omega⟩) (sortedCoordY y ⟨k + 1, hk⟩) := by rfl
/-- The four-corner set `V_{j,k}` of `gridRectangle y j k hj hk`. -/
noncomputable def rectVertices {n : ℕ} (y : Fin n → Plane2) (j k : ℕ) (hj : j + 1 < n)
    (hk : k + 1 < n) : Set Plane2 :=
  {WithLp.toLp 2 ![sortedCoordX y ⟨j, by omega⟩, sortedCoordY y ⟨k, by omega⟩],
   WithLp.toLp 2 ![sortedCoordX y ⟨j + 1, hj⟩, sortedCoordY y ⟨k, by omega⟩],
   WithLp.toLp 2 ![sortedCoordX y ⟨j, by omega⟩, sortedCoordY y ⟨k + 1, hk⟩],
   WithLp.toLp 2 ![sortedCoordX y ⟨j + 1, hj⟩, sortedCoordY y ⟨k + 1, hk⟩]}
theorem rectVertices_def {n : ℕ} (y : Fin n → Plane2) (j k : ℕ) (hj : j + 1 < n)
    (hk : k + 1 < n) : rectVertices y j k hj hk =
      {WithLp.toLp 2 ![sortedCoordX y ⟨j, by omega⟩, sortedCoordY y ⟨k, by omega⟩],
       WithLp.toLp 2 ![sortedCoordX y ⟨j + 1, hj⟩, sortedCoordY y ⟨k, by omega⟩],
       WithLp.toLp 2 ![sortedCoordX y ⟨j, by omega⟩, sortedCoordY y ⟨k + 1, hk⟩],
       WithLp.toLp 2 ![sortedCoordX y ⟨j + 1, hj⟩, sortedCoordY y ⟨k + 1, hk⟩]} := by rfl
/-- The full candidate vertex grid `V = {(a_{(j)}, b_{(k)}) | j, k ∈ Fin n}`. -/
noncomputable def gridVertices {n : ℕ} (y : Fin n → Plane2) : Set Plane2 :=
  {x : Plane2 | ∃ j k : Fin n, x = WithLp.toLp 2 ![sortedCoordX y j, sortedCoordY y k]}
theorem gridVertices_def {n : ℕ} (y : Fin n → Plane2) : gridVertices y =
    {x : Plane2 | ∃ j k : Fin n, x = WithLp.toLp 2 ![sortedCoordX y j, sortedCoordY y k]} := by
  rfl
@[simp, grind =] theorem mem_gridVertices_iff {n : ℕ} {y : Fin n → Plane2} {x : Plane2} :
    x ∈ gridVertices y ↔
      ∃ j k : Fin n, x = WithLp.toLp 2 ![sortedCoordX y j, sortedCoordY y k] := by rfl
theorem rectVertices_subset_gridRectangle {n : ℕ} (y : Fin n → Plane2) (j k : ℕ)
    (hj : j + 1 < n) (hk : k + 1 < n) :
    rectVertices y j k hj hk ⊆ gridRectangle y j k hj hk := by
  have hmx := monotone_sortedCoordX y (Fin.mk_le_mk.mpr (Nat.le_succ j) : ⟨j, by omega⟩ ≤ ⟨_, hj⟩)
  have hmy := monotone_sortedCoordY y (Fin.mk_le_mk.mpr (Nat.le_succ k) : ⟨k, by omega⟩ ≤ ⟨_, hk⟩)
  rintro x (rfl | rfl | rfl | rfl) <;>
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
theorem rectVertices_subset_gridVertices {n : ℕ} (y : Fin n → Plane2) (j k : ℕ)
    (hj : j + 1 < n) (hk : k + 1 < n) : rectVertices y j k hj hk ⊆ gridVertices y := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact ⟨⟨j, by omega⟩, ⟨k, by omega⟩, rfl⟩
  · exact ⟨⟨j + 1, hj⟩, ⟨k, by omega⟩, rfl⟩
  · exact ⟨⟨j, by omega⟩, ⟨k + 1, hk⟩, rfl⟩
  · exact ⟨⟨j + 1, hj⟩, ⟨k + 1, hk⟩, rfl⟩
private lemma gridVertices_eq_range {n : ℕ} (y : Fin n → Plane2) : gridVertices y = Set.range
    (fun p : Fin n × Fin n ↦ WithLp.toLp 2 ![sortedCoordX y p.1, sortedCoordY y p.2]) := by
  ext x; simp only [mem_gridVertices_iff, mem_range, Prod.exists]
  exact ⟨fun ⟨j, k, h⟩ ↦ ⟨j, k, h.symm⟩, fun ⟨j, k, h⟩ ↦ ⟨j, k, h.symm⟩⟩
theorem finite_gridVertices {n : ℕ} (y : Fin n → Plane2) : (gridVertices y).Finite := by
  rw [gridVertices_eq_range y]; exact Set.finite_range _
/-- The order-statistic vertex grid `gridVertices y` contains at most `n ^ 2` points. -/
theorem ncard_gridVertices_le {n : ℕ} (y : Fin n → Plane2) : (gridVertices y).ncard ≤ n ^ 2 := by
  rw [gridVertices_eq_range y, ← Set.image_univ]
  exact (Set.ncard_image_le).trans_eq (by rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, sq])
/-- For `n ≥ 1`, `closedConvexHull (demandSet y)` is contained in the global order-statistic
bounding box `[a_{(0)}, a_{(n-1)}] × [b_{(0)}, b_{(n-1)}]`. -/
theorem closedConvexHull_demandSet_subset_boundingBox {n : ℕ} (hn : 0 < n) (y : Fin n → Plane2) :
    closedConvexHull (demandSet y) ⊆
      {x : Plane2 | x 0 ∈ Set.Icc (sortedCoordX y ⟨0, hn⟩)
          (sortedCoordX y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
        x 1 ∈ Set.Icc (sortedCoordY y ⟨0, hn⟩)
          (sortedCoordY y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)} := by
  obtain ⟨hB_cl, hB_cvx⟩ := isClosed_and_convex_coordBox
    (sortedCoordX y ⟨0, hn⟩) (sortedCoordX y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (sortedCoordY y ⟨0, hn⟩) (sortedCoordY y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  refine _root_.closedConvexHull_min ?_ hB_cvx hB_cl; rintro _ ⟨i, rfl⟩
  let mx : Fin n := (Tuple.sort (fun r ↦ y r 0)).symm i
  let my : Fin n := (Tuple.sort (fun r ↦ y r 1)).symm i
  have hmx : sortedCoordX y mx = y i 0 := by simp [sortedCoordX_apply, mx]
  have hmy : sortedCoordY y my = y i 1 := by simp [sortedCoordY_apply, my]
  exact ⟨⟨hmx ▸ monotone_sortedCoordX y (Fin.mk_le_mk.mpr (Nat.zero_le _)),
      hmx ▸ monotone_sortedCoordX y (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt mx.2))⟩,
    ⟨hmy ▸ monotone_sortedCoordY y (Fin.mk_le_mk.mpr (Nat.zero_le _)),
      hmy ▸ monotone_sortedCoordY y (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt my.2))⟩⟩
private lemma exists_Icc_step_of_monotone {n : ℕ} (hn : 2 ≤ n) {f : Fin n → ℝ} (hf : Monotone f)
    {a : ℝ} (ha : a ∈ Set.Icc (f ⟨0, by omega⟩) (f ⟨n - 1, by omega⟩)) :
    ∃ j : ℕ, ∃ hj : j + 1 < n, a ∈ Set.Icc (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => exact ⟨0, by omega, ha⟩
  | succ m ih =>
    rcases le_total a (f ⟨m + 1, by omega⟩) with hle | hge
    · obtain ⟨j, _, hj_mem⟩ := ih (by omega) (f := fun i : Fin (m + 2) ↦ f ⟨i.val, by omega⟩)
        (fun _ _ h12 ↦ hf (Fin.mk_le_mk.mpr h12)) ⟨ha.1, hle⟩
      exact ⟨j, by omega, hj_mem⟩
    · exact ⟨m + 1, by omega, ⟨hge, ha.2⟩⟩
/-- For `n ≥ 2`, every point in the global order-statistic bounding box belongs to some elementary
grid rectangle `gridRectangle y j k hj hk`. -/
theorem exists_mem_gridRectangle_of_mem_boundingBox {n : ℕ} (hn : 2 ≤ n) (y : Fin n → Plane2)
    {x : Plane2}
    (hx : x 0 ∈ Set.Icc (sortedCoordX y ⟨0, by omega⟩) (sortedCoordX y ⟨n - 1, by omega⟩) ∧
      x 1 ∈ Set.Icc (sortedCoordY y ⟨0, by omega⟩) (sortedCoordY y ⟨n - 1, by omega⟩)) :
    ∃ (j k : ℕ) (hj : j + 1 < n) (hk : k + 1 < n), x ∈ gridRectangle y j k hj hk := by
  obtain ⟨j, hj, hjx⟩ := exists_Icc_step_of_monotone hn (monotone_sortedCoordX y) hx.1
  obtain ⟨k, hk, hky⟩ := exists_Icc_step_of_monotone hn (monotone_sortedCoordY y) hx.2
  exact ⟨j, k, hj, hk, ⟨hjx, hky⟩⟩
/-- For `n ≥ 2`, `closedConvexHull (demandSet y)` is covered by elementary grid rectangles. -/
theorem exists_mem_gridRectangle_of_mem_closedConvexHull {n : ℕ} (hn : 2 ≤ n)
    (y : Fin n → Plane2) {x : Plane2} (hx : x ∈ closedConvexHull (demandSet y)) :
    ∃ (j k : ℕ) (hj : j + 1 < n) (hk : k + 1 < n), x ∈ gridRectangle y j k hj hk :=
  exists_mem_gridRectangle_of_mem_boundingBox hn y
    (closedConvexHull_demandSet_subset_boundingBox (by omega) y hx)
private lemma plane2_eq_toLp_coords (z : Plane2) : z = WithLp.toLp 2 ![z 0, z 1] := by
  ext i; fin_cases i <;> rfl
/-- When `n = 1`, `closedConvexHull (demandSet y)` and `gridVertices y` both equal `{y 0}`. -/
theorem closedConvexHull_demandSet_eq_gridVertices_of_one {n : ℕ} (hn : n = 1)
    (y : Fin n → Plane2) :
    closedConvexHull (demandSet y) = gridVertices y ∧ gridVertices y = {y ⟨0, by omega⟩} := by
  subst hn; have hsx : Tuple.sort (fun i : Fin 1 ↦ y i 0) 0 = 0 := Subsingleton.elim _ _
  have hsy : Tuple.sort (fun i : Fin 1 ↦ y i 1) 0 = 0 := Subsingleton.elim _ _
  have hcvx : closedConvexHull (demandSet y) = {y 0} := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (singleton_subset_iff.mpr (subset_closedConvexHull (demandSet y) (apply_mem_demandSet y 0)))
    have hb := closedConvexHull_demandSet_subset_boundingBox zero_lt_one y hz
    simp only [sortedCoordX_apply, sortedCoordY_apply, Fin.zero_eta, Nat.sub_self, hsx, hsy,
      mem_ofPred_eq, Icc_self, mem_singleton_iff] at hb ⊢
    rw [plane2_eq_toLp_coords z, hb.1, hb.2, ← plane2_eq_toLp_coords (y 0)]
  have hgrid : gridVertices y = {y 0} := by
    ext z; simp only [mem_gridVertices_iff, Fin.exists_fin_one, mem_singleton_iff]
    rw [sortedCoordX_apply, sortedCoordY_apply, hsx, hsy, ← plane2_eq_toLp_coords (y 0)]
  exact ⟨hcvx.trans hgrid.symm, hgrid⟩

/-! ### Counterexample and Sharp Repair for Piecewise Strict Concavity -/
/-- Strict concavity of the one-dimensional radial Manhattan integral
`r ↦ ∫ t in Set.Iio r, exp(- μ(closedL1Ball y₀ t)) dβ(t)` on `[0, ∞)`. -/
theorem strictConcaveOn_radial_closedL1Ball (β : DeathFunction) (μ : Measure Plane2)
    [IsFiniteMeasure μ] (y₀ : Plane2) : StrictConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun r : ℝ ↦ ∫ t in Set.Iio r, Real.exp (- μ.real (closedL1Ball y₀ t)) ∂β.measure) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (- μ.real (closedL1Ball y₀ t))
  let G : ℝ → ℝ := fun r ↦ ∫ t in Set.Iio r, g t ∂β.measure
  have hg_int : Integrable g β.measure := integrable_exp_neg_measureReal_closedL1Ball β μ y₀
  have hg_anti : Antitone g := fun _ _ hst ↦ Real.exp_le_exp.mpr (neg_le_neg
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      (measure_mono (closedL1Ball_mono hst))))
  have hlt_ord : ∀ {r₁ r₂ a c : ℝ}, 0 ≤ r₁ → r₁ < r₂ → 0 < a → 0 < c → a + c = 1 →
      a * G r₁ + c * G r₂ < G (a * r₁ + c * r₂) := fun {r₁ r₂ a c} hr₁ hr₁₂ ha hc hac ↦ by
    let m : ℝ := a * r₁ + c * r₂
    have hr₁m : r₁ < m := by dsimp [m]; nlinarith
    have hmr₂ : m < r₂ := by dsimp [m]; nlinarith
    have hlow1 : (β m - β r₁) * g m ≤ G m - G r₁ := by
      rw [setIntegral_Iio_sub_eq_Ico hg_int hr₁m.le]
      have h1 : ∫ _ in Set.Ico r₁ m, g m ∂β.measure ≤ ∫ s in Set.Ico r₁ m, g s ∂β.measure :=
        setIntegral_mono_on (integrable_const _) hg_int.integrableOn measurableSet_Ico
          fun _ hs ↦ hg_anti hs.2.le
      rwa [setIntegral_const, smul_eq_mul, Measure.real, β.measure_Ico hr₁,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hr₁m.le))] at h1
    have hupp2 : G r₂ - G m ≤ (β r₂ - β m) * g m := by
      rw [setIntegral_Iio_sub_eq_Ico hg_int hmr₂.le]
      have h2 : ∫ s in Set.Ico m r₂, g s ∂β.measure ≤ ∫ _ in Set.Ico m r₂, g m ∂β.measure :=
        setIntegral_mono_on hg_int.integrableOn (integrable_const _) measurableSet_Ico
          fun _ hs ↦ hg_anti hs.1
      rwa [setIntegral_const, smul_eq_mul, Measure.real, β.measure_Ico (hr₁.trans hr₁m.le),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hmr₂.le))] at h2
    have hβ_sc : a * β r₁ + c * β r₂ < β m := by
      simpa only [smul_eq_mul, m] using
        β.strictConcaveOn.2 hr₁ (hr₁.trans hr₁₂.le) hr₁₂.ne ha hc hac
    have hpos : 0 < (β m - (a * β r₁ + c * β r₂)) * g m :=
      mul_pos (sub_pos.mpr hβ_sc) (Real.exp_pos _)
    have halg : G m - (a * G r₁ + c * G r₂) = a * (G m - G r₁) - c * (G r₂ - G m) := by
      rw [show G m - (a * G r₁ + c * G r₂) = (a + c) * G m - (a * G r₁ + c * G r₂) by
        rw [hac, one_mul]]; ring
    have hcomb_low : (β m - (a * β r₁ + c * β r₂)) * g m ≤
        a * (G m - G r₁) - c * (G r₂ - G m) := by
      have h3 : a * ((β m - β r₁) * g m) - c * ((β r₂ - β m) * g m) =
          ((a + c) * β m - (a * β r₁ + c * β r₂)) * g m := by ring
      rw [hac, one_mul] at h3
      linarith [mul_le_mul_of_nonneg_left hlow1 ha.le, mul_le_mul_of_nonneg_left hupp2 hc.le]
    dsimp [m] at halg hcomb_low hpos; linarith
  refine ⟨convex_Ici 0, fun r₁ hr₁ r₂ hr₂ hne a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]; change a * G r₁ + c * G r₂ < G (a * r₁ + c * r₂)
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact hlt_ord hr₁ hlt ha hc hac
  · exact (hne rfl).elim
  · rw [add_comm (a * G r₁), add_comm (a * r₁)]; exact hlt_ord hr₂ hgt hc ha (by linarith)
private lemma abs_convexComb_sub_eq_1d {lo hi p₁ p₂ q t : ℝ} (hp₁ : p₁ ∈ Set.Icc lo hi)
    (hp₂ : p₂ ∈ Set.Icc lo hi) (hq : q ≤ lo ∨ hi ≤ q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(t * p₁ + (1 - t) * p₂) - q| = t * |p₁ - q| + (1 - t) * |p₂ - q| := by
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hrew : (t * p₁ + (1 - t) * p₂) - q = t * (p₁ - q) + (1 - t) * (p₂ - q) := by ring
  rcases hq with hq_le | hq_ge
  · rw [hrew, abs_of_nonneg (add_nonneg (mul_nonneg ht.1 (by linarith [hp₁.1]))
      (mul_nonneg h1mt (by linarith [hp₂.1]))),
      abs_of_nonneg (by linarith [hp₁.1]), abs_of_nonneg (by linarith [hp₂.1])]
  · have hn : t * (p₁ - q) + (1 - t) * (p₂ - q) ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith [hp₁.2]))
      (mul_nonpos_of_nonneg_of_nonpos h1mt (by linarith [hp₂.2]))
    rw [hrew, abs_of_nonpos hn, abs_of_nonpos (by linarith [hp₁.2]),
      abs_of_nonpos (by linarith [hp₂.2])]; ring
private lemma abs_abs_sub_abs_eq_1d {lo hi p₁ p₂ q : ℝ} (hp₁ : p₁ ∈ Set.Icc lo hi)
    (hp₂ : p₂ ∈ Set.Icc lo hi) (hq : q ≤ lo ∨ hi ≤ q) :
    |(|p₁ - q| - |p₂ - q|)| = |p₁ - p₂| := by
  rcases hq with hq_le | hq_ge
  · have h1 : 0 ≤ p₁ - q := by linarith [hp₁.1]
    have h2 : 0 ≤ p₂ - q := by linarith [hp₂.1]
    rw [abs_of_nonneg h1, abs_of_nonneg h2, show (p₁ - q) - (p₂ - q) = p₁ - p₂ by ring]
  · have h1 : p₁ - q ≤ 0 := by linarith [hp₁.2]
    have h2 : p₂ - q ≤ 0 := by linarith [hp₂.2]
    rw [abs_of_nonpos h1, abs_of_nonpos h2,
      show -(p₁ - q) - -(p₂ - q) = -(p₁ - p₂) by ring, abs_neg]
/-- Sign-pattern linearity of `x ↦ l1Norm (x - y i)` on `gridRectangle y j k hj hk`. -/
theorem l1Norm_convexComb_sub_eq_on_gridRectangle {n : ℕ} (y : Fin n → Plane2)
    {j k : ℕ} (hj : j + 1 < n) (hk : k + 1 < n) (i : Fin n)
    {x₁ x₂ : Plane2} (hx₁ : x₁ ∈ gridRectangle y j k hj hk)
    (hx₂ : x₂ ∈ gridRectangle y j k hj hk) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    l1Norm ((t • x₁ + (1 - t) • x₂) - y i) =
      t * l1Norm (x₁ - y i) + (1 - t) * l1Norm (x₂ - y i) := by
  simp only [l1Norm_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_convexComb_sub_eq_1d hx₁.1 hx₂.1 (coordX_le_or_ge_sortedCoordX y hj i) ht,
    abs_convexComb_sub_eq_1d hx₁.2 hx₂.2 (coordY_le_or_ge_sortedCoordY y hk i) ht]; ring
private lemma l1Norm_sub_ne_on_gridRectangle_of_abs_sub_ne {n : ℕ} (y : Fin n → Plane2)
    {j k : ℕ} (hj : j + 1 < n) (hk : k + 1 < n)
    {x₁ x₂ : Plane2} (hx₁ : x₁ ∈ gridRectangle y j k hj hk)
    (hx₂ : x₂ ∈ gridRectangle y j k hj hk) (hdiag : |x₁ 0 - x₂ 0| ≠ |x₁ 1 - x₂ 1|)
    (i : Fin n) : l1Norm (x₁ - y i) ≠ l1Norm (x₂ - y i) := by
  intro heq; simp only [l1Norm_apply, PiLp.sub_apply] at heq
  have habs := congrArg abs (show (|x₁ 0 - y i 0| - |x₂ 0 - y i 0|) =
    -(|x₁ 1 - y i 1| - |x₂ 1 - y i 1|) by linarith)
  rw [abs_neg, abs_abs_sub_abs_eq_1d hx₁.1 hx₂.1 (coordX_le_or_ge_sortedCoordX y hj i),
    abs_abs_sub_abs_eq_1d hx₁.2 hx₂.2 (coordY_le_or_ge_sortedCoordY y hk i)] at habs
  exact hdiag habs
private lemma unitDiag_sort_eq_refl (c : Fin 2) :
    Tuple.sort (fun i : Fin 2 ↦
      ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]] : Fin 2 → Plane2) i) c) =
      Equiv.refl (Fin 2) :=
  Tuple.sort_eq_refl_iff_monotone.mpr fun i₁ i₂ h12 ↦ by
    fin_cases c <;> fin_cases i₁ <;> fin_cases i₂ <;> simp at h12 ⊢
private lemma mem_unitDiag_gridRectangle_iff {z : Plane2} :
    z ∈ gridRectangle (![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]] : Fin 2 → Plane2)
      0 0 (by decide) (by decide) ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 ∈ Set.Icc 0 1 := by
  simp [mem_gridRectangle_iff, sortedCoordX_apply, sortedCoordY_apply,
    unitDiag_sort_eq_refl 0, unitDiag_sort_eq_refl 1]
/-- Intended-domain diagonal counterexample refuting literal rectangle-wide strict concavity of
the Manhattan influence function on `[0, 1]²`. -/
theorem not_strictConcaveOn_gridRectangle_l1Influence :
    let y : Fin 2 → Plane2 := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Measure Plane2 := scaledDirac 1 (y 0)
    let h_μ : Plane2 → ℝ := influenceFunction
      (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) waalewijnDeathFunction) 1 μ
    let x₁ : Plane2 := WithLp.toLp 2 ![1, 0]; let x₂ : Plane2 := WithLp.toLp 2 ![0, 1]
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      μ ∈ fixedMassMeasures (closedConvexHull (demandSet y)) 1 ∧
      x₁ ∈ gridRectangle y 0 0 (by decide) (by decide) ∧
      x₂ ∈ gridRectangle y 0 0 (by decide) (by decide) ∧ x₁ ≠ x₂ ∧
      h_μ ((1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂) =
        (1 / 2 : ℝ) * h_μ x₁ + (1 - 1 / 2 : ℝ) * h_μ x₂ ∧
      ¬ StrictConcaveOn ℝ (gridRectangle y 0 0 (by decide) (by decide)) h_μ := by
  intro y w μ h_μ x₁ x₂
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; ring
  have hμ_mem : μ ∈ fixedMassMeasures (closedConvexHull (demandSet y)) 1 :=
    scaledDirac_mem_fixedMassMeasures zero_le_one
      (subset_closedConvexHull (demandSet y) (apply_mem_demandSet y 0))
  have : IsFiniteMeasure μ := hμ_mem.1
  have hx₁_mem : x₁ ∈ gridRectangle y 0 0 (by decide) (by decide) := by
    rw [mem_unitDiag_gridRectangle_iff]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [x₁] <;> norm_num
  have hx₂_mem : x₂ ∈ gridRectangle y 0 0 (by decide) (by decide) := by
    rw [mem_unitDiag_gridRectangle_iff]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [x₂] <;> norm_num
  have hx_ne : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrArg (fun z : Plane2 ↦ z 0) h; norm_num [x₁, x₂] at h0
  let xm : Plane2 := (1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂
  have hh_eq : ∀ z : Plane2, (∀ i : Fin 2, l1Norm (z - y i) = 1) → h_μ z = h_μ x₁ := fun z hz ↦ by
    dsimp only [h_μ]
    rw [influence_eq_sum_l1RadialTerm_add y hw_nn waalewijnDeathFunction zero_le_one μ z,
      influence_eq_sum_l1RadialTerm_add y hw_nn waalewijnDeathFunction zero_le_one μ x₁]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx1 : l1Norm (x₁ - y i) = 1 := by fin_cases i <;> simp [l1Norm_apply, x₁, y]
    simp only [l1RadialTerm, hz i, hx1]
  have hmid_aff : h_μ xm = (1 / 2 : ℝ) * h_μ x₁ + (1 - 1 / 2 : ℝ) * h_μ x₂ := by
    rw [hh_eq xm fun i ↦ by fin_cases i <;> simp [l1Norm_apply, x₁, x₂, xm, y] <;> norm_num,
      hh_eq x₂ fun i ↦ by fin_cases i <;> simp [l1Norm_apply, x₂, y]]; ring
  refine ⟨hw_pos, hw_sum, hμ_mem, hx₁_mem, hx₂_mem, hx_ne, hmid_aff, fun hsc ↦ ?_⟩
  have hlt := hsc.2 hx₁_mem hx₂_mem hx_ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 - 1 / 2) (by ring)
  simp only [smul_eq_mul] at hlt
  change (1 / 2 : ℝ) * h_μ x₁ + (1 - 1 / 2 : ℝ) * h_μ x₂ < h_μ xm at hlt; linarith
private lemma l1RadialTerm_convexComb_ge {n : ℕ} (y : Fin n → Plane2) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b) (μ : Measure Plane2)
    [IsFiniteMeasure μ] {j k : ℕ} (hj : j + 1 < n) (hk : k + 1 < n) (i : Fin n)
    {x₁ x₂ : Plane2} (hx₁ : x₁ ∈ gridRectangle y j k hj hk)
    (hx₂ : x₂ ∈ gridRectangle y j k hj hk) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * l1RadialTerm y w β b μ i x₁ + (1 - t) * l1RadialTerm y w β b μ i x₂ ≤
      l1RadialTerm y w β b μ i (t • x₁ + (1 - t) • x₂) := by
  dsimp only [l1RadialTerm]; rw [l1Norm_convexComb_sub_eq_on_gridRectangle y hj hk i hx₁ hx₂ ht]
  have hcv := (strictConcaveOn_radial_closedL1Ball β μ (y i)).concaveOn.2
    (l1Norm_nonneg (x₁ - y i)) (l1Norm_nonneg (x₂ - y i)) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at hcv
  linarith [mul_le_mul_of_nonneg_left hcv (mul_nonneg hb (hw i))]
/-- Unconditional concavity of `h_μ` on `gridRectangle y j k hj hk` for `0 ≤ b` and `w ≥ 0`. -/
theorem concaveOn_gridRectangle_l1Influence {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (j k : ℕ) (hj : j + 1 < n) (hk : k + 1 < n) :
    ConcaveOn ℝ (gridRectangle y j k hj hk) (influenceFunction
      (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ) := by
  refine ⟨(isClosed_and_convex_coordBox _ _ _ _).2, fun x₁ hx₁ x₂ hx₂ a d ha hd had ↦ ?_⟩
  have hd_eq : d = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  subst hd_eq; simp only [smul_eq_mul]
  rw [influence_eq_sum_l1RadialTerm_add y hw β hb μ x₁,
    influence_eq_sum_l1RadialTerm_add y hw β hb μ x₂,
    influence_eq_sum_l1RadialTerm_add y hw β hb μ (a • x₁ + (1 - a) • x₂)]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    l1RadialTerm_convexComb_ge y hw β hb μ hj hk i hx₁ hx₂ ha_mem
  have hlin : a * (∑ i : Fin n, l1RadialTerm y w β b μ i x₁) +
      (1 - a) * (∑ i : Fin n, l1RadialTerm y w β b μ i x₂) =
      ∑ i : Fin n, (a * l1RadialTerm y w β b μ i x₁ + (1 - a) * l1RadialTerm y w β b μ i x₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  linarith
/-- Strict concavity of `h_μ` along a segment in `gridRectangle y j k hj hk` whenever `0 < b` and
some positively weighted demand location satisfies `l1Norm (x₁ - y i₀) ≠ l1Norm (x₂ - y i₀)`. -/
theorem strict_concave_gridRectangle_l1Influence_of_exists_ne {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (β : DeathFunction) {b : ℝ} (hb : 0 < b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] {j k : ℕ} (hj : j + 1 < n) (hk : k + 1 < n)
    {x₁ x₂ : Plane2} (hx₁ : x₁ ∈ gridRectangle y j k hj hk)
    (hx₂ : x₂ ∈ gridRectangle y j k hj hk) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∃ i₀ : Fin n, 0 < w i₀ ∧ l1Norm (x₁ - y i₀) ≠ l1Norm (x₂ - y i₀)) :
    t * influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x₁ +
      (1 - t) * influenceFunction
        (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x₂ <
      influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ
        (t • x₁ + (1 - t) • x₂) := by
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rw [influence_eq_sum_l1RadialTerm_add y hw β hb.le μ x₁,
    influence_eq_sum_l1RadialTerm_add y hw β hb.le μ x₂,
    influence_eq_sum_l1RadialTerm_add y hw β hb.le μ (t • x₁ + (1 - t) • x₂)]
  obtain ⟨i₀, hwi₀, hl1_ne⟩ := hne
  have hsum_lt : ∑ i : Fin n, (t * l1RadialTerm y w β b μ i x₁ +
        (1 - t) * l1RadialTerm y w β b μ i x₂) <
      ∑ i : Fin n, l1RadialTerm y w β b μ i (t • x₁ + (1 - t) • x₂) := by
    refine Finset.sum_lt_sum
      (fun i _ ↦ l1RadialTerm_convexComb_ge y hw β hb.le μ hj hk i hx₁ hx₂ ht_cc)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    dsimp only [l1RadialTerm]
    rw [l1Norm_convexComb_sub_eq_on_gridRectangle y hj hk i₀ hx₁ hx₂ ht_cc]
    have hsc := (strictConcaveOn_radial_closedL1Ball β μ (y i₀)).2 (l1Norm_nonneg (x₁ - y i₀))
      (l1Norm_nonneg (x₂ - y i₀)) hl1_ne ht.1 (sub_pos.mpr ht.2) (by ring)
    simp only [smul_eq_mul] at hsc; linarith [mul_lt_mul_of_pos_left hsc (mul_pos hb hwi₀)]
  have hlin : t * (∑ i : Fin n, l1RadialTerm y w β b μ i x₁) +
      (1 - t) * (∑ i : Fin n, l1RadialTerm y w β b μ i x₂) =
      ∑ i : Fin n, (t * l1RadialTerm y w β b μ i x₁ + (1 - t) * l1RadialTerm y w β b μ i x₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  linarith
/-- Sharp repaired strict concavity on `gridRectangle y j k hj hk` along every segment satisfying
`|x₁ 0 - x₂ 0| ≠ |x₁ 1 - x₂ 1|` when `0 < b` and `∑ i, w i = 1`. -/
theorem strict_concave_gridRectangle_l1Influence {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (β : DeathFunction)
    {b : ℝ} (hb : 0 < b) (μ : Measure Plane2) [IsFiniteMeasure μ] {j k : ℕ}
    (hj : j + 1 < n) (hk : k + 1 < n) {x₁ x₂ : Plane2}
    (hx₁ : x₁ ∈ gridRectangle y j k hj hk) (hx₂ : x₂ ∈ gridRectangle y j k hj hk)
    (hdiag : |x₁ 0 - x₂ 0| ≠ |x₁ 1 - x₂ 1|) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t * influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x₁ +
      (1 - t) * influenceFunction
        (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x₂ <
      influenceFunction (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ
        (t • x₁ + (1 - t) • x₂) := by
  have hex_pos : ∃ i₀ : Fin n, 0 < w i₀ := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hnone i]
  obtain ⟨i₀, hwi₀⟩ := hex_pos
  exact strict_concave_gridRectangle_l1Influence_of_exists_ne y hw β hb μ hj hk hx₁ hx₂ ht
    ⟨i₀, hwi₀, l1Norm_sub_ne_on_gridRectangle_of_abs_sub_ne y hj hk hx₁ hx₂ hdiag i₀⟩
/-! ### Rectangle Corner Minimizers, Convex-Hull Domination, and Grid Support Localization -/
/-- Zero-mass sharpness witness showing that `0 < b` is required for rectangle minimizers of `h_μ`
to lie in `rectVertices`: at `b = 0`, `μ = 0` gives `h_μ ≡ 0` on `[0, 1]²`. -/
theorem not_minimizers_gridRectangle_subset_rectVertices_zero_mass :
    let y : Fin 2 → Plane2 := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let μ : Measure Plane2 := 0
    let h_μ : Plane2 → ℝ := influenceFunction
      (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) waalewijnDeathFunction) 0 μ
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      μ ∈ fixedMassMeasures (closedConvexHull (demandSet y)) 0 ∧
      ¬ ({x ∈ gridRectangle y 0 0 (by decide) (by decide) |
          ∀ z ∈ gridRectangle y 0 0 (by decide) (by decide), h_μ x ≤ h_μ z} ⊆
        rectVertices y 0 0 (by decide) (by decide)) := by
  intro y w μ h_μ
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; ring
  have hμ_mem : μ ∈ fixedMassMeasures (closedConvexHull (demandSet y)) 0 := by
    simp [mem_fixedMassMeasures_iff_univ_eq le_rfl, μ]
  have hh_zero : ∀ z : Plane2, h_μ z = 0 := fun z ↦ by
    have hd0 : scaledDirac 0 z = 0 := by simp [scaledDirac_def]
    dsimp only [h_μ, μ]; rw [← hd0, influenceFunction_scaledDirac_self]
  refine ⟨hw_pos, hw_sum, hμ_mem, fun hsub ↦ ?_⟩
  let xm : Plane2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hxm_rect : xm ∈ gridRectangle y 0 0 (by decide) (by decide) := by
    rw [mem_unitDiag_gridRectangle_iff]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [xm] <;> norm_num
  have hxm_vert := hsub ⟨hxm_rect, fun z _ ↦ by rw [hh_zero xm, hh_zero z]⟩
  rw [rectVertices_def] at hxm_vert
  have hsortX : Tuple.sort (fun i : Fin 2 ↦ y i 0) = Equiv.refl (Fin 2) := unitDiag_sort_eq_refl 0
  rcases hxm_vert with h | h | h | h <;>
    { have h0 := congrArg (fun u : Plane2 ↦ u 0) h
      simp [sortedCoordX_apply, hsortX, xm, y] at h0 }
/-- Every minimizer of `h_μ` on `gridRectangle y j k hj hk` belongs to `rectVertices y j k hj hk`
whenever `0 < b` and `w` is a probability weight vector. -/
theorem minimizers_gridRectangle_subset_rectVertices {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (β : DeathFunction)
    {b : ℝ} (hb : 0 < b) {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b)
    (j k : ℕ) (hj : j + 1 < n) (hk : k + 1 < n) :
    {x ∈ gridRectangle y j k hj hk | ∀ z ∈ gridRectangle y j k hj hk,
        influenceFunction
            (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ x ≤
          influenceFunction
            (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ z} ⊆
      rectVertices y j k hj hk := by
  have : IsFiniteMeasure μ := hμ.1
  let a₀ := sortedCoordX y ⟨j, by omega⟩; let a₁ := sortedCoordX y ⟨j + 1, hj⟩
  let b₀ := sortedCoordY y ⟨k, by omega⟩; let b₁ := sortedCoordY y ⟨k + 1, hk⟩
  rintro x ⟨hx, hmin⟩; by_contra hnot
  have hpert : ∀ (p₁ p₂ : Plane2), p₁ ∈ gridRectangle y j k hj hk →
      p₂ ∈ gridRectangle y j k hj hk → |p₁ 0 - p₂ 0| ≠ |p₁ 1 - p₂ 1| →
      (1 / 2 : ℝ) • p₁ + (1 - 1 / 2 : ℝ) • p₂ = x → False :=
    fun p₁ p₂ hp₁ hp₂ hdiag hmid ↦ by
      have hsc := strict_concave_gridRectangle_l1Influence y hw hw_sum β hb μ hj hk hp₁ hp₂ hdiag
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hmid] at hsc; linarith [hmin p₁ hp₁, hmin p₂ hp₂]
  have hnot_both : ¬ ((x 0 = a₀ ∨ x 0 = a₁) ∧ (x 1 = b₀ ∨ x 1 = b₁)) := by
    rintro ⟨hx0 | hx0, hx1 | hx1⟩ <;> apply hnot <;>
      rw [plane2_eq_toLp_coords x, hx0, hx1, rectVertices_def] <;> simp [a₀, a₁, b₀, b₁]
  by_cases hx0_end : x 0 = a₀ ∨ x 0 = a₁
  · have hx1_end : ¬ (x 1 = b₀ ∨ x 1 = b₁) := fun h ↦ hnot_both ⟨hx0_end, h⟩
    push Not at hx1_end; let ε : ℝ := min (x 1 - b₀) (b₁ - x 1)
    have hε : 0 < ε := lt_min (sub_pos.mpr (lt_of_le_of_ne hx.2.1 hx1_end.1.symm))
      (sub_pos.mpr (lt_of_le_of_ne hx.2.2 hx1_end.2))
    refine hpert (WithLp.toLp 2 ![x 0, x 1 - ε]) (WithLp.toLp 2 ![x 0, x 1 + ε])
      ⟨hx.1, ⟨by dsimp; linarith [min_le_left (x 1 - b₀) (b₁ - x 1)],
        by dsimp; linarith [hx.2.2]⟩⟩
      ⟨hx.1, ⟨by dsimp; linarith [hx.2.1],
        by dsimp; linarith [min_le_right (x 1 - b₀) (b₁ - x 1)]⟩⟩ ?_ ?_
    · dsimp; rw [sub_self, abs_zero, show (x 1 - ε) - (x 1 + ε) = -(2 * ε) by ring,
        abs_neg, abs_of_pos (by linarith)]; linarith
    · ext i; fin_cases i <;> dsimp <;> ring
  · push Not at hx0_end; let ε : ℝ := min (x 0 - a₀) (a₁ - x 0)
    have hε : 0 < ε := lt_min (sub_pos.mpr (lt_of_le_of_ne hx.1.1 hx0_end.1.symm))
      (sub_pos.mpr (lt_of_le_of_ne hx.1.2 hx0_end.2))
    refine hpert (WithLp.toLp 2 ![x 0 - ε, x 1]) (WithLp.toLp 2 ![x 0 + ε, x 1])
      ⟨⟨by dsimp; linarith [min_le_left (x 0 - a₀) (a₁ - x 0)],
        by dsimp; linarith [hx.1.2]⟩, hx.2⟩
      ⟨⟨by dsimp; linarith [hx.1.1],
        by dsimp; linarith [min_le_right (x 0 - a₀) (a₁ - x 0)]⟩, hx.2⟩ ?_ ?_
    · dsimp; rw [sub_self, abs_zero, show (x 0 - ε) - (x 0 + ε) = -(2 * ε) by ring,
        abs_neg, abs_of_pos (by linarith)]; linarith
    · ext i; fin_cases i <;> dsimp <;> ring
private lemma max_abs_add_abs_sub_eq (a b : ℝ) : max |a + b| |a - b| = |a| + |b| := by
  refine le_antisymm (max_le (abs_add_le a b) (abs_sub a b)) ?_
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact (by rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)] :
      |a| + |b| = |a + b|).trans_le (le_max_left _ _)
  · exact (by rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith)]; ring :
      |a| + |b| = |a - b|).trans_le (le_max_right _ _)
  · exact (by rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; ring :
      |a| + |b| = |a - b|).trans_le (le_max_right _ _)
  · exact (by rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]; ring :
      |a| + |b| = |a + b|).trans_le (le_max_left _ _)
/-- Two-dimensional Manhattan domination in `closedConvexHull S`: for every nonempty compact
`S ⊆ Plane2` and every `z : Plane2`, some `x ∈ closedConvexHull S` satisfies
`l1Norm (x - y₀) ≤ l1Norm (z - y₀)` for all `y₀ ∈ S`. -/
theorem exists_mem_closedConvexHull_l1Norm_le {S : Set Plane2} (hSne : S.Nonempty)
    (hScmp : IsCompact S) (z : Plane2) :
    ∃ x ∈ closedConvexHull S, ∀ y₀ ∈ S, l1Norm (x - y₀) ≤ l1Norm (z - y₀) := by
  let T : Plane2 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (x 0 + x 1, x 0 - x 1)
      map_add' := fun x y ↦ by ext <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun c x ↦ by ext <;> simp [PiLp.smul_apply] <;> ring }
  have hT_cont : Continuous T :=
    ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).prodMk
      ((PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1))
  have hl1_iff : ∀ x y₀ : Plane2, l1Norm (x - y₀) ≤ l1Norm (z - y₀) ↔
      |(T x).1 - (T y₀).1| ≤ l1Norm (z - y₀) ∧ |(T x).2 - (T y₀).2| ≤ l1Norm (z - y₀) :=
    fun x y₀ ↦ by
      have heq : max |(T x).1 - (T y₀).1| |(T x).2 - (T y₀).2| = l1Norm (x - y₀) := by
        dsimp [T]; rw [show x 0 + x 1 - (y₀ 0 + y₀ 1) = (x 0 - y₀ 0) + (x 1 - y₀ 1) by ring,
          show x 0 - x 1 - (y₀ 0 - y₀ 1) = (x 0 - y₀ 0) - (x 1 - y₀ 1) by ring,
          max_abs_add_abs_sub_eq, l1Norm_apply, PiLp.sub_apply, PiLp.sub_apply]
      rw [← heq, max_le_iff]
  have hz_in : ∀ y₀ : Plane2,
      |(T z).1 - (T y₀).1| ≤ l1Norm (z - y₀) ∧ |(T z).2 - (T y₀).2| ≤ l1Norm (z - y₀) :=
    fun y₀ ↦ (hl1_iff z y₀).mp le_rfl
  have hcl1 : Continuous (fun y₀ : Plane2 ↦ l1Norm (z - y₀)) :=
    continuous_l1Norm.comp (continuous_const.sub continuous_id)
  obtain ⟨ya, hya, hmax_a⟩ := hScmp.exists_isMaxOn hSne
    ((continuous_fst.comp hT_cont).sub hcl1).continuousOn
  obtain ⟨yb, hyb, hmin_b⟩ := hScmp.exists_isMinOn hSne
    ((continuous_fst.comp hT_cont).add hcl1).continuousOn
  obtain ⟨yc, hyc, hmax_c⟩ := hScmp.exists_isMaxOn hSne
    ((continuous_snd.comp hT_cont).sub hcl1).continuousOn
  obtain ⟨yd, hyd, hmin_d⟩ := hScmp.exists_isMinOn hSne
    ((continuous_snd.comp hT_cont).add hcl1).continuousOn
  let Pmin : ℝ := (T ya).1 - l1Norm (z - ya); let Pmax : ℝ := (T yb).1 + l1Norm (z - yb)
  let Qmin : ℝ := (T yc).2 - l1Norm (z - yc); let Qmax : ℝ := (T yd).2 + l1Norm (z - yd)
  let R : Set (ℝ × ℝ) := Set.Icc Pmin Pmax ×ˢ Set.Icc Qmin Qmax
  have hz1_mem : (T z).1 ∈ Set.Icc Pmin Pmax :=
    ⟨by dsimp [Pmin]; linarith [(abs_le.mp (hz_in ya).1).1],
      by dsimp [Pmax]; linarith [(abs_le.mp (hz_in yb).1).2]⟩
  have hz2_mem : (T z).2 ∈ Set.Icc Qmin Qmax :=
    ⟨by dsimp [Qmin]; linarith [(abs_le.mp (hz_in yc).2).1],
      by dsimp [Qmax]; linarith [(abs_le.mp (hz_in yd).2).2]⟩
  have hR_dom : ∀ x : Plane2, T x ∈ R → ∀ y₀ ∈ S, l1Norm (x - y₀) ≤ l1Norm (z - y₀) := by
    intro x hxR y₀ hy₀; rw [hl1_iff]
    have ha : (T y₀).1 - l1Norm (z - y₀) ≤ Pmin := hmax_a hy₀
    have hb : Pmax ≤ (T y₀).1 + l1Norm (z - y₀) := hmin_b hy₀
    have hc : (T y₀).2 - l1Norm (z - y₀) ≤ Qmin := hmax_c hy₀
    have hd : Qmax ≤ (T y₀).2 + l1Norm (z - y₀) := hmin_d hy₀
    exact ⟨abs_le.mpr ⟨by linarith [hxR.1.1], by linarith [hxR.1.2]⟩,
      abs_le.mpr ⟨by linarith [hxR.2.1], by linarith [hxR.2.2]⟩⟩
  by_contra hnone
  have hdisj : Disjoint (T '' closedConvexHull S) R := Set.disjoint_left.mpr
    fun _ ⟨x, hxC, hTx⟩ hxR ↦ hnone ⟨x, hxC, hR_dom x (hTx ▸ hxR)⟩
  have : LocallyConvexSpace ℝ (ℝ × ℝ) := NormedSpace.toLocallyConvexSpace' ℝ
  have hK_cmp := (isCompact_closedConvexHull hScmp).image hT_cont
  obtain ⟨L, u, v, hLK, huv, hLR⟩ := geometric_hahn_banach_compact_closed
    ((convex_closedConvexHull S).linear_image T) hK_cmp
    ((convex_Icc Pmin Pmax).prod (convex_Icc Qmin Qmax)) (isClosed_Icc.prod isClosed_Icc) hdisj
  let α : ℝ := L (1, 0); let γ : ℝ := L (0, 1)
  have hL_eval : ∀ p q : ℝ, L (p, q) = p * α + q * γ := fun p q ↦ by
    have hdecomp : ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsep : ∀ {p q : ℝ}, p ∈ Set.Icc Pmin Pmax → q ∈ Set.Icc Qmin Qmax → ∀ y₀ ∈ S,
      0 < (p - (T y₀).1) * α + (q - (T y₀).2) * γ := fun {p q} hp hq y₀ hy₀ ↦ by
    have h1 : L (T y₀) < u := hLK _ ⟨y₀, subset_closedConvexHull S hy₀, rfl⟩
    have h2 : v < L (p, q) := hLR _ ⟨hp, hq⟩
    have hTy : T y₀ = ((T y₀).1, (T y₀).2) := by ext <;> rfl
    rw [hTy, hL_eval] at h1; rw [hL_eval] at h2; linarith
  have hmul_bd : ∀ {d c δ m : ℝ}, |d| ≤ δ → |c| ≤ m → d * c ≤ δ * m := fun hd hc ↦
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul hd hc (abs_nonneg _) ((abs_nonneg _).trans hd)))
  rcases le_total |γ| |α| with hγα | hαγ
  · rcases le_total 0 α with hα0 | hα0
    · have hpos := hsep ⟨le_rfl, hz1_mem.1.trans hz1_mem.2⟩ hz2_mem ya hya
      dsimp [Pmin] at hpos; linarith [hmul_bd (hz_in ya).2 (abs_of_nonneg hα0 ▸ hγα)]
    · have hpos := hsep ⟨hz1_mem.1.trans hz1_mem.2, le_rfl⟩ hz2_mem yb hyb
      dsimp [Pmax] at hpos; linarith [hmul_bd (hz_in yb).2 (abs_of_nonpos hα0 ▸ hγα)]
  · rcases le_total 0 γ with hγ0 | hγ0
    · have hpos := hsep hz1_mem ⟨le_rfl, hz2_mem.1.trans hz2_mem.2⟩ yc hyc
      dsimp [Qmin] at hpos; linarith [hmul_bd (hz_in yc).1 (abs_of_nonneg hγ0 ▸ hαγ)]
    · have hpos := hsep hz1_mem ⟨hz2_mem.1.trans hz2_mem.2, le_rfl⟩ yd hyd
      dsimp [Qmax] at hpos; linarith [hmul_bd (hz_in yd).1 (abs_of_nonpos hγ0 ▸ hαγ)]
/-- When `μ_star` is optimal for `P(L₁)`, its Manhattan influence function `h_{μ_star}(z)` is
nonnegative at every ambient point `z : Plane2`. -/
theorem influenceFunction_ohcaL1Objective_nonneg_all {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) {μ_star : Measure Plane2}
    (hμ_star : μ_star ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
      ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ_star ≤
        ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β ν) (z : Plane2) :
    0 ≤ influenceFunction
      (ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β) b μ_star z := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hw_sum
  have : IsFiniteMeasure μ_star := hμ_star.1
  obtain ⟨x, hxC, hdom⟩ :=
    exists_mem_closedConvexHull_l1Norm_le (demandSet_nonempty hn_pos y) (isCompact_demandSet y) z
  refine ((ohcaL1Objective_optimal_iff_influenceFunction_nonneg y hw β hb hμ_star).mp
    hopt x hxC).trans ?_
  rw [influence_eq_sum_l1RadialTerm_add y hw β hb μ_star x,
    influence_eq_sum_l1RadialTerm_add y hw β hb μ_star z]
  refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hb (hw i))) _
  exact setIntegral_mono_set
    (integrable_exp_neg_measureReal_closedL1Ball β μ_star (y i)).integrableOn
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ hs ↦
      lt_of_lt_of_le hs (hdom (y i) (apply_mem_demandSet y i)))
/-- Unconditional grid support localization: for any optimal `μ_star`, its support
`ballSupport (closedConvexHull (demandSet y)) μ_star` is contained in `gridVertices y`. -/
theorem support_optimal_ohcaL1Objective_subset_gridVertices {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) {μ_star : Measure Plane2}
    (hμ_star : μ_star ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
      ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ_star ≤
        ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β ν) :
    ballSupport (closedConvexHull (demandSet y)) μ_star ⊆ gridVertices y := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hw_sum
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [eq_zero_of_mem_fixedMassMeasures_zero hμ_star]
    exact fun x hx ↦ absurd ((mem_ballSupport_iff.mp hx).2 1 zero_lt_one) (by simp)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn2
    · exact fun x hx ↦ (closedConvexHull_demandSet_eq_gridVertices_of_one hn1.symm y).1 ▸
        (mem_ballSupport_iff.mp hx).1
    · intro x hx
      obtain ⟨hxX, hx0⟩ := ballSupport_subset_influenceFunction_eq_zero_of_optimal_ohcaL1Objective
        y hw β hb hμ_star hopt hx
      obtain ⟨j, k, hj, hk, hx_rect⟩ := exists_mem_gridRectangle_of_mem_closedConvexHull hn2 y hxX
      exact rectVertices_subset_gridVertices y j k hj hk
        (minimizers_gridRectangle_subset_rectVertices y hw hw_sum β hb_pos hμ_star j k hj hk
          ⟨hx_rect, fun z _ ↦ hx0 ▸
            influenceFunction_ohcaL1Objective_nonneg_all y hw hw_sum β hb hμ_star hopt z⟩)
end Papers.arxiv_2507_09808
