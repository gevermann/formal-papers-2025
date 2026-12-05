module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw

/-!
# Importance Sampling Monte Carlo Gradient Estimator for MCOT-C

Formalization of Section 4.1 of Le Corre, Cardinal, and Bušić: support
inclusion `\mu^\lambda \ll \mu_2`, properties of the importance weight `w^\lambda`, and
unbiasedness, almost-sure consistency, variance representation, and optimal proposal
characterization (Proposition 3).

## Source correspondence

* `main.tex` (`arXiv:2508.20059`), Section 4.1:
  Eq. `\eqref{e:muL}`, Eq. `\eqref{e:MCApprox}`, and Proposition 3 (`\label{t:IS}`,
  Eqs. `\eqref{e:Var}` and `\eqref{e:MinG}`).

## Formalization Notes

* Eq. `\eqref{e:MinG}` (`main.tex:433`) requires `f > 0` and `\int f \, d\mu^\lambda > 0` (or
  replacement by `|f|` in `prop3_optimal_abs_proposal`).
-/

public section

open MeasureTheory Filter Real Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2508_20059

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (integral_add (hg a (Finset.mem_insert_self a s)) (integrable_sum fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi))).trans
      (by rw [ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)])

section ImportanceWeight

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

omit [MeasurableSpace 𝒳₀] in
/-- The importance sampling weight `w^\lambda(y)` is everywhere nonnegative. -/
theorem importanceWeight_nonneg {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (lam : Fin A → ℝ) (y : 𝒳) :
    0 ≤ importanceWeight initState μ₁ μ₂ c f ε lam y := by
  change 0 ≤ ∫ x, ({x' : 𝒳 | initState x' = initState y}.indicator
    (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ∂μ₁
  refine integral_nonneg fun x ↦ ?_
  by_cases hx : initState x = initState y <;> simp [Set.mem_ofPred_eq, hx, (Real.exp_pos _).le]

/-- Measurability of the importance sampling weight `w^\lambda : 𝒳 → ℝ`. -/
theorem importanceWeight_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Measurable (importanceWeight initState μ₁ μ₂ c f ε lam) := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  change Measurable (fun y ↦ ∫ x, ({x' : 𝒳 | initState x' = initState y}.indicator
    (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ∂μ₁)
  have h_meas : Measurable ({p : 𝒳 × 𝒳 | initState p.1 = initState p.2}.indicator
      (fun p : 𝒳 × 𝒳 ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.2 p.1))) :=
    (((gibbsLogRatio_measurable hreg lam).comp measurable_swap).exp).indicator hreg.meas_eq_init
  have h_eq : (fun y ↦ ∫ x, ({x' : 𝒳 | initState x' = initState y}.indicator
      (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ∂μ₁) =
      fun y ↦ ∫ x, ({p : 𝒳 × 𝒳 | initState p.1 = initState p.2}.indicator
        (fun p : 𝒳 × 𝒳 ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.2 p.1)))
        (y, x) ∂μ₁ := by
    ext y; congr 1 with x
    by_cases hp : initState y = initState x <;> simp [Set.mem_ofPred_eq, hp, eq_comm]
  rw [h_eq]; exact h_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise upper bound on `w^\lambda(y)` from the dual-tilt bound and fiber `\mu_2`-mass. -/
theorem importanceWeight_bdd {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) (y : 𝒳) :
    let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * hreg.feat_bdd.choose + hreg.cost_bdd.choose)
    importanceWeight initState μ₁ μ₂ c f ε lam y ≤
      Real.exp (2 * B) / μ₂.real {y' : 𝒳 | initState y' = initState y} := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst; dsimp only
  set B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * hreg.feat_bdd.choose + hreg.cost_bdd.choose)
  let C : ℝ := Real.exp (2 * B) / μ₂.real {y' : 𝒳 | initState y' = initState y}
  by_cases hy0 : 0 < μ₂.real {y' : 𝒳 | initState y' = initState y}
  · have hC0 : 0 ≤ C := div_nonneg (Real.exp_pos _).le hy0.le
    have h_pt : ∀ x, ({x' : 𝒳 | initState x' = initState y}.indicator
        (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ≤ C := fun x ↦ by
      by_cases hx : initState x = initState y
      · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem]
        change Real.exp (ε⁻¹ * (dualTilt c f lam x y -
          ε * Real.log (condPartition initState μ₂ c f ε lam x))) ≤ C
        have hlow := (condPartition_bounds hreg lam x).2.1; rw [hx] at hlow
        have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
          lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy0) hlow
        have harg : ε⁻¹ * (dualTilt c f lam x y -
            ε * Real.log (condPartition initState μ₂ c f ε lam x)) =
            ε⁻¹ * dualTilt c f lam x y - Real.log (condPartition initState μ₂ c f ε lam x) := by
          field_simp [hreg.eps_pos.ne']
        rw [harg, Real.exp_sub, Real.exp_log hZpos]
        have hnum : Real.exp (ε⁻¹ * dualTilt c f lam x y) ≤ Real.exp B :=
          Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (abs_le.mp (dualTilt_abs_le
            hreg.cost_nonneg hreg.cost_bdd.choose_spec.2 hreg.feat_bdd.choose_spec.2 lam x y)).2
            (inv_nonneg.mpr hreg.eps_pos.le)
        calc Real.exp (ε⁻¹ * dualTilt c f lam x y) / condPartition initState μ₂ c f ε lam x
            ≤ Real.exp B / (Real.exp (-B) * μ₂.real {y' : 𝒳 | initState y' = initState y}) :=
              div_le_div₀ (Real.exp_pos _).le hnum (mul_pos (Real.exp_pos _) hy0) hlow
          _ = C := by rw [← div_div, ← Real.exp_sub]; congr 2; ring
      · rw [Set.indicator_of_notMem hx]; exact hC0
    have hint_lhs : Integrable ({x' : 𝒳 | initState x' = initState y}.indicator
        (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) μ₁ :=
      Integrable.of_bound (((gibbsLogRatio_measurable hreg lam).comp
        (measurable_id.prodMk measurable_const)).exp.indicator
        (hreg.meas_fiber (initState y))).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact h_pt x
          · by_cases hx : initState x = initState y <;>
              simp [Set.mem_ofPred_eq, hx, (Real.exp_pos _).le])
    have hle := integral_mono hint_lhs (integrable_const C) h_pt
    simp only [integral_const, probReal_univ, one_smul] at hle; exact hle
  · have hae_zero : ({x' : 𝒳 | initState x' = initState y}.indicator
        (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) =ᵐ[μ₁]
        fun _ ↦ 0 := by
      filter_upwards [hreg.ae_fiber_pos] with x hx
      have hne : initState x ≠ initState y := by
        intro heq
        apply hy0
        simpa [heq] using hx
      simp [Set.mem_ofPred_eq, hne]
    have hw0 : importanceWeight initState μ₁ μ₂ c f ε lam y = 0 := by
      change ∫ x, _ ∂μ₁ = 0
      rw [integral_congr_ae hae_zero, integral_zero]
    rw [hw0]
    exact div_nonneg (Real.exp_pos _).le measureReal_nonneg

/-- Integrability of `w^\lambda` with respect to `\mu_2`. -/
theorem importanceWeight_integrable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Integrable (importanceWeight initState μ₁ μ₂ c f ε lam) μ₂ := by
  have : IsProbabilityMeasure (gibbsMarginal initState μ₁ μ₂ c f ε lam) :=
    gibbsMarginal_isProbabilityMeasure hreg lam
  have h1 : Integrable (fun _ : 𝒳 ↦ (1 : ℝ)) (gibbsMarginal initState μ₁ μ₂ c f ε lam) :=
    integrable_const 1
  change Integrable (fun _ : 𝒳 ↦ (1 : ℝ))
    (μ₂.withDensity fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) at h1
  have hm : Measurable (fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) :=
    ENNReal.measurable_ofReal.comp (importanceWeight_measurable hreg lam)
  rw [integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    at h1
  exact h1.congr (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [one_mul, ENNReal.toReal_ofReal (importanceWeight_nonneg lam y)])

/-- Change-of-measure formula `\int g \, d\mu^\lambda = \int w^\lambda(y) g(y) \, d\mu_2(y)`
(`main.tex`, Eq. `\eqref{e:muL}`). -/
theorem integral_gibbsMarginal_eq_integral_importanceWeight {initState : 𝒳 → 𝒳₀}
    {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) (g : 𝒳 → ℝ) :
    ∫ y, g y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam =
      ∫ y, importanceWeight initState μ₁ μ₂ c f ε lam y * g y ∂μ₂ := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) :=
    ENNReal.measurable_ofReal.comp (importanceWeight_measurable hreg lam)
  change ∫ y, g y
    ∂(μ₂.withDensity fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (importanceWeight_nonneg lam y), smul_eq_mul])

/-- When `w^\lambda > 0` `\mu_2`-almost everywhere, `\int (w^\lambda)^{-1} \, d\mu^\lambda = 1`. -/
theorem integral_inv_importanceWeight_eq_one {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) (hw_pos : ∀ᵐ y ∂μ₂, 0 < importanceWeight initState μ₁ μ₂ c f ε lam y) :
    ∫ y, (importanceWeight initState μ₁ μ₂ c f ε lam y)⁻¹
      ∂gibbsMarginal initState μ₁ μ₂ c f ε lam = 1 := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  rw [integral_gibbsMarginal_eq_integral_importanceWeight hreg lam, integral_congr_ae (by
    filter_upwards [hw_pos] with y hy using mul_inv_cancel₀ hy.ne')]
  simp

omit [MeasurableSpace 𝒳₀] in
/-- Support inclusion `\mathrm{supp}(\mu^\lambda) \subseteq \mathrm{supp}(\mu_2)`: `\mu^\lambda`
is absolutely continuous with respect to `\mu_2` (`main.tex:409-410`). -/
theorem gibbsMarginal_absolutelyContinuous (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) :
    gibbsMarginal initState μ₁ μ₂ c f ε lam ≪ μ₂ :=
  withDensity_absolutelyContinuous _ _

omit [MeasurableSpace 𝒳₀] in
/-- Any `\mu_2`-null set (e.g. non-ODE trajectories) has `\mu^\lambda`-measure zero
(`main.tex:409-410`). -/
theorem gibbsMarginal_measure_zero_of_null {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (lam : Fin A → ℝ) {s : Set 𝒳}
    (hs : μ₂ s = 0) :
    gibbsMarginal initState μ₁ μ₂ c f ε lam s = 0 :=
  gibbsMarginal_absolutelyContinuous initState μ₁ μ₂ c f ε lam hs

end ImportanceWeight

section Proposition3

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Importance sampling Monte Carlo estimator
`\hat{G}_Z(\omega, a) = \frac{1}{Z} \sum_{z=1}^Z w^\lambda(Y_z(\omega)) f^{(a)}(Y_z(\omega))`
(`main.tex`, Eq. `\eqref{e:MCApprox}`). -/
@[expose] noncomputable def isEstimator {Ω : Type*} (initState : 𝒳 → 𝒳₀)
    (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ)
    (lam : Fin A → ℝ) (Y : ℕ → Ω → 𝒳) (Z : ℕ) (ω : Ω) (a : Fin A) : ℝ :=
  (Z : ℝ)⁻¹ * ∑ z ∈ Finset.range Z,
    importanceWeight initState μ₁ μ₂ c f ε lam (Y z ω) * f (Y z ω) a

omit [MeasurableSpace 𝒳₀] in
/-- Unfolding equation for `isEstimator`. -/
theorem isEstimator_def {Ω : Type*} (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ)
    (Y : ℕ → Ω → 𝒳) (Z : ℕ) (ω : Ω) (a : Fin A) :
    isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a =
      (Z : ℝ)⁻¹ * ∑ z ∈ Finset.range Z,
        importanceWeight initState μ₁ μ₂ c f ε lam (Y z ω) * f (Y z ω) a := rfl

private lemma weightedFeature_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) (a : Fin A) :
    Measurable (fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a) :=
  (importanceWeight_measurable hreg lam).mul ((measurable_pi_apply a).comp hreg.meas_feat)

private lemma weightedFeature_integrable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) (a : Fin A) :
    Integrable (fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a) μ₂ := by
  refine Integrable.mono' ((importanceWeight_integrable hreg lam).const_mul hreg.feat_bdd.choose)
    (weightedFeature_measurable hreg lam a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (importanceWeight_nonneg lam y), mul_comm]
  exact mul_le_mul_of_nonneg_right (hreg.feat_bdd.choose_spec.2 y a) (importanceWeight_nonneg lam y)

private lemma integral_weightedFeature_draw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) {Y : Ω → 𝒳}
    (hY_meas : Measurable Y) (hY_map : P.map Y = μ₂) (a : Fin A) :
    Integrable (fun ω ↦ importanceWeight initState μ₁ μ₂ c f ε lam (Y ω) * f (Y ω) a) P ∧
      ∫ ω, importanceWeight initState μ₁ μ₂ c f ε lam (Y ω) * f (Y ω) a ∂P =
        ∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam := by
  let g : 𝒳 → ℝ := fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a
  have hg_meas : Measurable g := weightedFeature_measurable hreg lam a
  refine ⟨(integrable_map_measure hg_meas.aestronglyMeasurable hY_meas.aemeasurable).mp
    (hY_map ▸ weightedFeature_integrable hreg lam a), ?_⟩
  rw [← integral_map hY_meas.aemeasurable hg_meas.aestronglyMeasurable, hY_map]
  exact (integral_gibbsMarginal_eq_integral_importanceWeight hreg lam (fun y ↦ f y a)).symm

/-- Proposition 3(i), unbiasedness (`main.tex`): for draws `Y_z \sim \mu_2`,
the importance sampling estimator has expectation `\int f^{(a)} \, d\mu^\lambda`. -/
theorem prop3_isEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_map : ∀ k, P.map (Y k) = μ₂) (Z : ℕ) (a : Fin A) :
    ∫ ω, isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a ∂P =
      ∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam := by
  have hk := fun k ↦ integral_weightedFeature_draw hreg lam (hY_meas k) (hY_map k) a
  change ∫ ω, ((Z + 1 : ℕ) : ℝ)⁻¹ * ∑ z ∈ Finset.range (Z + 1),
    importanceWeight initState μ₁ μ₂ c f ε lam (Y z ω) * f (Y z ω) a ∂P = _
  rw [integral_const_mul, integral_sum (fun k _ ↦ (hk k).1)]
  simp_rw [fun k ↦ (hk k).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : ((Z + 1 : ℕ) : ℝ) ≠ 0), one_mul]

/-- Proposition 3(i), strong consistency (`main.tex`): for i.i.d. draws
`Y_z \sim \mu_2`, `\frac{1}{Z} \sum_{z=1}^Z w^\lambda(Y_z) f^{(a)}(Y_z) \to \langle \mu^\lambda,
f^{(a)} \rangle` almost surely as `Z \to \infty`. -/
theorem prop3_isEstimator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : Pairwise (fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) P))
    (hY_map : ∀ k, P.map (Y k) = μ₂) (a : Fin A) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun Z ↦ isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a)
      Filter.atTop (nhds (∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam)) := by
  let g : 𝒳 → ℝ := fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a
  have hg_meas : Measurable g := weightedFeature_measurable hreg lam a
  let X : ℕ → Ω → ℝ := fun k ω ↦ g (Y k ω)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hg_meas.comp (hY_meas k)
  have hX_map : ∀ k, P.map (X k) = μ₂.map g := fun k ↦ by
    change P.map (g ∘ Y k) = μ₂.map g; rw [← Measure.map_map hg_meas (hY_meas k), hY_map k]
  have h0 := integral_weightedFeature_draw hreg lam (hY_meas 0) (hY_map 0) a
  have hslln := ProbabilityTheory.strong_law_ae_real X h0.1
    (fun _ _ hij ↦ (hY_indep hij).comp hg_meas hg_meas)
    (fun k ↦ ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, (hX_map k).trans (hX_map 0).symm⟩)
  filter_upwards [hslln] with ω hω
  rw [h0.2] at hω; refine hω.congr fun Z ↦ ?_
  change (∑ i ∈ Finset.range Z, g (Y i ω)) / Z = (Z : ℝ)⁻¹ * ∑ z ∈ Finset.range Z, g (Y z ω)
  rw [div_eq_inv_mul, mul_comm]

private lemma weightedFeature_memLp {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) (a : Fin A)
    (hL2 : Integrable (fun y ↦ (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y)
      (gibbsMarginal initState μ₁ μ₂ c f ε lam)) :
    MemLp (fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a) 2 μ₂ := by
  rw [memLp_two_iff_integrable_sq (weightedFeature_measurable hreg lam a).aestronglyMeasurable]
  have hm : Measurable (fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) :=
    ENNReal.measurable_ofReal.comp (importanceWeight_measurable hreg lam)
  change Integrable (fun y ↦ (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y)
    (μ₂.withDensity fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)) at hL2
  rw [integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    at hL2
  exact hL2.congr (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (importanceWeight_nonneg lam y)]; ring)

/-- Proposition 3(ii), variance identity (`main.tex`, Eq. `\eqref{e:Var}`):
for `1 \le Z` and pairwise independent draws `Y_z \sim \mu_2`,
`\mathrm{Var}(\hat{G}_{Z,a}) = \frac{1}{Z}\bigl(\int (f^{(a)}(y))^2 w^\lambda(y) \, d\mu^\lambda(y)
- (\int f^{(a)}(y) \, d\mu^\lambda(y))^2\bigr)`. -/
theorem prop3_isEstimator_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : Pairwise (fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) P))
    (hY_map : ∀ k, P.map (Y k) = μ₂) {Z : ℕ} (hZ : 1 ≤ Z) (a : Fin A)
    (hL2 : Integrable (fun y ↦ (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y)
      (gibbsMarginal initState μ₁ μ₂ c f ε lam)) :
    ProbabilityTheory.variance (fun ω ↦ isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a) P =
      (Z : ℝ)⁻¹ * ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y
        ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) -
        (∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) ^ 2) := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  let g : 𝒳 → ℝ := fun y ↦ importanceWeight initState μ₁ μ₂ c f ε lam y * f y a
  have hg_meas : Measurable g := weightedFeature_measurable hreg lam a
  have hg_memLp : MemLp g 2 μ₂ := weightedFeature_memLp hreg lam a hL2
  let X : ℕ → Ω → ℝ := fun k ω ↦ g (Y k ω)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hg_meas.comp (hY_meas k)
  have hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) g P μ₂ := fun k ↦
    ⟨(hX_meas k).aemeasurable, hg_meas.aemeasurable, by
      change P.map (g ∘ Y k) = μ₂.map g; rw [← Measure.map_map hg_meas (hY_meas k), hY_map k]⟩
  have hX_memLp : ∀ k, MemLp (X k) 2 P := fun k ↦ (hX_ident k).symm.memLp_snd hg_memLp
  change ProbabilityTheory.variance (fun ω ↦ (Z : ℝ)⁻¹ * ∑ k ∈ Finset.range Z, X k ω) P = _
  rw [ProbabilityTheory.variance_const_mul (Z : ℝ)⁻¹ (fun ω ↦ ∑ k ∈ Finset.range Z, X k ω) P,
    ProbabilityTheory.variance_fun_sum' (fun k _ ↦ hX_memLp k)]
  have hsum_cov : ∑ i ∈ Finset.range Z, ∑ j ∈ Finset.range Z, cov[X i, X j; P] =
      (Z : ℝ) * ProbabilityTheory.variance g μ₂ := by
    have h_inner : ∀ i ∈ Finset.range Z,
        ∑ j ∈ Finset.range Z, cov[X i, X j; P] = ProbabilityTheory.variance g μ₂ := fun i hi ↦ by
      rw [Finset.sum_eq_single i]
      · rw [ProbabilityTheory.covariance_self (hX_meas i).aemeasurable, (hX_ident i).variance_eq]
      · exact fun j _ hji ↦
          ((hY_indep hji.symm).comp hg_meas hg_meas).covariance_eq_zero (hX_memLp i) (hX_memLp j)
      · exact fun hnot ↦ False.elim (hnot hi)
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hZ_ne : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : ((Z : ℝ)⁻¹) ^ 2 * ((Z : ℝ) * ProbabilityTheory.variance g μ₂) =
      (Z : ℝ)⁻¹ * ProbabilityTheory.variance g μ₂ := by field_simp [hZ_ne]
  rw [hsum_cov, hscale, ProbabilityTheory.variance_eq_sub hg_memLp]; simp only [Pi.pow_apply]
  have h1 : ∫ y, (g y) ^ 2 ∂μ₂ = ∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y
      ∂gibbsMarginal initState μ₁ μ₂ c f ε lam := by
    rw [integral_gibbsMarginal_eq_integral_importanceWeight hreg lam]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only [g]; ring)
  rw [h1, (integral_gibbsMarginal_eq_integral_importanceWeight hreg lam (fun y ↦ f y a)).symm]

private lemma sq_weighted_diff_eq {u w m : ℝ} (hw : 0 < w) :
    (u * Real.sqrt w - m / Real.sqrt w) ^ 2 = u ^ 2 * w - 2 * m * u + m ^ 2 * w⁻¹ := by
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  calc (u * Real.sqrt w - m / Real.sqrt w) ^ 2
      = u ^ 2 * Real.sqrt w ^ 2 - 2 * u * m * (Real.sqrt w / Real.sqrt w) +
          m ^ 2 / Real.sqrt w ^ 2 := by ring
    _ = u ^ 2 * w - 2 * m * u + m ^ 2 * w⁻¹ := by rw [hsq, div_self hne, div_eq_mul_inv]; ring

/-- Proposition 3(ii), Cauchy–Schwarz lower bound (`main.tex`, Eq.
`\eqref{e:MinG}`): for any proposal probability measure `\tilde{\mu}_2` with `\mu^\lambda = w \,
d\tilde{\mu}_2` and `w > 0` `\mu^\lambda`-almost everywhere, `(\int f^{(a)} \, d\mu^\lambda)^2 \le
\int (f^{(a)})^2 w \, d\mu^\lambda`. -/
theorem prop3_variance_lower_bound {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (lam : Fin A → ℝ) (μ₂' : Measure 𝒳) [IsProbabilityMeasure μ₂'] {w : 𝒳 → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_pos : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, 0 < w y)
    (hmarg : gibbsMarginal initState μ₁ μ₂ c f ε lam =
      μ₂'.withDensity (fun y ↦ ENNReal.ofReal (w y))) {a : Fin A}
    (hL2 : Integrable (fun y ↦ (f y a) ^ 2 * w y) (gibbsMarginal initState μ₁ μ₂ c f ε lam)) :
    (∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) ^ 2 ≤
      ∫ y, (f y a) ^ 2 * w y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam := by
  obtain ⟨μL, hμL⟩ : ∃ μL, μL = gibbsMarginal initState μ₁ μ₂ c f ε lam := ⟨_, rfl⟩
  rw [← hμL] at hw_pos hmarg hL2 ⊢
  have : IsProbabilityMeasure μL := hμL ▸ gibbsMarginal_isProbabilityMeasure hreg lam
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y a ∂μL := ⟨_, rfl⟩
  have hw_enn : Measurable (fun y ↦ ENNReal.ofReal (w y)) := ENNReal.measurable_ofReal.comp hw_meas
  have hf_int : Integrable (fun y ↦ f y a) μL :=
    Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable
      hreg.feat_bdd.choose (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact hreg.feat_bdd.choose_spec.2 y a)
  have hprod_int : Integrable (fun y ↦ (w y)⁻¹ * (ENNReal.ofReal (w y)).toReal) μ₂' :=
    Integrable.of_bound ((hw_meas.inv).mul hw_enn.ennreal_toReal).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [ENNReal.toReal_ofReal (hw_nonneg y), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hw_nonneg y)) (hw_nonneg y))]
        by_cases hy : w y = 0 <;> simp [hy])
  have hinv_int : Integrable (fun y ↦ (w y)⁻¹) μL := by
    rw [hmarg, integrable_withDensity_iff hw_enn
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; exact hprod_int
  have hinv_le_one : ∫ y, (w y)⁻¹ ∂μL ≤ 1 := by
    rw [hmarg, integral_withDensity_eq_integral_toReal_smul hw_enn
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul_int : Integrable (fun y ↦ (ENNReal.ofReal (w y)).toReal • (w y)⁻¹) μ₂' :=
      hprod_int.congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [smul_eq_mul, mul_comm])
    simpa using integral_mono hsmul_int (integrable_const (1 : ℝ)) fun y ↦ by
      rw [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul]; by_cases hy : w y = 0 <;> simp [hy]
  have hnonneg : 0 ≤ ∫ y, (f y a * Real.sqrt (w y) - m / Real.sqrt (w y)) ^ 2 ∂μL :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hae : (fun y ↦ (f y a * Real.sqrt (w y) - m / Real.sqrt (w y)) ^ 2) =ᵐ[μL]
      fun y ↦ (f y a) ^ 2 * w y - 2 * m * f y a + m ^ 2 * (w y)⁻¹ := by
    filter_upwards [hw_pos] with y hy using sq_weighted_diff_eq hy
  have hlin : ∫ y, ((f y a) ^ 2 * w y - 2 * m * f y a + m ^ 2 * (w y)⁻¹) ∂μL =
      (∫ y, (f y a) ^ 2 * w y ∂μL) - 2 * m * (∫ y, f y a ∂μL) + m ^ 2 * (∫ y, (w y)⁻¹ ∂μL) :=
    (integral_add (hL2.sub (hf_int.const_mul (2 * m))) (hinv_int.const_mul (m ^ 2))).trans (by
      dsimp only [Pi.sub_apply]
      rw [integral_sub hL2 (hf_int.const_mul (2 * m)), integral_const_mul, integral_const_mul])
  rw [integral_congr_ae hae, hlin, ← hm] at hnonneg
  have hmul : m ^ 2 * (∫ y, (w y)⁻¹ ∂μL) ≤ m ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hinv_le_one (sq_nonneg m)
  rw [← hm]; linarith

omit [MeasurableSpace 𝒳₀] in
/-- Proposition 3(ii), zero-variance optimal proposal (`main.tex`,
Eq. `\eqref{e:MinG}`): when `f^{(a)} > 0` `\mu^\lambda`-almost everywhere, `\int f^{(a)} \,
d\mu^\lambda > 0`, and `(w(y))^{-1} = f^{(a)}(y) / \int f^{(a)} \, d\mu^\lambda`
`\mu^\lambda`-almost everywhere, the variance integrand vanishes identically. -/
theorem prop3_optimal_proposal_zero_variance {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (lam : Fin A → ℝ) {w : 𝒳 → ℝ}
    (hw_pos : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, 0 < w y) {a : Fin A}
    (hf_pos : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, 0 < f y a)
    (hm_pos : 0 < ∫ s, f s a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam)
    (hw_opt : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam,
      (w y)⁻¹ = f y a / ∫ s, f s a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) :
    (∫ y, (f y a) ^ 2 * w y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) -
      (∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) ^ 2 = 0 := by
  let μL := gibbsMarginal initState μ₁ μ₂ c f ε lam
  let m : ℝ := ∫ s, f s a ∂μL
  have hae : (fun y ↦ (f y a) ^ 2 * w y) =ᵐ[μL] fun y ↦ m * f y a := by
    filter_upwards [hw_pos, hf_pos, hw_opt] with y hwy_pos _ hwy
    have hw_eq : f y a * w y = m := by
      rw [← (eq_div_iff hm_pos.ne').mp hwy, mul_assoc, mul_comm m (w y), ← mul_assoc,
        inv_mul_cancel₀ hwy_pos.ne', one_mul]
    rw [sq, mul_assoc, hw_eq, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul]; change m * m - m ^ 2 = 0; ring

/-- Proposition 3(ii), `|f|` Cauchy–Schwarz lower bound valid even for sign-changing `f`:
for any proposal probability measure `\tilde{\mu}_2` with `\mu^\lambda = w \, d\tilde{\mu}_2` and
`w > 0` `\mu^\lambda`-almost everywhere, `(\int |f^{(a)}| \, d\mu^\lambda)^2 \le \int
(f^{(a)})^2 w \, d\mu^\lambda`. -/
theorem prop3_variance_lower_bound_abs {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) (μ₂' : Measure 𝒳)
    [IsProbabilityMeasure μ₂'] {w : 𝒳 → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_pos : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, 0 < w y)
    (hmarg : gibbsMarginal initState μ₁ μ₂ c f ε lam =
      μ₂'.withDensity (fun y ↦ ENNReal.ofReal (w y))) {a : Fin A}
    (hL2 : Integrable (fun y ↦ (f y a) ^ 2 * w y) (gibbsMarginal initState μ₁ μ₂ c f ε lam)) :
    (∫ y, |f y a| ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) ^ 2 ≤
      ∫ y, (f y a) ^ 2 * w y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam := by
  obtain ⟨μL, hμL⟩ : ∃ μL, μL = gibbsMarginal initState μ₁ μ₂ c f ε lam := ⟨_, rfl⟩
  rw [← hμL] at hw_pos hmarg hL2 ⊢
  have : IsProbabilityMeasure μL := hμL ▸ gibbsMarginal_isProbabilityMeasure hreg lam
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, |f y a| ∂μL := ⟨_, rfl⟩
  have hw_enn : Measurable (fun y ↦ ENNReal.ofReal (w y)) := ENNReal.measurable_ofReal.comp hw_meas
  have hf_int : Integrable (fun y ↦ |f y a|) μL :=
    (Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable
      hreg.feat_bdd.choose (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact hreg.feat_bdd.choose_spec.2 y a)).abs
  have hprod_int : Integrable (fun y ↦ (w y)⁻¹ * (ENNReal.ofReal (w y)).toReal) μ₂' :=
    Integrable.of_bound ((hw_meas.inv).mul hw_enn.ennreal_toReal).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [ENNReal.toReal_ofReal (hw_nonneg y), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hw_nonneg y)) (hw_nonneg y))]
        by_cases hy : w y = 0 <;> simp [hy])
  have hinv_int : Integrable (fun y ↦ (w y)⁻¹) μL := by
    rw [hmarg, integrable_withDensity_iff hw_enn
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; exact hprod_int
  have hinv_le_one : ∫ y, (w y)⁻¹ ∂μL ≤ 1 := by
    rw [hmarg, integral_withDensity_eq_integral_toReal_smul hw_enn
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul_int : Integrable (fun y ↦ (ENNReal.ofReal (w y)).toReal • (w y)⁻¹) μ₂' :=
      hprod_int.congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [smul_eq_mul, mul_comm])
    simpa using integral_mono hsmul_int (integrable_const (1 : ℝ)) fun y ↦ by
      rw [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul]; by_cases hy : w y = 0 <;> simp [hy]
  have hnonneg : 0 ≤ ∫ y, (|f y a| * Real.sqrt (w y) - m / Real.sqrt (w y)) ^ 2 ∂μL :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hae : (fun y ↦ (|f y a| * Real.sqrt (w y) - m / Real.sqrt (w y)) ^ 2) =ᵐ[μL]
      fun y ↦ (f y a) ^ 2 * w y - 2 * m * |f y a| + m ^ 2 * (w y)⁻¹ := by
    filter_upwards [hw_pos] with y hy
    rw [sq_weighted_diff_eq hy, sq_abs]
  have hlin : ∫ y, ((f y a) ^ 2 * w y - 2 * m * |f y a| + m ^ 2 * (w y)⁻¹) ∂μL =
      (∫ y, (f y a) ^ 2 * w y ∂μL) - 2 * m * (∫ y, |f y a| ∂μL) + m ^ 2 * (∫ y, (w y)⁻¹ ∂μL) :=
    (integral_add (hL2.sub (hf_int.const_mul (2 * m))) (hinv_int.const_mul (m ^ 2))).trans (by
      dsimp only [Pi.sub_apply]
      rw [integral_sub hL2 (hf_int.const_mul (2 * m)), integral_const_mul, integral_const_mul])
  rw [integral_congr_ae hae, hlin, ← hm] at hnonneg
  have hmul : m ^ 2 * (∫ y, (w y)⁻¹ ∂μL) ≤ m ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hinv_le_one (sq_nonneg m)
  rw [← hm]; linarith

omit [MeasurableSpace 𝒳₀] in
/-- Proposition 3(ii), `|f|` optimal proposal achieving the Cauchy–Schwarz second-moment lower
bound (`\int (f^{(a)})^2 w \, d\mu^\lambda = (\int |f^{(a)}| \, d\mu^\lambda)^2`) for general
sign-changing `f` (`main.tex`, Eq. `\eqref{e:MinG}`). -/
theorem prop3_optimal_abs_proposal {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (lam : Fin A → ℝ) {w : 𝒳 → ℝ}
    (hw_pos : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, 0 < w y) {a : Fin A}
    (hf_ne : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam, f y a ≠ 0)
    (hm_pos : 0 < ∫ s, |f s a| ∂gibbsMarginal initState μ₁ μ₂ c f ε lam)
    (hw_opt : ∀ᵐ y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam,
      (w y)⁻¹ = |f y a| / ∫ s, |f s a| ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) :
    ∫ y, (f y a) ^ 2 * w y ∂gibbsMarginal initState μ₁ μ₂ c f ε lam =
      (∫ y, |f y a| ∂gibbsMarginal initState μ₁ μ₂ c f ε lam) ^ 2 := by
  let μL := gibbsMarginal initState μ₁ μ₂ c f ε lam
  let m : ℝ := ∫ s, |f s a| ∂μL
  have hae : (fun y ↦ (f y a) ^ 2 * w y) =ᵐ[μL] fun y ↦ m * |f y a| := by
    filter_upwards [hw_pos, hf_ne, hw_opt] with y hwy_pos _ hwy
    have hw_eq : |f y a| * w y = m := by
      rw [← (eq_div_iff hm_pos.ne').mp hwy, mul_assoc, mul_comm m (w y), ← mul_assoc,
        inv_mul_cancel₀ hwy_pos.ne', one_mul]
    rw [← sq_abs (f y a), sq, mul_assoc, hw_eq, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul]; change m * m = m ^ 2; ring

private lemma memLp_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {g : ι → Ω → ℝ} {p : ℝ≥0∞} (hg : ∀ i ∈ s, MemLp (g i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, g i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Measurability of the importance sampling estimator `\hat{G}_Z(\cdot, a)`. -/
theorem isEstimator_measurable {Ω : Type*} [MeasurableSpace Ω] {initState : 𝒳 → 𝒳₀}
    {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ)
    {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k)) (Z : ℕ) (a : Fin A) :
    Measurable (fun ω ↦ isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range Z) fun k _ ↦
    (weightedFeature_measurable hreg lam a).comp (hY_meas k))

/-- Integrability of the importance sampling estimator `\hat{G}_Z(\cdot, a)` under `P`. -/
theorem isEstimator_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ)
    {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k)) (hY_map : ∀ k, P.map (Y k) = μ₂)
    (Z : ℕ) (a : Fin A) :
    Integrable (fun ω ↦ isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a) P :=
  (integrable_sum (s := Finset.range Z) fun k _ ↦
    (integral_weightedFeature_draw hreg lam (hY_meas k) (hY_map k) a).1).const_mul _

/-- `L^2(P)` membership of the importance sampling estimator `\hat{G}_Z(\cdot, a)`. -/
theorem isEstimator_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ)
    {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k)) (hY_map : ∀ k, P.map (Y k) = μ₂)
    (Z : ℕ) (a : Fin A)
    (hL2 : Integrable (fun y ↦ (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y)
      (gibbsMarginal initState μ₁ μ₂ c f ε lam)) :
    MemLp (fun ω ↦ isEstimator initState μ₁ μ₂ c f ε lam Y Z ω a) 2 P :=
  (memLp_sum fun k _ ↦ (weightedFeature_memLp hreg lam a hL2).comp_measurePreserving
    ⟨hY_meas k, hY_map k⟩).const_mul _

end Proposition3

end Papers.arxiv_2508_20059
