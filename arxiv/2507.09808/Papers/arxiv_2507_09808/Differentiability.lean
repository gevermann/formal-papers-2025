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
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiability, Smoothness, and Optimality for the Emergency Response Objective

Formalization of the von Mises directional derivative and influence function of the out-of-hospital
cardiac arrest (OHCA) objective, `(2b + 1)`-smoothness and the smooth functional inequality,
necessary and sufficient optimality conditions, and support properties of optimal volunteer
measures for Di Yu, Shane G. Henderson, and Raghu Pasupathy,
"Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"
(`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `hasDirectionalDeriv_ohcaObjective`, `vonMisesDeriv_ohcaObjective_eq`,
  `influenceFunction_ohcaObjective_eq`, `influenceFunction_ohcaObjective_eq_radial_add_const`,
  `hasVonMisesDeriv_ohcaObjective`, `vonMisesDeriv_ohcaObjective_eq_inv_mul_integral`,
  `continuous_influenceFunction_ohcaObjective`: explicit directional derivative, influence
  function formulas, linear von Mises differentiability, and continuity on `ℝ²`.
- `ohcaObjective_isLSmooth`, `ohcaObjective_sSup_influence_sub_le`,
  `ohcaObjective_smoothFunctional_ineq`, `ohcaObjective_isSmoothFunctional`: `(2b + 1)`-Lipschitz
  smoothness of the influence function and quadratic smooth functional bounds.
- `isOptimal_iff_influenceFunction_nonneg`, `ohcaObjective_optimal_iff_influenceFunction_nonneg`,
  `influenceFunction_ohcaObjective_euclidProj_le`,
  `ohcaObjective_ballSupport_subset_influenceFunction_zero`,
  `ohcaObjective_ballSupport_subset_gradient_zero`: first-order optimality conditions and support
  characterizations of optimal volunteer measures.

## Source correspondence

- Section 4 & Section 6.1 (Theorem 7 `thm:vonMises`, Equations `eq:influence`, `vonMisesexp`,
  and radial decomposition `(679)`): `hasDirectionalDeriv_ohcaObjective`,
  `vonMisesDeriv_ohcaObjective_eq`, `influenceFunction_ohcaObjective_eq`,
  `influenceFunction_ohcaObjective_eq_radial_add_const`,
  `influenceFunction_ohcaObjective_eq_radial_Icc_add_const`, `hasVonMisesDeriv_ohcaObjective`,
  `vonMisesDeriv_ohcaObjective_eq_inv_mul_integral`, `continuous_influenceFunction_ohcaObjective`.
- Appendix B (Smoothness Lemma `smoothness` and Smooth Functional Inequality `descentlemmagen`):
  `ohcaObjective_isLSmooth`, `ohcaObjective_sSup_influence_sub_le`,
  `ohcaObjective_smoothFunctional_ineq`, `ohcaObjective_isSmoothFunctional`.
- Section 4 (Theorem 8 `thm:optCondition` and Lemma 2 `lem:supportopt`, Equations `suppinfl` and
  `suppdinfl`): `isOptimal_iff_influenceFunction_nonneg`,
  `ohcaObjective_optimal_iff_influenceFunction_nonneg`,
  `influenceFunction_ohcaObjective_euclidProj_le`,
  `ohcaObjective_influenceFunction_nonneg_of_optimal`,
  `ohcaObjective_ae_influenceFunction_eq_zero_of_optimal`,
  `ohcaObjective_ballSupport_subset_influenceFunction_zero`,
  `ohcaObjective_hasGradientAt_zero_of_optimal_at`,
  `ohcaObjective_ballSupport_subset_gradient_zero`,
  `ohcaObjective_ae_gradient_influenceFunction_eq_zero_of_optimal`.

## Formalization Notes

None for the concrete OHCA smoothness and optimality results in this module: Appendix B's
Smooth Functional Inequality (`descentlemmagen`, `(2b + 1) / (2b) * ‖μ - μ̃‖²`) holds
unconditionally for `ohcaObjective` (`ohcaObjective_smoothFunctional_ineq`), whereas for arbitrary
`L`-smooth functionals under `sup_A` total variation distance the general constant is `L / b`
(see `README.md#formalization-notes` #2).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2507_09808

/-! ### Stieltjes Null-Set Helpers for `DeathFunction` -/

namespace DeathFunction

/-- The Stieltjes death-rate measure `β.measure` assigns measure zero to `(-∞, 0]`. -/
@[simp]
theorem measure_Iic_zero (β : DeathFunction) : β.measure (Iic 0) = 0 := by
  simp [β.measure_Iic]

/-- The Stieltjes death-rate measure `β.measure` assigns measure zero to `(-∞, 0)`. -/
@[simp]
theorem measure_Iio_zero (β : DeathFunction) : β.measure (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self β.measure_Iic_zero

/-- Concave subadditivity of increments of `β` on `[0, ∞)`:
for `0 ≤ r` and `0 ≤ δ`, `β (r + δ) - β r ≤ β δ - β 0`. -/
theorem sub_le_sub_zero (β : DeathFunction) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    β (r + δ) - β r ≤ β δ - β 0 := by
  by_cases hsum : r + δ = 0
  · simp [(by linarith : r = 0), (by linarith : δ = 0)]
  · have hpos : 0 < r + δ := lt_of_le_of_ne (add_nonneg hr hδ) (Ne.symm hsum)
    have hcv := β.strictConcaveOn.concaveOn
    let a : ℝ := r / (r + δ)
    let c : ℝ := δ / (r + δ)
    have hac : a + c = 1 := by dsimp [a, c]; field_simp [hpos.ne']
    have h1 := hcv.2 (mem_Ici.mpr hpos.le) (mem_Ici.mpr le_rfl)
      (div_nonneg hr hpos.le) (div_nonneg hδ hpos.le) hac
    have h2 := hcv.2 (mem_Ici.mpr hpos.le) (mem_Ici.mpr le_rfl)
      (div_nonneg hδ hpos.le) (div_nonneg hr hpos.le) (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
    rw [div_mul_cancel₀ r hpos.ne'] at h1
    rw [div_mul_cancel₀ δ hpos.ne'] at h2
    have hadd : (a + c) * β (r + δ) + (c + a) * β 0 ≤ β r + β δ := by linarith
    rw [hac, (by linarith : c + a = 1), one_mul, one_mul] at hadd
    linarith

end DeathFunction

/-! ### Influence Function and von Mises Derivative of `ohcaObjective` -/

private lemma integrable_of_measurable_bound {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hbd : ∀ a, |f a| ≤ C) :
    Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hbd a)

private lemma abs_iteratedIntegral_le {S : Set Plane2} {η : Measure Plane2} [IsFiniteMeasure η]
    {β : DeathFunction} {F : Plane2 × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ q : Plane2 × ℝ, |F q| ≤ C) :
    |∫ y in S, (∫ t, F (y, t) ∂β.measure) ∂η| ≤ C * η.real S := by
  let ρ : Measure (Plane2 × ℝ) := (η.restrict S).prod β.measure
  rw [← integral_prod F (integrable_of_measurable_bound hF C hbd), ← Real.norm_eq_abs]
  have hae : ∀ᵐ q ∂ρ, ‖F q‖ ≤ C :=
    Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hbd q
  have h1 : ‖∫ q, F q ∂ρ‖ ≤ C * ρ.real univ := by
    simpa [mul_comm] using norm_integral_le_of_norm_le_const hae
  have hρ_le : ρ.real univ ≤ η.real S := by
    rw [Measure.real, (by ext ⟨_, _⟩; simp : (univ : Set (Plane2 × ℝ)) = univ ×ˢ univ),
      Measure.prod_prod, ENNReal.toReal_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ← Measure.real, ← Measure.real]
    exact (mul_le_mul_of_nonneg_left β.measureReal_univ_le_one measureReal_nonneg).trans_eq
      (mul_one _)
  exact h1.trans (mul_le_mul_of_nonneg_left hρ_le hC)

private lemma abs_exp_mul_sub_one_div_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (d : ℝ) :
    |(Real.exp (s * d) - 1) / s| ≤ |d| * Real.exp |d| := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (u * d)
  let f' : ℝ → ℝ := fun u ↦ Real.exp (u * d) * d
  have hf_deriv : ∀ u ∈ Icc (0 : ℝ) s, HasDerivWithinAt f (f' u) (Icc (0 : ℝ) s) u := fun u _ ↦
    (((hasDerivAt_id u).mul_const d).congr_deriv (one_mul d)).exp.hasDerivWithinAt
  have hf_bd : ∀ u ∈ Icc (0 : ℝ) s, ‖f' u‖ ≤ |d| * Real.exp |d| := fun u hu ↦ by
    rw [Real.norm_eq_abs]; dsimp [f']
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg d)
    calc u * d ≤ |u * d| := le_abs_self _
      _ = u * |d| := by rw [abs_mul, abs_of_nonneg hu.1]
      _ ≤ |d| := (mul_le_mul_of_nonneg_right (hu.2.trans hs.2.le) (abs_nonneg d)).trans_eq
          (one_mul _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf_bd
    (convex_Icc 0 s) (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le)
  rw [(by simp [f] : f 0 = 1), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs.1] at hmvt
  rwa [abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]

private lemma tendsto_exp_mul_sub_one_div (d : ℝ) :
    Tendsto (fun s : ℝ ↦ (Real.exp (s * d) - 1) / s) (𝓝[>] 0) (𝓝 d) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s * d)) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).exp
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ hs ↦ (mem_Ioi.mp hs).ne')).congr fun s ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Directional derivative of `ohcaObjective S η β` at any finite measure `μ` toward any finite
measure `ν`, proved via Lebesgue's dominated convergence theorem. -/
theorem hasDirectionalDeriv_ohcaObjective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ ν : Measure Plane2)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HasDirectionalDeriv (ohcaObjective S η β) μ ν
      (∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
        (μ.real (Metric.closedBall y t) - ν.real (Metric.closedBall y t)) ∂β.measure) ∂η) := by
  let ρ : Measure (Plane2 × ℝ) := (η.restrict S).prod β.measure
  let Δ : Plane2 × ℝ → ℝ := fun q ↦
    μ.real (Metric.closedBall q.1 q.2) - ν.real (Metric.closedBall q.1 q.2)
  let F : ℝ → Plane2 × ℝ → ℝ := fun s q ↦
    Real.exp (- μ.real (Metric.closedBall q.1 q.2)) * ((Real.exp (s * Δ q) - 1) / s)
  let F₀ : Plane2 × ℝ → ℝ := fun q ↦ Real.exp (- μ.real (Metric.closedBall q.1 q.2)) * Δ q
  let M : ℝ := μ.real univ + ν.real univ
  have hM_nn : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  have hΔ_meas : Measurable Δ :=
    (measurable_measure_closedBall μ).ennreal_toReal.sub
      (measurable_measure_closedBall ν).ennreal_toReal
  have hexp_meas := measurable_exp_neg_measureReal_closedBall μ
  have hΔ_bd : ∀ q : Plane2 × ℝ, |Δ q| ≤ M := fun q ↦
    (abs_sub _ _).trans (by
      dsimp [M]; rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      exact add_le_add (measureReal_mono (subset_univ _)) (measureReal_mono (subset_univ _)))
  have hexp_le_one : ∀ q : Plane2 × ℝ, Real.exp (- μ.real (Metric.closedBall q.1 q.2)) ≤ 1 :=
    fun _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
  have hF₀_int : Integrable F₀ ρ :=
    integrable_of_measurable_bound (hexp_meas.mul hΔ_meas) M fun q ↦ by
      dsimp [F₀]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hexp_le_one q) (hΔ_bd q) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hF_meas : ∀ s : ℝ, Measurable (F s) := fun s ↦
    hexp_meas.mul ((((Real.continuous_exp.measurable.comp
      (measurable_const.mul hΔ_meas)).sub measurable_const)).div_const s)
  have hF_bd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : Plane2 × ℝ, |F s q| ≤ M * Real.exp M := fun s hs q ↦ by
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hexp_le_one q)
      ((abs_exp_mul_sub_one_div_le hs (Δ q)).trans
        (mul_le_mul (hΔ_bd q) (Real.exp_le_exp.mpr (hΔ_bd q)) (Real.exp_pos _).le hM_nn))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdct : Tendsto (fun s : ℝ ↦ ∫ q, F s q ∂ρ) (𝓝[>] 0) (𝓝 (∫ q, F₀ q ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * Real.exp M)
      (Filter.Eventually.of_forall fun s ↦ (hF_meas s).aestronglyMeasurable) ?_
      (integrable_const _) (Filter.Eventually.of_forall fun q ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hF_bd s hs q
    · dsimp [F, F₀]
      simpa using (tendsto_exp_mul_sub_one_div (Δ q)).const_mul
        (Real.exp (- μ.real (Metric.closedBall q.1 q.2)))
  rw [← integral_prod F₀ hF₀_int]
  refine hdct.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hcomb_fin : IsFiniteMeasure (convexCombMeasure s μ ν) := ⟨by
    rw [convexCombMeasure_apply]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩⟩
  rw [integral_prod (F s) (integrable_of_measurable_bound (hF_meas s) (M * Real.exp M)
      (hF_bd s hs)),
    ohcaObjective_def, ohcaObjective_def,
    ← integral_sub (integrableOn_inner_ohcaObjective S η β (convexCombMeasure s μ ν))
      (integrableOn_inner_ohcaObjective S η β μ),
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [← integral_sub (integrable_exp_neg_measureReal_closedBall β (convexCombMeasure s μ ν) y)
      (integrable_exp_neg_measureReal_closedBall β μ y),
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only [F, Δ]
  rw [convexCombMeasure_real_apply ⟨hs.1.le, hs.2.le⟩,
    (by ring : -((1 - s) * μ.real (Metric.closedBall y t) +
      s * ν.real (Metric.closedBall y t)) = - μ.real (Metric.closedBall y t) +
        s * (μ.real (Metric.closedBall y t) - ν.real (Metric.closedBall y t))),
    Real.exp_add]
  ring

/-- Explicit integral formula for `vonMisesDeriv (ohcaObjective S η β) μ ν`. -/
theorem vonMisesDeriv_ohcaObjective_eq (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ ν : Measure Plane2)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    vonMisesDeriv (ohcaObjective S η β) μ ν =
      ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
        (μ.real (Metric.closedBall y t) - ν.real (Metric.closedBall y t)) ∂β.measure) ∂η :=
  (hasDirectionalDeriv_ohcaObjective S η β μ ν).vonMisesDeriv_eq

/-- Explicit integral formula for `influenceFunction (ohcaObjective S η β) b μ x` at any point
`x ∈ ℝ²` when `0 ≤ b`. -/
theorem influenceFunction_ohcaObjective_eq (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaObjective S η β) b μ x =
      ∫ y in S, (∫ t,
        (μ.real (Metric.closedBall y t) - b * (Set.Ici ‖y - x‖).indicator 1 t) *
          Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η := by
  classical
  have : IsFiniteMeasure (scaledDirac b x) :=
    (scaledDirac_mem_fixedMassMeasures (X := univ) hb (mem_univ x)).1
  rw [influenceFunction_def, vonMisesDeriv_ohcaObjective_eq S η β μ (scaledDirac b x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  rw [scaledDirac_real_apply b hb x (Metric.closedBall y t)]
  have hmem_iff : x ∈ Metric.closedBall y t ↔ t ∈ Set.Ici ‖y - x‖ := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, Set.mem_Ici]
  by_cases ht : t ∈ Set.Ici ‖y - x‖
  · simp only [hmem_iff.mpr ht, ↓reduceIte, Set.indicator_of_mem ht, Pi.one_apply, mul_one,
      mul_comm]
  · simp only [mt hmem_iff.mp ht, ↓reduceIte, Set.indicator_of_notMem ht, mul_zero, mul_comm]

private lemma integrable_radial_prod (S : Set Plane2) (η : Measure Plane2) [IsFiniteMeasure η]
    (β : DeathFunction) (b : ℝ) (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    Integrable (fun q : Plane2 × ℝ ↦
      (Set.Iio ‖x - q.1‖).indicator
        (fun s ↦ b * Real.exp (- μ.real (Metric.closedBall q.1 s))) q.2)
      ((η.restrict S).prod β.measure) := by
  let K : Set (Plane2 × ℝ) := {q | q.2 < ‖x - q.1‖}
  have hm : Measurable (fun q : Plane2 × ℝ ↦
      K.indicator (fun p ↦ b * Real.exp (- μ.real (Metric.closedBall p.1 p.2))) q) :=
    (measurable_const.mul (measurable_exp_neg_measureReal_closedBall μ)).indicator
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst).norm).measurableSet
  rw [(by ext ⟨y, t⟩; by_cases ht : t < ‖x - y‖ <;> simp [K, ht] :
    (fun q : Plane2 × ℝ ↦ (Set.Iio ‖x - q.1‖).indicator
      (fun s ↦ b * Real.exp (- μ.real (Metric.closedBall q.1 s))) q.2) =
    fun q : Plane2 × ℝ ↦
      K.indicator (fun p ↦ b * Real.exp (- μ.real (Metric.closedBall p.1 p.2))) q)]
  refine integrable_of_measurable_bound hm |b| fun q ↦ ?_
  by_cases hq : q ∈ K
  · simp only [Set.indicator_of_mem hq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
      (abs_nonneg b)).trans_eq (mul_one _)
  · simp [Set.indicator_of_notMem hq]

private lemma integrableOn_radial_outer (S : Set Plane2) (η : Measure Plane2) [IsFiniteMeasure η]
    (β : DeathFunction) (b : ℝ) (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    IntegrableOn (fun y : Plane2 ↦
      ∫ t in Set.Iio ‖x - y‖, b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) S η :=
  (integrable_radial_prod S η β b μ x).integral_prod_left.congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; exact integral_indicator measurableSet_Iio)

private lemma integrable_shifted_prod (S : Set Plane2) (η : Measure Plane2) [IsFiniteMeasure η]
    (β : DeathFunction) (b : ℝ) (μ : Measure Plane2) [IsFiniteMeasure μ] :
    Integrable (fun q : Plane2 × ℝ ↦
      (μ.real (Metric.closedBall q.1 q.2) - b) *
        Real.exp (- μ.real (Metric.closedBall q.1 q.2)))
      ((η.restrict S).prod β.measure) := by
  refine integrable_of_measurable_bound
    (((measurable_measure_closedBall μ).ennreal_toReal.sub measurable_const).mul
      (measurable_exp_neg_measureReal_closedBall μ)) (μ.real univ + |b|) fun q ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub : |μ.real (Metric.closedBall q.1 q.2) - b| ≤ μ.real univ + |b| :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg]
      exact add_le_add (measureReal_mono (subset_univ _)) le_rfl)
  exact (mul_le_mul hsub (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
    (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)

/-- Decomposition of `influenceFunction (ohcaObjective S η β) b μ x` into a radial integral over
`(-∞, ‖x - y‖)` plus an `x`-independent constant. -/
theorem influenceFunction_ohcaObjective_eq_radial_add_const (S : Set Plane2)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaObjective S η β) b μ x =
      (∫ y in S, (∫ t in Set.Iio ‖x - y‖,
        b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η) +
      ∫ y in S, (∫ t,
        (μ.real (Metric.closedBall y t) - b) *
          Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η := by
  rw [influenceFunction_ohcaObjective_eq S η β hb μ x]
  have hleft : (∫ y in S, (∫ t,
      (Set.Iio ‖x - y‖).indicator (fun s ↦ b * Real.exp (- μ.real (Metric.closedBall y s))) t +
        (μ.real (Metric.closedBall y t) - b) * Real.exp (- μ.real (Metric.closedBall y t))
      ∂β.measure) ∂η) =
      ∫ y in S, (∫ t,
        (μ.real (Metric.closedBall y t) - b * (Set.Ici ‖y - x‖).indicator 1 t) *
          Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [norm_sub_rev y x]
    by_cases ht : t < ‖x - y‖
    · have hnot : t ∉ Set.Ici ‖x - y‖ := not_le.mpr ht
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_mem (Set.mem_Iio.mpr ht)]; ring
    · have hmem : t ∈ Set.Ici ‖x - y‖ := not_lt.mp ht
      have hnot : t ∉ Set.Iio ‖x - y‖ := ht
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, Pi.one_apply]; ring
  rw [← hleft, integral_integral_add (integrable_radial_prod S η β b μ x)
    (integrable_shifted_prod S η β b μ)]
  congr 1
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; exact integral_indicator measurableSet_Iio)

private lemma Iio_ae_eq_Icc_measure (β : DeathFunction) (r : ℝ) :
    (Set.Iio r : Set ℝ) =ᵐ[β.measure] Set.Icc 0 r :=
  ae_eq_set.mpr
    ⟨measure_mono_null (fun _ ⟨ht1, ht2⟩ ↦ (not_and_or.mp ht2).elim not_le.mp
        (fun hgt ↦ absurd (Set.mem_Iio.mp ht1).le hgt)) β.measure_Iio_zero,
      measure_mono_null (fun _ ⟨ht1, ht2⟩ ↦
        Set.mem_singleton_iff.mpr (le_antisymm ht1.2 (not_lt.mp ht2))) (β.measure_singleton r)⟩

/-- Decomposition of `influenceFunction (ohcaObjective S η β) b μ x` into a radial integral over
`[0, ‖x - y‖]` plus an `x`-independent constant, using atomlessness and nonnegativity of
`β.measure`. -/
theorem influenceFunction_ohcaObjective_eq_radial_Icc_add_const (S : Set Plane2)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaObjective S η β) b μ x =
      (∫ y in S, (∫ t in Set.Icc 0 ‖x - y‖,
        b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η) +
      ∫ y in S, (∫ t,
        (μ.real (Metric.closedBall y t) - b) *
          Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η := by
  rw [influenceFunction_ohcaObjective_eq_radial_add_const S η β hb μ x]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    setIntegral_congr_set (Iio_ae_eq_Icc_measure β ‖x - y‖))

/-- Linear von Mises differentiability `HasVonMisesDeriv X b (ohcaObjective S η β)` on any subset
`X ⊆ ℝ²` and mass `b : ℝ`, established via Fubini's theorem with kernel
`φ_μ(x) = - ∫_{y ∈ S} ∫_{t ≥ ‖y - x‖} exp(- μ(closedBall y t)) dβ(t) dη(y)`. -/
theorem hasVonMisesDeriv_ohcaObjective (X S : Set Plane2) (b : ℝ) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) :
    HasVonMisesDeriv X b (ohcaObjective S η β) := by
  intro μ hμ
  have : IsFiniteMeasure μ := hμ.1
  let ρ : Measure (Plane2 × ℝ) := (η.restrict S).prod β.measure
  let E : Set ((Plane2 × ℝ) × Plane2) := {p | ‖p.1.1 - p.2‖ ≤ p.1.2}
  have hE_cl : IsClosed E :=
    isClosed_le ((continuous_fst.comp continuous_fst).sub continuous_snd).norm
      (continuous_snd.comp continuous_fst)
  let H : (Plane2 × ℝ) × Plane2 → ℝ := fun p ↦
    E.indicator (fun _ ↦ (1 : ℝ)) p * Real.exp (- μ.real (Metric.closedBall p.1.1 p.1.2))
  have hH_meas : Measurable H :=
    (measurable_const.indicator hE_cl.measurableSet).mul
      ((measurable_exp_neg_measureReal_closedBall μ).comp measurable_fst)
  have hH_bd : ∀ p, |H p| ≤ 1 := fun p ↦ by
    dsimp [H]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hind : |E.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := by by_cases hp : p ∈ E <;> simp [hp]
    exact (mul_le_mul hind (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  let φ : Plane2 → ℝ := fun x ↦ - ∫ q, H (q, x) ∂ρ
  have hφ_meas : Measurable φ :=
    (hH_meas.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable.neg
  have hφ_fubini : ∀ σ : Measure Plane2, [IsFiniteMeasure σ] →
      Integrable φ σ ∧
        Integrable (fun q : Plane2 × ℝ ↦
          Real.exp (- μ.real (Metric.closedBall q.1 q.2)) * σ.real (Metric.closedBall q.1 q.2)) ρ ∧
        ∫ x, φ x ∂σ = - ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
          σ.real (Metric.closedBall y t) ∂β.measure) ∂η := by
    intro σ _
    have hφ_int : Integrable φ σ := integrable_of_measurable_bound hφ_meas (ρ.real univ) fun x ↦ by
      dsimp [φ]; rw [abs_neg, ← Real.norm_eq_abs]
      have hbd : ∀ᵐ q ∂ρ, ‖H (q, x)‖ ≤ 1 :=
        Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hH_bd (q, x)
      simpa using norm_integral_le_of_norm_le_const hbd
    have hprod_G : Integrable (fun q : Plane2 × ℝ ↦
        Real.exp (- μ.real (Metric.closedBall q.1 q.2)) *
          σ.real (Metric.closedBall q.1 q.2)) ρ :=
      integrable_of_measurable_bound
        ((measurable_exp_neg_measureReal_closedBall μ).mul
          (measurable_measure_closedBall σ).ennreal_toReal) (σ.real univ) fun q ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
          (measureReal_mono (subset_univ _)) measureReal_nonneg zero_le_one).trans_eq (one_mul _)
    refine ⟨hφ_int, hprod_G, ?_⟩
    have hH_int_prod : Integrable H (ρ.prod σ) := integrable_of_measurable_bound hH_meas 1 hH_bd
    have hinner_σ : ∀ q : Plane2 × ℝ, ∫ x, H (q, x) ∂σ =
        Real.exp (- μ.real (Metric.closedBall q.1 q.2)) * σ.real (Metric.closedBall q.1 q.2) := by
      intro ⟨y, t⟩
      have heq : (fun x : Plane2 ↦ H ((y, t), x)) = (Metric.closedBall y t).indicator
          (fun _ ↦ Real.exp (- μ.real (Metric.closedBall y t))) := by
        ext x
        have hmem : ((y, t), x) ∈ E ↔ x ∈ Metric.closedBall y t := by
          simp only [E, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        by_cases hx : x ∈ Metric.closedBall y t
        · simp [H, hmem.mpr hx, hx]
        · simp [H, mt hmem.mp hx, hx]
      rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        mul_comm]
    dsimp [φ]
    rw [integral_neg, ← integral_prod_symm H hH_int_prod, integral_prod H hH_int_prod]
    simp_rw [hinner_σ]
    rw [integral_prod _ hprod_G]
  refine ⟨φ, hφ_meas, fun ν hν ↦ (by have : IsFiniteMeasure ν := hν.1; exact (hφ_fubini ν).1),
    fun ν hν ↦ ?_⟩
  have : IsFiniteMeasure ν := hν.1
  obtain ⟨_, hG_ν, hν_eq⟩ := hφ_fubini ν
  obtain ⟨_, hG_μ, hμ_eq⟩ := hφ_fubini μ
  have hdiff_eq : ∫ x, φ x ∂ν - ∫ x, φ x ∂μ =
      ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
        (μ.real (Metric.closedBall y t) - ν.real (Metric.closedBall y t)) ∂β.measure) ∂η := by
    rw [(by rw [hν_eq, hμ_eq]; ring : ∫ x, φ x ∂ν - ∫ x, φ x ∂μ =
      (∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
        μ.real (Metric.closedBall y t) ∂β.measure) ∂η) -
      (∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) *
        ν.real (Metric.closedBall y t) ∂β.measure) ∂η)),
      ← integral_integral_sub hG_μ hG_ν]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hdiff_eq]
  exact hasDirectionalDeriv_ohcaObjective S η β μ ν

/-- Representation `vonMisesDeriv (ohcaObjective S η β) μ ν = b⁻¹ * ∫ h_μ dν` on
`fixedMassMeasures (closedConvexHull S) b` when `0 < b`. -/
theorem vonMisesDeriv_ohcaObjective_eq_inv_mul_integral (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures (closedConvexHull S) b)
    (hν : ν ∈ fixedMassMeasures (closedConvexHull S) b) :
    vonMisesDeriv (ohcaObjective S η β) μ ν =
      b⁻¹ * ∫ x, influenceFunction (ohcaObjective S η β) b μ x ∂ν :=
  vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β) hμ hν

/-- Uniform modulus of continuity of `influenceFunction (ohcaObjective S η β) b μ` on `ℝ²`:
`|h_μ(x₁) - h_μ(x₂)| ≤ η.real S * (b * (β ‖x₁ - x₂‖ - β 0))`. -/
theorem abs_influenceFunction_ohcaObjective_sub_le (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x₁ x₂ : Plane2) :
    |influenceFunction (ohcaObjective S η β) b μ x₁ -
        influenceFunction (ohcaObjective S η β) b μ x₂| ≤
      η.real S * (b * (β ‖x₁ - x₂‖ - β 0)) := by
  have h_radial_diff : ∀ y : Plane2,
      |(∫ t in Set.Icc 0 ‖x₁ - y‖,
          b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) -
        (∫ t in Set.Icc 0 ‖x₂ - y‖,
          b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure)| ≤
      b * (β ‖x₁ - x₂‖ - β 0) := fun y ↦ by
    have hint := (integrable_exp_neg_measureReal_closedBall β μ y).const_mul b
    have h_ordered : ∀ {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂),
        |(∫ t in Set.Icc 0 r₂,
            b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) -
          (∫ t in Set.Icc 0 r₁,
            b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure)| ≤
        b * (β (r₂ - r₁) - β 0) := fun {r₁ r₂} hr₁ h12 ↦ by
      have hunion : Set.Icc 0 r₂ = Set.Icc 0 r₁ ∪ Set.Ioc r₁ r₂ := by
        ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ⟨ht0, htr2⟩ ↦ (le_or_gt t r₁).imp (⟨ht0, ·⟩) (⟨·, htr2⟩),
          fun h ↦ h.elim (fun ⟨ht0, hle⟩ ↦ ⟨ht0, hle.trans h12⟩)
            (fun ⟨hgt, htr2⟩ ↦ ⟨hr₁.trans hgt.le, htr2⟩)⟩
      have hdisj : Disjoint (Set.Icc 0 r₁) (Set.Ioc r₁ r₂) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.not_ge hx1.2
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
        add_sub_cancel_left,
        abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg hb (Real.exp_pos _).le)]
      have hle_const := integral_mono (μ := β.measure.restrict (Set.Ioc r₁ r₂))
        hint.integrableOn (integrable_const b) fun _ ↦ (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)) hb).trans_eq (mul_one b)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle_const
      have hmeas_le : β.measure.real (Set.Ioc r₁ r₂) ≤ β (r₂ - r₁) - β 0 := by
        refine (measureReal_mono Ioc_subset_Icc_self).trans ?_
        rw [Measure.real, β.measure_Icc hr₁,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone h12))]
        conv_lhs => rw [(by ring : r₂ = r₁ + (r₂ - r₁))]
        exact β.sub_le_sub_zero hr₁ (sub_nonneg.mpr h12)
      exact hle_const.trans (mul_le_mul_of_nonneg_left hmeas_le hb)
    have hnorm_diff : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
      simpa [(by abel : (x₁ - y) - (x₂ - y) = x₁ - x₂)] using
        abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
    rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with hle | hge
    · rw [abs_sub_comm]
      exact (h_ordered (norm_nonneg _) hle).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (β.monotone
          ((le_abs_self _).trans (abs_sub_comm ‖x₁ - y‖ ‖x₂ - y‖ ▸ hnorm_diff))) _)
        hb)
    · exact (h_ordered (norm_nonneg _) hge).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (β.monotone ((le_abs_self _).trans hnorm_diff)) _) hb)
  rw [influenceFunction_ohcaObjective_eq_radial_Icc_add_const S η β hb μ x₁,
    influenceFunction_ohcaObjective_eq_radial_Icc_add_const S η β hb μ x₂,
    add_sub_add_right_eq_sub,
    ← integral_sub ((integrableOn_radial_outer S η β b μ x₁).congr
        (Filter.Eventually.of_forall fun y ↦
          setIntegral_congr_set (Iio_ae_eq_Icc_measure β ‖x₁ - y‖)))
      ((integrableOn_radial_outer S η β b μ x₂).congr
        (Filter.Eventually.of_forall fun y ↦
          setIntegral_congr_set (Iio_ae_eq_Icc_measure β ‖x₂ - y‖))),
    ← Real.norm_eq_abs]
  have hbd : ∀ᵐ y ∂(η.restrict S),
      ‖(∫ t in Set.Icc 0 ‖x₁ - y‖,
          b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) -
        (∫ t in Set.Icc 0 ‖x₂ - y‖,
          b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure)‖ ≤
      b * (β ‖x₁ - x₂‖ - β 0) :=
    Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact h_radial_diff y
  refine (norm_integral_le_of_norm_le_const hbd).trans_eq ?_
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← Measure.real,
    mul_comm]

/-- Continuity of `influenceFunction (ohcaObjective S η β) b μ` on `ℝ²`. -/
theorem continuous_influenceFunction_ohcaObjective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure Plane2) [IsFiniteMeasure μ] :
    Continuous (influenceFunction (ohcaObjective S η β) b μ) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hc : Continuous (fun r : ℝ ↦ η.real S * (b * (β r - β 0))) :=
    continuous_const.mul (continuous_const.mul (β.continuous.sub continuous_const))
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using hc.tendsto 0) ε hε
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  have h2 := hball (by simpa [Real.dist_eq, dist_eq_norm] using hx : dist ‖x - x₀‖ (0 : ℝ) < δ)
  rw [Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq]
  exact (abs_influenceFunction_ohcaObjective_sub_le S η β hb μ x x₀).trans_lt
    ((le_abs_self _).trans_lt h2)

/-! ### `(2b + 1)`-Smoothness and Smooth Functional Inequality -/

private lemma abs_exp_neg_sub_exp_neg_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |Real.exp (-u₁) - Real.exp (-u₂)| ≤ |u₁ - u₂| := by
  have h_ord : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → |Real.exp (-c) - Real.exp (-a)| ≤ c - a := by
    intro a c ha hac
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hac))),
      (by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf :
        Real.exp (-a) - Real.exp (-c) = Real.exp (-a) * (1 - Real.exp (-(c - a))))]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
      (by linarith [Real.add_one_le_exp (-(c - a))])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hac))))
      zero_le_one).trans_eq (one_mul _)
  rcases le_total u₁ u₂ with hle | hge
  · rw [abs_sub_comm (Real.exp (-u₁)), abs_sub_comm u₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h_ord hu₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact h_ord hu₂ hge

/-- Pointwise Lipschitz bound in total variation for `influenceFunction (ohcaObjective S η β) b`
at any point `x ∈ ℝ²` when `η.real S ≤ 1`. -/
theorem abs_influenceFunction_ohcaObjective_sub_le_tvDist (S : Set Plane2) {b : ℝ} (hb : 0 ≤ b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {μ₁ μ₂ : Measure Plane2} (h₁ : μ₁ ∈ fixedMassMeasures (closedConvexHull S) b)
    (h₂ : μ₂ ∈ fixedMassMeasures (closedConvexHull S) b) (x : Plane2) :
    |influenceFunction (ohcaObjective S η β) b μ₁ x -
        influenceFunction (ohcaObjective S η β) b μ₂ x| ≤
      (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ := by
  have : IsFiniteMeasure μ₁ := h₁.1
  have : IsFiniteMeasure μ₂ := h₂.1
  let ρ : Measure (Plane2 × ℝ) := (η.restrict S).prod β.measure
  let Kx : Set (Plane2 × ℝ) := {q | ‖q.1 - x‖ ≤ q.2}
  have hKx_cl : IsClosed Kx :=
    isClosed_le (continuous_fst.sub continuous_const).norm continuous_snd
  have hInd_meas : Measurable (fun q : Plane2 × ℝ ↦
      (Set.Ici ‖q.1 - x‖).indicator (1 : ℝ → ℝ) q.2) := by
    have heq : (fun q : Plane2 × ℝ ↦ (Set.Ici ‖q.1 - x‖).indicator (1 : ℝ → ℝ) q.2) =
        Kx.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨y, t⟩
      by_cases h : ‖y - x‖ ≤ t <;> simp [Kx, h]
    rw [heq]
    exact measurable_const.indicator hKx_cl.measurableSet
  let F : Measure Plane2 → Plane2 × ℝ → ℝ := fun μ q ↦
    (μ.real (Metric.closedBall q.1 q.2) - b * (Set.Ici ‖q.1 - x‖).indicator 1 q.2) *
      Real.exp (- μ.real (Metric.closedBall q.1 q.2))
  have hF_meas : ∀ (μ : Measure Plane2) [IsFiniteMeasure μ], Measurable (F μ) := fun μ _ ↦
    (((measurable_measure_closedBall μ).ennreal_toReal.sub
      (measurable_const.mul hInd_meas))).mul (measurable_exp_neg_measureReal_closedBall μ)
  have hF_int : ∀ (μ : Measure Plane2), μ ∈ fixedMassMeasures (closedConvexHull S) b →
      Integrable (F μ) ρ := by
    intro μ hμ
    have : IsFiniteMeasure μ := hμ.1
    refine integrable_of_measurable_bound (hF_meas μ) (2 * b) fun q ↦ ?_
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hu_le : μ.real (Metric.closedBall q.1 q.2) ≤ b :=
      hμ.2.2 ▸ measureReal_mono (μ := μ) (subset_univ _)
    have hu_nn : 0 ≤ μ.real (Metric.closedBall q.1 q.2) := measureReal_nonneg
    have hind_bd : 0 ≤ b * (Set.Ici ‖q.1 - x‖).indicator 1 q.2 ∧
        b * (Set.Ici ‖q.1 - x‖).indicator 1 q.2 ≤ b := by
      by_cases hq : q.2 ∈ Set.Ici ‖q.1 - x‖ <;> simp [hq, hb]
    have h2b : |μ.real (Metric.closedBall q.1 q.2) -
        b * (Set.Ici ‖q.1 - x‖).indicator 1 q.2| ≤ 2 * b := by
      rw [abs_le]; constructor <;> linarith
    have hexp1 : Real.exp (- μ.real (Metric.closedBall q.1 q.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn)
    exact (mul_le_mul h2b hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
  rw [influenceFunction_ohcaObjective_eq S η β hb μ₁ x,
    influenceFunction_ohcaObjective_eq S η β hb μ₂ x,
    ← integral_integral_sub (hF_int μ₁ h₁) (hF_int μ₂ h₂)]
  have hC_nn : 0 ≤ (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ :=
    mul_nonneg (by positivity) (tvDist_nonneg _ μ₁ μ₂)
  have hpt_bd : ∀ q : Plane2 × ℝ,
      |F μ₁ q - F μ₂ q| ≤ (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ := by
    intro ⟨y, t⟩
    dsimp [F]
    let u₁ := μ₁.real (Metric.closedBall y t)
    let u₂ := μ₂.real (Metric.closedBall y t)
    let ind := (Set.Ici ‖y - x‖).indicator (1 : ℝ → ℝ) t
    have halg : (u₁ - b * ind) * Real.exp (-u₁) - (u₂ - b * ind) * Real.exp (-u₂) =
        (u₁ - b * ind) * (Real.exp (-u₁) - Real.exp (-u₂)) +
          (u₁ - u₂) * Real.exp (-u₂) := by ring
    have hu₁_nn : 0 ≤ u₁ := measureReal_nonneg
    have hu₂_nn : 0 ≤ u₂ := measureReal_nonneg
    have hu₁_le : u₁ ≤ b := h₁.2.2 ▸ measureReal_mono (μ := μ₁) (subset_univ _)
    have hind_bd : 0 ≤ b * ind ∧ b * ind ≤ b := by
      dsimp [ind]; by_cases ht : t ∈ Set.Ici ‖y - x‖ <;> simp [ht, hb]
    have hcoef_le : |u₁ - b * ind| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith
    have htv : |u₁ - u₂| ≤ tvDist (closedConvexHull S) μ₁ μ₂ :=
      abs_measureReal_sub_le_tvDist_of_compl_zero h₁.2.1 h₂.2.1 measurableSet_closedBall
    have hexp_diff : |Real.exp (-u₁) - Real.exp (-u₂)| ≤ tvDist (closedConvexHull S) μ₁ μ₂ :=
      (abs_exp_neg_sub_exp_neg_le hu₁_nn hu₂_nn).trans htv
    have hexp2 : Real.exp (-u₂) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu₂_nn)
    rw [halg]
    calc |(u₁ - b * ind) * (Real.exp (-u₁) - Real.exp (-u₂)) + (u₁ - u₂) * Real.exp (-u₂)|
        ≤ |(u₁ - b * ind) * (Real.exp (-u₁) - Real.exp (-u₂))| +
          |(u₁ - u₂) * Real.exp (-u₂)| := abs_add_le _ _
      _ = |u₁ - b * ind| * |Real.exp (-u₁) - Real.exp (-u₂)| +
          |u₁ - u₂| * Real.exp (-u₂) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (2 * b) * tvDist (closedConvexHull S) μ₁ μ₂ +
          tvDist (closedConvexHull S) μ₁ μ₂ * 1 :=
          add_le_add (mul_le_mul hcoef_le hexp_diff (abs_nonneg _) (by positivity))
            (mul_le_mul htv hexp2 (Real.exp_pos _).le (tvDist_nonneg _ μ₁ μ₂))
      _ = (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ := by ring
  have h_it := abs_iteratedIntegral_le (S := S) (η := η) (β := β)
    ((hF_meas μ₁).sub (hF_meas μ₂)) hC_nn hpt_bd
  calc |∫ y in S, (∫ t, F μ₁ (y, t) - F μ₂ (y, t) ∂β.measure) ∂η|
      ≤ ((2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂) * η.real S := h_it
    _ ≤ ((2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂) * 1 :=
        mul_le_mul_of_nonneg_left hηS hC_nn
    _ = (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ := mul_one _

/-- `(2b + 1)`-smoothness of `ohcaObjective S η β` on `fixedMassMeasures (closedConvexHull S) b`
whenever `0 ≤ b` and `η.real S ≤ 1`. -/
theorem ohcaObjective_isLSmooth (S : Set Plane2) {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2)
    [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction) :
    IsLSmooth (closedConvexHull S) b (2 * b + 1) (ohcaObjective S η β) :=
  ⟨by positivity, hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β,
    fun _ h₁ _ h₂ x _ ↦ abs_influenceFunction_ohcaObjective_sub_le_tvDist S hb η hηS β h₁ h₂ x⟩

/-- `(2b + 1)`-smoothness of `ohcaObjective S η β` when `η` is a probability measure. -/
theorem ohcaObjective_isLSmooth_of_isProbabilityMeasure (S : Set Plane2) {b : ℝ} (hb : 0 ≤ b)
    (η : Measure Plane2) [IsProbabilityMeasure η] (β : DeathFunction) :
    IsLSmooth (closedConvexHull S) b (2 * b + 1) (ohcaObjective S η β) :=
  ohcaObjective_isLSmooth S hb η
    ((measureReal_mono (μ := η) (subset_univ S)).trans_eq probReal_univ) β

/-- Supremum form of `(2b + 1)`-smoothness of `ohcaObjective S η β` over `closedConvexHull S`
when `S` is nonempty and `η.real S ≤ 1`. -/
theorem ohcaObjective_sSup_influence_sub_le {S : Set Plane2} (hS : S.Nonempty) {b : ℝ}
    (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1)
    (β : DeathFunction) {μ₁ μ₂ : Measure Plane2}
    (h₁ : μ₁ ∈ fixedMassMeasures (closedConvexHull S) b)
    (h₂ : μ₂ ∈ fixedMassMeasures (closedConvexHull S) b) :
    sSup ((fun x ↦ |influenceFunction (ohcaObjective S η β) b μ₁ x -
        influenceFunction (ohcaObjective S η β) b μ₂ x|) '' closedConvexHull S) ≤
      (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ := by
  refine csSup_le ((closedConvexHull_nonempty hS).image _) ?_
  rintro _ ⟨x, _, rfl⟩
  exact abs_influenceFunction_ohcaObjective_sub_le_tvDist S hb η hηS β h₁ h₂ x

/-- Supremum form of `(2b + 1)`-smoothness of `ohcaObjective S η β` over `closedConvexHull S`
when `S` is nonempty and `η` is a probability measure. -/
theorem ohcaObjective_sSup_influence_sub_le_of_isProbabilityMeasure {S : Set Plane2}
    (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsProbabilityMeasure η]
    (β : DeathFunction) {μ₁ μ₂ : Measure Plane2}
    (h₁ : μ₁ ∈ fixedMassMeasures (closedConvexHull S) b)
    (h₂ : μ₂ ∈ fixedMassMeasures (closedConvexHull S) b) :
    sSup ((fun x ↦ |influenceFunction (ohcaObjective S η β) b μ₁ x -
        influenceFunction (ohcaObjective S η β) b μ₂ x|) '' closedConvexHull S) ≤
      (2 * b + 1) * tvDist (closedConvexHull S) μ₁ μ₂ :=
  ohcaObjective_sSup_influence_sub_le hS hb η
    ((measureReal_mono (μ := η) (subset_univ S)).trans_eq probReal_univ) β h₁ h₂

private lemma exp_neg_bregman_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ Real.exp (-v) - Real.exp (-u) + Real.exp (-u) * (v - u) ∧
      Real.exp (-v) - Real.exp (-u) + Real.exp (-u) * (v - u) ≤ (1 / 2 : ℝ) * (v - u) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have he : Real.exp (-u) * Real.exp (u - v) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [(by linear_combination -he : Real.exp (-v) - Real.exp (-u) + Real.exp (-u) * (v - u) =
      Real.exp (-u) * (Real.exp (u - v) - 1 - (u - v)))]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (u - v)])
  · let g : ℝ → ℝ := fun x ↦
      (1 / 2 : ℝ) * (x - u) ^ 2 - (Real.exp (-x) - Real.exp (-u) + Real.exp (-u) * (x - u))
    let g' : ℝ → ℝ := fun x ↦ (x - u) + Real.exp (-x) - Real.exp (-u)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - u) ^ 2) (x - u) x :=
        (((hasDerivAt_pow 2 (x - u)).comp x ((hasDerivAt_id x).sub_const u)).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-u) * (s - u)) (Real.exp (-u)) x := by
        simpa using ((hasDerivAt_id x).sub_const u).const_mul (Real.exp (-u))
      exact (hd1.sub ((hd2.sub_const (Real.exp (-u))).add hd3)).congr_deriv (by dsimp [g']; ring)
    have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (1 - Real.exp (-x)) x := fun x ↦ by
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      exact ((((hasDerivAt_id x).sub_const u).add hd2).sub_const
        (Real.exp (-u))).congr_deriv (by ring)
    have hg'_mono : MonotoneOn g' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg'_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg'_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hg'_deriv x).deriv, sub_nonneg, Real.exp_le_one_iff]
          linarith [mem_Ioi.mp hx]
    have hg'_u : g' u = 0 := by dsimp [g']; ring
    have hg_u : g u = 0 := by dsimp [g]; ring
    have hg_v_nn : 0 ≤ g v := by
      rcases le_total u v with huv | hvu
      · rw [← hg_u]
        exact monotoneOn_of_deriv_nonneg (convex_Icc u v)
          (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_deriv x).deriv, ← hg'_u]
            exact hg'_mono hu (hu.trans (interior_subset hx).1) (interior_subset hx).1)
          (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
      · rw [← hg_u]
        exact antitoneOn_of_deriv_nonpos (convex_Icc v u)
          (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_deriv x).deriv, ← hg'_u]
            exact hg'_mono (hv.trans (interior_subset hx).1) hu (interior_subset hx).2)
          (left_mem_Icc.mpr hvu) (right_mem_Icc.mpr hvu) hvu
    dsimp [g] at hg_v_nn; linarith

/-- Two-sided quadratic Bregman bounds for `ohcaObjective S η β` on
`fixedMassMeasures (closedConvexHull S) b` with smoothness parameter `L = 2 * b + 1`:
`0 ≤ J(μ_tilde) - (J(μ) + J'_μ(μ_tilde - μ)) ≤ ((2 * b + 1) / (2 * b)) ‖μ - μ_tilde‖²`. -/
theorem ohcaObjective_smoothFunctional_ineq (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {μ μ_tilde : Measure Plane2} (hμ : μ ∈ fixedMassMeasures (closedConvexHull S) b)
    (hμt : μ_tilde ∈ fixedMassMeasures (closedConvexHull S) b) :
    0 ≤ ohcaObjective S η β μ_tilde -
        (ohcaObjective S η β μ + vonMisesDeriv (ohcaObjective S η β) μ μ_tilde) ∧
      ohcaObjective S η β μ_tilde -
        (ohcaObjective S η β μ + vonMisesDeriv (ohcaObjective S η β) μ μ_tilde) ≤
        ((2 * b + 1) / (2 * b)) * (tvDist (closedConvexHull S) μ μ_tilde) ^ 2 := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure μ_tilde := hμt.1
  let ρ : Measure (Plane2 × ℝ) := (η.restrict S).prod β.measure
  let f_t : Plane2 × ℝ → ℝ := fun q ↦ Real.exp (- μ_tilde.real (Metric.closedBall q.1 q.2))
  let f_m : Plane2 × ℝ → ℝ := fun q ↦ Real.exp (- μ.real (Metric.closedBall q.1 q.2))
  let f_v : Plane2 × ℝ → ℝ := fun q ↦ Real.exp (- μ.real (Metric.closedBall q.1 q.2)) *
    (μ.real (Metric.closedBall q.1 q.2) - μ_tilde.real (Metric.closedBall q.1 q.2))
  have hft_int : Integrable f_t ρ :=
    integrable_of_measurable_bound (measurable_exp_neg_measureReal_closedBall μ_tilde) 1 fun _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; exact neg_nonpos.mpr measureReal_nonneg
  have hfm_int : Integrable f_m ρ :=
    integrable_of_measurable_bound (measurable_exp_neg_measureReal_closedBall μ) 1 fun _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; exact neg_nonpos.mpr measureReal_nonneg
  have hfv_meas : Measurable f_v :=
    (measurable_exp_neg_measureReal_closedBall μ).mul
      ((measurable_measure_closedBall μ).ennreal_toReal.sub
        (measurable_measure_closedBall μ_tilde).ennreal_toReal)
  have hfv_int : Integrable f_v ρ := integrable_of_measurable_bound hfv_meas b fun q ↦ by
    dsimp [f_v]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : μ.real (Metric.closedBall q.1 q.2) ≤ b := hμ.2.2 ▸ measureReal_mono (subset_univ _)
    have h2 : μ_tilde.real (Metric.closedBall q.1 q.2) ≤ b :=
      hμt.2.2 ▸ measureReal_mono (subset_univ _)
    have hsub : |μ.real (Metric.closedBall q.1 q.2) - μ_tilde.real (Metric.closedBall q.1 q.2)| ≤
        b := abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := Metric.closedBall q.1 q.2)],
          by linarith [measureReal_nonneg (μ := μ_tilde) (s := Metric.closedBall q.1 q.2)]⟩
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)) hsub
      (abs_nonneg _) zero_le_one).trans_eq (one_mul b)
  let G : Plane2 × ℝ → ℝ := fun q ↦ f_t q - (f_m q + f_v q)
  have hG_meas : Measurable G :=
    (measurable_exp_neg_measureReal_closedBall μ_tilde).sub
      ((measurable_exp_neg_measureReal_closedBall μ).add hfv_meas)
  have hrep : ohcaObjective S η β μ_tilde -
      (ohcaObjective S η β μ + vonMisesDeriv (ohcaObjective S η β) μ μ_tilde) =
      ∫ y in S, (∫ t, G (y, t) ∂β.measure) ∂η := by
    rw [ohcaObjective_def, ohcaObjective_def, vonMisesDeriv_ohcaObjective_eq,
      ← integral_integral_add hfm_int hfv_int]
    exact (integral_integral_sub (f := f_t) (g := fun q ↦ f_m q + f_v q) hft_int
      (hfm_int.add hfv_int)).symm
  have hG_pt : ∀ q : Plane2 × ℝ,
      0 ≤ G q ∧ G q ≤ (1 / 2 : ℝ) * (tvDist (closedConvexHull S) μ μ_tilde) ^ 2 := fun ⟨y, t⟩ ↦ by
    have hbreg := exp_neg_bregman_bounds (measureReal_nonneg (μ := μ) (s := Metric.closedBall y t))
      (measureReal_nonneg (μ := μ_tilde) (s := Metric.closedBall y t))
    rw [(by dsimp [G, f_t, f_m, f_v]; ring : G (y, t) =
      Real.exp (- μ_tilde.real (Metric.closedBall y t)) -
        Real.exp (- μ.real (Metric.closedBall y t)) +
        Real.exp (- μ.real (Metric.closedBall y t)) *
          (μ_tilde.real (Metric.closedBall y t) - μ.real (Metric.closedBall y t)))]
    refine ⟨hbreg.1, hbreg.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
    have htv : |μ_tilde.real (Metric.closedBall y t) - μ.real (Metric.closedBall y t)| ≤
        tvDist (closedConvexHull S) μ μ_tilde := by
      rw [abs_sub_comm]
      exact abs_measureReal_sub_le_tvDist_of_compl_zero hμ.2.1 hμt.2.1 measurableSet_closedBall
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (tvDist_nonneg _ μ μ_tilde)])
  rw [hrep]
  refine ⟨integral_nonneg fun y ↦ integral_nonneg fun t ↦ (hG_pt (y, t)).1, ?_⟩
  have hC_nn : 0 ≤ (1 / 2 : ℝ) * (tvDist (closedConvexHull S) μ μ_tilde) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hit := abs_iteratedIntegral_le (S := S) (η := η) (β := β) hG_meas hC_nn fun q ↦ by
    rw [abs_of_nonneg (hG_pt q).1]; exact (hG_pt q).2
  have hcoef : (1 / 2 : ℝ) ≤ (2 * b + 1) / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  exact (le_abs_self _).trans ((hit.trans
    ((mul_le_mul_of_nonneg_left hηS hC_nn).trans_eq (mul_one _))).trans
    (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))

/-- Two-sided quadratic Bregman bounds for `ohcaObjective S η β` when `η` is a probability
measure. -/
theorem ohcaObjective_smoothFunctional_ineq_of_isProbabilityMeasure (S : Set Plane2) {b : ℝ}
    (hb : 0 < b) (η : Measure Plane2) [IsProbabilityMeasure η] (β : DeathFunction)
    {μ μ_tilde : Measure Plane2} (hμ : μ ∈ fixedMassMeasures (closedConvexHull S) b)
    (hμt : μ_tilde ∈ fixedMassMeasures (closedConvexHull S) b) :
    0 ≤ ohcaObjective S η β μ_tilde -
        (ohcaObjective S η β μ + vonMisesDeriv (ohcaObjective S η β) μ μ_tilde) ∧
      ohcaObjective S η β μ_tilde -
        (ohcaObjective S η β μ + vonMisesDeriv (ohcaObjective S η β) μ μ_tilde) ≤
        ((2 * b + 1) / (2 * b)) * (tvDist (closedConvexHull S) μ μ_tilde) ^ 2 :=
  ohcaObjective_smoothFunctional_ineq S hb η
    ((measureReal_mono (μ := η) (subset_univ S)).trans_eq probReal_univ) β hμ hμt

/-- `ohcaObjective S η β` satisfies `IsSmoothFunctional (closedConvexHull S) b (2 * b + 1)`
whenever `0 < b` and `η.real S ≤ 1`. -/
theorem ohcaObjective_isSmoothFunctional (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction) :
    IsSmoothFunctional (closedConvexHull S) b (2 * b + 1) (ohcaObjective S η β) := fun _ hμ _ hν ↦
  by linarith [(ohcaObjective_smoothFunctional_ineq S hb η hηS β hμ hν).2]

/-- `ohcaObjective S η β` satisfies `IsSmoothFunctional (closedConvexHull S) b (2 * b + 1)`
whenever `0 < b` and `η` is a probability measure. -/
theorem ohcaObjective_isSmoothFunctional_of_isProbabilityMeasure (S : Set Plane2) {b : ℝ}
    (hb : 0 < b) (η : Measure Plane2) [IsProbabilityMeasure η] (β : DeathFunction) :
    IsSmoothFunctional (closedConvexHull S) b (2 * b + 1) (ohcaObjective S η β) :=
  ohcaObjective_isSmoothFunctional S hb η
    ((measureReal_mono (μ := η) (subset_univ S)).trans_eq probReal_univ) β

/-! ### Optimality Conditions and Support of Optimal Measures -/

private lemma eq_zero_of_mem_fixedMassMeasures_zero {X : Set Plane2} {ν : Measure Plane2}
    (hν : ν ∈ fixedMassMeasures X 0) : ν = 0 := by
  have huniv := ((mem_fixedMassMeasures_iff_univ_eq le_rfl).mp hν).2
  rw [ENNReal.ofReal_zero] at huniv
  exact Measure.measure_univ_eq_zero.mp huniv

/-- First-order necessary and sufficient optimality condition for a convex functional `J` with
linear von Mises derivative on `fixedMassMeasures X b`: `μ_star` minimizes `J` over
`fixedMassMeasures X b` if and only if `0 ≤ influenceFunction J b μ_star x` for all `x ∈ X`. -/
theorem isOptimal_iff_influenceFunction_nonneg {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J) (hcvx : IsConvexOnMeasures X b J)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures X b) :
    (∀ ν ∈ fixedMassMeasures X b, J μ_star ≤ J ν) ↔
      ∀ x ∈ X, 0 ≤ influenceFunction J b μ_star x := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hμ0 : μ_star = 0 := eq_zero_of_mem_fixedMassMeasures_zero hμ
    refine ⟨fun _ x _ ↦ ?_, fun _ ν hν ↦ by rw [hμ0, eq_zero_of_mem_fixedMassMeasures_zero hν]⟩
    have hd0 : scaledDirac 0 x = 0 := by simp [scaledDirac_def]
    rw [hμ0, ← hd0, influenceFunction_scaledDirac_self]
  · obtain ⟨φ, _, _, hdir⟩ := hJ μ_star hμ
    constructor
    · intro hopt x hx
      have hdir_mem := scaledDirac_mem_fixedMassMeasures hb_pos.le hx
      have hlim := hdir (scaledDirac b x) hdir_mem
      rw [influenceFunction_def, hlim.vonMisesDeriv_eq]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact div_nonneg (sub_nonneg.mpr (hopt _
        (convexCombMeasure_mem_fixedMassMeasures hμ hdir_mem ⟨ht.1.le, ht.2.le⟩))) ht.1.le
    · intro hnn ν hν
      have : IsFiniteMeasure ν := hν.1
      have hlim := hdir ν hν
      have hvm_le : vonMisesDeriv J μ_star ν ≤ J ν - J μ_star := by
        rw [hlim.vonMisesDeriv_eq]
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [div_le_iff₀ ht.1]; linarith [hcvx μ_star hμ ν hν t ⟨ht.1.le, ht.2.le⟩]
      have hvm_nn : 0 ≤ vonMisesDeriv J μ_star ν := by
        rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb_pos hJ hμ hν]
        have hae : 0 ≤ᵐ[ν] influenceFunction J b μ_star := by
          filter_upwards [ae_iff.mpr hν.2.1] with x hx using hnn x hx
        exact mul_nonneg (inv_pos.mpr hb_pos).le (integral_nonneg_of_ae hae)
      linarith

/-- Necessary and sufficient first-order optimality condition for `ohcaObjective S η β` on
`fixedMassMeasures (closedConvexHull S) b`: `μ_star` is optimal if and only if
`0 ≤ influenceFunction (ohcaObjective S η β) b μ_star x` for all `x ∈ closedConvexHull S`. -/
theorem ohcaObjective_optimal_iff_influenceFunction_nonneg (S : Set Plane2) {b : ℝ}
    (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b) :
    (∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
        ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν) ↔
      ∀ x ∈ closedConvexHull S, 0 ≤ influenceFunction (ohcaObjective S η β) b μ_star x :=
  isOptimal_iff_influenceFunction_nonneg hb
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β)
    (ohcaObjective_isConvexOnMeasures S b η β) hμ

/-- Projecting any point `x ∈ ℝ²` onto `closedConvexHull S` does not increase
`influenceFunction (ohcaObjective S η β) b μ`. -/
theorem influenceFunction_ohcaObjective_euclidProj_le {S : Set Plane2} (hS : S.Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    (μ : Measure Plane2) [IsFiniteMeasure μ] (x : Plane2) :
    influenceFunction (ohcaObjective S η β) b μ (euclidProj (closedConvexHull S) x) ≤
      influenceFunction (ohcaObjective S η β) b μ x := by
  let C := closedConvexHull S
  have hne := closedConvexHull_nonempty hS
  have hcl := isClosed_closedConvexHull S
  have hcvx := convex_closedConvexHull S
  rw [influenceFunction_ohcaObjective_eq_radial_add_const S η β hb μ (euclidProj C x),
    influenceFunction_ohcaObjective_eq_radial_add_const S η β hb μ x]
  have hae_C : ∀ᵐ y ∂(η.restrict C),
      (∫ t in Set.Iio ‖euclidProj C x - y‖,
        b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ≤
      (∫ t in Set.Iio ‖x - y‖,
        b * Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) := by
    filter_upwards [ae_restrict_mem hcl.measurableSet] with y hyC
    have hnorm_le : ‖euclidProj C x - y‖ ≤ ‖x - y‖ :=
      calc ‖euclidProj C x - y‖
          = ‖euclidProj C x - euclidProj C y‖ := by rw [euclidProj_eq_self hne hcl hcvx hyC]
        _ ≤ ‖x - y‖ := norm_euclidProj_sub_le hne hcl hcvx x y
    have hint : IntegrableOn (fun t ↦ b * Real.exp (- μ.real (Metric.closedBall y t)))
        (Set.Iio ‖x - y‖) β.measure :=
      ((integrable_exp_neg_measureReal_closedBall β μ y).const_mul b).integrableOn
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hb (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ ht ↦ lt_of_lt_of_le ht hnorm_le)
  exact add_le_add (integral_mono_ae (integrableOn_radial_outer S η β b μ (euclidProj C x))
    (integrableOn_radial_outer S η β b μ x)
    (ae_mono (Measure.restrict_mono (subset_closedConvexHull S) le_rfl) hae_C)) le_rfl

/-- Global nonnegativity of `influenceFunction (ohcaObjective S η β) b μ_star` on all of `ℝ²`
when `μ_star` is optimal for the restricted problem and `S` is nonempty. -/
theorem ohcaObjective_influenceFunction_nonneg_of_optimal {S : Set Plane2} (hS : S.Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν) (x : Plane2) :
    0 ≤ influenceFunction (ohcaObjective S η β) b μ_star x := by
  have : IsFiniteMeasure μ_star := hμ.1
  exact ((ohcaObjective_optimal_iff_influenceFunction_nonneg S hb η β hμ).mp hopt _
    (euclidProj_mem (closedConvexHull_nonempty hS) (isClosed_closedConvexHull S)
      (convex_closedConvexHull S) x)).trans
    (influenceFunction_ohcaObjective_euclidProj_le hS hb η β μ_star x)

/-- Almost-everywhere vanishing of `influenceFunction` under any optimal measure `μ_star` for a
convex functional `J` with linear von Mises derivative. -/
theorem ae_influenceFunction_eq_zero_of_isOptimal {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J) (hcvx : IsConvexOnMeasures X b J)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures X b)
    (hopt : ∀ ν ∈ fixedMassMeasures X b, J μ_star ≤ J ν) :
    ∀ᵐ x ∂μ_star, x ∈ X ∧ influenceFunction J b μ_star x = 0 := by
  have hnn_X := (isOptimal_iff_influenceFunction_nonneg hb hJ hcvx hμ).mp hopt
  have hX_ae : ∀ᵐ x ∂μ_star, x ∈ X := ae_iff.mpr hμ.2.1
  have hnn_ae : 0 ≤ᵐ[μ_star] influenceFunction J b μ_star := by
    filter_upwards [hX_ae] with x hx using hnn_X x hx
  have hae_zero : influenceFunction J b μ_star =ᵐ[μ_star] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn_ae (integrable_influenceFunction hb hJ hμ hμ)).mp
      (integral_influenceFunction_self hb hJ hμ)
  filter_upwards [hX_ae, hae_zero] with x hx hz using ⟨hx, hz⟩

/-- For an optimal measure `μ_star` of `ohcaObjective S η β`, `x ∈ closedConvexHull S` and
`influenceFunction (ohcaObjective S η β) b μ_star x = 0` hold `μ_star`-almost everywhere. -/
theorem ohcaObjective_ae_influenceFunction_eq_zero_of_optimal (S : Set Plane2) {b : ℝ}
    (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν) :
    ∀ᵐ x ∂μ_star,
      x ∈ closedConvexHull S ∧ influenceFunction (ohcaObjective S η β) b μ_star x = 0 :=
  ae_influenceFunction_eq_zero_of_isOptimal hb
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β)
    (ohcaObjective_isConvexOnMeasures S b η β) hμ hopt

/-- Pointwise support inclusion for any optimal measure `μ_star` of `ohcaObjective S η β`:
`ballSupport (closedConvexHull S) μ_star` is contained in the zero set of `influenceFunction`
inside `closedConvexHull S`. -/
theorem ohcaObjective_ballSupport_subset_influenceFunction_zero (S : Set Plane2) {b : ℝ}
    (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν) :
    ballSupport (closedConvexHull S) μ_star ⊆
      {x ∈ closedConvexHull S | influenceFunction (ohcaObjective S η β) b μ_star x = 0} := by
  have : IsFiniteMeasure μ_star := hμ.1
  intro x hx
  rw [mem_ballSupport_iff] at hx
  refine ⟨hx.1, ?_⟩
  by_contra hne
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (continuous_influenceFunction_ohcaObjective S η β hb μ_star) continuous_const)
    x hne
  have hnull : μ_star {z : Plane2 | influenceFunction (ohcaObjective S η β) b μ_star z ≠ 0} =
      0 := by
    rw [← ae_iff]
    filter_upwards [ohcaObjective_ae_influenceFunction_eq_zero_of_optimal S hb η β hμ hopt]
      with z hz using hz.2
  exact (hx.2 ε hε).ne' (measure_mono_null hball_sub hnull)

/-- At any point `x ∈ ℝ²` where `influenceFunction (ohcaObjective S η β) b μ_star` vanishes and
is differentiable, optimality of `μ_star` (with `S.Nonempty`) forces both `HasGradientAt ... 0 x`
and `gradient ... x = 0`. -/
theorem ohcaObjective_hasGradientAt_zero_of_optimal_at {S : Set Plane2} (hS : S.Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν)
    {x : Plane2} (hz : influenceFunction (ohcaObjective S η β) b μ_star x = 0)
    (hdiff : DifferentiableAt ℝ (influenceFunction (ohcaObjective S η β) b μ_star) x) :
    HasGradientAt (influenceFunction (ohcaObjective S η β) b μ_star) 0 x ∧
      gradient (influenceFunction (ohcaObjective S η β) b μ_star) x = 0 := by
  have hmin : IsLocalMin (influenceFunction (ohcaObjective S η β) b μ_star) x :=
    Filter.Eventually.of_forall fun z ↦
      hz.symm ▸ ohcaObjective_influenceFunction_nonneg_of_optimal hS hb η β hμ hopt z
  have hfderiv_at : HasFDerivAt (influenceFunction (ohcaObjective S η β) b μ_star)
      ((InnerProductSpace.toDual ℝ Plane2) 0) x := by
    rw [map_zero, ← hmin.fderiv_eq_zero]; exact hdiff.hasFDerivAt
  have hgrad_at := hasGradientAt_iff_hasFDerivAt.mpr hfderiv_at
  exact ⟨hgrad_at, hgrad_at.gradient⟩

/-- Pointwise gradient-vanishing support inclusion for an optimal measure `μ_star` when
`influenceFunction (ohcaObjective S η β) b μ_star` is differentiable at points of
`closedConvexHull S`. -/
theorem ohcaObjective_ballSupport_subset_gradient_zero {S : Set Plane2} (hS : S.Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {μ_star : Measure Plane2} (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν)
    (hdiff : ∀ x ∈ closedConvexHull S,
      DifferentiableAt ℝ (influenceFunction (ohcaObjective S η β) b μ_star) x) :
    ballSupport (closedConvexHull S) μ_star ⊆
      {x ∈ closedConvexHull S |
        gradient (influenceFunction (ohcaObjective S η β) b μ_star) x = 0} := fun x hx ↦
  let hx0 := ohcaObjective_ballSupport_subset_influenceFunction_zero S hb η β hμ hopt hx
  ⟨hx0.1,
    (ohcaObjective_hasGradientAt_zero_of_optimal_at hS hb η β hμ hopt hx0.2 (hdiff x hx0.1)).2⟩

/-- Almost-everywhere gradient vanishing under an optimal measure `μ_star` when
`influenceFunction (ohcaObjective S η β) b μ_star` is differentiable at points of
`closedConvexHull S`. -/
theorem ohcaObjective_ae_gradient_influenceFunction_eq_zero_of_optimal {S : Set Plane2}
    (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η]
    (β : DeathFunction) {μ_star : Measure Plane2}
    (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull S) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν)
    (hdiff : ∀ x ∈ closedConvexHull S,
      DifferentiableAt ℝ (influenceFunction (ohcaObjective S η β) b μ_star) x) :
    ∀ᵐ x ∂μ_star,
      x ∈ closedConvexHull S ∧
        gradient (influenceFunction (ohcaObjective S η β) b μ_star) x = 0 := by
  filter_upwards [ohcaObjective_ae_influenceFunction_eq_zero_of_optimal S hb η β hμ hopt]
    with x ⟨hxC, hx0⟩
  exact ⟨hxC,
    (ohcaObjective_hasGradientAt_zero_of_optimal_at hS hb η β hμ hopt hx0 (hdiff x hxC)).2⟩

end Papers.arxiv_2507_09808
