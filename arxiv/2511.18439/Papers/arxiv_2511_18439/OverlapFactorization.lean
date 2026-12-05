module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.FreeEnergy
public import Papers.arxiv_2511_18439.SphereFactorization
public import TauCeti.MeasureTheory.Measure.Tilted

import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Conditional Two-Spike Factorization and Optimizer Concentration for Overlaps

This module develops the technical ingredients for Theorem 2 (`\label{thm:over}`, lines 189–203
& 315–392) of Banerjee and Jana (`arXiv:2511.18439`):

1. **Limiting overlap distribution (`\label{eq:resultden}`, lines 191–202)**:
   `rHatZero`, `tiltedBetaLaw`, `limitingOverlapBaseMeasure`, `limitingOverlapRV`,
   `limitingOverlapLaw`, and weak continuity with respect to the spike weight `r₀` at `rHatZero`.
2. **Exponential concentration on the optimizer neighborhood (`\label{lem:open}`, lines 326–351)**:
   `simplexBlockVec`, `optimizerBlockNbhd`, and
   `eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le` proving exponential decay of
   `(diagGibbsMeasure (sortedEigenvalues hX) β).real (optimizerBlockNbhd ...)ᶜ`.
3. **Two-spike conditional factorization and bulk overlap variance (`\label{eq:densityfinale}`,
   lines 354–391)**:
   exact factorization of the two-replica Gibbs integral under `sphereRadFactor m` into the
   tilted rescaled `Beta(1 / 2, 1 / 2)` conditional law on the top two eigenvalues, together with
   the Rademacher product law and Chebyshev tail bound for the bulk overlap sum.

## Main declarations

- `Papers.arxiv_2511_18439.rHatZero`, `Papers.arxiv_2511_18439.tiltedBetaLaw`,
  `Papers.arxiv_2511_18439.limitingOverlapBaseMeasure`,
  `Papers.arxiv_2511_18439.limitingOverlapRV`, `Papers.arxiv_2511_18439.limitingOverlapLaw`:
  limiting overlap law $\sqrt{s_1 s_2}\zeta_1 + \sqrt{(\hat{r}_0 - s_1)(\hat{r}_0 - s_2)}\zeta_2$.
- `Papers.arxiv_2511_18439.tendsto_integral_limitingOverlapLawAt`:
  continuity of bounded continuous test integrals as `r₀ → rHatZero β J`.
- `Papers.arxiv_2511_18439.simplexBlockVec`, `Papers.arxiv_2511_18439.optimizerBlockNbhd`,
  `Papers.arxiv_2511_18439.eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le`:
  exponential tail bound for the `K`-block optimizer neighborhood via `simplexObj_sub_max_le`.
- `Papers.arxiv_2511_18439.integral_diagGibbs_prod_eq_sphereRadFactor`,
  `Papers.arxiv_2511_18439.rademacher_prod_map_mul`,
  `Papers.arxiv_2511_18439.chebyshev_bulk_rademacher_sum`:
  exact two-spike conditional density factorization and bulk overlap
  Chebyshev bound (lines 379–391).

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 3 (`Theorem 2`, lines 189–203):
  `rHatZero`, `tiltedBetaLaw`, `limitingOverlapBaseMeasure`, `limitingOverlapRV`,
  `limitingOverlapLaw`.
- Section 4 (`Proof of Theorem 2`, `\label{eq:densityfinale}`–`\label{eq:rv}`, lines 326–391):
  `optimizerBlockNbhd`, `eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le`,
  `integral_diagGibbs_prod_eq_sphereRadFactor`, `rademacher_prod_map_mul`,
  `chebyshev_bulk_rademacher_sum`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Limiting Two-Spike Overlap Distribution -/

section LimitingOverlap

/-- Asymptotic spike mass $\hat{r}_0 = 1 - \frac{1}{\beta J}$ in Theorem 2 (`\label{thm:over}`,
line 194). -/
def rHatZero (β J : ℝ) : ℝ :=
  1 - (β * J)⁻¹

/-- `0 < rHatZero β J` and `rHatZero β J < 1` whenever `0 < β`, `0 < J`, and `1 < β * J`. -/
theorem rHatZero_pos_and_lt_one {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hβJ : 1 < β * J) :
    0 < rHatZero β J ∧ rHatZero β J < 1 := by
  unfold rHatZero
  have hinv_pos : 0 < (β * J)⁻¹ := inv_pos.mpr (mul_pos hβ hJ)
  have hinv_lt : (β * J)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβJ
  exact ⟨sub_pos.mpr hinv_lt, sub_lt_self 1 hinv_pos⟩

/-- Tilted rescaled `Beta(1 / 2, 1 / 2)` distribution on `[0, r₀]` with density proportional to
`(x * (r₀ - x))⁻¹/² * exp(-a * x)` (`\label{eq:densityfinale}`, lines 196–201 & 358). -/
def tiltedBetaLaw (r₀ a : ℝ) : Measure ℝ :=
  ((betaMeasure (1 / 2) (1 / 2)).map (fun u : ℝ ↦ r₀ * u)).tilted (fun x : ℝ ↦ -a * x)

/-- `tiltedBetaLaw r₀ a` is a probability measure for every `r₀ a : ℝ`. -/
instance isProbabilityMeasure_tiltedBetaLaw (r₀ a : ℝ) :
    IsProbabilityMeasure (tiltedBetaLaw r₀ a) := by
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hmap : IsProbabilityMeasure ((betaMeasure (1 / 2) (1 / 2)).map (fun u : ℝ ↦ r₀ * u)) :=
    inferInstance
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-a * x))
      ((betaMeasure (1 / 2) (1 / 2)).map (fun u : ℝ ↦ r₀ * u)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have hae : ∀ᵐ u ∂betaMeasure (1 / 2) (1 / 2), ‖Real.exp (-a * (r₀ * u))‖ ≤
        Real.exp (|a * r₀|) := by
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc -a * (r₀ * u) = -(a * r₀) * u := by ring
        _ ≤ |-(a * r₀) * u| := le_abs_self _
        _ = |a * r₀| * u := by rw [abs_mul, abs_neg, abs_of_pos hu.1]
        _ ≤ |a * r₀| * 1 := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
        _ = |a * r₀| := mul_one _
    exact Integrable.of_bound (by fun_prop) (Real.exp (|a * r₀|)) hae
  exact isProbabilityMeasure_tilted hint

/-- Pullback formula expressing `tiltedBetaLaw r₀ a` as the pushforward of a tilted
`betaMeasure (1 / 2) (1 / 2)` law under `u ↦ r₀ * u`. -/
theorem tiltedBetaLaw_eq_map_beta (r₀ a : ℝ) :
    tiltedBetaLaw r₀ a =
      ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u : ℝ ↦ -a * (r₀ * u))).map
        (fun u : ℝ ↦ r₀ * u) := by
  unfold tiltedBetaLaw
  have hcomp : ((fun x : ℝ ↦ -a * x) ∘ fun u : ℝ ↦ r₀ * u) = fun u : ℝ ↦ -a * (r₀ * u) := by
    funext u; rfl
  rw [← hcomp, Measure.map_tilted _ (by fun_prop) (by fun_prop)]

/-- `tiltedBetaLaw r₀ a` has the explicit normalized density `\label{eq:densityfinale}` on
`Set.Ioo 0 r₀` whenever `0 < r₀`. -/
theorem tiltedBetaLaw_eq_withDensity {r₀ a : ℝ} (hr₀ : 0 < r₀) :
    tiltedBetaLaw r₀ a =
      volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal (if x ∈ Set.Ioo 0 r₀ then
          (Real.exp (-a * x) / Real.sqrt (x * (r₀ - x))) /
            ∫ y in Set.Ioo 0 r₀, Real.exp (-a * y) / Real.sqrt (y * (r₀ - y))
        else 0)) := by
  rw [tiltedBetaLaw_eq_map_beta r₀ a]
  have hrew : (fun u : ℝ ↦ -a * (r₀ * u)) = fun u : ℝ ↦ -a * r₀ * u := by funext u; ring
  rw [hrew]
  exact betaHalf_tilt_rescale_eq_withDensity hr₀ a

/-- Integration formula for `Measure.tilted`. -/
theorem integral_tilted_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : Measurable f)
    (_hfg : Integrable (fun x ↦ Real.exp (f x) * g x) μ) :
    ∫ x, g x ∂(μ.tilted f) = (∫ x, Real.exp (f x) * g x ∂μ) / (∫ y, Real.exp (f y) ∂μ) := by
  rw [Measure.tilted, integral_withDensity_ofReal
    (by fun_prop) (ae_of_all _ fun _ ↦ by positivity)]
  have hrew : (fun x ↦ (Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ) • g x) =
      fun x ↦ (Real.exp (f x) * g x) * (∫ y, Real.exp (f y) ∂μ)⁻¹ := by
    funext x
    rw [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrew, integral_mul_const, div_eq_mul_inv]

/-- Integration formula for the product of two tilted probability measures. -/
theorem integral_tilted_prod_tilted_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f₁ : α → ℝ} {f₂ : β → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hint₁ : Integrable (fun x ↦ Real.exp (f₁ x)) μ)
    (hint₂ : Integrable (fun y ↦ Real.exp (f₂ y)) ν)
    {g : α × β → ℝ} (hg_meas : Measurable g) (C : ℝ) (hg_bdd : ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂((μ.tilted f₁).prod (ν.tilted f₂)) =
      (∫ p, Real.exp (f₁ p.1 + f₂ p.2) * g p ∂(μ.prod ν)) /
        ((∫ x, Real.exp (f₁ x) ∂μ) * (∫ y, Real.exp (f₂ y) ∂ν)) := by
  have _ : IsProbabilityMeasure (μ.tilted f₁) := isProbabilityMeasure_tilted hint₁
  have _ : IsProbabilityMeasure (ν.tilted f₂) := isProbabilityMeasure_tilted hint₂
  have hZ₁_pos : 0 < ∫ x, Real.exp (f₁ x) ∂μ := integral_exp_pos hint₁
  have hZ₂_pos : 0 < ∫ y, Real.exp (f₂ y) ∂ν := integral_exp_pos hint₂
  have hg_int : Integrable g ((μ.tilted f₁).prod (ν.tilted f₂)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun p ↦ (hg_bdd p).trans (le_max_left _ _))
  rw [integral_prod g hg_int]
  have hint_slice : ∀ x : α, Integrable (fun y : β ↦ Real.exp (f₂ y) * g (x, y)) ν := fun x ↦
    (hint₂.bdd_mul (c := max C 0)
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (hg_bdd (x, y)).trans (le_max_left _ _))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hinner : ∀ x : α,
      ∫ y, g (x, y) ∂(ν.tilted f₂) =
        (∫ y, Real.exp (f₂ y) * g (x, y) ∂ν) / (∫ y, Real.exp (f₂ y) ∂ν) := fun x ↦
    integral_tilted_eq ν hf₂ (hint_slice x)
  simp_rw [hinner, integral_div]
  have houter_int : Integrable (fun x ↦ ∫ y, Real.exp (f₂ y) * g (x, y) ∂ν) μ := by
    refine Integrable.of_bound
      ((((hf₂.comp measurable_snd).exp.mul
        hg_meas).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
      ((∫ y, Real.exp (f₂ y) ∂ν) * max C 0) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ y, Real.exp (f₂ y) * g (x, y) ∂ν|
        ≤ ∫ y, |Real.exp (f₂ y) * g (x, y)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, Real.exp (f₂ y) * max C 0 ∂ν := by
          refine integral_mono (hint_slice x).abs (hint₂.mul_const _) fun y ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left ((hg_bdd (x, y)).trans (le_max_left _ _))
            (Real.exp_pos _).le
      _ = (∫ y, Real.exp (f₂ y) ∂ν) * max C 0 := integral_mul_const _ _
  have hint_prod_outer :
      Integrable (fun x ↦ Real.exp (f₁ x) * ∫ y, Real.exp (f₂ y) * g (x, y) ∂ν) μ :=
    (hint₁.bdd_mul houter_int.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ y, Real.exp (f₂ y) * g (x, y) ∂ν|
          ≤ ∫ y, Real.exp (f₂ y) * max C 0 ∂ν := by
            refine (abs_integral_le_integral_abs).trans (integral_mono
              (hint_slice x).abs (hint₂.mul_const _) fun y ↦ ?_)
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left ((hg_bdd (x, y)).trans (le_max_left _ _))
              (Real.exp_pos _).le
        _ = (∫ y, Real.exp (f₂ y) ∂ν) * max C 0 := integral_mul_const _ _)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [integral_tilted_eq μ hf₁ hint_prod_outer]
  have hprod_int : Integrable (fun p : α × β ↦ Real.exp (f₁ p.1 + f₂ p.2) * g p) (μ.prod ν) := by
    have hexp_prod : Integrable (fun p : α × β ↦ Real.exp (f₁ p.1 + f₂ p.2)) (μ.prod ν) := by
      have hid : (fun p : α × β ↦ Real.exp (f₁ p.1 + f₂ p.2)) =
          fun p ↦ Real.exp (f₁ p.1) * Real.exp (f₂ p.2) := by
        funext p; exact Real.exp_add _ _
      rw [hid]
      exact hint₁.mul_prod hint₂
    exact (hexp_prod.bdd_mul (c := max C 0) hg_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hg_bdd p).trans (le_max_left _ _))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [integral_prod _ hprod_int, div_div]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.exp_add]
  ring

/-- Product probability space carrying i.i.d. Rademacher signs `(ζ₁, ζ₂)` and i.i.d. spike weights
`(s₁, s₂)` with marginal law `tiltedBetaLaw r₀ (c * β / 2)` (`\label{eq:rv}`, line 389). -/
def limitingOverlapBaseMeasureAt (r₀ β c : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (rademacherMeasure.prod rademacherMeasure).prod
    ((tiltedBetaLaw r₀ (c * β / 2)).prod (tiltedBetaLaw r₀ (c * β / 2)))

/-- Unfolding identity for `limitingOverlapBaseMeasureAt`. -/
theorem limitingOverlapBaseMeasureAt_def (r₀ β c : ℝ) :
    limitingOverlapBaseMeasureAt r₀ β c =
      (rademacherMeasure.prod rademacherMeasure).prod
        ((tiltedBetaLaw r₀ (c * β / 2)).prod (tiltedBetaLaw r₀ (c * β / 2))) := rfl

/-- `limitingOverlapBaseMeasureAt r₀ β c` is a probability measure. -/
instance isProbabilityMeasure_limitingOverlapBaseMeasureAt (r₀ β c : ℝ) :
    IsProbabilityMeasure (limitingOverlapBaseMeasureAt r₀ β c) := by
  unfold limitingOverlapBaseMeasureAt
  infer_instance

/-- Canonical limiting base measure at `r₀ = rHatZero β J`. -/
def limitingOverlapBaseMeasure (β J c : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  limitingOverlapBaseMeasureAt (rHatZero β J) β c

/-- Two-spike overlap functional
`√(s₁ s₂) ζ₁ + √((r₀ - s₁)(r₀ - s₂)) ζ₂` (`\label{eq:resultden}`, line 192; `\label{eq:rv}`,
line 389), clamped at `0` inside `Real.sqrt` so it is globally continuous on `(ℝ × ℝ) × (ℝ × ℝ)`
and agrees identically with `Real.sqrt (s₁ * s₂) * ζ₁ + Real.sqrt ((r₀ - s₁) * (r₀ - s₂)) * ζ₂`
on `0 ≤ s₁ ≤ r₀`, `0 ≤ s₂ ≤ r₀`. -/
def limitingOverlapRV (r₀ : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (max 0 p.2.1 * max 0 p.2.2) * p.1.1 +
    Real.sqrt (max 0 (r₀ - p.2.1) * max 0 (r₀ - p.2.2)) * p.1.2

/-- On `0 ≤ s₁ ≤ r₀` and `0 ≤ s₂ ≤ r₀`, `limitingOverlapRV` simplifies to the exact formula
`Real.sqrt (s₁ * s₂) * ζ₁ + Real.sqrt ((r₀ - s₁) * (r₀ - s₂)) * ζ₂`. -/
theorem limitingOverlapRV_eq_of_mem_Icc {r₀ s₁ s₂ ζ₁ ζ₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 r₀) (hs₂ : s₂ ∈ Set.Icc 0 r₀) :
    limitingOverlapRV r₀ ((ζ₁, ζ₂), (s₁, s₂)) =
      Real.sqrt (s₁ * s₂) * ζ₁ + Real.sqrt ((r₀ - s₁) * (r₀ - s₂)) * ζ₂ := by
  unfold limitingOverlapRV
  rw [max_eq_right hs₁.1, max_eq_right hs₂.1,
    max_eq_right (sub_nonneg.mpr hs₁.2), max_eq_right (sub_nonneg.mpr hs₂.2)]

/-- `limitingOverlapRV r₀` is continuous. -/
@[fun_prop]
theorem continuous_limitingOverlapRV (r₀ : ℝ) : Continuous (limitingOverlapRV r₀) := by
  unfold limitingOverlapRV
  fun_prop

/-- `limitingOverlapRV r₀` is measurable. -/
@[fun_prop]
theorem measurable_limitingOverlapRV (r₀ : ℝ) : Measurable (limitingOverlapRV r₀) :=
  (continuous_limitingOverlapRV r₀).measurable

/-- Pushforward probability measure of `limitingOverlapRV r₀` under
`limitingOverlapBaseMeasureAt r₀ β c`. -/
def limitingOverlapLawAt (r₀ β c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(limitingOverlapBaseMeasureAt r₀ β c).map (limitingOverlapRV r₀), inferInstance⟩

/-- Unfolding identity for `limitingOverlapLawAt`. -/
theorem limitingOverlapLawAt_def (r₀ β c : ℝ) :
    (limitingOverlapLawAt r₀ β c : Measure ℝ) =
      (limitingOverlapBaseMeasureAt r₀ β c).map (limitingOverlapRV r₀) := rfl

/-- Limiting two-replica overlap distribution in Theorem 2
(`\label{thm:over}`, lines 191–202). -/
def limitingOverlapLaw (β J c : ℝ) : ProbabilityMeasure ℝ :=
  limitingOverlapLawAt (rHatZero β J) β c

/-- Unfolding identity for `limitingOverlapLaw`. -/
theorem limitingOverlapLaw_def (β J c : ℝ) :
    limitingOverlapLaw β J c = limitingOverlapLawAt (rHatZero β J) β c := rfl

/-- Continuity of `r₀ ↦ ∫ x, f x ∂(limitingOverlapLawAt r₀ β c)` at `r₀ = rHatZero β J` for every
bounded continuous function `f : ℝ →ᵇ ℝ`. -/
theorem tendsto_integral_limitingOverlapLawAt (β J c : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun r₀ : ℝ ↦ ∫ x, f x ∂(limitingOverlapLawAt r₀ β c : Measure ℝ))
      (𝓝 (rHatZero β J)) (𝓝 (∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ))) := by
  let μr : Measure (ℝ × ℝ) := rademacherMeasure.prod rademacherMeasure
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  let μ₀ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μr.prod (μu.prod μu)
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μr := by dsimp [μr]; infer_instance
  have _ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  let a : ℝ := c * β / 2
  let w : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun r₀ q ↦ Real.exp (-a * r₀ * (q.2.1 + q.2.2))
  let ψ : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun r₀ q ↦
    limitingOverlapRV r₀ (q.1, (r₀ * q.2.1, r₀ * q.2.2))
  have hint_u : ∀ r₀ : ℝ, Integrable (fun u : ℝ ↦ Real.exp (-a * (r₀ * u))) μu := by
    intro r₀
    have hae : ∀ᵐ u ∂μu, ‖Real.exp (-a * (r₀ * u))‖ ≤ Real.exp (|a * r₀|) := by
      filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc -a * (r₀ * u) = -(a * r₀) * u := by ring
        _ ≤ |-(a * r₀) * u| := le_abs_self _
        _ = |a * r₀| * u := by rw [abs_mul, abs_neg, abs_of_pos hu.1]
        _ ≤ |a * r₀| * 1 := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
        _ = |a * r₀| := mul_one _
    exact Integrable.of_bound (by fun_prop) (Real.exp (|a * r₀|)) hae
  have ae_fst : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₂] {P : α → Prop},
      (∀ᵐ x ∂ν₁, P x) → ∀ᵐ p ∂(ν₁.prod ν₂), P p.1 := by
    intro α β _ _ ν₁ ν₂ _ P hP
    rw [ae_iff] at hP ⊢
    have hset : {p : α × β | ¬P p.1} = {x | ¬P x} ×ˢ Set.univ := by ext p; simp
    rw [hset, Measure.prod_prod, hP, zero_mul]
  have ae_snd : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
      {Q : β → Prop},
      (∀ᵐ y ∂ν₂, Q y) → ∀ᵐ p ∂(ν₁.prod ν₂), Q p.2 := by
    intro α β _ _ ν₁ ν₂ _ _ Q hQ
    rw [ae_iff] at hQ ⊢
    have hset : {p : α × β | ¬Q p.2} = Set.univ ×ˢ {y | ¬Q y} := by ext p; simp
    rw [hset, Measure.prod_prod, hQ, mul_zero]
  have hae_u : ∀ᵐ q ∂μ₀, q.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hu_pair : ∀ᵐ u ∂(μu.prod μu), u.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (ae_fst μu μu (ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2))).and
        (ae_snd μu μu (ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)))
    exact ae_snd μr (μu.prod μu) hu_pair
  have hrew : ∀ r₀ : ℝ,
      ∫ x, f x ∂(limitingOverlapLawAt r₀ β c : Measure ℝ) =
        (∫ q, w r₀ q * f (ψ r₀ q) ∂μ₀) / (∫ q, w r₀ q ∂μ₀) := by
    intro r₀
    rw [limitingOverlapLawAt, ProbabilityMeasure.coe_mk,
      integral_map (measurable_limitingOverlapRV r₀).aemeasurable
        f.continuous.aestronglyMeasurable]
    unfold limitingOverlapBaseMeasureAt
    let νu : Measure ℝ := μu.tilted (fun u : ℝ ↦ -a * (r₀ * u))
    have _ : IsProbabilityMeasure νu := isProbabilityMeasure_tilted (hint_u r₀)
    have hZ_pos : 0 < ∫ u, Real.exp (-a * (r₀ * u)) ∂μu := integral_exp_pos (hint_u r₀)
    have hmap_base :
        μr.prod ((tiltedBetaLaw r₀ a).prod (tiltedBetaLaw r₀ a)) =
        (μr.prod (νu.prod νu)).map
          (Prod.map id (Prod.map (fun u : ℝ ↦ r₀ * u) (fun u : ℝ ↦ r₀ * u))) := by
      rw [tiltedBetaLaw_eq_map_beta r₀ a,
        Measure.map_prod_map νu νu (measurable_const_mul r₀) (measurable_const_mul r₀),
        ← Measure.map_prod_map μr (νu.prod νu) measurable_id
          ((measurable_const_mul r₀).prodMap (measurable_const_mul r₀)),
        Measure.map_id]
    have hφ_meas : Measurable
        (Prod.map (id : (ℝ × ℝ) → (ℝ × ℝ))
          (Prod.map (fun u : ℝ ↦ r₀ * u) (fun u : ℝ ↦ r₀ * u))) :=
      measurable_id.prodMap ((measurable_const_mul r₀).prodMap (measurable_const_mul r₀))
    change ∫ y, (f ∘ limitingOverlapRV r₀) y ∂
        (μr.prod ((tiltedBetaLaw r₀ a).prod (tiltedBetaLaw r₀ a))) =
      (∫ q, w r₀ q * f (ψ r₀ q) ∂μ₀) / ∫ q, w r₀ q ∂μ₀
    rw [hmap_base,
      integral_map hφ_meas.aemeasurable
        (f.continuous.comp (continuous_limitingOverlapRV r₀)).aestronglyMeasurable]
    dsimp [Function.comp]
    have hprod_eq : ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable g → (∀ q, |g q| ≤ ‖f‖ + 1) →
        ∫ q, g q ∂(μr.prod (νu.prod νu)) =
          (∫ q, w r₀ q * g q ∂μ₀) / (∫ q, w r₀ q ∂μ₀) := by
      intro g hg hg_bdd
      have hg_int : Integrable g (μr.prod (νu.prod νu)) :=
        Integrable.of_bound hg.aestronglyMeasurable (‖f‖ + 1) (ae_of_all _ hg_bdd)
      rw [integral_prod g hg_int]
      have hinner : ∀ ζ : ℝ × ℝ,
          ∫ u, g (ζ, u) ∂(νu.prod νu) =
            (∫ u, Real.exp (-a * (r₀ * u.1) + -a * (r₀ * u.2)) * g (ζ, u) ∂(μu.prod μu)) /
              ((∫ x, Real.exp (-a * (r₀ * x)) ∂μu) * (∫ y, Real.exp (-a * (r₀ * y)) ∂μu)) := by
        intro ζ
        exact integral_tilted_prod_tilted_eq μu μu (by fun_prop) (by fun_prop)
          (hint_u r₀) (hint_u r₀) (hg.comp (measurable_const.prodMk measurable_id))
          (‖f‖ + 1) (fun u ↦ hg_bdd (ζ, u))
      simp_rw [hinner, integral_div]
      have hw_prod_int : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ w r₀ q) μ₀ := by
        refine Integrable.of_bound (by fun_prop) (Real.exp (2 * |a * r₀|)) ?_
        filter_upwards [hae_u] with q ⟨hu₁, hu₂⟩
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have h1 : -a * r₀ * (q.2.1 + q.2.2) = -(a * r₀) * q.2.1 + -(a * r₀) * q.2.2 := by ring
        have h2 : -(a * r₀) * q.2.1 ≤ |a * r₀| := by
          calc -(a * r₀) * q.2.1 ≤ |-(a * r₀) * q.2.1| := le_abs_self _
            _ = |a * r₀| * q.2.1 := by rw [abs_mul, abs_neg, abs_of_pos hu₁.1]
            _ ≤ |a * r₀| * 1 := mul_le_mul_of_nonneg_left hu₁.2.le (abs_nonneg _)
            _ = |a * r₀| := mul_one _
        have h3 : -(a * r₀) * q.2.2 ≤ |a * r₀| := by
          calc -(a * r₀) * q.2.2 ≤ |-(a * r₀) * q.2.2| := le_abs_self _
            _ = |a * r₀| * q.2.2 := by rw [abs_mul, abs_neg, abs_of_pos hu₂.1]
            _ ≤ |a * r₀| * 1 := mul_le_mul_of_nonneg_left hu₂.2.le (abs_nonneg _)
            _ = |a * r₀| := mul_one _
        linarith
      have hZ_denom : (∫ q, w r₀ q ∂μ₀) =
          (∫ x, Real.exp (-a * (r₀ * x)) ∂μu) * (∫ y, Real.exp (-a * (r₀ * y)) ∂μu) := by
        rw [integral_prod _ hw_prod_int]
        have h_in : ∀ ζ : ℝ × ℝ, ∫ u, w r₀ (ζ, u) ∂(μu.prod μu) =
            (∫ x, Real.exp (-a * (r₀ * x)) ∂μu) * (∫ y, Real.exp (-a * (r₀ * y)) ∂μu) := by
          intro ζ
          have hid : (fun u : ℝ × ℝ ↦ w r₀ (ζ, u)) =
              fun u ↦ Real.exp (-a * (r₀ * u.1)) * Real.exp (-a * (r₀ * u.2)) := by
            funext u; dsimp [w]; rw [← Real.exp_add]; congr 1; ring
          rw [hid, integral_prod _ ((hint_u r₀).mul_prod (hint_u r₀))]
          simp_rw [integral_const_mul, integral_mul_const]
        simp_rw [h_in, integral_const, probReal_univ, one_smul]
      rw [hZ_denom, integral_prod _ ((hw_prod_int.bdd_mul hg.aestronglyMeasurable
        (ae_of_all _ hg_bdd)).congr (ae_of_all _ fun _ ↦ mul_comm _ _))]
      congr 1
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp [w]
      congr 2
      ring
    have heta : (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        f (limitingOverlapRV r₀
          (Prod.map id (Prod.map (fun u : ℝ ↦ r₀ * u) (fun u : ℝ ↦ r₀ * u)) x))) =
        fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (ψ r₀ q) := by
      funext ⟨z, u₁, u₂⟩; rfl
    rw [heta]
    exact hprod_eq (fun q ↦ f (ψ r₀ q))
      (f.continuous.measurable.comp (by unfold ψ; fun_prop))
      (fun q ↦ (f.norm_coe_le_norm _).trans (by linarith))
  simp_rw [hrew]
  let r₀Hat : ℝ := rHatZero β J
  let B_dom : ℝ := Real.exp (2 * |a| * (|r₀Hat| + 1))
  have hw_dom : ∀ r₀ ∈ Metric.ball r₀Hat 1, ∀ᵐ q ∂μ₀, ‖w r₀ q‖ ≤ B_dom := by
    intro r₀ hr₀
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr₀
    have hr₀_abs : |r₀| ≤ |r₀Hat| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le r₀Hat], by linarith [le_abs_self r₀Hat]⟩
    filter_upwards [hae_u] with q ⟨hu₁, hu₂⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc -a * r₀ * (q.2.1 + q.2.2) ≤ |(-a * r₀ * (q.2.1 + q.2.2))| := le_abs_self _
      _ = |a| * |r₀| * (q.2.1 + q.2.2) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (add_pos hu₁.1 hu₂.1)]
      _ ≤ |a| * (|r₀Hat| + 1) * 2 := by
          have h1 : |a| * |r₀| ≤ |a| * (|r₀Hat| + 1) :=
            mul_le_mul_of_nonneg_left hr₀_abs (abs_nonneg _)
          exact mul_le_mul h1 (by linarith [hu₁.2, hu₂.2]) (by linarith [hu₁.1, hu₂.1])
            (by positivity)
      _ = 2 * |a| * (|r₀Hat| + 1) := by ring
  have hnum_tendsto :
      Tendsto (fun r₀ ↦ ∫ q, w r₀ q * f (ψ r₀ q) ∂μ₀) (𝓝 r₀Hat)
        (𝓝 (∫ q, w r₀Hat q * f (ψ r₀Hat q) ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom * ‖f‖)
      (Eventually.of_forall fun r₀ ↦ (by unfold w ψ; fun_prop))
      (?_) (integrable_const _) (?_)
    · rw [Metric.eventually_nhds_iff]
      refine ⟨1, zero_lt_one, fun r₀ hr₀ ↦ ?_⟩
      filter_upwards [hw_dom r₀ hr₀] with q hq
      rw [norm_mul]
      exact mul_le_mul hq (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    · refine Eventually.of_forall fun q ↦ ?_
      have hcont : Continuous (fun r₀ : ℝ ↦ w r₀ q * f (ψ r₀ q)) := by
        unfold w ψ limitingOverlapRV; fun_prop
      exact hcont.continuousAt
  have hden_tendsto :
      Tendsto (fun r₀ ↦ ∫ q, w r₀ q ∂μ₀) (𝓝 r₀Hat) (𝓝 (∫ q, w r₀Hat q ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom)
      (Eventually.of_forall fun r₀ ↦ (by unfold w; fun_prop))
      (?_) (integrable_const _) (?_)
    · rw [Metric.eventually_nhds_iff]
      exact ⟨1, zero_lt_one, fun r₀ hr₀ ↦ hw_dom r₀ hr₀⟩
    · refine Eventually.of_forall fun q ↦ ?_
      have hcont : Continuous (fun r₀ : ℝ ↦ w r₀ q) := by unfold w; fun_prop
      exact hcont.continuousAt
  have hden_pos : 0 < ∫ q, w r₀Hat q ∂μ₀ := by
    refine integral_exp_pos ?_
    refine Integrable.of_bound (by fun_prop) B_dom ?_
    filter_upwards [hw_dom r₀Hat (Metric.mem_ball_self zero_lt_one)] with q hq
    exact hq
  have hdiv : Tendsto (fun r₀ : ℝ ↦ (∫ q, w r₀ q * f (ψ r₀ q) ∂μ₀) / (∫ q, w r₀ q ∂μ₀))
      (𝓝 r₀Hat) (𝓝 ((∫ q, w r₀Hat q * f (ψ r₀Hat q) ∂μ₀) / (∫ q, w r₀Hat q ∂μ₀))) :=
    hnum_tendsto.div hden_tendsto hden_pos.ne'
  dsimp only [r₀Hat] at hdiv
  rw [limitingOverlapLaw, hrew (rHatZero β J)]
  exact hdiv

end LimitingOverlap

/-! ### 2. Exponential Concentration on the Optimizer Neighborhood -/

section OptimizerConcentration

/-- Map sending a unit-sphere vector `η` to its `(K + 1)`-tuple of squared-coordinate block
sums `(η₀² + η₁², ∑_{j ∈ block 1} η_j², ..., ∑_{j ∈ block K} η_j²)`. -/
def simplexBlockVec (n K : ℕ) (hK : 0 < K)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Fin (K + 1) → ℝ :=
  fun l : Fin (K + 1) ↦ ∑ j with spikeBlockMap n K hK j = l, (η.val.ofLp j) ^ 2

/-- Unfolding identity for `simplexBlockVec`. -/
theorem simplexBlockVec_def (n K : ℕ) (hK : 0 < K)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    simplexBlockVec n K hK η =
      fun l : Fin (K + 1) ↦ ∑ j with spikeBlockMap n K hK j = l, (η.val.ofLp j) ^ 2 := rfl

/-- Optimizer neighborhood `A_n = {η ∈ S^{n-1} | ∀ l, |r_l(η) - rHat_l| ≤ epsTilde}`
(`\label{lem:open}`, line 326). -/
def optimizerBlockNbhd (n K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {η | ∀ l : Fin (K + 1), |simplexBlockVec n K hK η l - rHat l| ≤ epsTilde}

/-- Unfolding identity for `optimizerBlockNbhd`. -/
theorem optimizerBlockNbhd_def (n K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ) :
    optimizerBlockNbhd n K hK rHat epsTilde =
      {η | ∀ l : Fin (K + 1), |simplexBlockVec n K hK η l - rHat l| ≤ epsTilde} := rfl

/-- `optimizerBlockNbhd` is measurable (in fact closed). -/
theorem measurableSet_optimizerBlockNbhd (n K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ) :
    MeasurableSet (optimizerBlockNbhd n K hK rHat epsTilde) := by
  have heq : optimizerBlockNbhd n K hK rHat epsTilde =
      ⋂ l : Fin (K + 1),
        {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          |simplexBlockVec n K hK η l - rHat l| ≤ epsTilde} := by
    ext η; simp [optimizerBlockNbhd]
  have hclosed : IsClosed (optimizerBlockNbhd n K hK rHat epsTilde) := by
    rw [heq]
    refine isClosed_iInter fun l ↦ ?_
    refine isClosed_le ?_ continuous_const
    unfold simplexBlockVec
    fun_prop
  exact hclosed.measurableSet

private theorem blockLevel_out_integrand_le {n K : ℕ} (hK : 0 < K) (hn : 4 * K + 2 ≤ n)
    {J β epsTilde : ℝ} (hβ : 0 < β) (hJ : 1 < J) (hepsTilde : 0 < epsTilde)
    {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0)
    {u : Fin K → ℝ} (hu : u ∈ simplexOpenRegion K)
    (h_out : ∃ j₀ : Fin (K + 1),
      epsTilde < |(dirichletChartZero K u).ofLp j₀ - simplexOptimizer β J K lamTilde j₀|) :
    (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
      Real.exp (((n : ℝ) / 2) *
        (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
          β * ∑ i : Fin K, lamTilde i.castSucc * u i)) ≤
    Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
      (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
      Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
        (simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
          dropConst β J * epsTilde ^ 2)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have h_all : ∀ j : Fin (K + 1), lamTilde j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦
    ⟨hgrid.2.2.2.1 ▸ hgrid.2.1 (Fin.le_last j), (hgrid.2.1 (Fin.zero_le j)).trans hgrid.2.2.1⟩
  have hu_pos : ∀ i : Fin K, 0 < u i := hu.1
  have hu_lt1 : ∀ i : Fin K, u i < 1 := fun i ↦ by
    have hle : u i ≤ ∑ j : Fin K, u j :=
      Finset.single_le_sum (fun j _ ↦ (hu_pos j).le) (Finset.mem_univ i)
    linarith [hu.2]
  have hpow_le : (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) ≤
      ∏ i : Fin K, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) := by
    suffices h : ∀ s : Finset (Fin K),
        (∏ i ∈ s, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) ≤
          ∏ i ∈ s, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        refine mul_le_mul ?_ ih
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu_pos j).le _)
          (Real.rpow_nonneg (hu_pos i).le _)
        refine Real.rpow_le_rpow_of_exponent_ge (hu_pos i) (hu_lt1 i).le ?_
        have hm_lo := (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
        have hdiv : (n - 2) < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
        have hnat : n - 4 * K ≤ K * ((n - 2) / K) - 2 * K := by
          have : n - 2 < K * ((n - 2) / K) + K := by
            have hcomm : K * ((n - 2) / K + 1) = K * ((n - 2) / K) + K := by ring
            omega
          omega
        have hcast : ((n - 4 * K : ℕ) : ℝ) ≤ (K : ℝ) * ((spikeBlockCard n K hK i : ℝ) - 2) := by
          have h1 : ((n - 4 * K : ℕ) : ℝ) ≤ ((K * ((n - 2) / K) : ℕ) : ℝ) - 2 * (K : ℝ) := by
            have hsub : ((K * ((n - 2) / K) - 2 * K : ℕ) : ℝ) =
                ((K * ((n - 2) / K) : ℕ) : ℝ) - 2 * (K : ℝ) := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            have hle : ((n - 4 * K : ℕ) : ℝ) ≤ ((K * ((n - 2) / K) - 2 * K : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            linarith
          have h2 : ((K * ((n - 2) / K) : ℕ) : ℝ) ≤ (K : ℝ) * (spikeBlockCard n K hK i : ℝ) := by
            rw [Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_lo) hK_pos.le
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        linarith
  have hpow_exp :
      (∏ i : Fin K, u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ)))) =
      Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
        ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i))) := by
    have hterm : ∀ i : Fin K,
        u i ^ (((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) =
        Real.exp ((((n - 4 * K : ℕ) : ℝ) / (2 * (K : ℝ))) * Real.log (u i)) := fun i ↦ by
      rw [Real.rpow_def_of_pos (hu_pos i), mul_comm]
    simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1; field_simp [hK_ne]
  let L : ℝ := β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
    β * ∑ i : Fin K, lamTilde i.castSucc * u i
  have hL_le : |L| ≤ 2 * β * (J + J⁻¹ + 2) := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin K, u i := Finset.sum_nonneg fun i _ ↦ (hu_pos i).le
    have hsum_le1 : ∑ i : Fin K, u i ≤ 1 := hu.2.le
    have hterm1 : |β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i)| ≤ β * (J + J⁻¹) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < β * (J + J⁻¹)),
        abs_of_nonneg (by linarith)]
      have : (β * (J + J⁻¹)) * (1 - ∑ i : Fin K, u i) ≤ (β * (J + J⁻¹)) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hterm2 : |β * ∑ i : Fin K, lamTilde i.castSucc * u i| ≤ 2 * β := by
      rw [abs_mul, abs_of_pos hβ]
      calc β * |∑ i : Fin K, lamTilde i.castSucc * u i|
          ≤ β * ∑ i : Fin K, |lamTilde i.castSucc * u i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
        _ = β * ∑ i : Fin K, |lamTilde i.castSucc| * u i := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (hu_pos i)]
        _ ≤ β * ∑ i : Fin K, 2 * u i := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ.le
            exact mul_le_mul_of_nonneg_right (abs_le.mpr (h_all i.castSucc)) (hu_pos i).le
        _ = 2 * β * ∑ i : Fin K, u i := by rw [← Finset.mul_sum]; ring
        _ ≤ 2 * β := by nlinarith
    have htri := abs_add_le (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i))
      (β * ∑ i : Fin K, lamTilde i.castSucc * u i)
    have h1 : |L| ≤ β * (J + J⁻¹) + 2 * β := by dsimp [L]; linarith
    have h2 : β * (J + J⁻¹) + 2 * β ≤ 2 * β * (J + J⁻¹ + 2) := by
      have : 0 ≤ β * (J + J⁻¹) + 2 * β := by positivity
      linarith [show 2 * β * (J + J⁻¹ + 2) = 2 * (β * (J + J⁻¹) + 2 * β) by ring]
    linarith
  have hn_split : (n : ℝ) / 2 = ((n - 4 * K : ℕ) : ℝ) / 2 + 2 * (K : ℝ) := by
    have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    linarith
  have hdrop := simplexObj_sub_max_le hβ hJ hepsTilde hgrid hrHat0
    (by rw [dirichletChartZero_zero]; exact sub_nonneg.mpr hu.2.le)
    (fun i ↦ by simpa using hu.1 i)
    (sum_dirichletChartZero K u) h_out
  have hobj_eq : simplexObj β J K lamTilde (dirichletChartZero K u).ofLp =
      L + Real.log K + (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i) := by
    simp only [simplexObj_def, dirichletChartZero_zero, dirichletChartZero_succ, L]
  have hK_rpow : (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) =
      Real.exp (-(((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K) := by
    rw [Real.rpow_def_of_pos hK_pos]
    ring_nf
  calc (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) * Real.exp (((n : ℝ) / 2) * L)
      ≤ Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i))) *
          Real.exp (((n : ℝ) / 2) * L) := by
        rw [← hpow_exp]
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            ((1 / (K : ℝ)) * ∑ i : Fin K, Real.log (u i)) + ((n : ℝ) / 2) * L) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2) -
          (((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K +
          (((n - 4 * K : ℕ) : ℝ) / 2) *
            (simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
              dropConst β J * epsTilde ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hL_bound : 2 * (K : ℝ) * L ≤ 4 * (K : ℝ) * β * (J + J⁻¹ + 2) := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hL_le).2 (by positivity : 0 ≤ 2 * (K : ℝ))
          linarith
        have hdrop_mul : (((n - 4 * K : ℕ) : ℝ) / 2) *
            simplexObj β J K lamTilde (dirichletChartZero K u).ofLp ≤
            (((n - 4 * K : ℕ) : ℝ) / 2) *
              (simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
                dropConst β J * epsTilde ^ 2) :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
        have hsplit_L : ((n : ℝ) / 2) * L =
            (((n - 4 * K : ℕ) : ℝ) / 2) * L + 2 * (K : ℝ) * L := by
          rw [hn_split]; ring
        rw [hsplit_L]
        rw [hobj_eq] at hdrop_mul
        linarith
    _ = Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
          (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
          Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) *
            (simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
              dropConst β J * epsTilde ^ 2)) := by
        rw [hK_rpow, ← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- Exponential tail bound on `(diagGibbsMeasure lam β).real (optimizerBlockNbhd ...)ᶜ`
(`\label{lem:open}`, lines 344–351): if `dropConst β J * epsTilde ^ 2 > 4 * (β * ε + δ)`, then
for all sufficiently large `n` the Gibbs probability of leaving `optimizerBlockNbhd` decays
exponentially as `2 * exp(-((n : ℝ) / 2) * (dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ)))`. -/
theorem eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le
    {K : ℕ} (hK : 0 < K) {J c β ε δ epsTilde : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J) (hε : 0 < ε) (hδ : 0 < δ) (hepsTilde : 0 < epsTilde)
    {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 4 * K + 2 ≤ n) (lam : Fin n → ℝ),
        lam ⟨0, by omega⟩ = J + J⁻¹ →
        lam ⟨1, by omega⟩ = J + J⁻¹ - c / (n : ℝ) →
        (∀ r : Fin (n - 2),
          |lam ⟨r.val + 2, by omega⟩ - lamTilde (spikeBlockAssign n K hgrid.1 r).castSucc| ≤ ε) →
        (diagGibbsMeasure lam β).real
            (optimizerBlockNbhd n K hK (simplexOptimizer β J K lamTilde) epsTilde)ᶜ ≤
          2 * Real.exp (-((n : ℝ) / 2) *
            (dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ))) := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let rHat : Fin (K + 1) → ℝ := simplexOptimizer β J K lamTilde
  have hasymp_norm := tendsto_log_dirichletNormConst_div_n hK
  have hev_lb := eventually_diagFreeEnergy_blockLevel_ge hK hJ hβJ hδ hgrid hrHat0
  let U : ℕ → ℝ := fun n ↦
    ((1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) - (1 / 2) * Real.log K) +
      ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K +
      (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ) +
      (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat
  have hev_ub_err : ∀ᶠ n : ℕ in atTop,
      U n ≤ (1 / 2) * simplexObj β J K lamTilde rHat + δ / 2 := by
    have hU_lim : Tendsto U atTop (𝓝 ((1 / 2) * simplexObj β J K lamTilde rHat)) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (1 / (n : ℝ)) * Real.log (dirichletNormConst n K hK) - (1 / 2) * Real.log K)
          atTop (𝓝 0) := by
        simpa using hasymp_norm.sub_const ((1 / 2) * Real.log K)
      have h2 : Tendsto (fun n : ℕ ↦ ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 * (K : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).mul_const (Real.log K)
      have h3 : Tendsto (fun n : ℕ ↦ (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) / (n : ℝ))
          atTop (𝓝 0) :=
        (tendsto_const_nhds (x := 4 * (K : ℝ) * β * (J + J⁻¹ + 2))).div_atTop
          tendsto_natCast_atTop_atTop
      have h4 : Tendsto (fun n : ℕ ↦
          (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat)
          atTop (𝓝 ((1 / 2) * simplexObj β J K lamTilde rHat)) := by
        have hcoef : Tendsto (fun n : ℕ ↦ (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))))
            atTop (𝓝 (1 / 2)) := by
          have hsub_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (4 * (K : ℝ)) / (2 * (n : ℝ)))
              atTop (𝓝 (1 / 2 - 0)) :=
            tendsto_const_nhds.sub ((tendsto_const_nhds (x := 4 * (K : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
          rw [sub_zero] at hsub_lim
          refine hsub_lim.congr' ?_
          filter_upwards [eventually_ge_atTop (4 * K + 2)] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
          rw [hsub]
          field_simp [hn_pos.ne']
        exact hcoef.mul_const _
      simpa [U] using ((h1.add h2).add h3).add h4
    exact (hU_lim.eventually (Iio_mem_nhds (by linarith [half_pos hδ]))).mono fun _ h ↦ h.le
  have hev_c : ∀ᶠ n : ℕ in atTop, (β * |c|) / (2 * (n : ℝ)) ≤ δ / 4 := by
    have hlim : Tendsto (fun n : ℕ ↦ (β * |c|) / (2 * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := β * |c|)).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact (hlim.eventually (Iio_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  let dropVal : ℝ := dropConst β J * epsTilde ^ 2
  have hdropVal_pos : 0 < dropVal := by
    dsimp [dropVal]; have := dropConst_pos hβ hJ; positivity
  have hev_drop_rem : ∀ᶠ n : ℕ in atTop,
      (2 * (K : ℝ)) * dropVal ≤ (n : ℝ) * (β * ε) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((2 * (K : ℝ)) * dropVal) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 * (K : ℝ)) * dropVal)).div_atTop
        tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Iio_mem_nhds (mul_pos hβ hε)), eventually_ge_atTop 1]
      with n hn_lt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_le_iff₀ hn_pos).mp hn_lt.le).trans_eq (mul_comm _ _)
  filter_upwards [hev_lb, hev_ub_err, hev_c, hev_drop_rem, eventually_ge_atTop (4 * K)]
    with n hlb hub_err hc_n hdrop_rem hn4K
  intro hn lam hlam0 hlam1 hbulk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let S_comp : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (optimizerBlockNbhd n K hK rHat epsTilde)ᶜ
  have hS_meas : MeasurableSet S_comp :=
    (measurableSet_optimizerBlockNbhd n K hK rHat epsTilde).compl
  let lamDisc : Fin n → ℝ := blockLevel J lamTilde ∘ spikeBlockMap n K hK
  let Δ_disc : ℝ := ((n : ℝ) * β / 2) * (|c| / (n : ℝ) + ε)
  have hΔ_nonneg : 0 ≤ Δ_disc := by positivity
  -- Step 1: Bound the numerator integral over `S_comp` by replacing `lam` with `lamDisc`
  have h_num_eq : (diagGibbsMeasure lam β).real S_comp =
      (∫ η in S_comp, Real.exp (β * diagHamiltonian lam η.val)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) / diagPartitionFun lam β := by
    rw [Measure.real, diagGibbsMeasure_def, tilted_apply_eq_ofReal_integral' _ hS_meas,
      integral_div, ENNReal.toReal_ofReal (div_nonneg
        (setIntegral_nonneg hS_meas fun _ _ ↦ (Real.exp_pos _).le)
        (integral_nonneg fun _ ↦ (Real.exp_pos _).le))]
    rfl
  have h_num_le_disc :
      (∫ η in S_comp, Real.exp (β * diagHamiltonian lam η.val)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
      Real.exp Δ_disc *
        ∫ η in S_comp, Real.exp (β * diagHamiltonian lamDisc η.val)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_exp_diagHamiltonian (by omega) lam β).integrableOn
      ((integrable_exp_diagHamiltonian (by omega) lamDisc β).const_mul _).integrableOn
      hS_meas fun η _ ↦ ?_
    have hcoord_diff : ∀ j : Fin n, |lam j - lamDisc j| ≤ |c| / (n : ℝ) + ε := by
      intro j
      rcases j with ⟨_ | _ | r, hj⟩
      · simp only [lamDisc, Function.comp_apply, hlam0, spikeBlockMap_zero (n := n) hK (by omega),
          blockLevel_zero, sub_self, abs_zero]
        positivity
      · have h1 : (⟨1, hj⟩ : Fin n) = ⟨1, by omega⟩ := rfl
        simp only [lamDisc, Function.comp_apply, h1, hlam1,
          spikeBlockMap_one (n := n) hK (by omega),
          blockLevel_zero, sub_sub_cancel_left, abs_neg, abs_div, Nat.abs_cast]
        linarith
      · have hr : (⟨r + 2, hj⟩ : Fin n) = ⟨(⟨r, by omega⟩ : Fin (n - 2)).val + 2, by omega⟩ := rfl
        simp only [lamDisc, Function.comp_apply, hr,
          spikeBlockMap_add_two (n := n) hK ⟨r, by omega⟩,
          blockLevel_succ]
        linarith [hbulk ⟨r, by omega⟩, show (0 : ℝ) ≤ |c| / (n : ℝ) by positivity]
    have hnorm : ‖η.val‖ = 1 := by simp [mem_sphere_zero_iff_norm.mp η.property]
    have hsq1 : ∑ j : Fin n, (η.val.ofLp j) ^ 2 = 1 := by
      have hsq : ‖η.val‖ ^ 2 = ∑ j : Fin n, (η.val.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      linarith [show ‖η.val‖ ^ 2 = 1 by rw [hnorm]; norm_num]
    have hdiff : β * diagHamiltonian lam η.val - β * diagHamiltonian lamDisc η.val ≤ Δ_disc := by
      rw [← mul_sub, diagHamiltonian_def, diagHamiltonian_def,
        ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_le : ∑ j : Fin n, (lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2) ≤
          |c| / (n : ℝ) + ε := by
        calc ∑ j : Fin n, (lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2)
            ≤ ∑ j : Fin n, |lam j * (η.val.ofLp j) ^ 2 - lamDisc j * (η.val.ofLp j) ^ 2| :=
              Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ = ∑ j : Fin n, |lam j - lamDisc j| * (η.val.ofLp j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (η.val.ofLp j))]
          _ ≤ ∑ j : Fin n, (|c| / (n : ℝ) + ε) * (η.val.ofLp j) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcoord_diff j) (sq_nonneg _)
          _ = |c| / (n : ℝ) + ε := by rw [← Finset.mul_sum, hsq1, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ β * ((n : ℝ) / 2))
      have hid : β * ((n : ℝ) / 2) * (|c| / (n : ℝ) + ε) = Δ_disc := by dsimp [Δ_disc]; ring
      linarith
    calc Real.exp (β * diagHamiltonian lam η.val)
        ≤ Real.exp (Δ_disc + β * diagHamiltonian lamDisc η.val) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp Δ_disc * Real.exp (β * diagHamiltonian lamDisc η.val) := Real.exp_add _ _
  -- Step 2: Express the indicator integral on `S_comp` as a `K`-simplex Dirichlet chart integral
  let B_out : Set (Fin (K + 1) → ℝ) :=
    {r | ¬∀ l : Fin (K + 1), |r l - rHat l| ≤ epsTilde}
  have hB_open : IsOpen B_out := by
    have heq : {r : Fin (K + 1) → ℝ | ∀ l : Fin (K + 1), |r l - rHat l| ≤ epsTilde} =
        ⋂ l : Fin (K + 1), {r : Fin (K + 1) → ℝ | |r l - rHat l| ≤ epsTilde} := by
      ext r; simp
    have hclosed :
        IsClosed {r : Fin (K + 1) → ℝ | ∀ l : Fin (K + 1), |r l - rHat l| ≤ epsTilde} := by
      rw [heq]
      exact isClosed_iInter fun l ↦
        isClosed_le
          (continuous_abs.comp ((continuous_apply l).sub continuous_const)) continuous_const
    exact hclosed.isOpen_compl
  let g_out : (Fin (K + 1) → ℝ) → ℝ := fun r ↦
    B_out.indicator (fun r' ↦
      Real.exp (((n : ℝ) / 2) * (β * ∑ l : Fin (K + 1), blockLevel J lamTilde l * r' l))) r
  have hg_sm : StronglyMeasurable g_out :=
    (by fun_prop : StronglyMeasurable (fun r' : Fin (K + 1) → ℝ ↦
      Real.exp (((n : ℝ) / 2) *
        (β * ∑ l : Fin (K + 1), blockLevel J lamTilde l * r' l)))).indicator hB_open.measurableSet
  have h_ind_eq :
      (∫ η in S_comp, Real.exp (β * diagHamiltonian lamDisc η.val)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ η, g_out (simplexBlockVec n K hK η)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    by_cases hη : η ∈ S_comp
    · have hmemB : simplexBlockVec n K hK η ∈ B_out := hη
      simp only [Set.indicator_of_mem hη, g_out, Set.indicator_of_mem hmemB, lamDisc,
        diagHamiltonian_def, Function.comp_apply]
      congr 1
      have hsum : ∑ j : Fin n, blockLevel J lamTilde (spikeBlockMap n K hK j) * (η.val.ofLp j) ^ 2 =
          ∑ l : Fin (K + 1), blockLevel J lamTilde l * simplexBlockVec n K hK η l := by
        unfold simplexBlockVec
        rw [← Finset.sum_fiberwise_of_maps_to (g := spikeBlockMap n K hK) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hsum]
      ring
    · have hnotB : simplexBlockVec n K hK η ∉ B_out := hη
      simp [Set.indicator_of_notMem hη, g_out, Set.indicator_of_notMem hnotB]
  rw [h_ind_eq] at h_num_le_disc
  unfold simplexBlockVec at h_num_le_disc
  rw [integral_comp_fiberSum_sq_uniformSphereMeasure
    (surjective_spikeBlockMap hK (by omega)) (card_fiber_zero_spikeBlockMap hK (by omega)) hg_sm]
    at h_num_le_disc
  -- Step 3: Pointwise upper bound on `simplexOpenRegion K` using `simplexObj_sub_max_le`
  let M_out : ℝ := Real.exp (4 * (K : ℝ) * β * (J + J⁻¹ + 2)) *
    (K : ℝ) ^ (-(((n - 4 * K : ℕ) : ℝ) / 2)) *
    Real.exp ((((n - 4 * K : ℕ) : ℝ) / 2) * (simplexObj β J K lamTilde rHat - dropVal))
  have hM_out_pos : 0 < M_out := by positivity
  have hpt_out : ∀ u ∈ simplexOpenRegion K,
      (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
        g_out (dirichletChartZero K u) ≤ M_out := by
    intro u hu
    by_cases huB : (dirichletChartZero K u).ofLp ∈ B_out
    · simp only [g_out, Set.indicator_of_mem huB, Fin.sum_univ_succ, dirichletChartZero_zero,
        dirichletChartZero_succ, blockLevel_zero, blockLevel_succ]
      dsimp [B_out] at huB
      push Not at huB
      have hlin : (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          Real.exp (((n : ℝ) / 2) *
            (β * ((J + J⁻¹) * (1 - ∑ i : Fin K, u i) + ∑ i : Fin K, lamTilde i.castSucc * u i))) =
          (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          Real.exp (((n : ℝ) / 2) *
            (β * (J + J⁻¹) * (1 - ∑ i : Fin K, u i) +
              β * ∑ i : Fin K, lamTilde i.castSucc * u i)) := by
        congr 2; ring
      rw [hlin]
      exact blockLevel_out_integrand_le hK hn hβ hJ hepsTilde hgrid hrHat0 hu huB
    · simp only [g_out, Set.indicator_of_notMem huB, mul_zero]
      exact hM_out_pos.le
  -- Step 4: Integrate over `simplexOpenRegion K` and combine with denominator lower bound
  have hmeas_open : MeasurableSet (simplexOpenRegion K) := by
    have hpi : {u : Fin K → ℝ | ∀ i, 0 < u i} = Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ)) := by
      ext u; simp
    have hopen1 : IsOpen {u : Fin K → ℝ | ∀ i, 0 < u i} := by
      rw [hpi]
      exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
    have hcont_sum : Continuous (fun u : Fin K → ℝ ↦ ∑ i : Fin K, u i) := by fun_prop
    exact (hopen1.inter (isOpen_lt hcont_sum continuous_const)).measurableSet
  have hvol_le : volume (simplexOpenRegion K) ≤ 1 := by
    have hsub : simplexOpenRegion K ⊆ Set.univ.pi (fun _ : Fin K ↦ Set.Ioo (0 : ℝ) 1) := by
      intro u hu
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
      refine fun i ↦ ⟨hu.1 i, ?_⟩
      have hle : u i ≤ ∑ j : Fin K, u j :=
        Finset.single_le_sum (fun j _ ↦ (hu.1 j).le) (Finset.mem_univ i)
      linarith [hu.2]
    calc volume (simplexOpenRegion K)
        ≤ volume (Set.univ.pi (fun _ : Fin K ↦ Set.Ioo (0 : ℝ) 1)) := measure_mono hsub
      _ = ∏ _ : Fin K, volume (Set.Ioo (0 : ℝ) 1) := Measure.pi_pi _ _
      _ = 1 := by simp [Real.volume_Ioo]
  have hint_out_le :
      (∫ u in simplexOpenRegion K,
        (dirichletNormConst n K hK *
          ∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) •
        g_out (dirichletChartZero K u)) ≤
      dirichletNormConst n K hK * M_out := by
    have hrew_smul : (fun u : Fin K → ℝ ↦
        (dirichletNormConst n K hK *
          ∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) •
        g_out (dirichletChartZero K u)) =
        fun u ↦ dirichletNormConst n K hK *
          ((∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
            g_out (dirichletChartZero K u)) := by
      funext u; rw [smul_eq_mul]; ring
    rw [hrew_smul, integral_const_mul]
    have hnorm_pos : 0 < dirichletNormConst n K hK := by
      rw [dirichletNormConst_def]
      refine div_pos (Real.Gamma_pos_of_pos (by positivity)) (Finset.prod_pos fun i _ ↦ ?_)
      have hcard : 0 < spikeBlockCard n K hK i := by
        have hlo := (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
        have hdiv : 0 < (n - 2) / K := Nat.div_pos (by omega) hK
        exact lt_of_lt_of_le hdiv hlo
      exact Real.Gamma_pos_of_pos (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hnorm_pos.le
    have hchart_meas : Measurable (fun u : Fin K → ℝ ↦ (dirichletChartZero K u).ofLp) := by
      rw [measurable_pi_iff]
      intro j
      refine Fin.cases ?_ ?_ j
      · simp_rw [dirichletChartZero_zero]; fun_prop
      · intro i; simp_rw [dirichletChartZero_succ]; exact measurable_pi_apply i
    have hle1 : (∫ u in simplexOpenRegion K,
        (∏ i : Fin K, u i ^ ((spikeBlockCard n K hK i : ℝ) / 2 - 1)) *
          g_out (dirichletChartZero K u)) ≤
        ∫ _ in simplexOpenRegion K, M_out := by
      refine setIntegral_mono_on ?_ ?_ hmeas_open hpt_out
      · refine IntegrableOn.of_bound
          (lt_of_le_of_lt hvol_le ENNReal.one_lt_top) ?_ M_out
          (ae_restrict_of_forall_mem hmeas_open fun u hu ↦ ?_)
        · exact ((Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
              (measurable_pi_apply i |>.pow_const _).aestronglyMeasurable).mul
            (hg_sm.comp_measurable hchart_meas).aestronglyMeasurable)
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _)
            (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _))]
          exact hpt_out u hu
      · exact integrableOn_const
          (hs := (lt_of_le_of_lt hvol_le ENNReal.one_lt_top).ne)
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hvol_real : volume.real (simplexOpenRegion K) ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
    nlinarith
  have hZ_lam_pos : 0 < diagPartitionFun lam β := diagPartitionFun_pos (by omega) lam β
  have hZ_disc_pos : 0 < diagPartitionFun lamDisc β := diagPartitionFun_pos (by omega) lamDisc β
  have hdisc := abs_diagFreeEnergy_sub_blockLevel_le hK (by omega : K + 2 ≤ n) hβ hε.le
    hlam0 hlam1 hbulk
  have hZ_lo : Real.exp (-Δ_disc) * diagPartitionFun lamDisc β ≤ diagPartitionFun lam β := by
    have h1 : diagFreeEnergy lamDisc β - Δ_disc ≤ diagFreeEnergy lam β := by
      dsimp [Δ_disc]; linarith [(abs_le.mp hdisc).1]
    rw [diagFreeEnergy_def, diagFreeEnergy_def] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_sub, Real.exp_log hZ_disc_pos, Real.exp_log hZ_lam_pos,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm] at h2
    exact h2
  have hZ_disc_lb :
      Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat - δ)) ≤
        diagPartitionFun lamDisc β := by
    rw [diagFreeEnergy_def] at hlb
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlb hn_pos.le)
    have hid : (n : ℝ) * ((1 / (n : ℝ)) * Real.log (diagPartitionFun lamDisc β)) =
        Real.log (diagPartitionFun lamDisc β) := by field_simp [hn_pos.ne']
    rw [hid, Real.exp_log hZ_disc_pos] at h1
    exact h1
  have hnorm_ub : dirichletNormConst n K hK * M_out ≤
      Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat + δ / 2 -
        ((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ)) * dropVal)) := by
    have hnorm_pos : 0 < dirichletNormConst n K hK := by
      rw [dirichletNormConst_def]
      refine div_pos (Real.Gamma_pos_of_pos (by positivity)) (Finset.prod_pos fun i _ ↦ ?_)
      have hcard : 0 < spikeBlockCard n K hK i := by
        have hlo := (card_fiber_succ_spikeBlockMap_bounds (n := n) hK (by omega) i).1
        have hdiv : 0 < (n - 2) / K := Nat.div_pos (by omega) hK
        exact lt_of_lt_of_le hdiv hlo
      exact Real.Gamma_pos_of_pos (by positivity)
    rw [← Real.exp_log (mul_pos hnorm_pos hM_out_pos)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul hnorm_pos.ne' hM_out_pos.ne']
    dsimp [M_out]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hK_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_rpow hK_pos]
    have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hcoef : -(((n - 4 * K : ℕ) : ℝ) / 2) * Real.log K =
        (n : ℝ) * (-(1 / 2 : ℝ) * Real.log K + ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K) := by
      rw [hsub]; field_simp [hn_pos.ne']; ring
    have hobj_coef : (((n - 4 * K : ℕ) : ℝ) / 2) *
        (simplexObj β J K lamTilde rHat - dropVal) =
        (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat -
          (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) := by
      field_simp [hn_pos.ne']
    rw [hcoef, hobj_coef]
    have hmul_n := mul_le_mul_of_nonneg_left hub_err hn_pos.le
    have hrew_n : (n : ℝ) * U n =
        Real.log (dirichletNormConst n K hK) +
          4 * (K : ℝ) * β * (J + J⁻¹ + 2) +
          (n : ℝ) * (-(1 / 2 : ℝ) * Real.log K + ((2 * (K : ℝ)) / (n : ℝ)) * Real.log K) +
          (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat) := by
      dsimp [U]; field_simp [hn_pos.ne']; ring
    have hdist_r : (n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat + δ / 2 -
          (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) =
        (n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat + δ / 2) -
          (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) := by ring
    have hdist_l :
        (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat -
          (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) =
        (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * simplexObj β J K lamTilde rHat) -
          (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) := by ring
    linarith
  -- Step 5: Assemble the exponential bound
  have h_quot :
      (∫ η in S_comp, Real.exp (β * diagHamiltonian lam η.val)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) / diagPartitionFun lam β ≤
      (Real.exp Δ_disc * Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat + δ / 2 -
        ((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ)) * dropVal))) /
      (Real.exp (-Δ_disc) *
        Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat - δ))) := by
    refine div_le_div₀ (by positivity)
      (h_num_le_disc.trans (mul_le_mul_of_nonneg_left (hint_out_le.trans hnorm_ub)
        (Real.exp_pos _).le))
      (by positivity)
      ((mul_le_mul_of_nonneg_left hZ_disc_lb (Real.exp_pos _).le).trans hZ_lo)
  have h_exp_simp :
      (Real.exp Δ_disc * Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat + δ / 2 -
        ((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ)) * dropVal))) /
      (Real.exp (-Δ_disc) * Real.exp ((n : ℝ) * ((1 / 2) * simplexObj β J K lamTilde rHat - δ))) =
      Real.exp (2 * Δ_disc + (n : ℝ) * ((3 / 2) * δ -
        (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [h_exp_simp] at h_quot
  have hexp_bound :
      2 * Δ_disc + (n : ℝ) * ((3 / 2) * δ - (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) ≤
      Real.log 2 - ((n : ℝ) / 2) * (dropVal - 4 * (β * ε + δ)) := by
    have h2Δ : 2 * Δ_disc = (n : ℝ) * ((β * |c|) / (n : ℝ) + β * ε) := by
      dsimp [Δ_disc]; field_simp [hn_pos.ne']
    have hc2 : (β * |c|) / (n : ℝ) ≤ δ / 2 := by
      have : (β * |c|) / (n : ℝ) = 2 * ((β * |c|) / (2 * (n : ℝ))) := by ring
      linarith
    have hsub : ((n - 4 * K : ℕ) : ℝ) = (n : ℝ) - 4 * (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hdrop_split :
        (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) =
        ((n : ℝ) / 2) * dropVal - (2 * (K : ℝ)) * dropVal := by
      rw [hsub]; field_simp [hn_pos.ne']; ring
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlin1 : 2 * Δ_disc ≤ (n : ℝ) * (δ / 2 + β * ε) := by
      rw [h2Δ]
      exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    have hlin2 : (n : ℝ) * ((3 / 2) * δ - (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) ≤
        (n : ℝ) * ((3 / 2) * δ) - ((n : ℝ) / 2) * dropVal + (n : ℝ) * (β * ε) := by
      have hid : (n : ℝ) * ((3 / 2) * δ - (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) =
          (n : ℝ) * ((3 / 2) * δ) -
            (n : ℝ) * ((((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal) := by ring
      rw [hid, hdrop_split]
      linarith
    have hlin3 : (n : ℝ) * (δ / 2 + β * ε) +
        ((n : ℝ) * ((3 / 2) * δ) - ((n : ℝ) / 2) * dropVal + (n : ℝ) * (β * ε)) =
        -((n : ℝ) / 2) * (dropVal - 4 * (β * ε + δ)) := by ring
    linarith
  calc (diagGibbsMeasure lam β).real S_comp
      = (∫ η in S_comp, Real.exp (β * diagHamiltonian lam η.val)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) / diagPartitionFun lam β := h_num_eq
    _ ≤ Real.exp (2 * Δ_disc + (n : ℝ) * ((3 / 2) * δ -
          (((n - 4 * K : ℕ) : ℝ) / (2 * (n : ℝ))) * dropVal)) := h_quot
    _ ≤ Real.exp (Real.log 2 - ((n : ℝ) / 2) * (dropVal - 4 * (β * ε + δ))) :=
        Real.exp_le_exp.mpr hexp_bound
    _ = 2 * Real.exp (-((n : ℝ) / 2) * (dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ))) := by
        rw [Real.exp_sub, Real.exp_log two_pos, div_eq_mul_inv, ← Real.exp_neg]
        dsimp [dropVal]
        ring_nf

end OptimizerConcentration

/-! ### 3. Two-Spike Conditional Factorization and Rademacher Bulk Variance -/

section TwoSpikeConditional

/-- Spike-block diagonal energy
`((m + 2) / 2) * (lam 0 * d 0 + ∑ r : Fin m, lam (r + 2) * d r.succ)`
remaining after separating the `O(1 / n)` spike-splitting term `-(c * β / 2) * (d 0 * u)`. -/
def spikeBlockDiagEnergy {m : ℕ} (lam : Fin (m + 2) → ℝ)
    (d : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ((m + 2 : ℝ) / 2) *
    (lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ)

/-- Unfolding identity for `spikeBlockDiagEnergy`. -/
theorem spikeBlockDiagEnergy_def {m : ℕ} (lam : Fin (m + 2) → ℝ)
    (d : EuclideanSpace ℝ (Fin (m + 1))) :
    spikeBlockDiagEnergy lam d =
      ((m + 2 : ℝ) / 2) *
        (lam ⟨0, by omega⟩ * d 0 + ∑ r : Fin m, lam ⟨r.val + 2, by omega⟩ * d r.succ) := rfl

/-- Exact energy decomposition on `sphereOfRadBetaDir (ζ, u, d)`: when `lam 0 = J + J⁻¹` and
`lam 1 = J + J⁻¹ - c / (m + 2)`,
`β * diagHamiltonian lam (WithLp.toLp 2 (sphereOfRadBetaDir (ζ, u, d)))` equals
`-(c * β / 2) * (d 0 * u) + β * spikeBlockDiagEnergy lam d`. -/
theorem beta_diagHamiltonian_sphereOfRadBetaDir {m : ℕ} {J c β : ℝ}
    {lam : Fin (m + 2) → ℝ}
    (hlam0 : lam ⟨0, by omega⟩ = J + J⁻¹)
    (hlam1 : lam ⟨1, by omega⟩ = J + J⁻¹ - c / ((m + 2 : ℕ) : ℝ))
    (ζ : Fin (m + 2) → ℝ) (hζ : ∀ i, ζ i = 1 ∨ ζ i = -1)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (d : EuclideanSpace ℝ (Fin (m + 1))) (hd : ∀ l, 0 ≤ d l) :
    β * diagHamiltonian lam (WithLp.toLp 2 (sphereOfRadBetaDir (ζ, u, d))) =
      -(c * β / 2) * (d 0 * u) + β * spikeBlockDiagEnergy lam d := by
  have hsq : ∀ i : Fin (m + 2),
      ((WithLp.toLp 2 (sphereOfRadBetaDir (ζ, u, d))).ofLp i) ^ 2 =
        recombineSpikeDirichlet u d i := by
    intro i
    simp only [sphereOfRadBetaDir_apply, mul_pow]
    have hζ2 : (ζ i) ^ 2 = 1 := by rcases hζ i with h | h <;> simp [h]
    have hnonneg : 0 ≤ recombineSpikeDirichlet u d i := by
      rcases i with ⟨_ | _ | r, hi⟩
      · have h0 : (⟨0, hi⟩ : Fin (m + 2)) = 0 := rfl
        rw [h0, recombineSpikeDirichlet_zero]; exact mul_nonneg (sub_nonneg.mpr hu.2) (hd 0)
      · have h1 : (⟨0 + 1, hi⟩ : Fin (m + 2)) = 1 := rfl
        rw [h1, recombineSpikeDirichlet_one]; exact mul_nonneg hu.1 (hd 0)
      · have hr : (⟨r + 2, hi⟩ : Fin (m + 2)) =
            ⟨(⟨r, by omega⟩ : Fin m).val + 2, by omega⟩ := rfl
        rw [hr, recombineSpikeDirichlet_add_two]
        exact hd _
    rw [hζ2, one_mul, Real.sq_sqrt hnonneg]
  rw [diagHamiltonian_def]
  unfold spikeBlockDiagEnergy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hsq]
  have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
  have h1_succ : Fin.succ (0 : Fin (m + 1)) = (1 : Fin (m + 2)) := rfl
  have h1 : (1 : Fin (m + 2)) = ⟨1, by omega⟩ := rfl
  have hr : ∀ r : Fin m, r.succ.succ = ⟨r.val + 2, by omega⟩ := fun r ↦ rfl
  have hsucc : ∀ r : Fin m, (⟨r.val + 1, by omega⟩ : Fin (m + 1)) = r.succ := fun _ ↦ rfl
  simp_rw [hr, recombineSpikeDirichlet_add_two, hsucc]
  rw [recombineSpikeDirichlet_zero, h1_succ, recombineSpikeDirichlet_one, h0, h1, hlam0, hlam1]
  have hm_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm_cast : (((m + 2 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
  rw [hm_cast] at hm_ne ⊢
  field_simp [hm_ne]
  ring

/-- Single-replica conditional factorization of `diagGibbsMeasure lam β`
(`\label{eq:densityfinale}`, lines 354–361): for any bounded measurable
`ψ : (Fin (m + 2) → ℝ) → ℝ`, `∫ σ, ψ (fun i ↦ σ.val.ofLp i) ∂(diagGibbsMeasure lam β)` factors
into an outer integral over `d ~ Dirichlet(1, 1/2, ..., 1/2)`, a conditional tilted `Beta(1/2, 1/2)`
integral over `u` with potential `-(c * β / 2) * (d 0 * u)`, and an independent Rademacher sign
integral over `ζ`. -/
theorem integral_diagGibbs_eq_sphereRadFactor {m : ℕ} {J c β : ℝ}
    {lam : Fin (m + 2) → ℝ}
    (hlam0 : lam ⟨0, by omega⟩ = J + J⁻¹)
    (hlam1 : lam ⟨1, by omega⟩ = J + J⁻¹ - c / ((m + 2 : ℕ) : ℝ))
    {ψ : (Fin (m + 2) → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) (C : ℝ) (hψ_bdd : ∀ x, |ψ x| ≤ C) :
    let μd : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
      dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        ψ (fun i ↦ σ.val.ofLp i) ∂(diagGibbsMeasure lam β) =
      (∫ d, Real.exp (β * spikeBlockDiagEnergy lam d) *
        (∫ u, Real.exp (-(c * β / 2) * (d 0 * u)) ∂μu) *
        (∫ u, ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
          ∂(μu.tilted (fun u ↦ -(c * β / 2) * (d 0 * u)))) ∂μd) /
      diagPartitionFun lam β := by
  intro μd μu μζ
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m + 2))) := inferInstance
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μd := isProbabilityMeasure_dirichletMeasure fun l ↦
    Fin.cases zero_lt_one (fun _ ↦ by norm_num) l
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  have hZ_pos : 0 < diagPartitionFun lam β := diagPartitionFun_pos (by omega) lam β
  have hψ_sph : Measurable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      ψ (fun i ↦ σ.val.ofLp i)) :=
    hψ_meas.comp (measurable_pi_iff.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
        continuous_subtype_val.measurable)
  have hint_tilted : Integrable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      Real.exp (β * diagHamiltonian lam σ.val) * ψ (fun i ↦ σ.val.ofLp i))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))) :=
    ((integrable_exp_diagHamiltonian (by omega) lam β).bdd_mul hψ_sph.aestronglyMeasurable
      (ae_of_all _ fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
        (hψ_bdd _).trans (le_max_left C (0 : ℝ)))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [diagGibbsMeasure_def, integral_tilted_eq _ (by fun_prop) hint_tilted]
  congr 1
  let g : (Fin (m + 2) → ℝ) → ℝ := fun x ↦
    Real.exp (β * diagHamiltonian lam (WithLp.toLp 2 x)) * ψ x
  have hg_meas : Measurable g := by
    unfold g
    refine (Real.measurable_exp.comp (measurable_const.mul
      ((continuous_diagHamiltonian lam).measurable.comp
        (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.measurable))).mul hψ_meas
  have h_lhs_eq : (∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      Real.exp (β * diagHamiltonian lam σ.val) * ψ (fun i ↦ σ.val.ofLp i)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))) =
      ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        g (fun i ↦ σ.val.ofLp i) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2))) :=
    integral_congr_ae (.of_forall fun _ ↦ rfl)
  rw [h_lhs_eq, integral_uniformSphereMeasure_eq_sphereRadFactor hg_meas.stronglyMeasurable,
    sphereRadFactor_def]
  have hae_d : ∀ᵐ d ∂μd, (∀ l : Fin (m + 1), 0 ≤ d l) ∧ ∑ l : Fin (m + 1), d l = 1 :=
    (ae_pos_dirichletMeasure.mono fun _ hd l ↦ (hd l).le).and ae_sum_eq_one_dirichletMeasure
  have hae_ζ : ∀ᵐ ζ ∂μζ, ∀ i : Fin (m + 2), ζ i = 1 ∨ ζ i = -1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval
      (fun _ : Fin (m + 2) ↦ rademacherMeasure) i).quasiMeasurePreserving.ae
      ae_rademacherMeasure
  have hae_u : ∀ᵐ u ∂μu, u ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)).mono fun _ hu ↦ Set.Ioo_subset_Icc_self hu
  have ae_fst_prod : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₂] {P : α → Prop},
      (∀ᵐ x ∂μ₁, P x) → ∀ᵐ p ∂(μ₁.prod μ₂), P p.1 := by
    intro α β _ _ μ₁ μ₂ _ P hP
    rw [ae_iff] at hP ⊢
    have hset : {p : α × β | ¬P p.1} = {x | ¬P x} ×ˢ Set.univ := by ext p; simp
    rw [hset, Measure.prod_prod, hP, zero_mul]
  have ae_snd_prod : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      {Q : β → Prop},
      (∀ᵐ y ∂μ₂, Q y) → ∀ᵐ p ∂(μ₁.prod μ₂), Q p.2 := by
    intro α β _ _ μ₁ μ₂ _ _ Q hQ
    rw [ae_iff] at hQ ⊢
    have hset : {p : α × β | ¬Q p.2} = Set.univ ×ˢ {y | ¬Q y} := by ext p; simp
    rw [hset, Measure.prod_prod, hQ, mul_zero]
  -- Swap `(μζ.prod (μu.prod μd))` to `μd.prod (μu.prod μζ)` via Fubini
  have hint_prod : Integrable (fun p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      g (sphereOfRadBetaDir p)) (μζ.prod (μu.prod μd)) := by
    let B_sph : ℝ := Real.exp (((m + 2 : ℝ) / 2) * |β| * ∑ i : Fin (m + 2), |lam i|) * max C 0
    have hae_p_all : ∀ᵐ p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1)) ∂
        (μζ.prod (μu.prod μd)),
        (∀ i : Fin (m + 2), p.1 i = 1 ∨ p.1 i = -1) ∧
          (p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
            ((∀ l : Fin (m + 1), 0 ≤ p.2.2 l) ∧ ∑ l : Fin (m + 1), p.2.2 l = 1)) :=
      (ae_fst_prod μζ (μu.prod μd) hae_ζ).and
        (ae_snd_prod μζ (μu.prod μd)
          ((ae_fst_prod μu μd hae_u).and (ae_snd_prod μu μd hae_d)))
    have hae_p : ∀ᵐ p ∂(μζ.prod (μu.prod μd)), ‖g (sphereOfRadBetaDir p)‖ ≤ B_sph := by
      filter_upwards [hae_p_all] with p ⟨hζ, hu, hd_nonneg, hd_sum⟩
      rcases p with ⟨ζ, u, d⟩
      dsimp only at hζ hu hd_nonneg hd_sum
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsq_coord : ∀ i : Fin (m + 2),
          (sphereOfRadBetaDir (ζ, u, d) i) ^ 2 = recombineSpikeDirichlet u d i := by
        intro i
        rw [sphereOfRadBetaDir_apply, mul_pow]
        have hζ2 : (ζ i) ^ 2 = 1 := by rcases hζ i with h | h <;> simp [h]
        have hnonneg : 0 ≤ recombineSpikeDirichlet u d i := by
          rcases i with ⟨_ | _ | r, hi⟩
          · have h0 : (⟨0, hi⟩ : Fin (m + 2)) = 0 := rfl
            rw [h0, recombineSpikeDirichlet_zero]
            exact mul_nonneg (sub_nonneg.mpr hu.2) (hd_nonneg 0)
          · have h1 : (⟨0 + 1, hi⟩ : Fin (m + 2)) = 1 := rfl
            rw [h1, recombineSpikeDirichlet_one]; exact mul_nonneg hu.1 (hd_nonneg 0)
          · rw [recombineSpikeDirichlet_add_two]; exact hd_nonneg _
        rw [hζ2, one_mul, Real.sq_sqrt hnonneg]
      have hcoord_le : ∀ i : Fin (m + 2), (sphereOfRadBetaDir (ζ, u, d) i) ^ 2 ≤ 1 := fun i ↦ by
        rw [hsq_coord i]
        have hnonneg : ∀ j : Fin (m + 2), 0 ≤ recombineSpikeDirichlet u d j := fun j ↦ by
          rcases j with ⟨_ | _ | r, hj⟩
          · have h0 : (⟨0, hj⟩ : Fin (m + 2)) = 0 := rfl
            rw [h0, recombineSpikeDirichlet_zero]
            exact mul_nonneg (sub_nonneg.mpr hu.2) (hd_nonneg 0)
          · have h1 : (⟨0 + 1, hj⟩ : Fin (m + 2)) = 1 := rfl
            rw [h1, recombineSpikeDirichlet_one]; exact mul_nonneg hu.1 (hd_nonneg 0)
          · rw [recombineSpikeDirichlet_add_two]; exact hd_nonneg _
        have hle := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        rw [sum_recombineSpikeDirichlet, hd_sum] at hle
        exact hle
      have hham_le : β * diagHamiltonian lam (WithLp.toLp 2 (sphereOfRadBetaDir (ζ, u, d))) ≤
          ((m + 2 : ℝ) / 2) * |β| * ∑ i : Fin (m + 2), |lam i| := by
        rw [diagHamiltonian_def]
        calc β * (((m + 2 : ℕ) : ℝ) / 2 * ∑ i : Fin (m + 2),
                lam i * (sphereOfRadBetaDir (ζ, u, d) i) ^ 2)
            ≤ |β * (((m + 2 : ℝ) / 2) * ∑ i : Fin (m + 2),
                lam i * (sphereOfRadBetaDir (ζ, u, d) i) ^ 2)| := by
              push_cast; exact le_abs_self _
          _ = ((m + 2 : ℝ) / 2) * |β| *
                |∑ i : Fin (m + 2), lam i * (sphereOfRadBetaDir (ζ, u, d) i) ^ 2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((m + 2 : ℝ) / 2))]
              ring
          _ ≤ ((m + 2 : ℝ) / 2) * |β| *
                ∑ i : Fin (m + 2), |lam i * (sphereOfRadBetaDir (ζ, u, d) i) ^ 2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ ((m + 2 : ℝ) / 2) * |β| * ∑ i : Fin (m + 2), |lam i| := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              rw [abs_mul, abs_of_nonneg (sq_nonneg (sphereOfRadBetaDir (ζ, u, d) i))]
              exact mul_le_of_le_one_right (abs_nonneg _) (hcoord_le i)
      exact mul_le_mul (Real.exp_le_exp.mpr hham_le)
        ((hψ_bdd _).trans (le_max_left _ _)) (abs_nonneg _) (Real.exp_pos _).le
    exact Integrable.of_bound (hg_meas.comp measurable_sphereOfRadBetaDir).aestronglyMeasurable
      B_sph hae_p
  change (∫ p, g (sphereOfRadBetaDir p) ∂(μζ.prod (μu.prod μd))) = _
  rw [integral_prod_symm _ hint_prod, integral_prod_symm _ hint_prod.integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [hae_d] with d ⟨hd, _⟩
  have hinner_u : (fun u : ℝ ↦
      ∫ ζ, g (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) =ᵐ[μu]
      fun u : ℝ ↦ Real.exp (β * spikeBlockDiagEnergy lam d) *
        (Real.exp (-(c * β / 2) * (d 0 * u)) * ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) := by
    filter_upwards [hae_u] with u hu
    have hae_inner : (fun ζ : Fin (m + 2) → ℝ ↦
        g (sphereOfRadBetaDir (ζ, u, d))) =ᵐ[μζ]
        fun ζ ↦ (Real.exp (β * spikeBlockDiagEnergy lam d) *
          Real.exp (-(c * β / 2) * (d 0 * u))) * ψ (sphereOfRadBetaDir (ζ, u, d)) := by
      filter_upwards [hae_ζ] with ζ hζ
      dsimp [g]
      rw [beta_diagHamiltonian_sphereOfRadBetaDir hlam0 hlam1 ζ hζ u hu d hd,
        add_comm, Real.exp_add]
    rw [integral_congr_ae hae_inner, integral_const_mul, mul_assoc]
  rw [integral_congr_ae hinner_u, integral_const_mul]
  have hint_tilt : Integrable (fun u : ℝ ↦
      Real.exp (-(c * β / 2) * (d 0 * u)) * ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) μu := by
    have hint_e : Integrable (fun u : ℝ ↦ Real.exp (-(c * β / 2) * (d 0 * u))) μu := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (|c * β / 2 * d 0|)) ?_
      filter_upwards [hae_u] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc -(c * β / 2) * (d 0 * u) ≤ |-(c * β / 2) * (d 0 * u)| := le_abs_self _
        _ = |c * β / 2 * d 0| * u := by
            rw [show -(c * β / 2) * (d 0 * u) = -(c * β / 2 * d 0) * u by ring,
              abs_mul, abs_neg, abs_of_nonneg hu.1]
        _ ≤ |c * β / 2 * d 0| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
        _ = |c * β / 2 * d 0| := mul_one _
    have hm_int : Measurable (fun u : ℝ ↦ ∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) :=
      ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
        (measurable_fst.prodMk
          (measurable_snd.prodMk
            measurable_const)))).stronglyMeasurable.integral_prod_left').measurable
    refine (hint_e.bdd_mul (c := max C 0) hm_int.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [Real.norm_eq_abs]
    have hζ_int : Integrable (fun ζ : Fin (m + 2) → ℝ ↦ ψ (sphereOfRadBetaDir (ζ, u, d))) μζ :=
      Integrable.of_bound
        ((hψ_meas.comp (measurable_sphereOfRadBetaDir.comp
          (measurable_id.prodMk
            (measurable_const.prodMk measurable_const)))).aestronglyMeasurable)
        (max C 0) (ae_of_all _ fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
    calc |∫ ζ, ψ (sphereOfRadBetaDir (ζ, u, d)) ∂μζ|
        ≤ ∫ ζ, |ψ (sphereOfRadBetaDir (ζ, u, d))| ∂μζ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin (m + 2) → ℝ, max C 0 ∂μζ :=
          integral_mono hζ_int.abs (integrable_const _)
            (fun ζ ↦ (hψ_bdd _).trans (le_max_left _ _))
      _ = max C 0 := by simp
  rw [integral_tilted_eq μu (by fun_prop) hint_tilt]
  have hZ_u_pos : 0 < ∫ y, Real.exp (-(c * β / 2) * (d 0 * y)) ∂μu := by
    refine integral_exp_pos ?_
    refine Integrable.of_bound (by fun_prop) (Real.exp (|c * β / 2 * d 0|)) ?_
    filter_upwards [hae_u] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc -(c * β / 2) * (d 0 * u) ≤ |-(c * β / 2) * (d 0 * u)| := le_abs_self _
      _ = |c * β / 2 * d 0| * u := by
          rw [show -(c * β / 2) * (d 0 * u) = -(c * β / 2 * d 0) * u by ring,
            abs_mul, abs_neg, abs_of_nonneg hu.1]
      _ ≤ |c * β / 2 * d 0| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
      _ = |c * β / 2 * d 0| := mul_one _
  rw [mul_assoc, mul_div_cancel₀ _ hZ_u_pos.ne']


end TwoSpikeConditional

end Papers.arxiv_2511_18439
