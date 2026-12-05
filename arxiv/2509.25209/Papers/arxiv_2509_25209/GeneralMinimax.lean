module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.Defs
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Minimax Global Worst-Case Error Estimates on General Unit Balls

This module formalizes the general unit-ball minimax estimates from Section 4 (Theorem 6,
lines 1131–1210) and Footnote 2 (lines 461–462) of Simon Foucart, *"Learning
the Maximum of a Hölder Function from Inexact Data"* (`arXiv:2509.25209v1`), working directly with
Mathlib's canonical `MeasureTheory.lpNorm` with respect to the normalized Haar probability measure
on the closed unit ball `Metric.closedBall (0 : E) 1`.

## Main declarations

* `Papers.arxiv_2509_25209.unitBallMeasure`,
  `Papers.arxiv_2509_25209.instIsProbabilityMeasureUnitBallMeasure`: normalized Haar probability
  measure on `Metric.closedBall (0 : E) 1`, with closed-ball and open-ball scaling API
  (`unitBallMeasure_closedBall_unit`, `unitBallMeasure_closedBall_le`,
  `unitBallMeasure_closedBall_of_subset`, `unitBallMeasure_ball_of_subset`,
  `unitBallMeasure_real_closedBall_le`, `unitBallMeasure_real_closedBall_of_subset`),
  support (`ae_mem_closedBall_unitBallMeasure`), and `L_p` / Bochner integration lemmas
  (`memLp_of_continuous_unitBallMeasure`, `integrable_of_continuous_unitBallMeasure`,
  `lpNorm_one_unitBallMeasure_eq_integral`, `lpNorm_rpow_unitBallMeasure_eq_integral`).
* `Papers.arxiv_2509_25209.maxVal_fillEnvelope_one_eq_fillDistance`: identifies `max[U]` at
  `α = 1` with `Metric.fillDistance` from `PaperLib.NumericalAnalysis.Approximation.Kernel`
  (`OR_Max_final.tex`, Footnote 2).
* `Papers.arxiv_2509_25209.integral_fillEnvelope_ge`,
  `Papers.arxiv_2509_25209.maxVal_fillEnvelope_ge_of_unitBall`: Sukharev-type volumetric lower
  bounds `(d / (d + α)) / M^{α/d} ≤ ∫ U dμ`, `(1 / 2) / M^{α/d} ≤ ∫ U dμ`, and
  `(1 / 2) / M^{α/d} ≤ max[U]` (`OR_Max_final.tex`, lines 1121 and 1188–1192).
* `Papers.arxiv_2509_25209.thmGenX`, `Papers.arxiv_2509_25209.thmGenX_witness`: two-sided
  minimax bound `min_m ε_m + (1 / 2) / M^{α/d} ≤ inf_{sites} ‖u_{0,ε}‖_{L_p(X)} ≤
  max_m ε_m + 3 / M^{α/d}` (Theorem 6) and non-degenerate witness on `Fin 2 → ℝ`.
-/

public section

open Filter Set Metric MeasureTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section UnitBallMeasure

/-- Normalized Haar measure on a finite-dimensional real normed space `E`, obtained by restricting
`MeasureTheory.Measure.addHaar` to `Metric.closedBall (0 : E) 1` and scaling so that
`unitBallMeasure E (Metric.closedBall (0 : E) 1) = 1`. -/
noncomputable def unitBallMeasure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ •
    (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1))

private lemma addHaar_closedBall_unit_ne_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (Measure.addHaar (Metric.closedBall (0 : E) 1) : ℝ≥0∞) ≠ 0 :=
  (measure_closedBall_pos Measure.addHaar (0 : E) zero_lt_one).ne'

private lemma addHaar_closedBall_unit_ne_top (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (Measure.addHaar (Metric.closedBall (0 : E) 1) : ℝ≥0∞) ≠ ∞ :=
  measure_closedBall_lt_top.ne

/-- `unitBallMeasure E` is a probability measure supported on `Metric.closedBall (0 : E) 1`. -/
instance instIsProbabilityMeasureUnitBallMeasure (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbabilityMeasure (unitBallMeasure E) where
  measure_univ := by
    simp only [unitBallMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (addHaar_closedBall_unit_ne_zero E)
      (addHaar_closedBall_unit_ne_top E)

/-- The unit ball has unit measure under `unitBallMeasure E`. -/
@[simp]
theorem unitBallMeasure_closedBall_unit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    unitBallMeasure E (Metric.closedBall (0 : E) 1) = 1 := by
  simp only [unitBallMeasure, smul_apply,
    Measure.restrict_apply measurableSet_closedBall, inter_self, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (addHaar_closedBall_unit_ne_zero E)
    (addHaar_closedBall_unit_ne_top E)

/-- Upper bound `r ^ dim E` on the normalized Haar measure of any closed ball of radius `r ≥ 0`. -/
theorem unitBallMeasure_closedBall_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    unitBallMeasure E (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
  have h1 : (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.closedBall x r) ≤
      Measure.addHaar (Metric.closedBall x r) := by
    rw [Measure.restrict_apply measurableSet_closedBall]
    exact measure_mono inter_subset_left
  calc unitBallMeasure E (Metric.closedBall x r)
      = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
          (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.closedBall x r) := rfl
    _ ≤ (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
          Measure.addHaar (Metric.closedBall x r) := by gcongr
    _ = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            Measure.addHaar (Metric.closedBall (0 : E) 1)) := by
        rw [Measure.addHaar_closedBall' Measure.addHaar x hr]
    _ = ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (addHaar_closedBall_unit_ne_zero E)
          (addHaar_closedBall_unit_ne_top E), mul_one]

/-- Exact normalized Haar measure `r ^ dim E` of a closed ball contained in the unit ball. -/
theorem unitBallMeasure_closedBall_of_subset (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hsub : Metric.closedBall x r ⊆ Metric.closedBall (0 : E) 1) :
    unitBallMeasure E (Metric.closedBall x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
  have h1 : (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.closedBall x r) =
      Measure.addHaar (Metric.closedBall x r) := by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hsub]
  calc unitBallMeasure E (Metric.closedBall x r)
      = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
          (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.closedBall x r) := rfl
    _ = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            Measure.addHaar (Metric.closedBall (0 : E) 1)) := by
        rw [h1, Measure.addHaar_closedBall' Measure.addHaar x hr]
    _ = ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (addHaar_closedBall_unit_ne_zero E)
          (addHaar_closedBall_unit_ne_top E), mul_one]

/-- Exact real-valued normalized Haar measure `r ^ dim E` of an open ball contained in the unit
ball. -/
theorem unitBallMeasure_ball_of_subset (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hsub : Metric.ball x r ⊆ Metric.closedBall (0 : E) 1) :
    (unitBallMeasure E).real (Metric.ball x r) = r ^ Module.finrank ℝ E := by
  have h1 : (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.ball x r) =
      Measure.addHaar (Metric.ball x r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub]
  have hmeas : unitBallMeasure E (Metric.ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
    calc unitBallMeasure E (Metric.ball x r)
        = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
            (Measure.addHaar.restrict (Metric.closedBall (0 : E) 1)) (Metric.ball x r) := rfl
      _ = (Measure.addHaar (Metric.closedBall (0 : E) 1))⁻¹ *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              Measure.addHaar (Metric.closedBall (0 : E) 1)) := by
          rw [h1, Measure.addHaar_ball Measure.addHaar x hr,
            ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
      _ = ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (addHaar_closedBall_unit_ne_zero E)
            (addHaar_closedBall_unit_ne_top E), mul_one]
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (pow_nonneg hr _)]

/-- Real-valued upper bound `r ^ dim E` on the normalized Haar measure of any closed ball. -/
theorem unitBallMeasure_real_closedBall_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (unitBallMeasure E).real (Metric.closedBall x r) ≤ r ^ Module.finrank ℝ E := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitBallMeasure_closedBall_le E x hr)
  rwa [ENNReal.toReal_ofReal (pow_nonneg hr _)] at h

/-- Exact real-valued normalized Haar measure `r ^ dim E` of a closed ball inside the unit
ball. -/
theorem unitBallMeasure_real_closedBall_of_subset (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hsub : Metric.closedBall x r ⊆ Metric.closedBall (0 : E) 1) :
    (unitBallMeasure E).real (Metric.closedBall x r) = r ^ Module.finrank ℝ E := by
  rw [measureReal_def, unitBallMeasure_closedBall_of_subset E hr hsub,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

/-- Almost every point with respect to `unitBallMeasure E` lies in `Metric.closedBall (0 : E) 1`. -/
theorem ae_mem_closedBall_unitBallMeasure (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∀ᵐ x ∂(unitBallMeasure E), x ∈ Metric.closedBall (0 : E) 1 := by
  rw [ae_iff, unitBallMeasure, smul_apply,
    Measure.restrict_apply' measurableSet_closedBall]
  simp only [smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero]
  right
  have hemp : {a : E | a ∉ Metric.closedBall (0 : E) 1} ∩ Metric.closedBall (0 : E) 1 = ∅ := by
    ext x; simp
  rw [hemp, measure_empty]

/-- Every continuous real-valued function belongs to `ℒ^p(unitBallMeasure E)` for all
`p ∈ [0, ∞]`. -/
theorem memLp_of_continuous_unitBallMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (unitBallMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  have hae : ∀ᵐ x ∂(unitBallMeasure E), ‖f x‖ ≤ C :=
    (ae_mem_closedBall_unitBallMeasure E).mono fun x hx ↦ hC x hx
  exact MemLp.of_bound hf.aestronglyMeasurable C hae

/-- Every continuous real-valued function is Bochner integrable with respect to
`unitBallMeasure E`. -/
theorem integrable_of_continuous_unitBallMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) :
    Integrable f (unitBallMeasure E) :=
  (memLp_one_iff_integrable).mp (memLp_of_continuous_unitBallMeasure hf 1)

/-- For a continuous nonnegative function `f`, `MeasureTheory.lpNorm f 1 (unitBallMeasure E)`
equals the Bochner integral `∫ x, f x ∂(unitBallMeasure E)`. -/
theorem lpNorm_one_unitBallMeasure_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    MeasureTheory.lpNorm f 1 (unitBallMeasure E) = ∫ x, f x ∂(unitBallMeasure E) := by
  rw [MeasureTheory.lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hf0 x)]

/-- For a continuous nonnegative function `f` and `p > 0`, the `p`-th power of
`MeasureTheory.lpNorm f (ENNReal.ofReal p) (unitBallMeasure E)` equals
`∫ x, f x ^ p ∂(unitBallMeasure E)`. -/
theorem lpNorm_rpow_unitBallMeasure_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) (unitBallMeasure E) ^ p =
      ∫ x, f x ^ p ∂(unitBallMeasure E) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hf.aestronglyMeasurable,
    hpreal, ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hf0 x)]

/-- Continuity of the zero-data upper envelope `u_{0,ε}(x) = min_m (ε_m + dist(x, x^{(m)})^α)`. -/
theorem continuous_zeroDataUpperFun {E : Type*} [MetricSpace E]
    {M : ℕ} [NeZero M] (sites : Fin M → E) (α : ℝ≥0) (ε : Fin M → ℝ≥0) :
    Continuous (zeroDataUpperFun sites α ε) := by
  have hterm : ∀ m : Fin M, Continuous (fun x : E ↦ (ε m : ℝ) + dist x (sites m) ^ (α : ℝ)) :=
    fun m ↦ continuous_const.add
      ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr α.coe_nonneg)
  have hfun : zeroDataUpperFun sites α ε =
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun m ↦ (ε m : ℝ) + dist x (sites m) ^ (α : ℝ)) := by
    ext x
    exact zeroDataUpperFun_def sites α ε x
  rw [hfun]
  have aux : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
      Continuous (fun x ↦ s.inf' hs fun m ↦ (ε m : ℝ) + dist x (sites m) ^ (α : ℝ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | cons a s _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hterm a
      · simp_rw [Finset.inf'_cons hs']
        exact (hterm a).min (ih hs')
  exact aux Finset.univ Finset.univ_nonempty

/-- Nonnegativity of the zero-data upper envelope `u_{0,ε}(x)`. -/
theorem zeroDataUpperFun_nonneg {E : Type*} [MetricSpace E]
    {M : ℕ} [NeZero M] (sites : Fin M → E) (α : ℝ≥0) (ε : Fin M → ℝ≥0) (x : E) :
    0 ≤ zeroDataUpperFun sites α ε x := by
  rw [zeroDataUpperFun_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
  exact add_nonneg (ε m).coe_nonneg (Real.rpow_nonneg dist_nonneg _)

end UnitBallMeasure

section GeneralUnitBall

/-- For `α = 1`, the supremum `max[U]` of the fill envelope on the closed unit ball equals the
scattered-data fill distance `Metric.fillDistance` of the site set in
`Metric.closedBall (0 : E) 1`. -/
theorem maxVal_fillEnvelope_one_eq_fillDistance {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : ℕ} [NeZero M] (sites : Fin M → Metric.closedBall (0 : E) 1) :
    BoundedFun.maxVal (fillBoundedFun sites zero_lt_one le_rfl) =
      Metric.fillDistance (Set.range fun m ↦ (sites m : E)) (Metric.closedBall (0 : E) 1) := by
  let g : Fin M → E := fun m ↦ (sites m : E)
  have hg_ne : (Set.range g).Nonempty := ⟨g ⟨0, NeZero.pos M⟩, ⟨0, NeZero.pos M⟩, rfl⟩
  have hinfDist : ∀ y : E,
      Metric.infDist y (Set.range g) =
        Finset.univ.inf' Finset.univ_nonempty fun m ↦ dist y (g m) := by
    intro y
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
      exact Metric.infDist_le_dist_of_mem ⟨m, rfl⟩
    · refine (Metric.le_infDist hg_ne).mpr ?_
      rintro _ ⟨m, rfl⟩
      exact Finset.inf'_le (fun k ↦ dist y (g k)) (Finset.mem_univ m)
  have hrange : Set.range (fillBoundedFun sites zero_lt_one le_rfl) =
      (fun y : E ↦ Metric.infDist y (Set.range g)) '' Metric.closedBall (0 : E) 1 := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x : E), x.2, ?_⟩
      rw [hinfDist, fillBoundedFun_apply, fillEnvelope_def]
      simp [g, Subtype.dist_eq]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [hinfDist, fillBoundedFun_apply, fillEnvelope_def]
      simp [g, Subtype.dist_eq]
  rw [BoundedFun.maxVal_def, Metric.fillDistance_def, hrange]

/-- Volumetric lower bounds on the unit-ball integral of the fill envelope `U(x) = min_m dist(x,
x^{(m)})^α`: `∫ U dμ ≥ (d / (d + α)) / M^{α/d} ≥ (1 / 2) / M^{α/d}`. -/
theorem integral_fillEnvelope_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} [NeZero M] (sites : Fin M → E) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let d := Module.finrank ℝ E
    ((d : ℝ) / ((d : ℝ) + α)) / (M : ℝ) ^ ((α : ℝ) / d) ≤
      ∫ x, fillEnvelope sites α x ∂(unitBallMeasure E) ∧
    (1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) ≤
      ∫ x, fillEnvelope sites α x ∂(unitBallMeasure E) := by
  intro d
  set μ := unitBallMeasure E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
  have hU_cont : Continuous (fillEnvelope sites α) := continuous_zeroDataUpperFun sites α 0
  have hU_nonneg : ∀ x, 0 ≤ fillEnvelope sites α x := zeroDataUpperFun_nonneg sites α 0
  have hU_int : Integrable (fillEnvelope sites α) μ :=
    integrable_of_continuous_unitBallMeasure hU_cont
  set τ : ℝ := (M : ℝ) ^ (-(α : ℝ) / d)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hM_pos _
  have htail_bound : ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      1 - (M : ℝ) * t ^ ((d : ℝ) / α) ≤ μ.real {x | t < fillEnvelope sites α x} := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hmeas_le : MeasurableSet {x | fillEnvelope sites α x ≤ t} :=
      (isClosed_le hU_cont continuous_const).measurableSet
    have hcompl : {x | t < fillEnvelope sites α x} = {x | fillEnvelope sites α x ≤ t}ᶜ := by
      ext x; simp [not_le]
    have hprob_compl : μ.real {x | fillEnvelope sites α x ≤ t}ᶜ =
        1 - μ.real {x | fillEnvelope sites α x ≤ t} := by
      have h1 := measureReal_add_measureReal_compl (μ := μ) hmeas_le
      rw [probReal_univ] at h1
      simp only [measureReal_def] at h1 ⊢
      linarith
    rw [hcompl, hprob_compl]
    have hsub : {x | fillEnvelope sites α x ≤ t} ⊆
        ⋃ m : Fin M, Metric.closedBall (sites m) (t ^ ((1 : ℝ) / α)) := by
      intro x hx
      rw [Set.mem_ofPred_eq, fillEnvelope_def, Finset.inf'_le_iff] at hx
      obtain ⟨m, _, hm⟩ := hx
      rw [mem_iUnion]
      refine ⟨m, ?_⟩
      rw [Metric.mem_closedBall]
      have hr : (dist x (sites m) ^ (α : ℝ)) ^ ((1 : ℝ) / α) ≤ t ^ ((1 : ℝ) / α) :=
        Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hm (by positivity)
      rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hr
    have hunion_le : μ.real {x | fillEnvelope sites α x ≤ t} ≤
        ∑ m : Fin M, μ.real (Metric.closedBall (sites m) (t ^ ((1 : ℝ) / α))) :=
      (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    have hball_le : ∀ m : Fin M,
        μ.real (Metric.closedBall (sites m) (t ^ ((1 : ℝ) / α))) ≤ t ^ ((d : ℝ) / α) := by
      intro m
      have hr0 : 0 ≤ t ^ ((1 : ℝ) / α) := Real.rpow_nonneg ht_pos.le _
      refine (unitBallMeasure_real_closedBall_le E (sites m) hr0).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, one_div_mul_eq_div]
    have hsum_le : μ.real {x | fillEnvelope sites α x ≤ t} ≤ (M : ℝ) * t ^ ((d : ℝ) / α) := by
      refine hunion_le.trans ((Finset.sum_le_sum fun m _ ↦ hball_le m).trans_eq ?_)
      simp
    linarith
  have hlayer : ∫ x, fillEnvelope sites α x ∂μ =
      ∫ t in Set.Ioi (0 : ℝ), μ.real {x | t < fillEnvelope sites α x} :=
    hU_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hU_nonneg)
  have hanti : Antitone (fun t : ℝ ↦ μ.real {x | t < fillEnvelope sites α x}) :=
    fun _ _ hab ↦ measureReal_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ μ.real {x | t < fillEnvelope sites α x})
      (Set.Ioi (0 : ℝ)) := by
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    have hlt := hU_int.lintegral_lt_top
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hU_nonneg)
      hU_int.aemeasurable] at hlt
    simpa [HasFiniteIntegral, Real.eNorm_ofReal_of_nonneg measureReal_nonneg,
      measureReal_def] using hlt
  have hint_Ioi_Ioc : ∫ t in Set.Ioc (0 : ℝ) τ, μ.real {x | t < fillEnvelope sites α x} ≤
      ∫ t in Set.Ioi (0 : ℝ), μ.real {x | t < fillEnvelope sites α x} := by
    have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (0 : ℝ)))]
        fun t ↦ μ.real {x | t < fillEnvelope sites α x} :=
      Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
    exact setIntegral_mono_set hint_Ioi hnonneg Ioc_subset_Ioi_self.eventuallySubset
  have hneg1 : (-1 : ℝ) < (d : ℝ) / α := by
    have : (0 : ℝ) < (d : ℝ) / α := by positivity
    linarith
  have hpoly_int : IntervalIntegrable (fun t : ℝ ↦ 1 - (M : ℝ) * t ^ ((d : ℝ) / α))
      volume 0 τ :=
    intervalIntegrable_const.sub
      ((intervalIntegral.intervalIntegrable_rpow' hneg1).const_mul _)
  have hstep1 : ∫ t in (0 : ℝ)..τ, (1 - (M : ℝ) * t ^ ((d : ℝ) / α)) ≤
      ∫ x, fillEnvelope sites α x ∂μ := by
    rw [hlayer]
    refine le_trans ?_ hint_Ioi_Ioc
    rw [intervalIntegral.integral_of_le hτ_pos.le]
    exact setIntegral_mono_on hpoly_int.1 (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc htail_bound
  have heval : ∫ t in (0 : ℝ)..τ, (1 - (M : ℝ) * t ^ ((d : ℝ) / α)) =
      ((d : ℝ) / ((d : ℝ) + α)) / (M : ℝ) ^ ((α : ℝ) / d) := by
    have hr_ne : (d : ℝ) / α + 1 ≠ 0 := by positivity
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' hneg1).const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hneg1),
      Real.zero_rpow hr_ne, sub_zero]
    have hpow : τ ^ ((d : ℝ) / α + 1) = (M : ℝ)⁻¹ * τ := by
      rw [Real.rpow_add hτ_pos, Real.rpow_one]
      congr 1
      dsimp [τ]
      rw [← Real.rpow_mul hM_pos.le]
      have hexp : -(α : ℝ) / (d : ℝ) * ((d : ℝ) / (α : ℝ)) = -1 := by
        field_simp [hd_pos.ne', hα_pos.ne']
      rw [hexp, Real.rpow_neg_one]
    rw [hpow]
    have hcancel : (M : ℝ) * ((M : ℝ)⁻¹ * τ / ((d : ℝ) / α + 1)) = τ / ((d : ℝ) / α + 1) := by
      rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    rw [hcancel]
    have hτ_eq : τ = 1 / (M : ℝ) ^ ((α : ℝ) / d) := by
      dsimp [τ]
      rw [neg_div, Real.rpow_neg hM_pos.le, one_div]
    rw [hτ_eq]
    field_simp [hα_pos.ne', hr_ne]
    ring
  have hsharp : ((d : ℝ) / ((d : ℝ) + α)) / (M : ℝ) ^ ((α : ℝ) / d) ≤
      ∫ x, fillEnvelope sites α x ∂μ := heval ▸ hstep1
  have hhalf : (1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) ≤
      ((d : ℝ) / ((d : ℝ) + α)) / (M : ℝ) ^ ((α : ℝ) / d) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hα1' : (α : ℝ) ≤ 1 := hα1
    linarith
  exact ⟨hsharp, hhalf.trans hsharp⟩

/-- Lower bound `(1 / 2) / M^{α/d} ≤ max[U]` on the unit ball `Metric.closedBall (0 : E) 1`. -/
theorem maxVal_fillEnvelope_ge_of_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} [NeZero M] (sites : Fin M → Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let d := Module.finrank ℝ E
    (1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) ≤ BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) := by
  intro d
  borelize E
  let sitesE : Fin M → E := fun m ↦ (sites m : E)
  have hint_ge := (integral_fillEnvelope_ge sitesE hα0 hα1).2
  have hae : ∀ᵐ x ∂(unitBallMeasure E),
      fillEnvelope sitesE α x ≤ BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) := by
    refine (ae_mem_closedBall_unitBallMeasure E).mono fun x hx ↦ ?_
    have hle := BoundedFun.le_maxVal (fillBoundedFun sites hα0 hα1) ⟨x, hx⟩
    rw [fillBoundedFun_apply, fillEnvelope_def] at hle
    rw [fillEnvelope_def]
    simpa only [sitesE, Subtype.dist_eq] using hle
  have hint_le : ∫ x, fillEnvelope sitesE α x ∂(unitBallMeasure E) ≤
      BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) := by
    have hmono := integral_mono_ae
      (integrable_of_continuous_unitBallMeasure (continuous_zeroDataUpperFun sitesE α 0))
      (integrable_const (BoundedFun.maxVal (fillBoundedFun sites hα0 hα1))) hae
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  exact hint_ge.trans hint_le

private lemma thmGenX_lower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} [NeZero M] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) (sites : Fin M → E) :
    let d := Module.finrank ℝ E
    let ε_min := Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    ε_min + (1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) ≤
      MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) p (unitBallMeasure E) := by
  intro d ε_min
  set μ := unitBallMeasure E
  have hp_le : MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) 1 μ ≤
      MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) p μ := by
    have hmem := memLp_of_continuous_unitBallMeasure (continuous_zeroDataUpperFun sites α ε) p
    exact ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
      (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hU_cont : Continuous (fillEnvelope sites α) := continuous_zeroDataUpperFun sites α 0
  have hU_int : Integrable (fillEnvelope sites α) μ :=
    integrable_of_continuous_unitBallMeasure hU_cont
  have hpoint : ∀ x : E, ε_min + fillEnvelope sites α x ≤ zeroDataUpperFun sites α ε x := by
    intro x
    rw [zeroDataUpperFun_def, fillEnvelope_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
    have hm_min : ε_min ≤ (ε m : ℝ) :=
      Finset.inf'_le (fun k ↦ (ε k : ℝ)) (Finset.mem_univ m)
    have hm_fill : (Finset.univ.inf' Finset.univ_nonempty
        fun k ↦ dist x (sites k) ^ (α : ℝ)) ≤ dist x (sites m) ^ (α : ℝ) :=
      Finset.inf'_le (fun k ↦ dist x (sites k) ^ (α : ℝ)) (Finset.mem_univ m)
    linarith
  have hint_le : ε_min + ∫ x, fillEnvelope sites α x ∂μ ≤
      MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) 1 μ := by
    rw [lpNorm_one_unitBallMeasure_eq_integral (continuous_zeroDataUpperFun sites α ε)
      (zeroDataUpperFun_nonneg sites α ε)]
    have hadd : ∫ x, (ε_min + fillEnvelope sites α x) ∂μ =
        ε_min + ∫ x, fillEnvelope sites α x ∂μ := by
      rw [integral_add (integrable_const ε_min) hU_int]
      simp [measureReal_def]
    rw [← hadd]
    exact integral_mono ((integrable_const ε_min).add hU_int)
      (integrable_of_continuous_unitBallMeasure (continuous_zeroDataUpperFun sites α ε)) hpoint
  have hfill := (integral_fillEnvelope_ge sites hα0 hα1).2
  linarith

private lemma thmGenX_upper (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} [NeZero M] {α : ℝ≥0} (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (p : ℝ≥0∞) :
    let d := Module.finrank ℝ E
    let ε_max := Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    ∃ sites : Fin M → E, (∀ m, sites m ∈ Metric.closedBall (0 : E) 1) ∧
      MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) p (unitBallMeasure E) ≤
        ε_max + (3 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) := by
  intro d ε_max
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  set θ : ℝ := 3 / (M : ℝ) ^ ((1 : ℝ) / d)
  have hθ_pos : 0 < θ := by positivity
  have hexists : ∃ sites : Fin M → E,
      (∀ m, sites m ∈ Metric.closedBall (0 : E) 1) ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ∃ m₀ : Fin M, dist x (sites m₀) ≤ θ := by
    by_cases hθ1 : θ ≤ 1
    · have hcard_le : ∀ S : Finset E,
          (↑S : Set E) ⊆ Metric.closedBall (0 : E) 1 →
          (↑S : Set E).Pairwise (fun a b ↦ θ < dist a b) →
          S.card ≤ M := by
        intro S hS_sub hS_sep
        have hdisj : (↑S : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x (θ / 2)) := by
          intro x hx y hy hxy
          rw [Function.onFun, Set.disjoint_left]
          intro z hzx hzy
          rw [Metric.mem_ball] at hzx hzy
          have hlt : θ < dist x y := hS_sep hx hy hxy
          have htri : dist x y ≤ dist z x + dist z y := by
            simpa [dist_comm x z] using dist_triangle x z y
          linarith
        have hsub : (⋃ x ∈ S, Metric.ball x (θ / 2)) ⊆ Metric.ball (0 : E) (1 + θ / 2) := by
          intro z hz
          simp only [mem_iUnion, exists_prop] at hz
          obtain ⟨x, hxS, hzx⟩ := hz
          rw [Metric.mem_ball] at hzx ⊢
          have hx1 : dist x 0 ≤ 1 := Metric.mem_closedBall.mp (hS_sub hxS)
          linarith [dist_triangle z x 0]
        have hmeas_union : Measure.addHaar (⋃ x ∈ S, Metric.ball x (θ / 2)) =
            ∑ x ∈ S, Measure.addHaar (Metric.ball x (θ / 2)) :=
          measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
        have hmono := measure_mono (μ := Measure.addHaar) hsub
        rw [hmeas_union] at hmono
        have hball_x : ∀ x ∈ S, Measure.addHaar (Metric.ball x (θ / 2)) =
            ENNReal.ofReal ((θ / 2) ^ d) * Measure.addHaar (Metric.ball (0 : E) 1) := fun x _ ↦
          Measure.addHaar_ball Measure.addHaar x (by positivity)
        have hball_big : Measure.addHaar (Metric.ball (0 : E) (1 + θ / 2)) =
            ENNReal.ofReal ((1 + θ / 2) ^ d) * Measure.addHaar (Metric.ball (0 : E) 1) :=
          Measure.addHaar_ball Measure.addHaar (0 : E) (by positivity)
        rw [Finset.sum_congr rfl hball_x, Finset.sum_const, nsmul_eq_mul, hball_big, ← mul_assoc]
          at hmono
        have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((θ / 2) ^ d) ≤
            ENNReal.ofReal ((1 + θ / 2) ^ d) :=
          (ENNReal.mul_le_mul_iff_left (measure_ball_pos Measure.addHaar (0 : E) zero_lt_one).ne'
            measure_ball_lt_top.ne).mp hmono
        have hofReal : ENNReal.ofReal ((S.card : ℝ) * (θ / 2) ^ d) ≤
            ENNReal.ofReal ((1 + θ / 2) ^ d) := by
          rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        have hreal : (S.card : ℝ) * (θ / 2) ^ d ≤ (1 + θ / 2) ^ d :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
        have hpow_le : (S.card : ℝ) ≤ (M : ℝ) := by
          have h1 : (S.card : ℝ) ≤ ((1 + θ / 2) / (θ / 2)) ^ d := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            exact hreal
          have hbase : (1 + θ / 2) / (θ / 2) ≤ 3 / θ := by
            rw [div_le_div_iff₀ (by positivity) hθ_pos]
            nlinarith
          refine h1.trans ((pow_le_pow_left₀ (by positivity) hbase d).trans_eq ?_)
          have h3θ : 3 / θ = (M : ℝ) ^ ((1 : ℝ) / d) := by
            dsimp [θ]
            rw [div_div_cancel₀ (by norm_num)]
          rw [h3θ, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, one_div_mul_cancel hd_ne,
            Real.rpow_one]
        exact Nat.cast_le.mp hpow_le
      classical
      let K : Finset ℕ := (Finset.range (M + 1)).filter fun k ↦
        ∃ S : Finset E, (↑S : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
          (↑S : Set E).Pairwise (fun a b ↦ θ < dist a b) ∧ S.card = k
      have hK_ne : K.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), ∅, by simp, by simp, rfl⟩⟩
      obtain ⟨hN_range, N, hN_sub, hN_sep, hN_card⟩ :=
        Finset.mem_filter.mp (Finset.max'_mem K hK_ne)
      have hN_card_le : N.card ≤ M := hN_card ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hN_range)
      have hN_cov : ∀ x ∈ Metric.closedBall (0 : E) 1, ∃ y ∈ N, dist x y ≤ θ := by
        intro x hx
        by_contra! hfar
        have hxN : x ∉ N := fun hx_mem ↦ by linarith [hfar x hx_mem, dist_self x]
        let N' := insert x N
        have hN'_sub : (↑N' : Set E) ⊆ Metric.closedBall (0 : E) 1 := by
          rw [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨hx, hN_sub⟩
        have hN'_sep : (↑N' : Set E).Pairwise (fun a b ↦ θ < dist a b) := by
          rw [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hN_sep, fun y hy _ ↦ ⟨hfar y hy, by simpa [dist_comm] using hfar y hy⟩⟩
        have hN'_card : N'.card = K.max' hK_ne + 1 := by
          simp [N', hxN, hN_card]
        have hN'_le : N'.card ≤ M := hcard_le N' hN'_sub hN'_sep
        have hmem' : K.max' hK_ne + 1 ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN'_card ▸ hN'_le)),
            N', hN'_sub, hN'_sep, hN'_card⟩
        linarith [Finset.le_max' K (K.max' hK_ne + 1) hmem']
      have hN_nonempty : N.Nonempty := by
        obtain ⟨y, hy, _⟩ := hN_cov (0 : E) (Metric.mem_closedBall_self zero_le_one)
        exact ⟨y, hy⟩
      obtain ⟨y₀, hy₀⟩ := hN_nonempty
      let sites : Fin M → E := fun m ↦
        if hm : (m : ℕ) < N.card then (N.equivFin.symm ⟨m, hm⟩ : E) else y₀
      have hsites_mem_N : ∀ m : Fin M, sites m ∈ N := by
        intro m
        dsimp [sites]
        split_ifs with hm
        · exact (N.equivFin.symm ⟨m, hm⟩).2
        · exact hy₀
      refine ⟨sites, fun m ↦ hN_sub (hsites_mem_N m), fun x hx ↦ ?_⟩
      obtain ⟨y, hyN, hxy⟩ := hN_cov x hx
      let idx := N.equivFin ⟨y, hyN⟩
      let m₀ : Fin M := ⟨idx, lt_of_lt_of_le idx.2 hN_card_le⟩
      have hsites_m₀ : sites m₀ = y := by
        simp only [sites, m₀, idx.2, ↓reduceDIte, Fin.eta]
        exact congrArg Subtype.val (N.equivFin.symm_apply_apply ⟨y, hyN⟩)
      exact ⟨m₀, hsites_m₀ ▸ hxy⟩
    · push Not at hθ1
      refine ⟨fun _ ↦ (0 : E), fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun x hx ↦ ?_⟩
      refine ⟨⟨0, NeZero.pos M⟩, ?_⟩
      rw [Metric.mem_closedBall] at hx
      linarith
  obtain ⟨sites, hsites_ball, hcover⟩ := hexists
  refine ⟨sites, hsites_ball, ?_⟩
  have hbound_on_ball : ∀ x ∈ Metric.closedBall (0 : E) 1,
      ‖zeroDataUpperFun sites α ε x‖ ≤ ε_max + (3 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) := by
    intro x hx
    rw [Real.norm_of_nonneg (zeroDataUpperFun_nonneg sites α ε x)]
    obtain ⟨m₀, hdist_le⟩ := hcover x hx
    have hu_le : zeroDataUpperFun sites α ε x ≤ (ε m₀ : ℝ) + dist x (sites m₀) ^ (α : ℝ) :=
      (upperBoundFun_le sites α ε 0 x m₀).trans_eq (by simp)
    have hε_le : (ε m₀ : ℝ) ≤ ε_max :=
      Finset.le_sup' (fun k ↦ (ε k : ℝ)) (Finset.mem_univ m₀)
    have hθ_rpow : θ ^ (α : ℝ) ≤ (3 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) := by
      dsimp [θ]
      rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_mul hM_pos.le,
        one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc (3 : ℝ) ^ (α : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 3 := Real.rpow_one 3
    have hd_rpow : dist x (sites m₀) ^ (α : ℝ) ≤ θ ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hdist_le α.coe_nonneg
    linarith
  set B := ε_max + (3 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d)
  have hB_nonneg : 0 ≤ B := by
    have h0 : (0 : ℝ) ≤ ε_max := le_trans (ε ⟨0, NeZero.pos M⟩).coe_nonneg
      (Finset.le_sup' (fun k ↦ (ε k : ℝ)) (Finset.mem_univ ⟨0, NeZero.pos M⟩))
    positivity
  have hae : ∀ᵐ x ∂(unitBallMeasure E), ‖zeroDataUpperFun sites α ε x‖ ≤ B :=
    (ae_mem_closedBall_unitBallMeasure E).mono hbound_on_ball
  have help_le : MeasureTheory.eLpNorm (zeroDataUpperFun sites α ε) p (unitBallMeasure E) ≤
      ENNReal.ofReal B := by
    calc MeasureTheory.eLpNorm (zeroDataUpperFun sites α ε) p (unitBallMeasure E)
        ≤ (unitBallMeasure E Set.univ) ^ p.toReal⁻¹ * ENNReal.ofReal B :=
          MeasureTheory.eLpNorm_le_of_ae_bound
            (continuous_zeroDataUpperFun sites α ε).aestronglyMeasurable hae
      _ = ENNReal.ofReal B := by simp [measure_univ]
  have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top help_le
  rwa [ENNReal.toReal_ofReal hB_nonneg] at hres

/-- Two-sided minimax estimate on the unit ball `Metric.closedBall (0 : E) 1` of a
finite-dimensional nontrivial real normed space `E` of dimension `d = Module.finrank ℝ E`: for
`α ∈ (0, 1]` and `p ∈ [1, ∞]`,
`min_m ε_m + (1 / 2) / M^{α/d} ≤ inf_{x^{(1)},...,x^{(M)} ∈ X} ‖u_{0,ε}‖_{L_p(X)}
≤ max_m ε_m + 3 / M^{α/d}`. -/
theorem thmGenX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} [NeZero M] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let d := Module.finrank ℝ E
    let ε_min := Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    let ε_max := Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    let S := { MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) p (unitBallMeasure E) |
      (sites : Fin M → E) (_ : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1) }
    ε_min + (1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) ≤ sInf S ∧
      sInf S ≤ ε_max + (3 : ℝ) / (M : ℝ) ^ ((α : ℝ) / d) := by
  intro d ε_min ε_max S
  have hS_ne : S.Nonempty :=
    ⟨MeasureTheory.lpNorm (zeroDataUpperFun (fun _ ↦ (0 : E)) α ε) p (unitBallMeasure E),
      fun _ ↦ (0 : E), fun _ ↦ Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨sites, _, rfl⟩
    exact MeasureTheory.lpNorm_nonneg
  refine ⟨le_csInf hS_ne ?_, ?_⟩
  · rintro _ ⟨sites, _, rfl⟩
    exact thmGenX_lower E hα0 hα1 ε hp sites
  · obtain ⟨sites, hsites, hup⟩ := thmGenX_upper E hα1 ε p
    exact (csInf_le hS_bdd ⟨sites, hsites, rfl⟩).trans hup

/-- Non-degenerate joint-hypothesis witness for `thmGenX` on `E = Fin 2 → ℝ`, `M = 4`,
`α = 1 / 2`, `ε = ![1 / 4, 1 / 8, 1 / 8, 1 / 4]`, and `p = 2`. -/
theorem thmGenX_witness :
    let E := Fin 2 → ℝ
    let α : ℝ≥0 := 1 / 2
    let ε : Fin 4 → ℝ≥0 := ![1 / 4, 1 / 8, 1 / 8, 1 / 4]
    let sites : Fin 4 → E := ![ ![1, 1], ![1, -1], ![-1, 1], ![-1, -1] ]
    let d := Module.finrank ℝ E
    let ε_min := Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    let ε_max := Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
    let S := { MeasureTheory.lpNorm (zeroDataUpperFun sites α ε) 2 (unitBallMeasure E) |
      (sites : Fin 4 → E) (_ : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1) }
    (0 < α ∧ α ≤ 1) ∧ ((1 : ℝ≥0∞) ≤ 2) ∧
      (∀ m, sites m ∈ Metric.closedBall (0 : E) 1) ∧
      (ε_min + (1 / 2 : ℝ) / (4 : ℝ) ^ ((α : ℝ) / d) ≤ sInf S ∧
        sInf S ≤ ε_max + (3 : ℝ) / (4 : ℝ) ^ ((α : ℝ) / d)) := by
  intro E α ε sites d ε_min ε_max S
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1 := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    fin_cases m <;> intro i <;> fin_cases i <;> norm_num [sites]
  exact ⟨⟨hα0, hα1⟩, hp, hsites, thmGenX E hα0 hα1 ε hp⟩

end GeneralUnitBall

end Papers.arxiv_2509_25209
