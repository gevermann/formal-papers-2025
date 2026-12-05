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

public import Papers.arxiv_2507_09808.Differentiability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Demand-Point Analytical Solutions and Three-Point Support Counterexample

Formalization of the two-demand-point analytical optimal volunteer allocation and the
three-symmetric-demand-point counterexample for the out-of-hospital cardiac arrest (OHCA)
emergency response problem in Di Yu, Shane G. Henderson, and Raghu Pasupathy,
"Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"
(`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `twoDemandIncident`, `twoDemandAlpha1`, `twoDemandAlpha2`, `twoDemandOptMeasure`:
  two-point incident arrival distribution, piecewise closed-form optimal volunteer weights across
  all three regimes of `λ₁ / λ₂` relative to `[exp(-b), exp(b)]`, and optimal Dirac-mixture
  measure.
- `twoDemandOptMeasure_mem_fixedMassMeasures`, `twoDemandOptMeasure_closedBall_real`,
  `twoDemandOptMeasure_closedBall_real_right`: feasibility in `fixedMassMeasures` and closed-ball
  mass formulas around each demand point.
- `influenceFunction_twoDemandOptMeasure_interior`, `twoDemandOptMeasure_isOptimal`,
  `ballSupport_twoDemandOptMeasure_subset`: interior-regime influence function identity and
  nonnegativity, unconditional optimality across all regimes (including `y₁ = y₂`), and inclusion
  of `ballSupport` in `{y₁, y₂}`.
- `triVertex1`, `triVertex2`, `triVertex3`, `triCentroid`, `triDemandSet`, `triIncidentMeasure`,
  `triSymmetricMeasure`: unit equilateral triangle configuration, centroid geometry, uniform
  three-point incident measure, and symmetric vertex measure.
- `influenceFunction_triSymmetricMeasure`, `empiricalSurvival_centroid_increment_mem_Ioo`,
  `influenceFunction_triSymmetricMeasure_centroid_lt_zero`,
  `exists_lt_ohcaObjective_triSymmetricMeasure`, `not_support_subset_triDemandSet_of_optimal`,
  `waalewijnDeathFunction_not_support_subset_triDemandSet`: exact influence formula on the
  equilateral triangle, rigorous rational Taylor bounds proving the negative centroid value
  `∈ (-0.0130, -0.0128)` for the empirical OHCA death curve `1 - (1 + exp(0.679 + 0.262 t))⁻¹`,
  non-optimality of the symmetric vertex allocation for all `b > 0`, and proof that no optimal
  volunteer measure has support contained in `{y₁, y₂, y₃}`.

## Source correspondence

- Section 5.1 (Theorem 9 `thm:opt2dem`, Equations `opt2Dem` and `eq:ballmeasure2Dem`, and support
  inclusion): `twoDemandIncident`, `twoDemandAlpha1`, `twoDemandAlpha2`, `twoDemandOptMeasure`,
  `twoDemandOptMeasure_mem_fixedMassMeasures`, `twoDemandOptMeasure_closedBall_real`,
  `influenceFunction_twoDemandOptMeasure_interior`, `twoDemandOptMeasure_isOptimal`,
  `ballSupport_twoDemandOptMeasure_subset`.
- Section 5.2 (three symmetric demand points, Equations `(662)`–`(663)`, empirical survival
  evaluation at centroid `o`, and `supp(μ*) ⊄ {y₁, y₂, y₃}`): `triVertex1`, `triVertex2`,
  `triVertex3`, `triCentroid`, `triDemandSet`, `triIncidentMeasure`, `triSymmetricMeasure`,
  `influenceFunction_triSymmetricMeasure`, `empiricalSurvival_centroid_increment_mem_Ioo`,
  `not_support_subset_triDemandSet_of_optimal`,
  `waalewijnDeathFunction_not_support_subset_triDemandSet`.

## Formalization Notes

None (in Section 5.2 line 664, the numerical prefactor displays `b = 1` while the sign
`h_{μ̃}(o) < 0` and conclusion `supp(μ*) ⊄ {y₁, y₂, y₃}` hold for every `b > 0`, proved in full
generality by `waalewijnDeathFunction_not_support_subset_triDemandSet`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2507_09808

/-! ### Stieltjes and Discrete-Dirac Integration Helpers -/

private lemma restrict_dirac_of_mem {S : Set Plane2} (hSm : MeasurableSet S) {y : Plane2}
    (hy : y ∈ S) : (Measure.dirac y).restrict S = Measure.dirac y := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.dirac_apply' y (hA.inter hSm),
    Measure.dirac_apply' y hA]
  by_cases hyA : y ∈ A <;> simp [hyA, hy]

private lemma setIntegral_two_dirac {S : Set Plane2} (hSm : MeasurableSet S)
    {y₁ y₂ : Plane2} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (g : Plane2 → ℝ) :
    ∫ y in S, g y ∂(ENNReal.ofReal w₁ • Measure.dirac y₁ +
      ENNReal.ofReal w₂ • Measure.dirac y₂) = w₁ * g y₁ + w₂ * g y₂ := by
  have h1 : (ENNReal.ofReal w₁ • Measure.dirac y₁).restrict S =
      ENNReal.ofReal w₁ • Measure.dirac y₁ := by
    rw [Measure.restrict_smul, restrict_dirac_of_mem hSm hy₁]
  have h2 : (ENNReal.ofReal w₂ • Measure.dirac y₂).restrict S =
      ENNReal.ofReal w₂ • Measure.dirac y₂ := by
    rw [Measure.restrict_smul, restrict_dirac_of_mem hSm hy₂]
  rw [Measure.restrict_add, h1, h2]
  have hi1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac y₁) :=
    (integrable_dirac (a := y₁) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac y₂) :=
    (integrable_dirac (a := y₂) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma setIntegral_three_dirac {S : Set Plane2} (hSm : MeasurableSet S)
    {y₁ y₂ y₃ : Plane2} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hy₃ : y₃ ∈ S)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (g : Plane2 → ℝ) :
    ∫ y in S, g y ∂(ENNReal.ofReal w₁ • Measure.dirac y₁ +
      ENNReal.ofReal w₂ • Measure.dirac y₂ + ENNReal.ofReal w₃ • Measure.dirac y₃) =
      w₁ * g y₁ + w₂ * g y₂ + w₃ * g y₃ := by
  have h12 : (ENNReal.ofReal w₁ • Measure.dirac y₁ +
      ENNReal.ofReal w₂ • Measure.dirac y₂).restrict S =
      ENNReal.ofReal w₁ • Measure.dirac y₁ + ENNReal.ofReal w₂ • Measure.dirac y₂ := by
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      restrict_dirac_of_mem hSm hy₁, restrict_dirac_of_mem hSm hy₂]
  have h3 : (ENNReal.ofReal w₃ • Measure.dirac y₃).restrict S =
      ENNReal.ofReal w₃ • Measure.dirac y₃ := by
    rw [Measure.restrict_smul, restrict_dirac_of_mem hSm hy₃]
  rw [Measure.restrict_add, h12, h3]
  have hi1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac y₁) :=
    (integrable_dirac (a := y₁) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac y₂) :=
    (integrable_dirac (a := y₂) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable g (ENNReal.ofReal w₃ • Measure.dirac y₃) :=
    (integrable_dirac (a := y₃) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃]

private lemma integral_two_step_deathMeasure (β : DeathFunction) {R : ℝ} (hR : 0 ≤ R)
    (v₁ v₂ : ℝ) {f : ℝ → ℝ} (hf1 : ∀ t ∈ Ico 0 R, f t = v₁) (hf2 : ∀ t ∈ Ici R, f t = v₂) :
    ∫ t, f t ∂β.measure = v₁ * (β R - β 0) + v₂ * (β.limitAtTop - β R) := by
  let g : ℝ → ℝ := (Ico 0 R).indicator (fun _ ↦ v₁) + (Ici R).indicator (fun _ ↦ v₂)
  have hae : f =ᵐ[β.measure] g := by
    have hpos : ∀ᵐ t ∂β.measure, 0 ≤ t := by
      rw [ae_iff]
      convert β.measure_Iio_zero using 2
      ext t; simp
    filter_upwards [hpos] with t ht0
    dsimp [g]
    rcases lt_or_ge t R with htR | htR
    · have hmem : t ∈ Ico 0 R := ⟨ht0, htR⟩
      have hnot : t ∉ Ici R := not_le.mpr htR
      simp [hmem, hnot, hf1 t hmem]
    · have hnot : t ∉ Ico 0 R := fun h ↦ not_lt_of_ge htR h.2
      have hmem : t ∈ Ici R := htR
      simp [hmem, hnot, hf2 t hmem]
  rw [integral_congr_ae hae]
  dsimp only [g, Pi.add_apply]
  have hi1 : Integrable ((Ico 0 R).indicator (fun _ ↦ v₁)) β.measure :=
    (integrable_const v₁).indicator measurableSet_Ico
  have hi2 : Integrable ((Ici R).indicator (fun _ ↦ v₂)) β.measure :=
    (integrable_const v₂).indicator measurableSet_Ici
  rw [integral_add hi1 hi2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ici, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, Measure.real, β.measure_Ico le_rfl,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hR)),
    Measure.real, β.measure_Ici hR,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (β.le_limitAtTop R))]
  ring

private lemma integral_influence_step_deathMeasure (β : DeathFunction) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (α b : ℝ) {u : ℝ → ℝ}
    (hu1 : ∀ t ∈ Ico 0 R, u t = α) (hu2 : ∀ t ∈ Ici R, u t = b) :
    ∫ t, (u t - b * (Set.Ici r).indicator 1 t) * Real.exp (- u t) ∂β.measure =
      α * Real.exp (-α) * (β R - β 0) - b * Real.exp (-α) * (β R - β r) := by
  let c₁ : ℝ := α * Real.exp (-α)
  let c₂ : ℝ := (α - b) * Real.exp (-α)
  let g : ℝ → ℝ := (Ico 0 r).indicator (fun _ ↦ c₁) + (Ico r R).indicator (fun _ ↦ c₂)
  have hae : (fun t ↦ (u t - b * (Set.Ici r).indicator 1 t) * Real.exp (- u t)) =ᵐ[β.measure]
      g := by
    have hpos : ∀ᵐ t ∂β.measure, 0 ≤ t := by
      rw [ae_iff]
      convert β.measure_Iio_zero using 2
      ext t; simp
    filter_upwards [hpos] with t ht0
    dsimp [g, c₁, c₂]
    rcases lt_or_ge t r with htr | htr
    · have hm1 : t ∈ Ico 0 r := ⟨ht0, htr⟩
      have hn2 : t ∉ Ico r R := fun h ↦ not_le_of_gt htr h.1
      have hn3 : t ∉ Ici r := not_le.mpr htr
      rw [hu1 t ⟨ht0, htr.trans_le hrR⟩]
      simp [hm1, hn2, hn3]
    · rcases lt_or_ge t R with htR | htR
      · have hn1 : t ∉ Ico 0 r := fun h ↦ not_lt_of_ge htr h.2
        have hm2 : t ∈ Ico r R := ⟨htr, htR⟩
        have hm3 : t ∈ Ici r := htr
        rw [hu1 t ⟨ht0, htR⟩]
        simp [hn1, hm2, hm3]
      · have hn1 : t ∉ Ico 0 r := fun h ↦ not_lt_of_ge (hrR.trans htR) h.2
        have hn2 : t ∉ Ico r R := fun h ↦ not_lt_of_ge htR h.2
        have hm3 : t ∈ Ici r := hrR.trans htR
        rw [hu2 t htR]
        simp [hn1, hn2, hm3]
  rw [integral_congr_ae hae]
  dsimp only [g, Pi.add_apply]
  have hi1 : Integrable ((Ico 0 r).indicator (fun _ ↦ c₁)) β.measure :=
    (integrable_const c₁).indicator measurableSet_Ico
  have hi2 : Integrable ((Ico r R).indicator (fun _ ↦ c₂)) β.measure :=
    (integrable_const c₂).indicator measurableSet_Ico
  rw [integral_add hi1 hi2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, Measure.real, β.measure_Ico le_rfl,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hr)),
    Measure.real, β.measure_Ico hr,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (β.monotone hrR))]
  dsimp [c₁, c₂]
  ring

/-! ### Section 5.1: Two Demand Points and Analytical Optimal Measure -/

/-- Incident arrival distribution `η = lam₁ δ_{y₁} + lam₂ δ_{y₂}` concentrated at two demand
points `y₁, y₂ ∈ ℝ²`. -/
noncomputable def twoDemandIncident (y₁ y₂ : Plane2) (lam₁ lam₂ : ℝ) : Measure Plane2 :=
  ENNReal.ofReal lam₁ • Measure.dirac y₁ + ENNReal.ofReal lam₂ • Measure.dirac y₂

theorem twoDemandIncident_def (y₁ y₂ : Plane2) (lam₁ lam₂ : ℝ) :
    twoDemandIncident y₁ y₂ lam₁ lam₂ =
      ENNReal.ofReal lam₁ • Measure.dirac y₁ + ENNReal.ofReal lam₂ • Measure.dirac y₂ := by rfl

@[simp]
theorem twoDemandIncident_apply (y₁ y₂ : Plane2) (lam₁ lam₂ : ℝ) (s : Set Plane2) :
    twoDemandIncident y₁ y₂ lam₁ lam₂ s =
      ENNReal.ofReal lam₁ * Measure.dirac y₁ s + ENNReal.ofReal lam₂ * Measure.dirac y₂ s := by
  simp [twoDemandIncident]

/-- Analytical optimal volunteer weight `α₁` at the first demand point `y₁`, equal to `0` when
`lam₁ / lam₂ < exp(-b)`, `b / 2 + (1 / 2) log(lam₁ / lam₂)` when
`exp(-b) ≤ lam₁ / lam₂ ≤ exp(b)`, and `b` when `exp(b) < lam₁ / lam₂`. -/
noncomputable def twoDemandAlpha1 (b lam₁ lam₂ : ℝ) : ℝ :=
  if lam₁ / lam₂ < Real.exp (-b) then 0
  else if Real.exp (-b) ≤ lam₁ / lam₂ ∧ lam₁ / lam₂ ≤ Real.exp b then
    b / 2 + (1 / 2) * Real.log (lam₁ / lam₂)
  else b

theorem twoDemandAlpha1_def (b lam₁ lam₂ : ℝ) :
    twoDemandAlpha1 b lam₁ lam₂ =
      if lam₁ / lam₂ < Real.exp (-b) then 0
      else if Real.exp (-b) ≤ lam₁ / lam₂ ∧ lam₁ / lam₂ ≤ Real.exp b then
        b / 2 + (1 / 2) * Real.log (lam₁ / lam₂)
      else b := by rfl

theorem twoDemandAlpha1_of_lt {b lam₁ lam₂ : ℝ} (h : lam₁ / lam₂ < Real.exp (-b)) :
    twoDemandAlpha1 b lam₁ lam₂ = 0 := by
  rw [twoDemandAlpha1, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

theorem twoDemandAlpha1_of_mem_Icc {b lam₁ lam₂ : ℝ} (h1 : Real.exp (-b) ≤ lam₁ / lam₂)
    (h2 : lam₁ / lam₂ ≤ Real.exp b) :
    twoDemandAlpha1 b lam₁ lam₂ = b / 2 + (1 / 2) * Real.log (lam₁ / lam₂) := by
  have hnot : ¬ (lam₁ / lam₂ < Real.exp (-b)) := not_lt_of_ge h1
  have hmid : Real.exp (-b) ≤ lam₁ / lam₂ ∧ lam₁ / lam₂ ≤ Real.exp b := ⟨h1, h2⟩
  simp [twoDemandAlpha1, hnot, hmid]

theorem twoDemandAlpha1_of_gt {b lam₁ lam₂ : ℝ} (hb : 0 ≤ b) (h : Real.exp b < lam₁ / lam₂) :
    twoDemandAlpha1 b lam₁ lam₂ = b := by
  have hle : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
  have hnot1 : ¬ (lam₁ / lam₂ < Real.exp (-b)) := not_lt_of_ge (hle.trans h.le)
  have hnot2 : ¬ (Real.exp (-b) ≤ lam₁ / lam₂ ∧ lam₁ / lam₂ ≤ Real.exp b) :=
    fun hm ↦ not_lt_of_ge hm.2 h
  simp [twoDemandAlpha1, hnot1, hnot2]

/-- Analytical optimal volunteer weight `α₂ = b - α₁` at the second demand point `y₂`. -/
noncomputable def twoDemandAlpha2 (b lam₁ lam₂ : ℝ) : ℝ :=
  b - twoDemandAlpha1 b lam₁ lam₂

theorem twoDemandAlpha2_def (b lam₁ lam₂ : ℝ) :
    twoDemandAlpha2 b lam₁ lam₂ = b - twoDemandAlpha1 b lam₁ lam₂ := by rfl

@[simp]
theorem twoDemandAlpha1_add_twoDemandAlpha2 (b lam₁ lam₂ : ℝ) :
    twoDemandAlpha1 b lam₁ lam₂ + twoDemandAlpha2 b lam₁ lam₂ = b := by
  simp [twoDemandAlpha2]

/-- Analytical optimal volunteer measure `μ* = α₁ δ_{y₁} + α₂ δ_{y₂}` for two demand points. -/
noncomputable def twoDemandOptMeasure (y₁ y₂ : Plane2) (b lam₁ lam₂ : ℝ) : Measure Plane2 :=
  ENNReal.ofReal (twoDemandAlpha1 b lam₁ lam₂) • Measure.dirac y₁ +
    ENNReal.ofReal (twoDemandAlpha2 b lam₁ lam₂) • Measure.dirac y₂

theorem twoDemandOptMeasure_def (y₁ y₂ : Plane2) (b lam₁ lam₂ : ℝ) :
    twoDemandOptMeasure y₁ y₂ b lam₁ lam₂ =
      ENNReal.ofReal (twoDemandAlpha1 b lam₁ lam₂) • Measure.dirac y₁ +
        ENNReal.ofReal (twoDemandAlpha2 b lam₁ lam₂) • Measure.dirac y₂ := by rfl

@[simp]
theorem twoDemandOptMeasure_apply (y₁ y₂ : Plane2) (b lam₁ lam₂ : ℝ) (s : Set Plane2) :
    twoDemandOptMeasure y₁ y₂ b lam₁ lam₂ s =
      ENNReal.ofReal (twoDemandAlpha1 b lam₁ lam₂) * Measure.dirac y₁ s +
        ENNReal.ofReal (twoDemandAlpha2 b lam₁ lam₂) * Measure.dirac y₂ s := by
  simp [twoDemandOptMeasure]

/-- When `0 ≤ lam₁`, `0 ≤ lam₂`, and `lam₁ + lam₂ = 1`, `twoDemandIncident y₁ y₂ lam₁ lam₂` is a
probability measure. -/
theorem twoDemandIncident_isProbabilityMeasure (y₁ y₂ : Plane2) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam : lam₁ + lam₂ = 1) :
    IsProbabilityMeasure (twoDemandIncident y₁ y₂ lam₁ lam₂) := by
  refine ⟨?_⟩
  rw [twoDemandIncident_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
    ← ENNReal.ofReal_add hlam₁ hlam₂, hlam, ENNReal.ofReal_one]

theorem isFiniteMeasure_twoDemandIncident (y₁ y₂ : Plane2) (lam₁ lam₂ : ℝ) :
    IsFiniteMeasure (twoDemandIncident y₁ y₂ lam₁ lam₂) := by
  refine ⟨?_⟩
  rw [twoDemandIncident_apply]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Both weights `twoDemandAlpha1` and `twoDemandAlpha2` lie in `[0, b]`, and
`twoDemandOptMeasure y₁ y₂ b lam₁ lam₂` belongs to
`fixedMassMeasures (closedConvexHull {y₁, y₂}) b` whenever `0 ≤ b`, `0 < lam₁`, and `0 < lam₂`. -/
theorem twoDemandOptMeasure_mem_fixedMassMeasures (y₁ y₂ : Plane2) {b lam₁ lam₂ : ℝ}
    (hb : 0 ≤ b) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    twoDemandAlpha1 b lam₁ lam₂ ∈ Set.Icc 0 b ∧
      twoDemandAlpha2 b lam₁ lam₂ ∈ Set.Icc 0 b ∧
      twoDemandOptMeasure y₁ y₂ b lam₁ lam₂ ∈
        fixedMassMeasures (closedConvexHull {y₁, y₂}) b := by
  have hq_pos : 0 < lam₁ / lam₂ := div_pos hlam₁ hlam₂
  have hα1 : twoDemandAlpha1 b lam₁ lam₂ ∈ Set.Icc 0 b := by
    rcases lt_or_ge (lam₁ / lam₂) (Real.exp (-b)) with hlt | hge
    · rw [twoDemandAlpha1_of_lt hlt]
      exact ⟨le_rfl, hb⟩
    · rcases le_or_gt (lam₁ / lam₂) (Real.exp b) with hle | hgt
      · rw [twoDemandAlpha1_of_mem_Icc hge hle]
        have hlog_lo : -b ≤ Real.log (lam₁ / lam₂) := by
          rw [← Real.log_exp (-b)]
          exact Real.log_le_log (Real.exp_pos _) hge
        have hlog_hi : Real.log (lam₁ / lam₂) ≤ b := by
          rw [← Real.log_exp b]
          exact Real.log_le_log hq_pos hle
        exact ⟨by linarith, by linarith⟩
      · rw [twoDemandAlpha1_of_gt hb hgt]
        exact ⟨hb, le_rfl⟩
  have hα2 : twoDemandAlpha2 b lam₁ lam₂ ∈ Set.Icc 0 b := by
    rw [twoDemandAlpha2_def]
    exact ⟨by linarith [hα1.2], by linarith [hα1.1]⟩
  refine ⟨hα1, hα2, ?_⟩
  rw [mem_fixedMassMeasures_iff_univ_eq hb]
  have hy₁ : y₁ ∈ closedConvexHull {y₁, y₂} :=
    subset_closedConvexHull {y₁, y₂} (mem_insert y₁ {y₂})
  have hy₂ : y₂ ∈ closedConvexHull {y₁, y₂} :=
    subset_closedConvexHull {y₁, y₂} (mem_insert_of_mem y₁ (mem_singleton y₂))
  refine ⟨?_, ?_⟩
  · rw [twoDemandOptMeasure_apply]
    simp [Measure.dirac_apply' _ (isClosed_closedConvexHull _).isOpen_compl.measurableSet,
      hy₁, hy₂]
  · rw [twoDemandOptMeasure_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      ← ENNReal.ofReal_add hα1.1 hα2.1, twoDemandAlpha1_add_twoDemandAlpha2]

private lemma two_dirac_real_apply {y₁ y₂ : Plane2} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {s : Set Plane2} (hs : MeasurableSet s) [Decidable (y₁ ∈ s)] [Decidable (y₂ ∈ s)] :
    (ENNReal.ofReal c₁ • Measure.dirac y₁ + ENNReal.ofReal c₂ • Measure.dirac y₂).real s =
      (if y₁ ∈ s then c₁ else 0) + (if y₂ ∈ s then c₂ else 0) := by
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' y₁ hs, Measure.dirac_apply' y₂ hs,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : y₁ ∈ s <;> simp [h]))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : y₂ ∈ s <;> simp [h]))]
  by_cases h1 : y₁ ∈ s <;> by_cases h2 : y₂ ∈ s <;>
    simp [h1, h2, ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂]

/-- Closed-ball mass around `y₁` under `twoDemandOptMeasure`: for `0 ≤ b`, `0 < lam₁`, `0 < lam₂`,
and `0 ≤ t`, `(twoDemandOptMeasure y₁ y₂ b lam₁ lam₂).real (Metric.closedBall y₁ t)` equals
`twoDemandAlpha1 b lam₁ lam₂` when `t < ‖y₁ - y₂‖` and `b` when `‖y₁ - y₂‖ ≤ t`. -/
theorem twoDemandOptMeasure_closedBall_real (y₁ y₂ : Plane2)
    {b lam₁ lam₂ t : ℝ} (hb : 0 ≤ b) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ht : 0 ≤ t) :
    (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂).real (Metric.closedBall y₁ t) =
      if t < ‖y₁ - y₂‖ then twoDemandAlpha1 b lam₁ lam₂ else b := by
  classical
  obtain ⟨hα1, hα2, _⟩ := twoDemandOptMeasure_mem_fixedMassMeasures y₁ y₂ hb hlam₁ hlam₂
  rw [twoDemandOptMeasure_def, two_dirac_real_apply hα1.1 hα2.1 measurableSet_closedBall]
  have hy₁ : y₁ ∈ Metric.closedBall y₁ t := Metric.mem_closedBall_self ht
  have hy₂_iff : y₂ ∈ Metric.closedBall y₁ t ↔ ‖y₁ - y₂‖ ≤ t := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  by_cases hlt : t < ‖y₁ - y₂‖
  · have hy₂ : y₂ ∉ Metric.closedBall y₁ t := mt hy₂_iff.mp (not_le.mpr hlt)
    simp [hy₁, hy₂, hlt]
  · have hy₂ : y₂ ∈ Metric.closedBall y₁ t := hy₂_iff.mpr (not_lt.mp hlt)
    simp [hy₁, hy₂, hlt, twoDemandAlpha1_add_twoDemandAlpha2]

/-- Symmetric closed-ball mass around `y₂` under `twoDemandOptMeasure`. -/
theorem twoDemandOptMeasure_closedBall_real_right (y₁ y₂ : Plane2)
    {b lam₁ lam₂ t : ℝ} (hb : 0 ≤ b) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ht : 0 ≤ t) :
    (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂).real (Metric.closedBall y₂ t) =
      if t < ‖y₁ - y₂‖ then twoDemandAlpha2 b lam₁ lam₂ else b := by
  classical
  obtain ⟨hα1, hα2, _⟩ := twoDemandOptMeasure_mem_fixedMassMeasures y₁ y₂ hb hlam₁ hlam₂
  rw [twoDemandOptMeasure_def, two_dirac_real_apply hα1.1 hα2.1 measurableSet_closedBall]
  have hy₂ : y₂ ∈ Metric.closedBall y₂ t := Metric.mem_closedBall_self ht
  have hy₁_iff : y₁ ∈ Metric.closedBall y₂ t ↔ ‖y₁ - y₂‖ ≤ t := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hlt : t < ‖y₁ - y₂‖
  · have hy₁ : y₁ ∉ Metric.closedBall y₂ t := mt hy₁_iff.mp (not_le.mpr hlt)
    simp [hy₁, hy₂, hlt]
  · have hy₁ : y₁ ∈ Metric.closedBall y₂ t := hy₁_iff.mpr (not_lt.mp hlt)
    simp [hy₁, hy₂, hlt, twoDemandAlpha1_add_twoDemandAlpha2]

/-- The closed convex hull of `{y₁, y₂}` in `ℝ²` equals the Euclidean line segment
`segment ℝ y₁ y₂`. -/
theorem closedConvexHull_pair (y₁ y₂ : Plane2) :
    closedConvexHull {y₁, y₂} = segment ℝ y₁ y₂ := by
  have hcmp : IsCompact ({y₁, y₂} : Set Plane2) :=
    ((Set.finite_singleton y₂).insert y₁).isCompact
  rw [closedConvexHull_eq_convexHull_of_isCompact hcmp, convexHull_pair]

/-- Every point `x ∈ closedConvexHull {y₁, y₂}` lies additively on the segment between `y₁` and
`y₂`: `‖x - y₁‖ + ‖x - y₂‖ = ‖y₁ - y₂‖`, and concavity of any `β : DeathFunction` yields
`0 ≤ β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0`. -/
theorem norm_add_norm_and_deathFunction_nonneg_of_mem_pair {y₁ y₂ x : Plane2}
    (hx : x ∈ closedConvexHull {y₁, y₂}) (β : DeathFunction) :
    ‖x - y₁‖ + ‖x - y₂‖ = ‖y₁ - y₂‖ ∧
      0 ≤ β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0 := by
  rw [closedConvexHull_pair, segment_eq_image] at hx
  rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  have h1 : (1 - θ) • y₁ + θ • y₂ - y₁ = θ • (y₂ - y₁) := by module
  have h2 : (1 - θ) • y₁ + θ • y₂ - y₂ = (1 - θ) • (y₁ - y₂) := by module
  have hsum : ‖(1 - θ) • y₁ + θ • y₂ - y₁‖ + ‖(1 - θ) • y₁ + θ • y₂ - y₂‖ = ‖y₁ - y₂‖ := by
    rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hθ0,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ1), norm_sub_rev y₂ y₁]
    ring
  refine ⟨hsum, ?_⟩
  have hconc := β.sub_le_sub_zero (norm_nonneg ((1 - θ) • y₁ + θ • y₂ - y₁))
    (norm_nonneg ((1 - θ) • y₁ + θ • y₂ - y₂))
  rw [hsum] at hconc
  linarith

private lemma influenceFunction_twoDemand_general (y₁ y₂ : Plane2) {b lam₁ lam₂ c₁ c₂ : ℝ}
    (hb : 0 ≤ b) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcb : c₁ + c₂ = b) (β : DeathFunction) {x : Plane2}
    (hx : x ∈ closedConvexHull {y₁, y₂}) :
    let μ := ENNReal.ofReal c₁ • Measure.dirac y₁ + ENNReal.ofReal c₂ • Measure.dirac y₂
    influenceFunction (ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β) b μ x =
      lam₁ * (c₁ * Real.exp (-c₁) * (β ‖y₁ - y₂‖ - β 0) -
          b * Real.exp (-c₁) * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) +
        lam₂ * (c₂ * Real.exp (-c₂) * (β ‖y₁ - y₂‖ - β 0) -
          b * Real.exp (-c₂) * (β ‖y₁ - y₂‖ - β ‖x - y₂‖)) := by
  classical
  intro μ
  have hη_fin : IsFiniteMeasure (twoDemandIncident y₁ y₂ lam₁ lam₂) :=
    isFiniteMeasure_twoDemandIncident y₁ y₂ lam₁ lam₂
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hSm : MeasurableSet ({y₁, y₂} : Set Plane2) :=
    ((Set.finite_singleton y₂).insert y₁).isClosed.measurableSet
  obtain ⟨hsum_norm, _⟩ := norm_add_norm_and_deathFunction_nonneg_of_mem_pair hx β
  have hr1_le : ‖x - y₁‖ ≤ ‖y₁ - y₂‖ := by linarith [norm_nonneg (x - y₂)]
  have hr2_le : ‖x - y₂‖ ≤ ‖y₁ - y₂‖ := by linarith [norm_nonneg (x - y₁)]
  rw [influenceFunction_ohcaObjective_eq {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β hb μ x,
    twoDemandIncident_def,
    setIntegral_two_dirac hSm (mem_insert y₁ {y₂}) (mem_insert_of_mem y₁ (mem_singleton y₂))
      hlam₁ hlam₂]
  have h_y1 : ∫ t, (μ.real (Metric.closedBall y₁ t) - b * (Set.Ici ‖y₁ - x‖).indicator 1 t) *
        Real.exp (- μ.real (Metric.closedBall y₁ t)) ∂β.measure =
      c₁ * Real.exp (-c₁) * (β ‖y₁ - y₂‖ - β 0) -
        b * Real.exp (-c₁) * (β ‖y₁ - y₂‖ - β ‖x - y₁‖) := by
    rw [norm_sub_rev y₁ x]
    refine integral_influence_step_deathMeasure β (norm_nonneg _) hr1_le c₁ b ?_ ?_
    · intro t ht
      dsimp [μ]
      rw [two_dirac_real_apply hc₁ hc₂ measurableSet_closedBall]
      have hy₁_in : y₁ ∈ Metric.closedBall y₁ t := Metric.mem_closedBall_self ht.1
      have hy₂_out : y₂ ∉ Metric.closedBall y₁ t := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact not_le.mpr ht.2
      simp [hy₁_in, hy₂_out]
    · intro t ht
      dsimp [μ]
      rw [two_dirac_real_apply hc₁ hc₂ measurableSet_closedBall]
      have hy₁_in : y₁ ∈ Metric.closedBall y₁ t :=
        Metric.mem_closedBall_self ((norm_nonneg _).trans ht)
      have hy₂_in : y₂ ∈ Metric.closedBall y₁ t := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact ht
      simp [hy₁_in, hy₂_in, hcb]
  have h_y2 : ∫ t, (μ.real (Metric.closedBall y₂ t) - b * (Set.Ici ‖y₂ - x‖).indicator 1 t) *
        Real.exp (- μ.real (Metric.closedBall y₂ t)) ∂β.measure =
      c₂ * Real.exp (-c₂) * (β ‖y₁ - y₂‖ - β 0) -
        b * Real.exp (-c₂) * (β ‖y₁ - y₂‖ - β ‖x - y₂‖) := by
    rw [norm_sub_rev y₂ x]
    refine integral_influence_step_deathMeasure β (norm_nonneg _) hr2_le c₂ b ?_ ?_
    · intro t ht
      dsimp [μ]
      rw [two_dirac_real_apply hc₁ hc₂ measurableSet_closedBall]
      have hy₂_in : y₂ ∈ Metric.closedBall y₂ t := Metric.mem_closedBall_self ht.1
      have hy₁_out : y₁ ∉ Metric.closedBall y₂ t := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact not_le.mpr ht.2
      simp [hy₁_out, hy₂_in]
    · intro t ht
      dsimp [μ]
      rw [two_dirac_real_apply hc₁ hc₂ measurableSet_closedBall]
      have hy₂_in : y₂ ∈ Metric.closedBall y₂ t :=
        Metric.mem_closedBall_self ((norm_nonneg _).trans ht)
      have hy₁_in : y₁ ∈ Metric.closedBall y₂ t := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact ht
      simp [hy₁_in, hy₂_in, hcb]
  rw [h_y1, h_y2]

/-- In the interior regime `exp(-b) ≤ lam₁ / lam₂ ≤ exp(b)` (for `0 ≤ b`, `0 < lam₁`, `0 < lam₂`,
and `x ∈ closedConvexHull {y₁, y₂}`), the influence function at `twoDemandOptMeasure` equals
`√(lam₁ lam₂) b exp(-b / 2) (β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0)`, which is
nonnegative. -/
theorem influenceFunction_twoDemandOptMeasure_interior (y₁ y₂ : Plane2) {b lam₁ lam₂ : ℝ}
    (hb : 0 ≤ b) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlo : Real.exp (-b) ≤ lam₁ / lam₂) (hhi : lam₁ / lam₂ ≤ Real.exp b)
    (β : DeathFunction) {x : Plane2} (hx : x ∈ closedConvexHull {y₁, y₂}) :
    influenceFunction (ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β) b
        (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) x =
      Real.sqrt (lam₁ * lam₂) * b * Real.exp (-b / 2) *
        (β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0) ∧
      0 ≤ influenceFunction (ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β) b
        (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) x := by
  obtain ⟨hα1, hα2, _⟩ := twoDemandOptMeasure_mem_fixedMassMeasures y₁ y₂ hb hlam₁ hlam₂
  have hgen := influenceFunction_twoDemand_general y₁ y₂ hb hlam₁.le hlam₂.le hα1.1 hα2.1
    (twoDemandAlpha1_add_twoDemandAlpha2 b lam₁ lam₂) β hx
  have hsqrt : Real.exp ((Real.log lam₁ + Real.log lam₂) / 2) = Real.sqrt (lam₁ * lam₂) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (mul_nonneg hlam₁.le hlam₂.le) (Real.exp_pos _).le,
      sq, ← Real.exp_add]
    have hsum : (Real.log lam₁ + Real.log lam₂) / 2 + (Real.log lam₁ + Real.log lam₂) / 2 =
        Real.log lam₁ + Real.log lam₂ := by ring
    rw [hsum, Real.exp_add, Real.exp_log hlam₁, Real.exp_log hlam₂]
  have hα1_eq := twoDemandAlpha1_of_mem_Icc hlo hhi
  have hα2_eq : twoDemandAlpha2 b lam₁ lam₂ = b / 2 - (1 / 2) * Real.log (lam₁ / lam₂) := by
    rw [twoDemandAlpha2_def, hα1_eq]; ring
  have hcoef1 : lam₁ * Real.exp (- twoDemandAlpha1 b lam₁ lam₂) =
      Real.sqrt (lam₁ * lam₂) * Real.exp (-b / 2) := by
    rw [hα1_eq, Real.log_div hlam₁.ne' hlam₂.ne']
    conv_lhs => enter [1]; rw [← Real.exp_log hlam₁]
    rw [← Real.exp_add, ← hsqrt, ← Real.exp_add]
    congr 1; ring
  have hcoef2 : lam₂ * Real.exp (- twoDemandAlpha2 b lam₁ lam₂) =
      Real.sqrt (lam₁ * lam₂) * Real.exp (-b / 2) := by
    rw [hα2_eq, Real.log_div hlam₁.ne' hlam₂.ne']
    conv_lhs => enter [1]; rw [← Real.exp_log hlam₂]
    rw [← Real.exp_add, ← hsqrt, ← Real.exp_add]
    congr 1; ring
  have hid : influenceFunction (ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β) b
        (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) x =
      Real.sqrt (lam₁ * lam₂) * b * Real.exp (-b / 2) *
        (β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0) := by
    rw [twoDemandOptMeasure_def]
    dsimp only at hgen
    rw [hgen]
    have hsum_α := twoDemandAlpha1_add_twoDemandAlpha2 b lam₁ lam₂
    calc
      lam₁ * (twoDemandAlpha1 b lam₁ lam₂ * Real.exp (-twoDemandAlpha1 b lam₁ lam₂) *
            (β ‖y₁ - y₂‖ - β 0) -
          b * Real.exp (-twoDemandAlpha1 b lam₁ lam₂) * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) +
        lam₂ * (twoDemandAlpha2 b lam₁ lam₂ * Real.exp (-twoDemandAlpha2 b lam₁ lam₂) *
            (β ‖y₁ - y₂‖ - β 0) -
          b * Real.exp (-twoDemandAlpha2 b lam₁ lam₂) * (β ‖y₁ - y₂‖ - β ‖x - y₂‖))
        = (lam₁ * Real.exp (-twoDemandAlpha1 b lam₁ lam₂)) *
            (twoDemandAlpha1 b lam₁ lam₂ * (β ‖y₁ - y₂‖ - β 0) -
              b * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) +
          (lam₂ * Real.exp (-twoDemandAlpha2 b lam₁ lam₂)) *
            (twoDemandAlpha2 b lam₁ lam₂ * (β ‖y₁ - y₂‖ - β 0) -
              b * (β ‖y₁ - y₂‖ - β ‖x - y₂‖)) := by ring
      _ = Real.sqrt (lam₁ * lam₂) * Real.exp (-b / 2) *
            ((twoDemandAlpha1 b lam₁ lam₂ + twoDemandAlpha2 b lam₁ lam₂) * (β ‖y₁ - y₂‖ - β 0) -
              b * (2 * β ‖y₁ - y₂‖ - β ‖x - y₁‖ - β ‖x - y₂‖)) := by
          rw [hcoef1, hcoef2]; ring
      _ = Real.sqrt (lam₁ * lam₂) * b * Real.exp (-b / 2) *
            (β ‖x - y₁‖ + β ‖x - y₂‖ - β ‖y₁ - y₂‖ - β 0) := by
          rw [hsum_α]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  obtain ⟨_, hconc⟩ := norm_add_norm_and_deathFunction_nonneg_of_mem_pair hx β
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb) (Real.exp_pos _).le) hconc

/-- Pointwise nonnegativity of `influenceFunction` at `twoDemandOptMeasure` across the entire
closed convex hull `closedConvexHull {y₁, y₂}` in all three parameter regimes. -/
theorem influenceFunction_twoDemandOptMeasure_nonneg (y₁ y₂ : Plane2) {b lam₁ lam₂ : ℝ}
    (hb : 0 ≤ b) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (β : DeathFunction)
    {x : Plane2} (hx : x ∈ closedConvexHull {y₁, y₂}) :
    0 ≤ influenceFunction (ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β) b
      (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) x := by
  obtain ⟨hα1, hα2, _⟩ := twoDemandOptMeasure_mem_fixedMassMeasures y₁ y₂ hb hlam₁ hlam₂
  obtain ⟨hsum_norm, hconc⟩ := norm_add_norm_and_deathFunction_nonneg_of_mem_pair hx β
  rcases lt_or_ge (lam₁ / lam₂) (Real.exp (-b)) with hlt | hge
  · have hgen := influenceFunction_twoDemand_general y₁ y₂ hb hlam₁.le hlam₂.le hα1.1 hα2.1
      (twoDemandAlpha1_add_twoDemandAlpha2 b lam₁ lam₂) β hx
    have hα1_0 := twoDemandAlpha1_of_lt hlt
    have hα2_b : twoDemandAlpha2 b lam₁ lam₂ = b := by rw [twoDemandAlpha2_def, hα1_0, sub_zero]
    rw [twoDemandOptMeasure_def]
    dsimp only at hgen
    rw [hgen, hα1_0, hα2_b, neg_zero, Real.exp_zero]
    have hlam_le : lam₁ ≤ lam₂ * Real.exp (-b) := by linarith [(div_lt_iff₀ hlam₂).mp hlt]
    have hβ_nn : 0 ≤ β ‖y₁ - y₂‖ - β ‖x - y₁‖ :=
      sub_nonneg.mpr (β.monotone (by linarith [norm_nonneg (x - y₂)]))
    have hβ_le : β ‖y₁ - y₂‖ - β ‖x - y₁‖ ≤ β ‖x - y₂‖ - β 0 := by linarith
    have hprod : lam₁ * (β ‖y₁ - y₂‖ - β ‖x - y₁‖) ≤
        (lam₂ * Real.exp (-b)) * (β ‖x - y₂‖ - β 0) :=
      mul_le_mul hlam_le hβ_le hβ_nn (by positivity)
    have hrew : lam₁ * (0 * 1 * (β ‖y₁ - y₂‖ - β 0) - b * 1 * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) +
          lam₂ * (b * Real.exp (-b) * (β ‖y₁ - y₂‖ - β 0) -
            b * Real.exp (-b) * (β ‖y₁ - y₂‖ - β ‖x - y₂‖)) =
        b * ((lam₂ * Real.exp (-b)) * (β ‖x - y₂‖ - β 0) -
          lam₁ * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) := by ring
    rw [hrew]
    exact mul_nonneg hb (sub_nonneg.mpr hprod)
  · rcases le_or_gt (lam₁ / lam₂) (Real.exp b) with hle | hgt
    · exact (influenceFunction_twoDemandOptMeasure_interior y₁ y₂ hb hlam₁ hlam₂ hge hle β hx).2
    · have hgen := influenceFunction_twoDemand_general y₁ y₂ hb hlam₁.le hlam₂.le hα1.1 hα2.1
        (twoDemandAlpha1_add_twoDemandAlpha2 b lam₁ lam₂) β hx
      have hα1_b := twoDemandAlpha1_of_gt hb hgt
      have hα2_0 : twoDemandAlpha2 b lam₁ lam₂ = 0 := by rw [twoDemandAlpha2_def, hα1_b, sub_self]
      rw [twoDemandOptMeasure_def]
      dsimp only at hgen
      rw [hgen, hα1_b, hα2_0, neg_zero, Real.exp_zero]
      have hlam_lt : lam₂ * Real.exp b < lam₁ := by linarith [(lt_div_iff₀ hlam₂).mp hgt]
      have hlam_le : lam₂ ≤ lam₁ * Real.exp (-b) := by
        have hm := mul_le_mul_of_nonneg_right hlam_lt.le (Real.exp_pos (-b)).le
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
      have hβ_nn : 0 ≤ β ‖y₁ - y₂‖ - β ‖x - y₂‖ :=
        sub_nonneg.mpr (β.monotone (by linarith [norm_nonneg (x - y₁)]))
      have hβ_le : β ‖y₁ - y₂‖ - β ‖x - y₂‖ ≤ β ‖x - y₁‖ - β 0 := by linarith
      have hprod : lam₂ * (β ‖y₁ - y₂‖ - β ‖x - y₂‖) ≤
          (lam₁ * Real.exp (-b)) * (β ‖x - y₁‖ - β 0) :=
        mul_le_mul hlam_le hβ_le hβ_nn (by positivity)
      have hrew : lam₁ * (b * Real.exp (-b) * (β ‖y₁ - y₂‖ - β 0) -
            b * Real.exp (-b) * (β ‖y₁ - y₂‖ - β ‖x - y₁‖)) +
          lam₂ * (0 * 1 * (β ‖y₁ - y₂‖ - β 0) - b * 1 * (β ‖y₁ - y₂‖ - β ‖x - y₂‖)) =
          b * ((lam₁ * Real.exp (-b)) * (β ‖x - y₁‖ - β 0) -
            lam₂ * (β ‖y₁ - y₂‖ - β ‖x - y₂‖)) := by ring
      rw [hrew]
      exact mul_nonneg hb (sub_nonneg.mpr hprod)

/-- Analytical optimality for two demand points: for any `y₁, y₂ ∈ ℝ²`, positive arrival weights
`0 < lam₁`, `0 < lam₂` with `lam₁ + lam₂ = 1`, death function `β`, total mass `0 ≤ b`, and any
feasible volunteer measure `ν ∈ fixedMassMeasures (closedConvexHull {y₁, y₂}) b`,
`twoDemandOptMeasure y₁ y₂ b lam₁ lam₂` minimizes `ohcaObjective`. -/
theorem twoDemandOptMeasure_isOptimal (y₁ y₂ : Plane2) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ = 1)
    (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    {ν : Measure Plane2} (hν : ν ∈ fixedMassMeasures (closedConvexHull {y₁, y₂}) b) :
    ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β
        (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) ≤
      ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β ν := by
  have hprob : IsProbabilityMeasure (twoDemandIncident y₁ y₂ lam₁ lam₂) :=
    twoDemandIncident_isProbabilityMeasure y₁ y₂ hlam₁.le hlam₂.le hlam
  have hμ := (twoDemandOptMeasure_mem_fixedMassMeasures y₁ y₂ hb hlam₁ hlam₂).2.2
  exact (ohcaObjective_optimal_iff_influenceFunction_nonneg {y₁, y₂} hb
    (twoDemandIncident y₁ y₂ lam₁ lam₂) β hμ).mpr
    (fun x hx ↦ influenceFunction_twoDemandOptMeasure_nonneg y₁ y₂ hb hlam₁ hlam₂ β hx) ν hν

/-- Transfer of Theorem 9 (`twoDemandOptMeasure_isOptimal`) to the ambient problem `(P₀)` over
`fixedMassMeasures univ b`. -/
theorem twoDemandOptMeasure_isOptimal_univ (y₁ y₂ : Plane2) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ = 1)
    (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b)
    {ν : Measure Plane2} (hν : ν ∈ fixedMassMeasures univ b) :
    ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β
        (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) ≤
      ohcaObjective {y₁, y₂} (twoDemandIncident y₁ y₂ lam₁ lam₂) β ν := by
  have : IsFiniteMeasure (twoDemandIncident y₁ y₂ lam₁ lam₂) :=
    isFiniteMeasure_twoDemandIncident y₁ y₂ lam₁ lam₂
  exact ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull ⟨y₁, mem_insert y₁ {y₂}⟩
    (twoDemandIncident y₁ y₂ lam₁ lam₂) β
    (fun ν' hν' ↦ twoDemandOptMeasure_isOptimal y₁ y₂ hlam₁ hlam₂ hlam β hb hν') ν hν

/-- The open-ball support of `twoDemandOptMeasure y₁ y₂ b lam₁ lam₂` is contained in the two-point
demand set `{y₁, y₂}`. -/
theorem ballSupport_twoDemandOptMeasure_subset (y₁ y₂ : Plane2) (b lam₁ lam₂ : ℝ) :
    ballSupport (closedConvexHull {y₁, y₂}) (twoDemandOptMeasure y₁ y₂ b lam₁ lam₂) ⊆
      {y₁, y₂} := by
  intro x hx
  rw [mem_ballSupport_iff] at hx
  by_contra hxnot
  have hx1 : x ≠ y₁ := by rintro rfl; exact hxnot (mem_insert _ _)
  have hx2 : x ≠ y₂ := by rintro rfl; exact hxnot (mem_insert_of_mem _ (mem_singleton _))
  let ε : ℝ := min (dist x y₁) (dist x y₂)
  have hε : 0 < ε := lt_min (dist_pos.mpr hx1) (dist_pos.mpr hx2)
  have hy1 : y₁ ∉ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_comm]; exact not_lt_of_ge (min_le_left _ _)
  have hy2 : y₂ ∉ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_comm]; exact not_lt_of_ge (min_le_right _ _)
  have hpos := hx.2 ε hε
  rw [twoDemandOptMeasure_apply, Measure.dirac_apply' y₁ Metric.isOpen_ball.measurableSet,
    Measure.dirac_apply' y₂ Metric.isOpen_ball.measurableSet] at hpos
  simp [hy1, hy2] at hpos

/-! ### Section 5.2: Three Symmetric Demand Points and Support Counterexample -/

/-- First vertex `y₁ = (0, 0)` of the unit equilateral triangle in `ℝ²`. -/
noncomputable def triVertex1 : Plane2 := WithLp.toLp 2 ![0, 0]

/-- Second vertex `y₂ = (1, 0)` of the unit equilateral triangle in `ℝ²`. -/
noncomputable def triVertex2 : Plane2 := WithLp.toLp 2 ![1, 0]

/-- Third vertex `y₃ = (1 / 2, √3 / 2)` of the unit equilateral triangle in `ℝ²`. -/
noncomputable def triVertex3 : Plane2 := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]

/-- Centroid `o = (1 / 2, 1 / (2 √3))` of the unit equilateral triangle in `ℝ²`. -/
noncomputable def triCentroid : Plane2 := WithLp.toLp 2 ![1 / 2, 1 / (2 * Real.sqrt 3)]

/-- Three-point demand set `{y₁, y₂, y₃}` at the vertices of the unit equilateral triangle. -/
noncomputable def triDemandSet : Set Plane2 := {triVertex1, triVertex2, triVertex3}

/-- Uniform three-point incident measure
`η = (1 / 3) δ_{y₁} + (1 / 3) δ_{y₂} + (1 / 3) δ_{y₃}`. -/
noncomputable def triIncidentMeasure : Measure Plane2 :=
  ENNReal.ofReal (1 / 3) • Measure.dirac triVertex1 +
    ENNReal.ofReal (1 / 3) • Measure.dirac triVertex2 +
    ENNReal.ofReal (1 / 3) • Measure.dirac triVertex3

/-- Symmetric three-vertex volunteer measure `μ̃ = (b / 3) (δ_{y₁} + δ_{y₂} + δ_{y₃})`. -/
noncomputable def triSymmetricMeasure (b : ℝ) : Measure Plane2 :=
  ENNReal.ofReal (b / 3) • Measure.dirac triVertex1 +
    ENNReal.ofReal (b / 3) • Measure.dirac triVertex2 +
    ENNReal.ofReal (b / 3) • Measure.dirac triVertex3

theorem triVertex1_def : triVertex1 = WithLp.toLp 2 ![0, 0] := by rfl
theorem triVertex2_def : triVertex2 = WithLp.toLp 2 ![1, 0] := by rfl
theorem triVertex3_def : triVertex3 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := by rfl
theorem triCentroid_def : triCentroid = WithLp.toLp 2 ![1 / 2, 1 / (2 * Real.sqrt 3)] := by rfl
theorem triDemandSet_def : triDemandSet = {triVertex1, triVertex2, triVertex3} := by rfl

@[simp] theorem triVertex1_apply_zero : triVertex1 0 = 0 := by rfl
@[simp] theorem triVertex1_apply_one : triVertex1 1 = 0 := by rfl
@[simp] theorem triVertex2_apply_zero : triVertex2 0 = 1 := by rfl
@[simp] theorem triVertex2_apply_one : triVertex2 1 = 0 := by rfl
@[simp] theorem triVertex3_apply_zero : triVertex3 0 = 1 / 2 := by rfl
@[simp] theorem triVertex3_apply_one : triVertex3 1 = Real.sqrt 3 / 2 := by rfl
@[simp] theorem triCentroid_apply_zero : triCentroid 0 = 1 / 2 := by rfl
@[simp] theorem triCentroid_apply_one : triCentroid 1 = 1 / (2 * Real.sqrt 3) := by rfl

@[simp]
theorem mem_triDemandSet_iff {x : Plane2} :
    x ∈ triDemandSet ↔ x = triVertex1 ∨ x = triVertex2 ∨ x = triVertex3 := by rfl

theorem triIncidentMeasure_def :
    triIncidentMeasure =
      ENNReal.ofReal (1 / 3) • Measure.dirac triVertex1 +
        ENNReal.ofReal (1 / 3) • Measure.dirac triVertex2 +
        ENNReal.ofReal (1 / 3) • Measure.dirac triVertex3 := by rfl

@[simp]
theorem triIncidentMeasure_apply (s : Set Plane2) :
    triIncidentMeasure s =
      ENNReal.ofReal (1 / 3) * Measure.dirac triVertex1 s +
        ENNReal.ofReal (1 / 3) * Measure.dirac triVertex2 s +
        ENNReal.ofReal (1 / 3) * Measure.dirac triVertex3 s := by
  simp [triIncidentMeasure]

theorem triSymmetricMeasure_def (b : ℝ) :
    triSymmetricMeasure b =
      ENNReal.ofReal (b / 3) • Measure.dirac triVertex1 +
        ENNReal.ofReal (b / 3) • Measure.dirac triVertex2 +
        ENNReal.ofReal (b / 3) • Measure.dirac triVertex3 := by rfl

@[simp]
theorem triSymmetricMeasure_apply (b : ℝ) (s : Set Plane2) :
    triSymmetricMeasure b s =
      ENNReal.ofReal (b / 3) * Measure.dirac triVertex1 s +
        ENNReal.ofReal (b / 3) * Measure.dirac triVertex2 s +
        ENNReal.ofReal (b / 3) * Measure.dirac triVertex3 s := by
  simp [triSymmetricMeasure]

private lemma norm_plane2_eq_of_sq {w : Plane2} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (w 0) ^ 2 + (w 1) ^ 2 = r ^ 2) : ‖w‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq hr]

@[simp]
theorem norm_triVertex1_sub_triVertex2 : ‖triVertex1 - triVertex2‖ = 1 :=
  norm_plane2_eq_of_sq zero_le_one (by simp)

@[simp]
theorem norm_triVertex1_sub_triVertex3 : ‖triVertex1 - triVertex3‖ = 1 := by
  refine norm_plane2_eq_of_sq zero_le_one ?_
  simp only [PiLp.sub_apply, triVertex1_apply_zero, triVertex1_apply_one,
    triVertex3_apply_zero, triVertex3_apply_one, zero_sub, neg_sq, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

@[simp]
theorem norm_triVertex2_sub_triVertex3 : ‖triVertex2 - triVertex3‖ = 1 := by
  refine norm_plane2_eq_of_sq zero_le_one ?_
  simp only [PiLp.sub_apply, triVertex2_apply_zero, triVertex2_apply_one,
    triVertex3_apply_zero, triVertex3_apply_one, zero_sub, neg_sq, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem triVertex_pairwise_ne :
    triVertex1 ≠ triVertex2 ∧ triVertex1 ≠ triVertex3 ∧ triVertex2 ≠ triVertex3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := norm_triVertex1_sub_triVertex2; rw [h, sub_self, norm_zero] at this; norm_num at this
  · have := norm_triVertex1_sub_triVertex3; rw [h, sub_self, norm_zero] at this; norm_num at this
  · have := norm_triVertex2_sub_triVertex3; rw [h, sub_self, norm_zero] at this; norm_num at this

/-- Barycentric representation of `triCentroid` as `(1 / 3) (y₁ + y₂ + y₃)` and membership in
`closedConvexHull triDemandSet`. -/
theorem triCentroid_mem_closedConvexHull :
    triCentroid = (1 / 3 : ℝ) • triVertex1 + (1 / 3 : ℝ) • triVertex2 +
        (1 / 3 : ℝ) • triVertex3 ∧
      triCentroid ∈ closedConvexHull triDemandSet := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbary : triCentroid = (1 / 3 : ℝ) • triVertex1 + (1 / 3 : ℝ) • triVertex2 +
      (1 / 3 : ℝ) • triVertex3 := by
    ext i
    fin_cases i
    · simp; ring
    · simp only [Fin.mk_one, triCentroid_apply_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, triVertex1_apply_one, triVertex2_apply_one, triVertex3_apply_one,
        mul_zero, add_zero]
      field_simp [hs3]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨hbary, ?_⟩
  have hv1 : triVertex1 ∈ closedConvexHull triDemandSet :=
    subset_closedConvexHull _ (by simp)
  have hv2 : triVertex2 ∈ closedConvexHull triDemandSet :=
    subset_closedConvexHull _ (by simp)
  have hv3 : triVertex3 ∈ closedConvexHull triDemandSet :=
    subset_closedConvexHull _ (by simp)
  have hcvx := convex_closedConvexHull triDemandSet
  have hm23 : (1 / 2 : ℝ) • triVertex2 + (1 / 2 : ℝ) • triVertex3 ∈
      closedConvexHull triDemandSet :=
    hcvx hv2 hv3 (by norm_num) (by norm_num) (by norm_num)
  have hm123 : (1 / 3 : ℝ) • triVertex1 +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • triVertex2 + (1 / 2 : ℝ) • triVertex3) ∈
      closedConvexHull triDemandSet :=
    hcvx hv1 hm23 (by norm_num) (by norm_num) (by norm_num)
  convert hm123 using 1
  rw [hbary]
  module

/-- Distances from `triCentroid` to each vertex of `triDemandSet` equal `1 / √3 < 1`. -/
theorem norm_triCentroid_sub_vertices :
    ‖triCentroid - triVertex1‖ = 1 / Real.sqrt 3 ∧
      ‖triCentroid - triVertex2‖ = 1 / Real.sqrt 3 ∧
      ‖triCentroid - triVertex3‖ = 1 / Real.sqrt 3 ∧
      1 / Real.sqrt 3 < 1 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := hs_pos.ne'
  have h1_nn : 0 ≤ 1 / Real.sqrt 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine norm_plane2_eq_of_sq h1_nn ?_
    simp only [PiLp.sub_apply, triCentroid_apply_zero, triCentroid_apply_one,
      triVertex1_apply_zero, triVertex1_apply_one, sub_zero]
    field_simp [hs_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · refine norm_plane2_eq_of_sq h1_nn ?_
    simp only [PiLp.sub_apply, triCentroid_apply_zero, triCentroid_apply_one,
      triVertex2_apply_zero, triVertex2_apply_one, sub_zero]
    field_simp [hs_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · refine norm_plane2_eq_of_sq h1_nn ?_
    simp only [PiLp.sub_apply, triCentroid_apply_zero, triCentroid_apply_one,
      triVertex3_apply_zero, triVertex3_apply_one, sub_self]
    field_simp [hs_ne]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · rw [div_lt_one hs_pos]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Every point `x ∈ closedConvexHull triDemandSet` has distance at most `1` to each of the three
triangle vertices. -/
theorem norm_sub_triVertex_le_one {x : Plane2} (hx : x ∈ closedConvexHull triDemandSet) :
    ‖x - triVertex1‖ ≤ 1 ∧ ‖x - triVertex2‖ ≤ 1 ∧ ‖x - triVertex3‖ ≤ 1 := by
  have hball : ∀ v ∈ triDemandSet, closedConvexHull triDemandSet ⊆ Metric.closedBall v 1 := by
    intro v hv
    refine _root_.closedConvexHull_min ?_ (convex_closedBall v 1) Metric.isClosed_closedBall
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    rcases mem_triDemandSet_iff.mp hv with rfl | rfl | rfl <;>
      rcases mem_triDemandSet_iff.mp hu with rfl | rfl | rfl
    · simp
    · rw [norm_sub_rev, norm_triVertex1_sub_triVertex2]
    · rw [norm_sub_rev, norm_triVertex1_sub_triVertex3]
    · rw [norm_triVertex1_sub_triVertex2]
    · simp
    · rw [norm_sub_rev, norm_triVertex2_sub_triVertex3]
    · rw [norm_triVertex1_sub_triVertex3]
    · rw [norm_triVertex2_sub_triVertex3]
    · simp
  refine ⟨?_, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hball triVertex1 (by simp) hx
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hball triVertex2 (by simp) hx
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hball triVertex3 (by simp) hx

theorem triIncidentMeasure_isProbabilityMeasure : IsProbabilityMeasure triIncidentMeasure := by
  refine ⟨?_⟩
  rw [triIncidentMeasure_apply]
  have hsum : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  simpa using hsum

theorem triSymmetricMeasure_mem_fixedMassMeasures {b : ℝ} (hb : 0 ≤ b) :
    triSymmetricMeasure b ∈ fixedMassMeasures (closedConvexHull triDemandSet) b := by
  rw [mem_fixedMassMeasures_iff_univ_eq hb]
  have hv1 : triVertex1 ∈ closedConvexHull triDemandSet := subset_closedConvexHull _ (by simp)
  have hv2 : triVertex2 ∈ closedConvexHull triDemandSet := subset_closedConvexHull _ (by simp)
  have hv3 : triVertex3 ∈ closedConvexHull triDemandSet := subset_closedConvexHull _ (by simp)
  refine ⟨?_, ?_⟩
  · rw [triSymmetricMeasure_apply]
    simp [Measure.dirac_apply' _ (isClosed_closedConvexHull _).isOpen_compl.measurableSet,
      hv1, hv2, hv3]
  · rw [triSymmetricMeasure_apply]
    have hb3 : 0 ≤ b / 3 := by positivity
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      ← ENNReal.ofReal_add hb3 hb3, ← ENNReal.ofReal_add (add_nonneg hb3 hb3) hb3]
    congr 1; ring

private lemma three_dirac_real_apply {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) {s : Set Plane2} (hs : MeasurableSet s)
    [Decidable (triVertex1 ∈ s)] [Decidable (triVertex2 ∈ s)] [Decidable (triVertex3 ∈ s)] :
    (ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
      ENNReal.ofReal c₂ • Measure.dirac triVertex2 +
      ENNReal.ofReal c₃ • Measure.dirac triVertex3).real s =
      (if triVertex1 ∈ s then c₁ else 0) + (if triVertex2 ∈ s then c₂ else 0) +
        (if triVertex3 ∈ s then c₃ else 0) := by
  have hf12 : (ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
      ENNReal.ofReal c₂ • Measure.dirac triVertex2) s ≠ ⊤ := by
    rw [add_apply]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have hf3 : (ENNReal.ofReal c₃ • Measure.dirac triVertex3) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real, add_apply, ENNReal.toReal_add hf12 hf3, ← Measure.real,
    two_dirac_real_apply hc₁ hc₂ hs, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h3 : triVertex3 ∈ s <;> simp [h3, ENNReal.toReal_ofReal hc₃]

private lemma three_dirac_closedBall_vertex_real {c₁ c₂ c₃ b : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcb : c₁ + c₂ + c₃ = b) :
    let μ := ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
      ENNReal.ofReal c₂ • Measure.dirac triVertex2 +
      ENNReal.ofReal c₃ • Measure.dirac triVertex3
    (∀ t ∈ Ico (0 : ℝ) 1, μ.real (Metric.closedBall triVertex1 t) = c₁) ∧
      (∀ t ∈ Ici (1 : ℝ), μ.real (Metric.closedBall triVertex1 t) = b) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, μ.real (Metric.closedBall triVertex2 t) = c₂) ∧
      (∀ t ∈ Ici (1 : ℝ), μ.real (Metric.closedBall triVertex2 t) = b) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, μ.real (Metric.closedBall triVertex3 t) = c₃) ∧
      (∀ t ∈ Ici (1 : ℝ), μ.real (Metric.closedBall triVertex3 t) = b) := by
  classical
  intro μ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h1 : triVertex1 ∈ Metric.closedBall triVertex1 t := Metric.mem_closedBall_self ht.1
    have h2 : triVertex2 ∉ Metric.closedBall triVertex1 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex1_sub_triVertex2]
      exact not_le.mpr ht.2
    have h3 : triVertex3 ∉ Metric.closedBall triVertex1 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex1_sub_triVertex3]
      exact not_le.mpr ht.2
    simp [h1, h2, h3]
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h1 : triVertex1 ∈ Metric.closedBall triVertex1 t :=
      Metric.mem_closedBall_self (zero_le_one.trans ht)
    have h2 : triVertex2 ∈ Metric.closedBall triVertex1 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex1_sub_triVertex2]
      exact ht
    have h3 : triVertex3 ∈ Metric.closedBall triVertex1 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex1_sub_triVertex3]
      exact ht
    simp [h1, h2, h3, hcb]
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h2 : triVertex2 ∈ Metric.closedBall triVertex2 t := Metric.mem_closedBall_self ht.1
    have h1 : triVertex1 ∉ Metric.closedBall triVertex2 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex1_sub_triVertex2]
      exact not_le.mpr ht.2
    have h3 : triVertex3 ∉ Metric.closedBall triVertex2 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex2_sub_triVertex3]
      exact not_le.mpr ht.2
    simp [h1, h2, h3]
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h2 : triVertex2 ∈ Metric.closedBall triVertex2 t :=
      Metric.mem_closedBall_self (zero_le_one.trans ht)
    have h1 : triVertex1 ∈ Metric.closedBall triVertex2 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex1_sub_triVertex2]; exact ht
    have h3 : triVertex3 ∈ Metric.closedBall triVertex2 t := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_triVertex2_sub_triVertex3]
      exact ht
    simp [h1, h2, h3, hcb]
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h3 : triVertex3 ∈ Metric.closedBall triVertex3 t := Metric.mem_closedBall_self ht.1
    have h1 : triVertex1 ∉ Metric.closedBall triVertex3 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex1_sub_triVertex3]
      exact not_le.mpr ht.2
    have h2 : triVertex2 ∉ Metric.closedBall triVertex3 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex2_sub_triVertex3]
      exact not_le.mpr ht.2
    simp [h1, h2, h3]
  · intro t ht
    dsimp [μ]; rw [three_dirac_real_apply hc₁ hc₂ hc₃ measurableSet_closedBall]
    have h3 : triVertex3 ∈ Metric.closedBall triVertex3 t :=
      Metric.mem_closedBall_self (zero_le_one.trans ht)
    have h1 : triVertex1 ∈ Metric.closedBall triVertex3 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex1_sub_triVertex3]; exact ht
    have h2 : triVertex2 ∈ Metric.closedBall triVertex3 t := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_triVertex2_sub_triVertex3]; exact ht
    simp [h1, h2, h3, hcb]

private lemma measurableSet_triDemandSet : MeasurableSet triDemandSet := by
  rw [triDemandSet_def]
  exact (((Set.finite_singleton triVertex3).insert triVertex2).insert
    triVertex1).isClosed.measurableSet

/-- Closed-form influence function of `triSymmetricMeasure b` on `closedConvexHull triDemandSet`:
for `0 ≤ b`, any `β : DeathFunction`, and any `x ∈ closedConvexHull triDemandSet`,
`h_{μ̃}(x) = (b / 3) exp(-b / 3) (β ‖x - y₁‖ + β ‖x - y₂‖ + β ‖x - y₃‖ - 2 β(1) - β(0))`. -/
theorem influenceFunction_triSymmetricMeasure {b : ℝ} (hb : 0 ≤ b) (β : DeathFunction)
    {x : Plane2} (hx : x ∈ closedConvexHull triDemandSet) :
    influenceFunction (ohcaObjective triDemandSet triIncidentMeasure β) b
        (triSymmetricMeasure b) x =
      (b / 3) * Real.exp (-b / 3) *
        (β ‖x - triVertex1‖ + β ‖x - triVertex2‖ + β ‖x - triVertex3‖ -
          2 * β 1 - β 0) := by
  have hη : IsProbabilityMeasure triIncidentMeasure := triIncidentMeasure_isProbabilityMeasure
  have hμ_mem := triSymmetricMeasure_mem_fixedMassMeasures hb
  have : IsFiniteMeasure (triSymmetricMeasure b) := hμ_mem.1
  obtain ⟨hr1, hr2, hr3⟩ := norm_sub_triVertex_le_one hx
  have hb3 : 0 ≤ b / 3 := by positivity
  obtain ⟨hu1a, hu1b, hu2a, hu2b, hu3a, hu3b⟩ :=
    three_dirac_closedBall_vertex_real hb3 hb3 hb3 (by ring : b / 3 + b / 3 + b / 3 = b)
  rw [← triSymmetricMeasure_def b] at hu1a hu1b hu2a hu2b hu3a hu3b
  rw [influenceFunction_ohcaObjective_eq triDemandSet triIncidentMeasure β hb
      (triSymmetricMeasure b) x,
    triIncidentMeasure_def,
    setIntegral_three_dirac measurableSet_triDemandSet (by simp) (by simp) (by simp)
      (by norm_num) (by norm_num) (by norm_num)]
  have hi1 : ∫ t, ((triSymmetricMeasure b).real (Metric.closedBall triVertex1 t) -
        b * (Set.Ici ‖triVertex1 - x‖).indicator 1 t) *
        Real.exp (- (triSymmetricMeasure b).real (Metric.closedBall triVertex1 t)) ∂β.measure =
      (b / 3) * Real.exp (-(b / 3)) * (β 1 - β 0) -
        b * Real.exp (-(b / 3)) * (β 1 - β ‖x - triVertex1‖) := by
    rw [norm_sub_rev triVertex1 x]
    exact integral_influence_step_deathMeasure β (norm_nonneg _) hr1 (b / 3) b hu1a hu1b
  have hi2 : ∫ t, ((triSymmetricMeasure b).real (Metric.closedBall triVertex2 t) -
        b * (Set.Ici ‖triVertex2 - x‖).indicator 1 t) *
        Real.exp (- (triSymmetricMeasure b).real (Metric.closedBall triVertex2 t)) ∂β.measure =
      (b / 3) * Real.exp (-(b / 3)) * (β 1 - β 0) -
        b * Real.exp (-(b / 3)) * (β 1 - β ‖x - triVertex2‖) := by
    rw [norm_sub_rev triVertex2 x]
    exact integral_influence_step_deathMeasure β (norm_nonneg _) hr2 (b / 3) b hu2a hu2b
  have hi3 : ∫ t, ((triSymmetricMeasure b).real (Metric.closedBall triVertex3 t) -
        b * (Set.Ici ‖triVertex3 - x‖).indicator 1 t) *
        Real.exp (- (triSymmetricMeasure b).real (Metric.closedBall triVertex3 t)) ∂β.measure =
      (b / 3) * Real.exp (-(b / 3)) * (β 1 - β 0) -
        b * Real.exp (-(b / 3)) * (β 1 - β ‖x - triVertex3‖) := by
    rw [norm_sub_rev triVertex3 x]
    exact integral_influence_step_deathMeasure β (norm_nonneg _) hr3 (b / 3) b hu3a hu3b
  rw [hi1, hi2, hi3, (by ring : -(b / 3) = -b / 3)]
  ring

/-- Explicit OHCA objective value for any three-vertex measure `∑ cᵢ δ_{yᵢ}` with `cᵢ ≥ 0` and
`c₁ + c₂ + c₃ = b` on `triDemandSet`. -/
theorem ohcaObjective_three_dirac {c₁ c₂ c₃ b : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hcb : c₁ + c₂ + c₃ = b) (β : DeathFunction) :
    ohcaObjective triDemandSet triIncidentMeasure β
        (ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
          ENNReal.ofReal c₂ • Measure.dirac triVertex2 +
          ENNReal.ofReal c₃ • Measure.dirac triVertex3) =
      (1 / 3) * (Real.exp (-c₁) + Real.exp (-c₂) + Real.exp (-c₃)) * (β 1 - β 0) +
        Real.exp (-b) * (β.limitAtTop - β 1) := by
  let μ := ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
    ENNReal.ofReal c₂ • Measure.dirac triVertex2 +
    ENNReal.ofReal c₃ • Measure.dirac triVertex3
  change ohcaObjective triDemandSet triIncidentMeasure β μ = _
  obtain ⟨hu1a, hu1b, hu2a, hu2b, hu3a, hu3b⟩ :=
    three_dirac_closedBall_vertex_real hc₁ hc₂ hc₃ hcb
  rw [ohcaObjective_def, triIncidentMeasure_def,
    setIntegral_three_dirac measurableSet_triDemandSet (by simp) (by simp) (by simp)
      (by norm_num) (by norm_num) (by norm_num)]
  have hj1 := integral_two_step_deathMeasure β zero_le_one (Real.exp (-c₁)) (Real.exp (-b))
    (f := fun t ↦ Real.exp (- μ.real (Metric.closedBall triVertex1 t)))
    (fun t ht ↦ by rw [hu1a t ht]) (fun t ht ↦ by rw [hu1b t ht])
  have hj2 := integral_two_step_deathMeasure β zero_le_one (Real.exp (-c₂)) (Real.exp (-b))
    (f := fun t ↦ Real.exp (- μ.real (Metric.closedBall triVertex2 t)))
    (fun t ht ↦ by rw [hu2a t ht]) (fun t ht ↦ by rw [hu2b t ht])
  have hj3 := integral_two_step_deathMeasure β zero_le_one (Real.exp (-c₃)) (Real.exp (-b))
    (f := fun t ↦ Real.exp (- μ.real (Metric.closedBall triVertex3 t)))
    (fun t ht ↦ by rw [hu3a t ht]) (fun t ht ↦ by rw [hu3b t ht])
  rw [hj1, hj2, hj3]
  ring

private lemma eq_three_dirac_of_compl_triDemandSet_zero {μ : Measure Plane2}
    [IsFiniteMeasure μ] (hcompl : μ triDemandSetᶜ = 0) :
    μ = ENNReal.ofReal (μ.real {triVertex1}) • Measure.dirac triVertex1 +
      ENNReal.ofReal (μ.real {triVertex2}) • Measure.dirac triVertex2 +
      ENNReal.ofReal (μ.real {triVertex3}) • Measure.dirac triVertex3 := by
  obtain ⟨hne12, hne13, hne23⟩ := triVertex_pairwise_ne
  ext A hA
  have hA_eq : μ A = μ (A ∩ triDemandSet) := by
    have hdiff : μ (A \ triDemandSet) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) hcompl
    have hunion : A = (A ∩ triDemandSet) ∪ (A \ triDemandSet) :=
      (inter_union_sdiff A triDemandSet).symm
    conv_lhs => rw [hunion]
    rw [measure_union disjoint_inf_sdiff (hA.diff measurableSet_triDemandSet), hdiff, add_zero]
  have hpart : A ∩ triDemandSet =
      (A ∩ {triVertex1}) ∪ (A ∩ {triVertex2}) ∪ (A ∩ {triVertex3}) := by
    ext x
    simp only [mem_inter_iff, mem_triDemandSet_iff, mem_union, mem_singleton_iff]
    tauto
  have hd12 : Disjoint (A ∩ {triVertex1}) (A ∩ {triVertex2}) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne12 (h1.2.symm.trans h2.2)
  have hd123 : Disjoint ((A ∩ {triVertex1}) ∪ (A ∩ {triVertex2})) (A ∩ {triVertex3}) :=
    Set.disjoint_left.mpr fun _ h12 h3 ↦
      h12.elim (fun h1 ↦ hne13 (h1.2.symm.trans h3.2)) (fun h2 ↦ hne23 (h2.2.symm.trans h3.2))
  have hsing : ∀ v : Plane2,
      μ (A ∩ {v}) = ENNReal.ofReal (μ.real {v}) * Measure.dirac v A := by
    intro v
    rw [ofReal_measureReal (measure_ne_top μ {v}), Measure.dirac_apply' v hA]
    by_cases hv : v ∈ A
    · have heq : A ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hv)
      rw [heq]; simp [hv]
    · have heq : A ∩ {v} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxv⟩ ↦ hv (hxv ▸ hxA)
      rw [heq]; simp [hv]
  rw [hA_eq, hpart,
    measure_union hd123 (hA.inter (measurableSet_singleton _)),
    measure_union hd12 (hA.inter (measurableSet_singleton _)),
    hsing, hsing, hsing]
  simp [add_apply]

/-! ### Rigorous Rational Taylor Bounds for the Empirical OHCA Death Function -/

private lemma inv_sqrt_three_bounds :
    (57735 : ℝ) / 100000 < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < (57736 : ℝ) / 100000 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hs_pos, one_mul]
    have hlt : (57735 * Real.sqrt 3) ^ 2 < (100000 : ℝ) ^ 2 := by
      rw [mul_pow, hsq]; norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 57735) hs_pos]
  · rw [div_lt_div_iff₀ hs_pos (by norm_num), one_mul]
    have hlt : (100000 : ℝ) ^ 2 < (57736 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, hsq]; norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 57736) hs_pos]

private lemma exp_bounds_empirical :
    (19718 : ℝ) / 10000 < Real.exp 0.679 ∧ Real.exp 0.679 < (19720 : ℝ) / 10000 ∧
      (25623 : ℝ) / 10000 < Real.exp 0.941 ∧ Real.exp 0.941 < (25626 : ℝ) / 10000 ∧
      (22938 : ℝ) / 10000 < Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)) ∧
      Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)) < (22940 : ℝ) / 10000 := by
  obtain ⟨hr_lo, hr_hi⟩ := inv_sqrt_three_bounds
  have hxm_lo : (83026 : ℝ) / 100000 < 0.679 + 0.262 * (1 / Real.sqrt 3) := by linarith
  have hxm_hi : 0.679 + 0.262 * (1 / Real.sqrt 3) < (83027 : ℝ) / 100000 := by linarith
  have h0_lo := Real.sum_le_exp_of_nonneg (x := (0.679 : ℝ)) (by norm_num) 7
  have h0_hi := Real.exp_bound' (x := (0.679 : ℝ)) (by norm_num) (by norm_num)
    (n := 7) (by decide)
  have h1_lo := Real.sum_le_exp_of_nonneg (x := (0.941 : ℝ)) (by norm_num) 7
  have h1_hi := Real.exp_bound' (x := (0.941 : ℝ)) (by norm_num) (by norm_num)
    (n := 7) (by decide)
  have hm_lo := Real.sum_le_exp_of_nonneg (x := (83026 : ℝ) / 100000) (by norm_num) 7
  have hm_hi := Real.exp_bound' (x := (83027 : ℝ) / 100000) (by norm_num) (by norm_num) (n := 7)
    (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) h0_lo
  · exact lt_of_le_of_lt h0_hi (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) h1_lo
  · exact lt_of_le_of_lt h1_hi (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (hm_lo.trans (Real.exp_le_exp.mpr hxm_lo.le))
  · exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hxm_hi)
      (hm_hi.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])).le

/-- Rigorous analytical numerical enclosure for the centroid increment of the empirical OHCA
survival curve `t ↦ 1 - (1 + exp(0.679 + 0.262 t))⁻¹`, showing its value lies strictly in
`(-0.0130, -0.0128)` (matching `-0.0129` to four decimal places). -/
theorem empiricalSurvival_centroid_increment_mem_Ioo :
    3 * (1 - (1 + Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)))⁻¹) -
      2 * (1 - (1 + Real.exp (0.679 + 0.262 * 1))⁻¹) -
      (1 - (1 + Real.exp (0.679 + 0.262 * 0))⁻¹) ∈
      Set.Ioo (-0.0130 : ℝ) (-0.0128) := by
  obtain ⟨he0_lo, he0_hi, he1_lo, he1_hi, hem_lo, hem_hi⟩ := exp_bounds_empirical
  have hrew : 3 * (1 - (1 + Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)))⁻¹) -
      2 * (1 - (1 + Real.exp (0.679 + 0.262 * 1))⁻¹) -
      (1 - (1 + Real.exp (0.679 + 0.262 * 0))⁻¹) =
      -3 * (1 + Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)))⁻¹ +
        2 * (1 + Real.exp 0.941)⁻¹ + (1 + Real.exp 0.679)⁻¹ := by
    rw [(by norm_num : (0.679 : ℝ) + 0.262 * 1 = 0.941),
      (by norm_num : (0.679 : ℝ) + 0.262 * 0 = 0.679)]
    ring
  rw [hrew, Set.mem_Ioo]
  have hm_inv_hi : (1 + Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)))⁻¹ <
      (1 + (22938 : ℝ) / 10000)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  have hm_inv_lo : (1 + (22940 : ℝ) / 10000)⁻¹ <
      (1 + Real.exp (0.679 + 0.262 * (1 / Real.sqrt 3)))⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  have h1_inv_lo : (1 + (25626 : ℝ) / 10000)⁻¹ < (1 + Real.exp 0.941)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  have h1_inv_hi : (1 + Real.exp 0.941)⁻¹ < (1 + (25623 : ℝ) / 10000)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  have h0_inv_lo : (1 + (19720 : ℝ) / 10000)⁻¹ < (1 + Real.exp 0.679)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  have h0_inv_hi : (1 + Real.exp 0.679)⁻¹ < (1 + (19718 : ℝ) / 10000)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  constructor
  · have h_num : (-0.0130 : ℝ) < -3 * (1 + (22938 : ℝ) / 10000)⁻¹ +
        2 * (1 + (25626 : ℝ) / 10000)⁻¹ + (1 + (19720 : ℝ) / 10000)⁻¹ := by norm_num
    linarith
  · have h_num : -3 * (1 + (22940 : ℝ) / 10000)⁻¹ +
        2 * (1 + (25623 : ℝ) / 10000)⁻¹ + (1 + (19718 : ℝ) / 10000)⁻¹ < (-0.0128 : ℝ) := by
      norm_num
    linarith

/-- Whenever `3 * β (1 / √3) - 2 * β 1 - β 0 < 0` and `0 < b`, the influence function at the
symmetric three-vertex allocation `triSymmetricMeasure b` is strictly negative at
`triCentroid`. -/
theorem influenceFunction_triSymmetricMeasure_centroid_lt_zero {b : ℝ} (hb : 0 < b)
    {β : DeathFunction} (hneg : 3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 < 0) :
    influenceFunction (ohcaObjective triDemandSet triIncidentMeasure β) b
      (triSymmetricMeasure b) triCentroid < 0 := by
  rw [influenceFunction_triSymmetricMeasure hb.le β triCentroid_mem_closedConvexHull.2]
  obtain ⟨hd1, hd2, hd3, _⟩ := norm_triCentroid_sub_vertices
  rw [hd1, hd2, hd3, (by ring :
    β (1 / Real.sqrt 3) + β (1 / Real.sqrt 3) + β (1 / Real.sqrt 3) - 2 * β 1 - β 0 =
      3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0)]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- Whenever `3 * β (1 / √3) - 2 * β 1 - β 0 < 0` and `0 < b`, `triSymmetricMeasure b` is strictly
suboptimal on `fixedMassMeasures (closedConvexHull triDemandSet) b`. -/
theorem exists_lt_ohcaObjective_triSymmetricMeasure {b : ℝ} (hb : 0 < b)
    {β : DeathFunction} (hneg : 3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 < 0) :
    ∃ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
      ohcaObjective triDemandSet triIncidentMeasure β ν <
        ohcaObjective triDemandSet triIncidentMeasure β (triSymmetricMeasure b) := by
  have hη : IsProbabilityMeasure triIncidentMeasure := triIncidentMeasure_isProbabilityMeasure
  have hμ := triSymmetricMeasure_mem_fixedMassMeasures hb.le
  by_contra hall
  push Not at hall
  have hnn := (ohcaObjective_optimal_iff_influenceFunction_nonneg triDemandSet hb.le
    triIncidentMeasure β hμ).mp hall triCentroid triCentroid_mem_closedConvexHull.2
  linarith [influenceFunction_triSymmetricMeasure_centroid_lt_zero hb hneg]

/-- For every `0 < b`, every death function `β` with `3 * β (1 / √3) - 2 * β 1 - β 0 < 0`, and
every optimal volunteer measure `μ_star ∈ fixedMassMeasures (closedConvexHull triDemandSet) b`,
the support `ballSupport (closedConvexHull triDemandSet) μ_star` is not contained in
`triDemandSet`. -/
theorem not_support_subset_triDemandSet_of_optimal {b : ℝ} (hb : 0 < b)
    {β : DeathFunction} (hneg : 3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 < 0)
    {μ_star : Measure Plane2}
    (hμ : μ_star ∈ fixedMassMeasures (closedConvexHull triDemandSet) b)
    (hopt : ∀ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
      ohcaObjective triDemandSet triIncidentMeasure β μ_star ≤
        ohcaObjective triDemandSet triIncidentMeasure β ν) :
    ¬ (ballSupport (closedConvexHull triDemandSet) μ_star ⊆ triDemandSet) := by
  intro hsub
  have : IsFiniteMeasure μ_star := hμ.1
  have hball_compl := measure_compl_ballSupport_eq_zero
    (isClosed_closedConvexHull triDemandSet) hμ.2.1
  have htri_compl : μ_star triDemandSetᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsub) hball_compl
  let c₁ : ℝ := μ_star.real {triVertex1}
  let c₂ : ℝ := μ_star.real {triVertex2}
  let c₃ : ℝ := μ_star.real {triVertex3}
  have hc₁ : 0 ≤ c₁ := measureReal_nonneg
  have hc₂ : 0 ≤ c₂ := measureReal_nonneg
  have hc₃ : 0 ≤ c₃ := measureReal_nonneg
  have hdecomp : μ_star =
      ENNReal.ofReal c₁ • Measure.dirac triVertex1 +
        ENNReal.ofReal c₂ • Measure.dirac triVertex2 +
        ENNReal.ofReal c₃ • Measure.dirac triVertex3 :=
    eq_three_dirac_of_compl_triDemandSet_zero htri_compl
  have hcb : c₁ + c₂ + c₃ = b := by
    classical
    have huniv := hμ.2.2
    rw [hdecomp, three_dirac_real_apply hc₁ hc₂ hc₃ MeasurableSet.univ] at huniv
    simpa using huniv
  have hj_star : ohcaObjective triDemandSet triIncidentMeasure β μ_star =
      (1 / 3) * (Real.exp (-c₁) + Real.exp (-c₂) + Real.exp (-c₃)) * (β 1 - β 0) +
        Real.exp (-b) * (β.limitAtTop - β 1) := by
    rw [hdecomp]
    exact ohcaObjective_three_dirac hc₁ hc₂ hc₃ hcb β
  have hj_sym : ohcaObjective triDemandSet triIncidentMeasure β (triSymmetricMeasure b) =
      Real.exp (-b / 3) * (β 1 - β 0) + Real.exp (-b) * (β.limitAtTop - β 1) := by
    rw [triSymmetricMeasure_def,
      ohcaObjective_three_dirac (by positivity) (by positivity) (by positivity)
        (by ring : b / 3 + b / 3 + b / 3 = b) β,
      (by ring : -(b / 3) = -b / 3)]
    ring
  have hexp_jensen : Real.exp (-b / 3) ≤
      (1 / 3) * (Real.exp (-c₁) + Real.exp (-c₂) + Real.exp (-c₃)) := by
    have hc23 := convexOn_exp.2 (mem_univ (-c₂)) (mem_univ (-c₃))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hc123 := convexOn_exp.2 (mem_univ (-c₁))
      (mem_univ ((1 / 2 : ℝ) • (-c₂) + (1 / 2 : ℝ) • (-c₃)))
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    simp only [smul_eq_mul] at hc23 hc123
    have harg : (1 / 3 : ℝ) * (-c₁) + (2 / 3 : ℝ) * ((1 / 2 : ℝ) * (-c₂) + (1 / 2 : ℝ) * (-c₃)) =
        -b / 3 := by linarith
    rw [harg] at hc123
    linarith
  have hsym_le_star :
      ohcaObjective triDemandSet triIncidentMeasure β (triSymmetricMeasure b) ≤
        ohcaObjective triDemandSet triIncidentMeasure β μ_star := by
    rw [hj_sym, hj_star]
    have hβ10 : 0 ≤ β 1 - β 0 := sub_nonneg.mpr (β.monotone zero_le_one)
    linarith [mul_le_mul_of_nonneg_right hexp_jensen hβ10]
  obtain ⟨ν, hν_mem, hν_lt⟩ := exists_lt_ohcaObjective_triSymmetricMeasure hb hneg
  linarith [hopt ν hν_mem]

/-- Specialization of the three-demand-point support counterexample to any `DeathFunction`
agreeing with `1 - (1 + exp(0.679 + 0.262 t))⁻¹` on `[0, ∞)`. -/
theorem not_support_subset_triDemandSet_of_empirical {b : ℝ} (hb : 0 < b)
    {β : DeathFunction}
    (hβ : ∀ t ≥ 0, β t = 1 - (1 + Real.exp (0.679 + 0.262 * t))⁻¹) :
    3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 ∈ Set.Ioo (-0.0130 : ℝ) (-0.0128) ∧
      influenceFunction (ohcaObjective triDemandSet triIncidentMeasure β) b
        (triSymmetricMeasure b) triCentroid < 0 ∧
      (∃ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
        ohcaObjective triDemandSet triIncidentMeasure β ν <
          ohcaObjective triDemandSet triIncidentMeasure β (triSymmetricMeasure b)) ∧
      ∀ μ_star ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
        (∀ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
          ohcaObjective triDemandSet triIncidentMeasure β μ_star ≤
            ohcaObjective triDemandSet triIncidentMeasure β ν) →
        ¬ (ballSupport (closedConvexHull triDemandSet) μ_star ⊆ triDemandSet) := by
  have hmem : 3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 ∈ Set.Ioo (-0.0130 : ℝ) (-0.0128) := by
    rw [hβ (1 / Real.sqrt 3) (by positivity), hβ 1 zero_le_one, hβ 0 le_rfl]
    exact empiricalSurvival_centroid_increment_mem_Ioo
  have hneg : 3 * β (1 / Real.sqrt 3) - 2 * β 1 - β 0 < 0 := hmem.2.trans (by norm_num)
  exact ⟨hmem, influenceFunction_triSymmetricMeasure_centroid_lt_zero hb hneg,
    exists_lt_ohcaObjective_triSymmetricMeasure hb hneg,
    fun _ hμ hopt ↦ not_support_subset_triDemandSet_of_optimal hb hneg hμ hopt⟩

/-- Three-demand-point support counterexample instantiated directly on `waalewijnDeathFunction`:
the centroid increment `3 β(1 / √3) - 2 β(1) - β(0)` lies in `(-0.0130, -0.0128)`, so for every
`b > 0` the symmetric vertex measure `triSymmetricMeasure b` has strictly negative influence at
`triCentroid`, is strictly suboptimal, and no optimal volunteer measure has support contained in
`triDemandSet`. -/
theorem waalewijnDeathFunction_not_support_subset_triDemandSet :
    3 * waalewijnDeathFunction (1 / Real.sqrt 3) - 2 * waalewijnDeathFunction 1 -
        waalewijnDeathFunction 0 ∈ Set.Ioo (-0.0130 : ℝ) (-0.0128) ∧
      ∀ b > 0,
        influenceFunction (ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction) b
            (triSymmetricMeasure b) triCentroid < 0 ∧
          (∃ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
            ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction ν <
              ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction
                (triSymmetricMeasure b)) ∧
          ∀ μ_star ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
            (∀ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
              ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction μ_star ≤
                ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction ν) →
            ¬ (ballSupport (closedConvexHull triDemandSet) μ_star ⊆ triDemandSet) := by
  have happly : ∀ t ≥ 0,
      waalewijnDeathFunction t = 1 - (1 + Real.exp (0.679 + 0.262 * t))⁻¹ :=
    fun _ ht ↦ waalewijnDeathFunction_apply_of_nonneg ht
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [happly (1 / Real.sqrt 3) (by positivity), happly 1 zero_le_one, happly 0 le_rfl]
    exact empiricalSurvival_centroid_increment_mem_Ioo
  · have h := not_support_subset_triDemandSet_of_empirical hb happly
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Joint non-vacuity for the `n = 3` support counterexample: for every `b > 0` (with
`waalewijnDeathFunction`), there exists an optimal measure `μ_star` solving `(P)` whose
`ballSupport` is strictly not contained in `triDemandSet`. -/
theorem exists_optimal_not_support_subset_triDemandSet {b : ℝ} (hb : 0 < b) :
    ∃ μ_star ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
      (∀ ν ∈ fixedMassMeasures (closedConvexHull triDemandSet) b,
        ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction μ_star ≤
          ohcaObjective triDemandSet triIncidentMeasure waalewijnDeathFunction ν) ∧
      ¬ (ballSupport (closedConvexHull triDemandSet) μ_star ⊆ triDemandSet) := by
  have : IsProbabilityMeasure triIncidentMeasure := triIncidentMeasure_isProbabilityMeasure
  have hne : triDemandSet.Nonempty := ⟨triVertex1, by simp [triDemandSet]⟩
  have hcmp : IsCompact triDemandSet := by
    rw [triDemandSet_def]
    exact (((Set.finite_singleton triVertex3).insert triVertex2).insert triVertex1).isCompact
  obtain ⟨μ_star, hμ_mem, hopt⟩ :=
    exists_optimal_ohcaObjective hne hcmp triIncidentMeasure waalewijnDeathFunction hb.le
  exact ⟨μ_star, hμ_mem, hopt,
    waalewijnDeathFunction_not_support_subset_triDemandSet.2 b hb |>.2.2 μ_star hμ_mem hopt⟩

end Papers.arxiv_2507_09808
