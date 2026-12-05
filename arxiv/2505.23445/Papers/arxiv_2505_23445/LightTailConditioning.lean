module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Light-Tailed Discrepancy and Almost-Sure Conditional Tail Convergence

Formalizes right and two-sided light-tailed random variables (`results.tex:52`, `appendix.tex:869`),
negative-goal exponential tail decay bounds, and Lemma 6.16
(, `appendix.tex:795-865`, `results.tex:62-65`) of
Majka and El-Mhamdi (`arXiv:2505.23445v2`).

## Main declarations

* `HasRightExpTailRate`, `HasLeftExpTailRate`, `IsRightLightTailed`, `IsLightTailedTwoSided`
  (with `_def` and `_iff` lemmas).
* `HasRightExpTailRate.mono_rate`, `HasRightExpTailRate.eventually_measureReal_Ioi_le`,
  `HasLeftExpTailRate.tendsto_neg_div_exp`, `HasLeftExpTailRate.eventually_measureReal_Iio_neg_le`.
* `lintegral_ofReal_neg_goal_lt_top`, `integrableOn_neg_goal_of_hasRightExpTailRate`,
  `HasRightExpTailRate.lintegral_ofReal_neg_goal_toReal_isLittleO_exp`,
  `HasRightExpTailRate.setIntegral_neg_goal_abs_isLittleO_exp`.
* `condDistrib_rightTail_ae_eq_condExp`, `lemma_HTLT_conditional_converge_as_condExp_nat`,
  `lemma_HTLT_conditional_converge_as_rate`, `lemma_HTLT_conditional_converge_as`.

## Source correspondence

* `results.tex:52`, `appendix.tex:869`: `HasRightExpTailRate`, `HasLeftExpTailRate`,
  `IsRightLightTailed`, `IsLightTailedTwoSided`.
* `appendix.tex:795-865` and `results.tex:62-65`:
  `condDistrib_rightTail_ae_eq_condExp`, `lemma_HTLT_conditional_converge_as_condExp_nat`,
  `lemma_HTLT_conditional_converge_as_rate`, `lemma_HTLT_conditional_converge_as`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace Papers.arxiv_2505_23445

/-! ### Light-tail predicates -/

/-- `X` has right exponential tail rate `s` under `P` if
`P.real {ω | t < X ω} / Real.exp (-s * t) → 0` as `t → ∞`. -/
def HasRightExpTailRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ P.real {ω | t < X ω} / Real.exp (-s * t)) atTop (𝓝 0)

/-- Definitional unfolding of `HasRightExpTailRate`. -/
theorem hasRightExpTailRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : HasRightExpTailRate P X s =
      Tendsto (fun t : ℝ ↦ P.real {ω | t < X ω} / Real.exp (-s * t)) atTop (𝓝 0) :=
  propext Iff.rfl

/-- Characterization of `HasRightExpTailRate`. -/
@[simp]
theorem hasRightExpTailRate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s : ℝ} : HasRightExpTailRate P X s ↔
      Tendsto (fun t : ℝ ↦ P.real {ω | t < X ω} / Real.exp (-s * t)) atTop (𝓝 0) :=
  Iff.rfl

/-- `X` has left exponential tail rate `s` under `P` if
`P.real {ω | X ω < t} / Real.exp (-s * |t|) → 0` as `t → -∞`. -/
def HasLeftExpTailRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ P.real {ω | X ω < t} / Real.exp (-s * |t|)) atBot (𝓝 0)

/-- Definitional unfolding of `HasLeftExpTailRate`. -/
theorem hasLeftExpTailRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (s : ℝ) : HasLeftExpTailRate P X s =
      Tendsto (fun t : ℝ ↦ P.real {ω | X ω < t} / Real.exp (-s * |t|)) atBot (𝓝 0) :=
  propext Iff.rfl

/-- Characterization of `HasLeftExpTailRate`. -/
@[simp]
theorem hasLeftExpTailRate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s : ℝ} : HasLeftExpTailRate P X s ↔
      Tendsto (fun t : ℝ ↦ P.real {ω | X ω < t} / Real.exp (-s * |t|)) atBot (𝓝 0) :=
  Iff.rfl

/-- `X` is right light-tailed under `P` if `HasRightExpTailRate P X s` for some `s > 0`. -/
def IsRightLightTailed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ s > 0, HasRightExpTailRate P X s

/-- Definitional unfolding of `IsRightLightTailed`. -/
theorem isRightLightTailed_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    IsRightLightTailed P X = (∃ s > 0, HasRightExpTailRate P X s) := propext Iff.rfl

/-- Characterization of `IsRightLightTailed`. -/
theorem isRightLightTailed_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} :
    IsRightLightTailed P X ↔ ∃ s > 0, HasRightExpTailRate P X s := Iff.rfl

/-- `X` is two-sided light-tailed under `P` (`results.tex:52`, `appendix.tex:869`) if some `s > 0`
witnesses both `HasRightExpTailRate P X s` and `HasLeftExpTailRate P X s`. -/
def IsLightTailedTwoSided {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ s > 0, HasRightExpTailRate P X s ∧ HasLeftExpTailRate P X s

/-- Definitional unfolding of `IsLightTailedTwoSided`. -/
theorem isLightTailedTwoSided_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    IsLightTailedTwoSided P X = (∃ s > 0, HasRightExpTailRate P X s ∧ HasLeftExpTailRate P X s) :=
  propext Iff.rfl

/-- Characterization of `IsLightTailedTwoSided`. -/
theorem isLightTailedTwoSided_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} :
    IsLightTailedTwoSided P X ↔ ∃ s > 0, HasRightExpTailRate P X s ∧ HasLeftExpTailRate P X s :=
  Iff.rfl

/-! ### Exponential tail monotonicity and bounds -/

/-- Right exponential tail rates are monotone downward: `c ≤ s` implies
`HasRightExpTailRate P X s → HasRightExpTailRate P X c`. -/
theorem HasRightExpTailRate.mono_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s c : ℝ} (h : HasRightExpTailRate P X s) (hcs : c ≤ s) :
    HasRightExpTailRate P X c := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hasRightExpTailRate_iff.mp h) (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact div_le_div_of_nonneg_left measureReal_nonneg (Real.exp_pos _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcs) ht))

/-- Under `HasRightExpTailRate P X s`, for every `c ≤ s`, eventually
`P.real {ω | t < X ω} ≤ Real.exp (-c * t)` as `t → ∞`. -/
theorem HasRightExpTailRate.eventually_measureReal_Ioi_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {s c : ℝ} (h : HasRightExpTailRate P X s) (hcs : c ≤ s) :
    ∀ᶠ t : ℝ in atTop, P.real {ω | t < X ω} ≤ Real.exp (-c * t) := by
  filter_upwards [(hasRightExpTailRate_iff.mp (h.mono_rate hcs)).eventually
    (Iio_mem_nhds (zero_lt_one' ℝ))] with t ht
  exact (div_le_one (Real.exp_pos (-c * t))).mp ht.le

/-- Left exponential tail decay written at `-u` as `u → ∞`. -/
theorem HasLeftExpTailRate.tendsto_neg_div_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {s : ℝ} (h : HasLeftExpTailRate P X s) :
    Tendsto (fun u : ℝ ↦ P.real {ω | X ω < -u} / Real.exp (-s * u)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun u : ℝ ↦ -u) atTop atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨-b, fun u hu ↦ by linarith⟩
  refine ((hasLeftExpTailRate_iff.mp h).comp hneg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  dsimp only [Function.comp_apply]; rw [abs_neg, abs_of_nonneg hu]

/-- Under `HasLeftExpTailRate P X s`, for every `c ≤ s`, eventually
`P.real {ω | X ω < -u} ≤ Real.exp (-c * u)` as `u → ∞`. -/
theorem HasLeftExpTailRate.eventually_measureReal_Iio_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {s c : ℝ} (h : HasLeftExpTailRate P X s) (hcs : c ≤ s) :
    ∀ᶠ u : ℝ in atTop, P.real {ω | X ω < -u} ≤ Real.exp (-c * u) := by
  filter_upwards [h.tendsto_neg_div_exp.eventually (Iio_mem_nhds (zero_lt_one' ℝ)),
    eventually_ge_atTop (0 : ℝ)] with u hu hu0
  exact ((div_le_one (Real.exp_pos (-s * u))).mp hu.le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcs) hu0))

/-! ### Negative-goal exponential-moment estimates -/

private lemma measurableSet_negGoal {Ω : Type*} [MeasurableSpace Ω] {G ξ : Ω → ℝ}
    (hG : Measurable G) (hξ : Measurable ξ) (m : ℝ) :
    MeasurableSet {ω | G ω < 0 ∧ m < G ω + ξ ω} :=
  (hG measurableSet_Iio).inter ((hG.add hξ) measurableSet_Ioi)

private lemma lintegral_ofReal_neg_goal_le_lintegral_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ) (m : ℝ) :
    ∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P ≤
      ∫⁻ t in Ioi (0 : ℝ), P {ω | m + t < ξ ω} := by
  let A : Set Ω := {ω | G ω < 0 ∧ m < G ω + ξ ω}
  have hnn : 0 ≤ᵐ[P.restrict A] fun ω ↦ -G ω :=
    ae_restrict_of_forall_mem (measurableSet_negGoal hG hξ m) fun _ hω ↦ neg_nonneg.mpr hω.1.le
  rw [lintegral_eq_lintegral_meas_lt (P.restrict A) hnn hG.neg.aemeasurable]
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  have hmt : MeasurableSet {ω | t < -G ω} := hG.neg measurableSet_Ioi
  rw [Measure.restrict_apply hmt]
  refine measure_mono fun ω ⟨hωt, hωA⟩ ↦ ?_
  change m + t < ξ ω
  linarith [hωA.2, show t < -G ω from hωt]

private lemma lintegral_Ioi_ofReal_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) ≤
      ENNReal.ofReal (∑' n : ℕ, Real.exp ((n : ℝ) * (-s))) := by
  have hsub : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (n : ℝ) ((n : ℝ) + 1) := fun t ht ↦
    mem_iUnion.mpr ⟨⌊t⌋₊, Nat.floor_le (le_of_lt ht), (Nat.lt_floor_add_one t).le⟩
  refine ((lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hs))]
  refine tsum_le_tsum fun n ↦ ?_
  have hpt : ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (Real.exp (-s * t)) ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (-s))) :=
    fun _ ht ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [ht.1, hs]))
  refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- Under a finite measure `P` and `HasRightExpTailRate P ξ s` with `s > 0`, the negative-goal
part `-G` on `{ω | G ω < 0 ∧ m < G ω + ξ ω}` has finite Lebesgue integral. -/
theorem lintegral_ofReal_neg_goal_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ)
    {s : ℝ} (hs : 0 < s) (hξ_right : HasRightExpTailRate P ξ s) (m : ℝ) :
    ∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hξ_right.eventually_measureReal_Ioi_le le_rfl)
  let T : ℝ := max 0 (M₀ - m)
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 T ∪ Ioi T := fun t ht ↦
    (le_or_gt t T).elim (fun hle ↦ Or.inl ⟨ht, hle⟩) Or.inr
  have h1 : ∫⁻ t in Ioc (0 : ℝ) T, P {ω | m + t < ξ ω} < ⊤ := by
    refine (lintegral_mono fun _ ↦ measure_mono (subset_univ _)).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (measure_lt_top P univ) ENNReal.ofReal_lt_top
  have h2 : ∫⁻ t in Ioi T, P {ω | m + t < ξ ω} < ⊤ := by
    have hle : ∫⁻ t in Ioi T, P {ω | m + t < ξ ω} ≤ ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * m)) * ENNReal.ofReal (Real.exp (-s * t)) := by
      refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)).trans
        (lintegral_mono_set (Ioi_subset_Ioi (le_max_left 0 (M₀ - m))))
      have hmt : M₀ ≤ m + t := by linarith [le_max_right 0 (M₀ - m), show T < t from ht]
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal
        ((hM₀ (m + t) hmt).trans_eq (by rw [mul_add, Real.exp_add]))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_Ioi_ofReal_exp_neg_mul_le hs).trans_lt ENNReal.ofReal_lt_top))
  exact (lintegral_ofReal_neg_goal_le_lintegral_tail hG hξ m).trans_lt
    (((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))

/-- Under a finite measure `P` and `HasRightExpTailRate P ξ s` with `s > 0`, `G` is integrable on
`{ω | G ω < 0 ∧ m < G ω + ξ ω}` for every `m : ℝ`. -/
theorem integrableOn_neg_goal_of_hasRightExpTailRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ)
    {s : ℝ} (hs : 0 < s) (hξ_right : HasRightExpTailRate P ξ s) (m : ℝ) :
    IntegrableOn G {ω | G ω < 0 ∧ m < G ω + ξ ω} P := by
  let A : Set Ω := {ω | G ω < 0 ∧ m < G ω + ξ ω}
  refine ⟨hG.aestronglyMeasurable.restrict, ?_⟩
  have heq : ∫⁻ ω in A, ‖G ω‖ₑ ∂P = ∫⁻ ω in A, ENNReal.ofReal (-G ω) ∂P :=
    setLIntegral_congr_fun (measurableSet_negGoal hG hξ m) fun _ hω ↦ by
      rw [← Real.eNorm_of_nonneg (neg_nonneg.mpr hω.1.le), eNorm_neg]
  rw [HasFiniteIntegral, heq]
  exact lintegral_ofReal_neg_goal_lt_top hG hξ hs hξ_right m

/-- For any `c < s`, `(∫⁻ ω in {G < 0 ∧ m < G + ξ}, ENNReal.ofReal (-G ω) ∂P).toReal` is
`o(exp (-c * m))` as `m → ∞`. -/
theorem HasRightExpTailRate.lintegral_ofReal_neg_goal_toReal_isLittleO_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ}
    (hG : Measurable G) (hξ : Measurable ξ) {s : ℝ} (hs : 0 < s)
    (hξ_right : HasRightExpTailRate P ξ s) {c : ℝ} (hcs : c < s) :
    (fun m : ℝ ↦
      (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal) =o[atTop]
      fun m : ℝ ↦ Real.exp (-c * m) := by
  let C₀ : ℝ := ∑' n : ℕ, Real.exp ((n : ℝ) * (-s))
  have hC₀_nonneg : 0 ≤ C₀ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := ε / (C₀ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((hasRightExpTailRate_iff.mp hξ_right).eventually (Iio_mem_nhds hδ))
  filter_upwards [eventually_ge_atTop (max M₀ 0)] with m hm
  have hm0 : 0 ≤ m := (le_max_right M₀ 0).trans hm
  have hbound_lint :
      ∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P ≤
        ENNReal.ofReal (δ * Real.exp (-s * m) * C₀) := by
    refine (lintegral_ofReal_neg_goal_le_lintegral_tail hG hξ m).trans ?_
    have hpt : ∀ t ∈ Ioi (0 : ℝ), P {ω | m + t < ξ ω} ≤
        ENNReal.ofReal (δ * Real.exp (-s * m)) * ENNReal.ofReal (Real.exp (-s * t)) := by
      intro t ht
      have hmt : M₀ ≤ m + t := by linarith [(le_max_left M₀ 0).trans hm, show (0 : ℝ) < t from ht]
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (mul_nonneg hδ.le (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal
        (((div_le_iff₀ (Real.exp_pos (-s * (m + t)))).mp (hM₀ (m + t) hmt).le).trans_eq
          (by rw [mul_add, Real.exp_add, mul_assoc]))
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (mul_nonneg hδ.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (lintegral_Ioi_ofReal_exp_neg_mul_le hs) zero_le
  have hbound_toReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_lint).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hδ.le (Real.exp_pos _).le) hC₀_nonneg))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hδC : δ * C₀ ≤ ε := by
    rw [show δ * C₀ = ε * (C₀ / (C₀ + 1)) by dsimp [δ]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  calc
    (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal
        ≤ (δ * C₀) * Real.exp (-s * m) := by linarith [hbound_toReal]
    _ ≤ ε * Real.exp (-s * m) := mul_le_mul_of_nonneg_right hδC (Real.exp_pos _).le
    _ ≤ ε * Real.exp (-c * m) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcs.le) hm0)) hε.le

/-- For any `c < s`, `∫ ω in {G < 0 ∧ m < G + ξ}, |G ω| ∂P =o[atTop] (fun m ↦ exp (-c * m))`. -/
theorem HasRightExpTailRate.setIntegral_neg_goal_abs_isLittleO_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ}
    (hG : Measurable G) (hξ : Measurable ξ) {s : ℝ} (hs : 0 < s)
    (hξ_right : HasRightExpTailRate P ξ s) {c : ℝ} (hcs : c < s) :
    (fun m : ℝ ↦ ∫ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, |G ω| ∂P) =o[atTop]
      fun m : ℝ ↦ Real.exp (-c * m) := by
  refine (hξ_right.lintegral_ofReal_neg_goal_toReal_isLittleO_exp hG hξ hs hcs).congr'
    (Eventually.of_forall fun m ↦ ?_) EventuallyEq.rfl
  let A : Set Ω := {ω | G ω < 0 ∧ m < G ω + ξ ω}
  have hA : MeasurableSet A := measurableSet_negGoal hG hξ m
  have hint_neg : IntegrableOn (fun ω ↦ -G ω) A P :=
    (integrableOn_neg_goal_of_hasRightExpTailRate hG hξ hs hξ_right m).neg
  have hnn : 0 ≤ᵐ[P.restrict A] fun ω ↦ -G ω :=
    ae_restrict_of_forall_mem hA fun _ hω ↦ neg_nonneg.mpr hω.1.le
  have h_nonneg : 0 ≤ ∫ ω in A, (-G ω) ∂P :=
    setIntegral_nonneg hA fun _ hω ↦ neg_nonneg.mpr hω.1.le
  dsimp only
  change (∫⁻ ω in A, ENNReal.ofReal (-G ω) ∂P).toReal = ∫ ω in A, |G ω| ∂P
  rw [setIntegral_congr_fun hA fun _ hω ↦ abs_of_neg hω.1, ← ENNReal.toReal_ofReal h_nonneg,
    ofReal_integral_eq_lintegral_ofReal hint_neg hnn]

/-! ### Lemma 6.16: Almost-sure conditional tail convergence -/

/-- The regular conditional right-tail `(condDistrib X Y P (Y ω)).real (Set.Ioi t)` agrees
`P`-almost surely with the conditional expectation of `1_{X > t}` given `σ(Y)`. -/
theorem condDistrib_rightTail_ae_eq_condExp
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    (fun ω ↦ (condDistrib X Y P (Y ω)).real (Set.Ioi t)) =ᵐ[P]
      P[Set.indicator (X ⁻¹' Set.Ioi t) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] :=
  ProbabilityTheory.condDistrib_ae_eq_condExp hY hX measurableSet_Ioi

private lemma markov_condExp_rightTail_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y) (c : ℝ) (n k : ℕ) :
    P.real {ω | (k + 1 : ℝ)⁻¹ ≤
      P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n)} ≤
      (k + 1 : ℝ) * (Real.exp (c * n) * P.real {ω | (n : ℝ) < X ω}) := by
  let C : Ω → ℝ := P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
    MeasurableSpace.comap Y inferInstance]
  let g : Ω → ℝ := fun ω ↦ C ω / Real.exp (-c * n)
  have hg_nn : 0 ≤ᵐ[P] g := (condDistrib_rightTail_ae_eq_condExp hX hY n).symm.mono fun _ hω ↦
    div_nonneg (measureReal_nonneg.trans_eq hω.symm) (Real.exp_pos _).le
  have hm := mul_meas_ge_le_integral_of_nonneg hg_nn (integrable_condExp.div_const _)
    ((k + 1 : ℝ)⁻¹)
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hg_eq : g = fun ω ↦ Real.exp (c * n) * C ω := by
    ext ω; dsimp only [g]; rw [div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv, mul_comm]
  have hint_g : ∫ ω, g ω ∂P = Real.exp (c * n) * P.real {ω | (n : ℝ) < X ω} := by
    rw [hg_eq, integral_const_mul, integral_condExp_indicator hY (hX measurableSet_Ioi)]; rfl
  rw [hint_g] at hm
  calc
    P.real {ω | (k + 1 : ℝ)⁻¹ ≤ g ω} =
        (k + 1 : ℝ) * ((k + 1 : ℝ)⁻¹ * P.real {ω | (k + 1 : ℝ)⁻¹ ≤ g ω}) := by
      field_simp [hkpos.ne']
    _ ≤ (k + 1 : ℝ) * (Real.exp (c * n) * P.real {ω | (n : ℝ) < X ω}) :=
      mul_le_mul_of_nonneg_left hm hkpos.le

private lemma ae_eventually_condExp_rightTail_lt
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {s c : ℝ} (hcs : c < s) (hright : HasRightExpTailRate P X s) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n) < (k + 1 : ℝ)⁻¹ := by
  let S : ℕ → Set Ω := fun n ↦
    {ω | (k + 1 : ℝ)⁻¹ ≤ P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n)}
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hright.eventually_measureReal_Ioi_le le_rfl)
  obtain ⟨N, hN⟩ := exists_nat_ge M₀
  have hsumm_rhs : Summable (fun n : ℕ ↦ P.real (S n)) := by
    refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ ?_) (((summable_nat_add_iff N).mpr (Real.summable_exp_nat_mul_iff.mpr
        (sub_neg.mpr hcs))).mul_left (k + 1 : ℝ)))
    refine (markov_condExp_rightTail_le hX hY c (n + N) k).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hNle : M₀ ≤ ((n + N : ℕ) : ℝ) := hN.trans (Nat.cast_le.mpr (Nat.le_add_left N n))
    exact (mul_le_mul_of_nonneg_left (hM₀ _ hNle) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have htsum_ne : ∑' n : ℕ, P (S n) ≠ ∞ := by
    have heq : (fun n : ℕ ↦ P (S n)) = fun n ↦ ENNReal.ofReal (P.real (S n)) := by
      ext n; rw [ofReal_measureReal]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_rhs]
    exact ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem htsum_ne).mono fun _ hω ↦ hω.mono fun _ hn ↦ lt_of_not_ge hn

/-- Discrete Borel–Cantelli step of Lemma 6.16 (,
`appendix.tex:817-838`): for `0 < c < s`, `P[1_{X > n} | σ(Y)] / exp (-c * n) → 0`
`P`-almost surely along `n : ℕ`. -/
theorem lemma_HTLT_conditional_converge_as_condExp_nat
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {s c : ℝ} (_hc0 : 0 < c) (hcs : c < s) (hright : HasRightExpTailRate P X s) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n))
      atTop (𝓝 0) := by
  have h_all_nonneg : ∀ᵐ ω ∂P, ∀ n : ℕ,
      0 ≤ P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n) :=
    ae_all_iff.mpr fun n ↦ (condDistrib_rightTail_ae_eq_condExp hX hY n).symm.mono fun _ hω ↦
      div_nonneg (measureReal_nonneg.trans_eq hω.symm) (Real.exp_pos _).le
  have h_all_bound : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] ω / Real.exp (-c * n) < (k + 1 : ℝ)⁻¹ :=
    ae_all_iff.mpr (ae_eventually_condExp_rightTail_lt hX hY hcs hright)
  filter_upwards [h_all_nonneg, h_all_bound] with ω hω_nn hω_lt
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hω_nn n),
    fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
  rw [one_div] at hk
  exact (hω_lt k).mono fun _ hn ↦ hn.trans hk

/-- Rate-explicit version of Lemma 6.16 (,
`results.tex:62-65`, `appendix.tex:795-865`): for any `0 < c < s` and
`HasRightExpTailRate P X s`, `(condDistrib X Y P (Y ω)).real (Set.Ioi t) / exp (-c * t) → 0`
as `t → ∞` for `P`-almost every `ω`. -/
theorem lemma_HTLT_conditional_converge_as_rate
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {s c : ℝ} (hc0 : 0 < c) (hcs : c < s) (hright : HasRightExpTailRate P X s) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ (condDistrib X Y P (Y ω)).real (Set.Ioi t) / Real.exp (-c * t))
      atTop (𝓝 0) := by
  have h_ae_eq : ∀ᵐ ω ∂P, ∀ n : ℕ, (condDistrib X Y P (Y ω)).real (Set.Ioi (n : ℝ)) =
      P[Set.indicator (X ⁻¹' Set.Ioi (n : ℝ)) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] ω :=
    ae_all_iff.mpr fun n ↦ condDistrib_rightTail_ae_eq_condExp hX hY n
  filter_upwards [h_ae_eq, lemma_HTLT_conditional_converge_as_condExp_nat hX hY hc0 hcs hright]
    with ω hω_eq hω_nat
  have h_nat_cd : Tendsto
      (fun n : ℕ ↦ (condDistrib X Y P (Y ω)).real (Set.Ioi (n : ℝ)) / Real.exp (-c * n))
      atTop (𝓝 0) :=
    hω_nat.congr fun n ↦ by rw [hω_eq n]
  have h_upper : Tendsto (fun t : ℝ ↦ Real.exp c *
      ((condDistrib X Y P (Y ω)).real (Set.Ioi (⌊t⌋₊ : ℝ)) / Real.exp (-c * (⌊t⌋₊ : ℝ))))
      atTop (𝓝 0) := by
    have hmul := (h_nat_cd.comp (tendsto_nat_floor_atTop (α := ℝ))).const_mul (Real.exp c)
    rwa [mul_zero] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hZ_le := measureReal_mono (Ioi_subset_Ioi (Nat.floor_le ht))
    (measure_ne_top (condDistrib X Y P (Y ω)) _)
  have hexp_le : Real.exp (c * t) ≤ Real.exp c * Real.exp (c * (⌊t⌋₊ : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le hc0.le).trans_eq (by ring))
  calc
    (condDistrib X Y P (Y ω)).real (Set.Ioi t) / Real.exp (-c * t)
        = (condDistrib X Y P (Y ω)).real (Set.Ioi t) * Real.exp (c * t) := by
          rw [div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv]
    _ ≤ (condDistrib X Y P (Y ω)).real (Set.Ioi (⌊t⌋₊ : ℝ)) *
          (Real.exp c * Real.exp (c * (⌊t⌋₊ : ℝ))) :=
        mul_le_mul hZ_le hexp_le (Real.exp_pos _).le measureReal_nonneg
    _ = Real.exp c * ((condDistrib X Y P (Y ω)).real (Set.Ioi (⌊t⌋₊ : ℝ)) /
          Real.exp (-c * (⌊t⌋₊ : ℝ))) := by
        rw [div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv]; ring

/-- **Lemma 6.16** (, `appendix.tex:795-865`,
`results.tex:62-65`): if `X` is right light-tailed under `P`, then there exists `s > 0` such that
`(condDistrib X Y P (Y ω)).real (Set.Ioi t) / Real.exp (-s * t) → 0` as `t → ∞` for `P`-almost
every `ω`. -/
theorem lemma_HTLT_conditional_converge_as
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (hlight : IsRightLightTailed P X) :
    ∃ s > 0, ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ (condDistrib X Y P (Y ω)).real (Set.Ioi t) / Real.exp (-s * t))
      atTop (𝓝 0) := by
  obtain ⟨s, hs, hright⟩ := hlight
  exact ⟨s / 2, half_pos hs,
    lemma_HTLT_conditional_converge_as_rate hX hY (half_pos hs) (half_lt_self hs) hright⟩

end Papers.arxiv_2505_23445

end
