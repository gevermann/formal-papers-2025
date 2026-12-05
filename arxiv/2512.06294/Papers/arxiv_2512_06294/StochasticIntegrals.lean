module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_06294.JumpCalculus

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Transition Kernel, Predictability, and Joint Measurability

Transition probability kernel `K(x, y, t) = ℙ_x(X(t) = y)`, state-sum expansion of expected
outputs, path-space strict past-dependence, and joint `AEStronglyMeasurable` criteria for
pre-jump states and left-continuous counting integrals under standard Lean axioms. (Dynkin's
formula and the Chemical Master Equation live in `DynkinAndCME.lean`, and the compensated
stochastic integral isometry lives in `DynkinAndIsometry.lean`.)

## Main declarations

* `Papers.arxiv_2512_06294.kroneckerDelta`, `transitionKernel`: Kronecker indicator delta and
  discrete transition probability kernel `K(x, y, t) = ℙ_x(X(t) = y)`.
* `Papers.arxiv_2512_06294.IsReactionProcess.transitionKernel_eq_expectedOutput`,
  `IsReactionProcess.expectedOutput_eq_tsum_transitionKernel`: Kronecker representation and
  state-sum expansion of expected outputs (`eq:166`).
* `Papers.arxiv_2512_06294.rtcPreJumpState_isStrictlyPastDependent`,
  `countingIntegralLeft_isStrictlyPastDependent`,
  `compensatedIntegralLeft_isStrictlyPastDependent`,
  `pathwiseLikelihoodRatioLeft_isStrictlyPastDependent`: path-space strict past-dependence
  (predictability) of pre-jump state functionals and strictly prior stochastic integrals.
* `Papers.arxiv_2512_06294.aesm_rtcPreJumpState_comp`, `aesm_state_comp`,
  `aesm_countingIntegralLeft_state`: joint `AEStronglyMeasurable` criteria on product spaces.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:158`) and (`eq:166`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section TransitionKernel

/-- Discrete Kronecker delta `δ_y(x) = 1` if `x = y`, else `0`. -/
def kroneckerDelta {N : ℕ} (y x : Fin N → ℕ) : ℝ :=
  if x = y then 1 else 0

/-- Definitional expansion of `kroneckerDelta`. -/
theorem kroneckerDelta_def {N : ℕ} (y : Fin N → ℕ) :
    kroneckerDelta y = fun x ↦ if x = y then 1 else 0 := by rfl

/-- Pointwise evaluation of `kroneckerDelta`. -/
@[simp]
theorem kroneckerDelta_apply {N : ℕ} (y x : Fin N → ℕ) :
    kroneckerDelta y x = if x = y then 1 else 0 := by rfl

/-- `kroneckerDelta` is bounded in absolute value by `1`. -/
theorem abs_kroneckerDelta_le_one {N : ℕ} (y x : Fin N → ℕ) :
    |kroneckerDelta y x| ≤ 1 := by
  by_cases h : x = y <;> simp [kroneckerDelta_apply, h]

/-- Transition probability kernel `K(x, y, t) = ℙ_x(X(t) = y)`. -/
noncomputable def transitionKernel {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x y : Fin N → ℕ) (t : ℝ) : ℝ :=
  (P x).real {ω | X t ω = y}

/-- Definitional expansion of `transitionKernel`. -/
theorem transitionKernel_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x y : Fin N → ℕ) (t : ℝ) :
    transitionKernel P X x y t = (P x).real {ω | X t ω = y} := by rfl

/-- Pointwise evaluation of `transitionKernel`. -/
@[simp]
theorem transitionKernel_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x y : Fin N → ℕ) (t : ℝ) :
    transitionKernel P X x y t = (P x).real {ω | X t ω = y} := by rfl

/-- The transition kernel takes values in `[0, 1]`. -/
theorem IsReactionProcess.transitionKernel_nonneg_and_le_one {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x y : Fin N → ℕ) (t : ℝ) :
    0 ≤ transitionKernel P X x y t ∧ transitionKernel P X x y t ≤ 1 := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The transition kernel equals the expected output of the Kronecker delta `δ_y`. -/
theorem IsReactionProcess.transitionKernel_eq_expectedOutput {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x y : Fin N → ℕ) (t : ℝ) :
    transitionKernel P X x y t = expectedOutput P X x (kroneckerDelta y) t := by
  have hm : MeasurableSet {ω | X t ω = y} :=
    (hproc.measurable_state_at t) (MeasurableSet.singleton y)
  have hind : (fun ω ↦ kroneckerDelta y (X t ω)) = {ω | X t ω = y}.indicator 1 := by
    ext ω
    by_cases h : X t ω = y <;> simp [kroneckerDelta_apply, h]
  rw [expectedOutput_apply, hind, integral_indicator_one hm, transitionKernel_apply]

/-- Expected output expands as the state-space sum against the transition kernel (`eq:166`). -/
theorem IsReactionProcess.expectedOutput_eq_tsum_transitionKernel {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (t : ℝ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    Summable (fun y ↦ f y * transitionKernel P X x y t) ∧
      expectedOutput P X x f t = ∑' y, f y * transitionKernel P X x y t := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  let ν : Measure (Fin N → ℕ) := (P x).map (X t)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hproc.measurable_state_at t).aemeasurable).mpr
      (hproc.isProbabilityMeasure x)
  obtain ⟨B, hB⟩ := hf
  have hf_int : Integrable f ν :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y ↦ hB y)
  have hν_real : ∀ y : Fin N → ℕ, ν.real {y} = transitionKernel P X x y t := fun y ↦ by
    rw [transitionKernel_apply, measureReal_def, measureReal_def,
      Measure.map_apply (hproc.measurable_state_at t) (MeasurableSet.singleton y)]
    rfl
  have hsum_ν : Summable (fun y : Fin N → ℕ ↦ ν.real {y}) := by
    have h1 : ∑' y : Fin N → ℕ, ν {y} = 1 := by
      have hl := lintegral_countable' (μ := ν) (fun _ ↦ (1 : ENNReal))
      simp only [lintegral_one, measure_univ, one_mul] at hl
      exact hl.symm
    exact ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
  have hsum' : Summable (fun y ↦ f y * transitionKernel P X x y t) := by
    refine Summable.of_norm_bounded (hsum_ν.mul_left B) fun y ↦ ?_
    rw [← hν_real y, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hB y) measureReal_nonneg
  have hint_map : expectedOutput P X x f t = ∫ y, f y ∂ν := by
    rw [expectedOutput_apply,
      ← integral_map (hproc.measurable_state_at t).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable]
  refine ⟨hsum', ?_⟩
  rw [hint_map, integral_countable hf_int]
  refine tsum_congr fun y ↦ ?_
  rw [hν_real y, smul_eq_mul, mul_comm]

end TransitionKernel

section PredictabilityAndMeasurability

private lemma leftCount_eq_of_past {N M : ℕ} {Ω : Type*} {X : ℝ → Ω → (Fin N → ℕ)}
    {R : Fin M → ℝ → Ω → ℕ} {u : ℝ} {ω₁ ω₂ : Ω}
    (hpast : ∀ v < u, X v ω₁ = X v ω₂ ∧ ∀ k, R k v ω₁ = R k v ω₂) (k : Fin M) :
    leftCount (R k · ω₁) u = leftCount (R k · ω₂) u := by
  simp only [leftCount_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ((hpast v hv).2 k).symm.trans h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ((hpast v hv).2 k).trans h⟩⟩

private lemma countingJump_eq_of_past {N M : ℕ} {Ω : Type*} {X : ℝ → Ω → (Fin N → ℕ)}
    {R : Fin M → ℝ → Ω → ℕ} {u s : ℝ} {ω₁ ω₂ : Ω} (hus : u < s)
    (hpast : ∀ v < s, X v ω₁ = X v ω₂ ∧ ∀ k, R k v ω₁ = R k v ω₂) (k : Fin M) :
    countingJump (R k · ω₁) u = countingJump (R k · ω₂) u := by
  have hRu : R k u ω₁ = R k u ω₂ := (hpast u hus).2 k
  have hlcu := leftCount_eq_of_past (fun v hv ↦ hpast v (hv.trans hus)) k
  simp only [countingJump_apply, hRu, hlcu]

private lemma rtcPreJumpState_eq_of_past {N M : ℕ} {Ω : Type*}
    (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} {s : ℝ} {ω₁ ω₂ : Ω}
    (hpast : ∀ u < s, X u ω₁ = X u ω₂ ∧ ∀ k, R k u ω₁ = R k u ω₂) :
    rtcPreJumpState net x₀ (fun k t ↦ R k t ω₁) s =
      rtcPreJumpState net x₀ (fun k t ↦ R k t ω₂) s := by
  ext i
  simp only [rtcPreJumpState_apply, leftCount_eq_of_past hpast]

/-- `rtcPreJumpState` is strictly past-dependent along any trajectory. -/
theorem rtcPreJumpState_isStrictlyPastDependent {N M : ℕ} {Ω : Type*}
    (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ)
    (Φ : (Fin N → ℕ) → ℝ → ℝ) :
    IsStrictlyPastDependent X R
      (fun s ω ↦ Φ (rtcPreJumpState net x₀ (fun k t ↦ R k t ω) s) s) := by
  rw [isStrictlyPastDependent_def]
  intro s ω₁ ω₂ _ hpast
  rw [rtcPreJumpState_eq_of_past net x₀ hpast]

/-- `countingIntegralLeft` on `(a, s)` depends strictly on paths prior to `s` when `0 ≤ a`. -/
theorem countingIntegralLeft_isStrictlyPastDependent {N M : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (k : Fin M) {a : ℝ} (ha : 0 ≤ a)
    (H : ℝ → Ω → ℝ) (hH : IsStrictlyPastDependent X R H) :
    IsStrictlyPastDependent X R (fun s ω ↦ countingIntegralLeft (R k · ω) (H · ω) a s) := by
  rw [isStrictlyPastDependent_def] at hH ⊢
  intro s ω₁ ω₂ _ hpast
  simp only [countingIntegralLeft_apply]
  congr 1
  ext u
  by_cases hu : u ∈ Set.Ioo a s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
      hH (lt_of_le_of_lt ha hu.1) fun v hv ↦ hpast v (hv.trans hu.2),
      countingJump_eq_of_past hu.2 hpast k]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]

/-- Indicator-truncated `compensatedIntegralLeft` on `(a, s)` for `s ≥ a` is strictly
past-dependent. -/
theorem compensatedIntegralLeft_isStrictlyPastDependent {N M : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (k : Fin M) {a : ℝ} (ha : 0 ≤ a)
    (lam H : ℝ → Ω → ℝ) (hlam : IsStrictlyPastDependent X R lam)
    (hH : IsStrictlyPastDependent X R H) :
    IsStrictlyPastDependent X R
      (fun s ω ↦ if a ≤ s then compensatedIntegralLeft (R k · ω) (lam · ω) (H · ω) a s else 0) := by
  have hc_spd := countingIntegralLeft_isStrictlyPastDependent X R k ha H hH
  rw [isStrictlyPastDependent_def] at hc_spd hlam hH ⊢
  intro s ω₁ ω₂ hs hpast
  by_cases has : a ≤ s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h has).elim, ite_eq_left_iff.mpr fun h ↦ (h has).elim]
    simp only [compensatedIntegralLeft_apply, hc_spd hs hpast]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ u ∂volume, u ≠ s := by
      have hset : {u : ℝ | ¬ u ≠ s} = {s} := by ext u; simp
      rw [ae_iff, hset]
      exact measure_singleton s
    filter_upwards [hnull] with u hus huI
    rw [Set.uIoc_of_le has] at huI
    have hu_lt : u < s := huI.2.lt_of_ne hus
    have hu0 : 0 < u := lt_of_le_of_lt ha huI.1
    rw [hlam hu0 fun v hv ↦ hpast v (hv.trans hu_lt),
      hH hu0 fun v hv ↦ hpast v (hv.trans hu_lt)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (has h).elim, ite_eq_right_iff.mpr fun h ↦ (has h).elim]

/-- `pathwiseLikelihoodRatioLeft` truncated to `a ≤ s` is strictly past-dependent. -/
theorem pathwiseLikelihoodRatioLeft_isStrictlyPastDependent {N M : ℕ} {Ω : Type*}
    (net : StochasticReactionNetwork N M) (q : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ)
    {a : ℝ} (_ha : 0 ≤ a) :
    IsStrictlyPastDependent X R
      (fun s ω ↦ if a ≤ s then pathwiseLikelihoodRatioLeft net q x₀ (X · ω) (R · · ω) a s
        else 0) := by
  rw [isStrictlyPastDependent_def]
  intro s ω₁ ω₂ _ hpast
  by_cases has : a ≤ s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h has).elim, ite_eq_left_iff.mpr fun h ↦ (h has).elim]
    simp only [pathwiseLikelihoodRatioLeft_apply]
    have h1 : ∀ k : Fin M,
        countingIntegralLeft (R k · ω₁)
          (fun u ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ (R · · ω₁) u) /
            q k (rtcPreJumpState net x₀ (R · · ω₁) u) u)) a s =
        countingIntegralLeft (R k · ω₂)
          (fun u ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ (R · · ω₂) u) /
            q k (rtcPreJumpState net x₀ (R · · ω₂) u) u)) a s := fun k ↦ by
      simp only [countingIntegralLeft_apply]
      congr 1
      ext u
      by_cases hu : u ∈ Set.Ioo a s
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
          rtcPreJumpState_eq_of_past net x₀ fun v hv ↦ hpast v (hv.trans hu.2),
          countingJump_eq_of_past hu.2 hpast k]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    have h2 : ∀ k : Fin M,
        (∫ u in a..s, (net.propensity k (X u ω₁) - q k (X u ω₁) u)) =
        ∫ u in a..s, (net.propensity k (X u ω₂) - q k (X u ω₂) u) := fun k ↦ by
      refine intervalIntegral.integral_congr_ae ?_
      have hnull : ∀ᵐ u ∂volume, u ≠ s := by
        have hset : {u : ℝ | ¬ u ≠ s} = {s} := by ext u; simp
        rw [ae_iff, hset]
        exact measure_singleton s
      filter_upwards [hnull] with u hus huI
      rw [Set.uIoc_of_le has] at huI
      rw [(hpast u (huI.2.lt_of_ne hus)).1]
    congr 1
    simp_rw [h1, h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (has h).elim, ite_eq_right_iff.mpr fun h ↦ (has h).elim]

private lemma measurable_ratLeftCount {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (R : Fin M → ℝ → Ω → ℕ) (hR : ∀ k, Measurable (Function.uncurry (R k))) (k : Fin M) :
    Measurable (fun p : ℝ × Ω ↦
      (⨆ q : ℚ, if (q : ℝ) < p.1 then (R k q p.2 : ℕ∞) else 0).toNat) := by
  let g (q : ℚ) (p : ℝ × Ω) : ℕ := if (q : ℝ) < p.1 then R k q p.2 else 0
  let S (p : ℝ × Ω) : ℕ∞ := ⨆ q : ℚ, (g q p : ℕ∞)
  have hg_meas : ∀ q : ℚ, Measurable (g q) := fun q ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((hR k).comp (measurable_const.prodMk measurable_snd)) measurable_const
  have hL_eq : (fun p : ℝ × Ω ↦
      (⨆ q : ℚ, if (q : ℝ) < p.1 then (R k q p.2 : ℕ∞) else 0).toNat) = fun p ↦ (S p).toNat := by
    ext p
    congr 1
    refine iSup_congr fun q ↦ ?_
    dsimp [g]
    split_ifs <;> simp
  rw [hL_eq]
  have h_pos : ∀ n : ℕ, n ≠ 0 → MeasurableSet {p : ℝ × Ω | (S p).toNat = n} := by
    intro n hn
    have hset : {p : ℝ × Ω | (S p).toNat = n} =
        (⋂ q : ℚ, (g q) ⁻¹' Set.Iic n) ∩ (⋃ q : ℚ, (g q) ⁻¹' Set.Ici n) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      rw [ENat.toNat_eq_iff hn, le_antisymm_iff]
      constructor
      · rintro ⟨hle, hge⟩
        refine ⟨fun q ↦ Nat.cast_le.mp ((le_iSup (fun q : ℚ ↦ (g q p : ℕ∞)) q).trans hle), ?_⟩
        by_contra hno
        push Not at hno
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hle_m : S p ≤ (m : ℕ∞) :=
          iSup_le fun q ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno q))
        have hlt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self m)
        exact not_le_of_gt (hle_m.trans_lt hlt) hge
      · rintro ⟨hle, q, hge⟩
        exact ⟨iSup_le fun q' ↦ Nat.cast_le.mpr (hle q'),
          (Nat.cast_le.mpr hge).trans (le_iSup (fun q' : ℚ ↦ (g q' p : ℕ∞)) q)⟩
    rw [hset]
    exact (MeasurableSet.iInter fun q ↦ (hg_meas q) .of_discrete).inter
      (MeasurableSet.iUnion fun q ↦ (hg_meas q) .of_discrete)
  refine measurable_to_countable fun p ↦ ?_
  by_cases hn : (S p).toNat = 0
  · rw [hn]
    have h0 : (fun q : ℝ × Ω ↦ (S q).toNat) ⁻¹' {0} =
        (⋃ m : {m : ℕ // m ≠ 0}, {q : ℝ × Ω | (S q).toNat = m.1})ᶜ := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, Subtype.exists, ne_eq]
      exact ⟨fun h ⟨m, hm, hqm⟩ ↦ hm (h ▸ hqm).symm, fun h ↦ by
        by_contra hne
        exact h ⟨(S q).toNat, hne, rfl⟩⟩
    rw [h0]
    exact (MeasurableSet.iUnion fun m : {m : ℕ // m ≠ 0} ↦ h_pos m.1 m.2).compl
  · exact h_pos _ hn

private lemma measurable_uncurry_discrete {N : ℕ} (Φ : (Fin N → ℕ) → ℝ → ℝ)
    (hΦ : ∀ y, Measurable (Φ y)) : Measurable (Function.uncurry Φ) := by
  intro U hU
  have hset : (Function.uncurry Φ) ⁻¹' U = ⋃ y : Fin N → ℕ, ({y} ×ˢ (Φ y ⁻¹' U)) := by
    ext ⟨y, s⟩; simp
  rw [hset]
  exact MeasurableSet.iUnion fun y ↦ (MeasurableSet.singleton y).prod ((hΦ y) hU)

/-- Joint `AEStronglyMeasurable` property of `Φ(X(s⁻), s)` for any product measure
`μ.prod (P x)` along an inhomogeneous reaction process. -/
theorem aesm_rtcPreJumpState_comp {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x₀ : Fin N → ℕ) (x : Fin N → ℕ) {μ : Measure ℝ}
    (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ : ∀ y, Measurable (Φ y)) :
    AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ Φ (rtcPreJumpState net x₀ (fun k t ↦ R k t p.2) p.1) p.1)
      (μ.prod (P x)) := by
  let L_rat (k : Fin M) (p : ℝ × Ω) : ℕ :=
    (⨆ q : ℚ, if (q : ℝ) < p.1 then (R k q p.2 : ℕ∞) else 0).toNat
  let X_rat (p : ℝ × Ω) : Fin N → ℕ :=
    fun i ↦ ((x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (L_rat k p : ℤ)).toNat
  have hL_meas : ∀ k : Fin M, Measurable (L_rat k) :=
    measurable_ratLeftCount R hproc.measurable_count
  have hX_meas : Measurable X_rat := by
    refine Measurable.of_eval fun i ↦ ?_
    have hsum : Measurable (fun p : ℝ × Ω ↦
        ∑ k : Fin M, net.stoich k i * (L_rat k p : ℤ)) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((measurable_of_countable (fun n : ℕ ↦ (n : ℤ))).comp (hL_meas k))
    exact (measurable_of_countable Int.toNat).comp (measurable_const.add hsum)
  have hΦ_meas : Measurable (fun p : ℝ × Ω ↦ Φ (X_rat p) p.1) :=
    (measurable_uncurry_discrete Φ hΦ).comp (hX_meas.prodMk measurable_fst)
  have hae : (fun p : ℝ × Ω ↦ Φ (X_rat p) p.1) =ᵐ[μ.prod (P x)]
      fun p : ℝ × Ω ↦ Φ (rtcPreJumpState net x₀ (fun k t ↦ R k t p.2) p.1) p.1 := by
    have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
    have hmono_ae : ∀ᵐ ω ∂(P x), ∀ k : Fin M, Monotone (fun t ↦ R k t ω) :=
      (hproc.ae_trajectory x).mono fun _ hω k ↦ hω.count_mono k
    have hprod_ae : ∀ᵐ p : ℝ × Ω ∂(μ.prod (P x)),
        ∀ k : Fin M, Monotone (fun t ↦ R k t p.2) :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P x)).ae hmono_ae
    refine hprod_ae.mono fun p hp ↦ ?_
    have hLeq : ∀ k : Fin M, L_rat k p = leftCount (R k · p.2) p.1 := fun k ↦ by
      have hr := leftCount_eq_iSup_rat (hp k) p.1
      dsimp only [L_rat]
      rw [← hr]
      rfl
    have hXeq : X_rat p = rtcPreJumpState net x₀ (fun k t ↦ R k t p.2) p.1 := by
      ext i
      simp only [X_rat, rtcPreJumpState_apply, hLeq]
    dsimp only
    rw [hXeq]
  exact hΦ_meas.aestronglyMeasurable.congr hae

/-- Joint `AEStronglyMeasurable` property of `(s, ω) ↦ Φ (X s ω) s` on any product measure
`μ.prod ν` when `∀ y, Measurable (Φ y)` and `(t, ω) ↦ X t ω` is measurable. -/
theorem aesm_state_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → (Fin N → ℕ)} (hX : Measurable (Function.uncurry X))
    {μ : Measure ℝ} {ν : Measure Ω} (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ : ∀ y, Measurable (Φ y)) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ Φ (X p.1 p.2) p.1) (μ.prod ν) :=
  ((measurable_uncurry_discrete Φ hΦ).comp (hX.prodMk measurable_fst)).aestronglyMeasurable

private lemma countingIntegralLeft_tendsto_dyadic {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) (k : Fin M) {a s : ℝ} (has : a ≤ s)
    (hsT : s ≤ T) (ha : 0 ≤ a)
    (φ : (Fin N → ℕ) → ℝ → ℝ) (hφ_cont : ∀ y, ContinuousOn (φ y) (Set.Icc a s)) :
    Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (2 ^ n),
        let tL := a + (s - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        let tR := a + (s - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        ((R k tR : ℝ) - (R k tL : ℝ)) * φ (X tL) tL)
      atTop (𝓝 (countingIntegralLeft (R k) (fun u ↦ φ (rtcPreJumpState net x₀ R u) u) a s)) := by
  classical
  rcases has.eq_or_lt with rfl | has_lt
  · simp
  · let J_all := Finset.biUnion Finset.univ fun k' : Fin M ↦
      (finite_jumpSet_Ioo (htraj.count_mono k') a s).toFinset
    let F := insert a (insert s J_all)
    have ha_mem : a ∈ F := Finset.mem_insert_self a _
    have hs_mem : s ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self s _)
    let P_pairs := (F ×ˢ F).filter (fun p ↦ p.1 < p.2)
    have hP_ne : P_pairs.Nonempty := ⟨(a, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha_mem, hs_mem⟩, has_lt⟩⟩
    let δ_min : ℝ := (P_pairs.image (fun p ↦ p.2 - p.1)).min' (Finset.image_nonempty.mpr hP_ne)
    have hδ_pos : 0 < δ_min := by
      rw [Finset.lt_min'_iff]
      rintro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      exact sub_pos.mpr (Finset.mem_filter.mp hp).2
    have hδ_le : ∀ u v : ℝ, u ∈ F → v ∈ F → u < v → δ_min ≤ v - u := by
      intro u v hu hv huv
      exact Finset.min'_le _ (v - u) (Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩)
    let S_n (n : ℕ) : ℝ :=
      ∑ j ∈ Finset.range (2 ^ n),
        let tL := a + (s - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        let tR := a + (s - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        ((R k tR : ℝ) - (R k tL : ℝ)) * φ (X tL) tL
    have h_eventually_eq : ∀ᶠ n : ℕ in atTop,
        ∃ inj : J_all → ℝ,
          S_n n = ∑ u : J_all,
            (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) ∧
          ∀ u : J_all, inj u ∈ Set.Icc a s ∧ |inj u - u.1| ≤ (s - a) / ((2 ^ n + 1 : ℕ) : ℝ) := by
      have hpow : Tendsto (fun n : ℕ ↦ (s - a) / ((2 ^ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hpow_real : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
          hpow_real.atTop_add tendsto_const_nhds
      filter_upwards [hpow.eventually (gt_mem_nhds (half_pos hδ_pos))] with n hn
      have h2n1_pos : (0 : ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) := by positivity
      let mesh : ℝ := (s - a) / ((2 ^ n + 1 : ℕ) : ℝ)
      let grid (j : ℕ) : ℝ := a + (s - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
      have hgrid_step : ∀ j : ℕ, grid (j + 1) - grid j = mesh := fun j ↦ by
        simp only [grid, mesh, Nat.cast_add, Nat.cast_one]
        ring
      have hgrid_mono : Monotone grid := fun j₁ j₂ hj ↦ by
        simp only [grid]
        gcongr
      have hgrid_0 : grid 0 = a := by simp [grid]
      have hgrid_end : s - grid (2 ^ n) = mesh := by
        simp only [grid, mesh, Nat.cast_add, Nat.cast_one]
        field_simp [h2n1_pos.ne']
        ring
      have hgrid_bounds : ∀ j ∈ Finset.range (2 ^ n),
          a ≤ grid j ∧ grid (j + 1) < s := by
        intro j hj
        have h1 : a ≤ grid j := by rw [← hgrid_0]; exact hgrid_mono (Nat.zero_le _)
        have h2 : grid (j + 1) ≤ grid (2 ^ n) :=
          hgrid_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
        have hm_pos : 0 < mesh := div_pos (sub_pos.mpr has_lt) h2n1_pos
        exact ⟨h1, by linarith⟩
      have hcell : ∀ u ∈ J_all, ∃! j ∈ Finset.range (2 ^ n), grid j < u ∧ u ≤ grid (j + 1) := by
        intro u hu
        have huI : u ∈ Set.Ioo a s := by
          rcases Finset.mem_biUnion.mp hu with ⟨k', _, hk'⟩
          exact ((Set.Finite.mem_toFinset _).mp hk').1
        have huF : u ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
        have hu_le_end : u ≤ grid (2 ^ n) := by
          have hgap := hδ_le u s huF hs_mem huI.2
          have hlt2 : mesh < δ_min / 2 := hn
          linarith [hδ_pos]
        have hS : (Finset.filter (fun j ↦ u ≤ grid (j + 1)) (Finset.range (2 ^ n))).Nonempty := by
          refine ⟨2 ^ n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.sub_lt (Nat.pow_pos Nat.zero_lt_two) Nat.one_pos), ?_⟩⟩
          rwa [Nat.sub_add_cancel (Nat.pow_pos Nat.zero_lt_two)]
        let j₀ := (Finset.filter (fun j ↦ u ≤ grid (j + 1)) (Finset.range (2 ^ n))).min' hS
        have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
        have hj₀_lt : grid j₀ < u := by
          rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
          · rw [hj0, hgrid_0]
            exact huI.1
          · by_contra hle
            push Not at hle
            have hmem' : j₀ - 1 ∈ Finset.filter (fun j ↦ u ≤ grid (j + 1))
                (Finset.range (2 ^ n)) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (lt_of_lt_of_le (Nat.sub_lt hjpos Nat.one_pos)
                  (Finset.mem_range.mp hj₀_mem.1).le), ?_⟩
              rw [Nat.sub_add_cancel hjpos]
              exact hle
            have hle' := Finset.min'_le _ _ hmem'
            omega
        refine ⟨j₀, ⟨hj₀_mem.1, hj₀_lt, hj₀_mem.2⟩, fun j ⟨_, hj1, hj2⟩ ↦ ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : grid (j + 1) ≤ grid j₀ := hgrid_mono (Nat.succ_le_of_lt hlt)
          linarith
        · have : grid (j₀ + 1) ≤ grid j := hgrid_mono (Nat.succ_le_of_lt hgt)
          linarith
      choose inj hinj_spec hinj_uniq using hcell
      let injFin : J_all → Fin (2 ^ n) := fun u ↦
        ⟨inj u.1 u.2, Finset.mem_range.mp (hinj_spec u.1 u.2).1⟩
      have hinj_inj : Function.Injective injFin := by
        intro u₁ u₂ heq
        by_contra hne
        have h1 := (hinj_spec u₁.1 u₁.2).2
        have h2 := (hinj_spec u₂.1 u₂.2).2
        have hj_eq : inj u₁.1 u₁.2 = inj u₂.1 u₂.2 := congrArg Fin.val heq
        rw [hj_eq] at h1
        have hgap : |u₁.1 - u₂.1| ≤ mesh := by
          rw [abs_le]
          constructor <;> linarith [hgrid_step (inj u₂.1 u₂.2)]
        have hu1F : u₁.1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u₁.2)
        have hu2F : u₂.1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u₂.2)
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
        · have := hδ_le _ _ hu1F hu2F hlt
          have hlt2 : mesh < δ_min / 2 := hn
          linarith [abs_sub_comm u₁.1 u₂.1, le_abs_self (u₂.1 - u₁.1)]
        · have := hδ_le _ _ hu2F hu1F hgt
          have hlt2 : mesh < δ_min / 2 := hn
          linarith [le_abs_self (u₁.1 - u₂.1)]
      have hno_other_jump : ∀ u : J_all, ∀ k' : Fin M,
          ∀ v ∈ Set.Ioc (grid (inj u.1 u.2)) (grid (inj u.1 u.2 + 1)),
          v ≠ u.1 → countingJump (R k') v = 0 := by
        intro u k' v hv hvu
        by_contra hv0
        have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
        have hvI : v ∈ Set.Ioo a s := ⟨lt_of_le_of_lt hb.1 hv.1, lt_of_le_of_lt hv.2 hb.2⟩
        have hvJ : v ∈ J_all := Finset.mem_biUnion.mpr
          ⟨k', Finset.mem_univ k', (Set.Finite.mem_toFinset _).mpr ⟨hvI, Nat.pos_of_ne_zero hv0⟩⟩
        have hu_spec := (hinj_spec u.1 u.2).2
        have hgap : |v - u.1| ≤ mesh := by
          rw [abs_le]
          constructor <;> linarith [hv.1, hv.2, hu_spec.1, hu_spec.2, hgrid_step (inj u.1 u.2)]
        have huF : u.1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)
        have hvF : v ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvJ)
        rcases lt_or_gt_of_ne hvu with hlt | hgt
        · have := hδ_le _ _ hvF huF hlt
          have hlt2 : mesh < δ_min / 2 := hn
          linarith [abs_sub_comm v u.1, le_abs_self (u.1 - v)]
        · have := hδ_le _ _ huF hvF hgt
          have hlt2 : mesh < δ_min / 2 := hn
          linarith [le_abs_self (v - u.1)]
      have hterm_at_jump : ∀ u : J_all,
          ((R k (grid (inj u.1 u.2 + 1)) : ℝ) - (R k (grid (inj u.1 u.2)) : ℝ)) *
              φ (X (grid (inj u.1 u.2))) (grid (inj u.1 u.2)) =
            (countingJump (R k) u.1 : ℝ) *
              φ (rtcPreJumpState net x₀ R u.1) (grid (inj u.1 u.2)) := by
        intro u
        have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
        have hu_spec := (hinj_spec u.1 u.2).2
        have hjump_int : (R k (grid (inj u.1 u.2 + 1)) : ℝ) - (R k (grid (inj u.1 u.2)) : ℝ) =
            countingJump (R k) u.1 := by
          rw [← countingIntegral_one (htraj.count_mono k) (htraj.count_right_continuous k)
            (hgrid_mono (Nat.le_succ _)), countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
          by_cases hju : 0 < countingJump (R k) u.1
          · rw [Finset.sum_eq_single u.1]
            · simp
            · intro v hv hvu
              have hvIoc := ((Set.Finite.mem_toFinset _).mp hv).1
              rw [hno_other_jump u k v hvIoc hvu]
              simp
            · intro hnot
              exfalso
              apply hnot
              rw [Set.Finite.mem_toFinset]
              exact ⟨⟨hu_spec.1, hu_spec.2⟩, hju⟩
          · have hj0 : countingJump (R k) u.1 = 0 := Nat.eq_zero_of_not_pos hju
            rw [hj0]
            simp only [Nat.cast_zero]
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have hvIoc := ((Set.Finite.mem_toFinset _).mp hv).1
            by_cases hvu : v = u.1
            · subst hvu; rw [hj0]; simp
            · rw [hno_other_jump u k v hvIoc hvu]; simp
        have hno_before : ∀ k' : Fin M, ∀ v ∈ Set.Ioo (grid (inj u.1 u.2)) u.1,
            countingJump (R k') v = 0 := fun k' v hv ↦
          hno_other_jump u k' v ⟨hv.1, hv.2.le.trans hu_spec.2⟩ hv.2.ne
        have hX_eq : X (grid (inj u.1 u.2)) = rtcPreJumpState net x₀ R u.1 := by
          have hlc : ∀ k' : Fin M, leftCount (R k') u.1 = R k' (grid (inj u.1 u.2)) := fun k' ↦
            leftCount_eq_of_no_jumps_Ioo (htraj.count_mono k') (htraj.count_right_continuous k')
              hu_spec.1 (hno_before k')
          have hu_T : u.1 ≤ T := (hu_spec.2.trans hb.2.le).trans hsT
          ext i
          rw [rtcPreJumpState_apply]
          simp_rw [hlc]
          rw [← htraj.rtc_eq (grid (inj u.1 u.2)) (ha.trans hb.1)
            (hu_spec.1.le.trans hu_T) i, Int.toNat_natCast]
        rw [hjump_int, hX_eq]
      have hterm_nonjump : ∀ j ∈ Finset.range (2 ^ n),
          (∀ u : J_all, inj u.1 u.2 ≠ j) →
          ((R k (grid (j + 1)) : ℝ) - (R k (grid j) : ℝ)) * φ (X (grid j)) (grid j) = 0 := by
        intro j hj hnot
        have hno_j : ∀ v ∈ Set.Ioc (grid j) (grid (j + 1)), countingJump (R k) v = 0 := by
          intro v hv
          by_contra hv0
          have hb := hgrid_bounds j hj
          have hvI : v ∈ Set.Ioo a s := ⟨lt_of_le_of_lt hb.1 hv.1, lt_of_le_of_lt hv.2 hb.2⟩
          have hvJ : v ∈ J_all := Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ k, (Set.Finite.mem_toFinset _).mpr ⟨hvI, Nat.pos_of_ne_zero hv0⟩⟩
          have huniq := hinj_uniq v hvJ j ⟨hj, hv.1, hv.2⟩
          exact hnot ⟨v, hvJ⟩ huniq.symm
        have hR_eq : R k (grid (j + 1)) = R k (grid j) :=
          eq_of_no_jumps_Ioc (htraj.count_mono k) (htraj.count_right_continuous k)
            hno_j (grid (j + 1)) ⟨hgrid_mono (Nat.le_succ _), le_rfl⟩
        rw [hR_eq, sub_self, zero_mul]
      let P_img := J_all.attach.image (fun u : J_all ↦ inj u.1 u.2)
      have hP_sub : P_img ⊆ Finset.range (2 ^ n) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
        exact (hinj_spec u.1 u.2).1
      have hS_eq : S_n n = ∑ u : J_all,
          (countingJump (R k) u.1 : ℝ) *
            φ (rtcPreJumpState net x₀ R u.1) (grid (inj u.1 u.2)) := by
        dsimp only [S_n]
        change ∑ j ∈ Finset.range (2 ^ n),
          ((R k (grid (j + 1)) : ℝ) - (R k (grid j) : ℝ)) * φ (X (grid j)) (grid j) = _
        rw [← Finset.sum_subset hP_sub]
        · rw [Finset.sum_image]
          · simpa only [Finset.univ_eq_attach] using
              Finset.sum_congr rfl fun (u : J_all) _ ↦ hterm_at_jump u
          · intro u₁ _ u₂ _ heq
            exact hinj_inj (Fin.ext heq)
        · intro j hj hnot
          refine hterm_nonjump j hj fun u hu ↦ hnot ?_
          exact Finset.mem_image.mpr ⟨u, Finset.mem_attach _ u, hu⟩
      refine ⟨fun u ↦ grid (inj u.1 u.2), hS_eq, fun u ↦ ?_⟩
      have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
      have hu_spec := (hinj_spec u.1 u.2).2
      refine ⟨⟨hb.1, ((hgrid_mono (Nat.le_succ _)).trans hb.2.le)⟩, ?_⟩
      rw [abs_le]
      constructor <;> linarith [hgrid_step (inj u.1 u.2)]
    have htarget : countingIntegralLeft (R k) (fun u ↦ φ (rtcPreJumpState net x₀ R u) u) a s =
        ∑ u : J_all, (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1 := by
      rw [countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k)]
      have hsub : (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset ⊆ J_all := by
        intro u hu
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hu⟩
      rw [Finset.sum_subset hsub]
      · simpa only [Finset.univ_eq_attach] using (Finset.sum_attach J_all
          fun u ↦ (countingJump (R k) u : ℝ) * φ (rtcPreJumpState net x₀ R u) u).symm
      · intro u hu hnot
        have huI : u ∈ Set.Ioo a s := by
          rcases Finset.mem_biUnion.mp hu with ⟨k', _, hk'⟩
          exact ((Set.Finite.mem_toFinset _).mp hk').1
        have hj0 : countingJump (R k) u = 0 := by
          by_contra hne
          exact hnot ((Set.Finite.mem_toFinset _).mpr ⟨huI, Nat.pos_of_ne_zero hne⟩)
        rw [hj0]
        simp
    rw [htarget, Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (s - a) / ((2 ^ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hpow_real : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
        hpow_real.atTop_add tendsto_const_nhds
    have h_unif : ∀ u : J_all, ∃ δu > 0, ∀ t ∈ Set.Icc a s, |t - u.1| ≤ δu →
        |φ (rtcPreJumpState net x₀ R u.1) t - φ (rtcPreJumpState net x₀ R u.1) u.1| ≤
          ε / (2 * ((J_all.card : ℝ) + 1) * ((countingJump (R k) u.1 : ℝ) + 1)) := by
      intro u
      have huI : u.1 ∈ Set.Ioo a s := by
        rcases Finset.mem_biUnion.mp u.2 with ⟨k', _, hk'⟩
        exact ((Set.Finite.mem_toFinset _).mp hk').1
      have hcont_u :=
        (hφ_cont (rtcPreJumpState net x₀ R u.1)).continuousWithinAt ⟨huI.1.le, huI.2.le⟩
      have hεu : 0 < ε / (2 * ((J_all.card : ℝ) + 1) * ((countingJump (R k) u.1 : ℝ) + 1)) := by
        positivity
      rw [Metric.continuousWithinAt_iff] at hcont_u
      obtain ⟨δu, hδu, hδu_spec⟩ := hcont_u _ hεu
      refine ⟨δu / 2, half_pos hδu, fun t ht hdist ↦ ?_⟩
      exact (hδu_spec ht (lt_of_le_of_lt hdist (half_lt_self hδu))).le
    choose δu hδu_pos hδu_spec using h_unif
    have hmin_delta : ∃ δ > 0, ∀ u : J_all, δ ≤ δu u := by
      by_cases hJne : Nonempty J_all
      · let S := (Finset.univ : Finset J_all).image (fun u : J_all ↦ δu u)
        have hSne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
        refine ⟨S.min' hSne, ?_, fun u ↦ Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
        rw [gt_iff_lt, Finset.lt_min'_iff]
        rintro d hd
        rcases Finset.mem_image.mp hd with ⟨u, _, rfl⟩
        exact hδu_pos u
      · exact ⟨1, zero_lt_one, fun u ↦ (hJne ⟨u⟩).elim⟩
    obtain ⟨δ, hδpos, hδle⟩ := hmin_delta
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_eventually_eq
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hδpos))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨inj, hS_eq, hinj_spec⟩ := hN₁ n (le_of_max_le_left hn)
    have hmesh_lt : (s - a) / ((2 ^ n + 1 : ℕ) : ℝ) < δ := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq]
    change |S_n n - _| < ε
    rw [hS_eq, ← Finset.sum_sub_distrib]
    have hsum_le : |∑ u : J_all,
        ((countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
          (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1)| ≤
        ∑ u : J_all,
          |(countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
            (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ u : J_all,
        |(countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
          (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1| ≤
        ε / (2 * ((J_all.card : ℝ) + 1)) := by
      intro u
      have hu_spec := hinj_spec u
      have hdiff := hδu_spec u (inj u) hu_spec.1 (hu_spec.2.trans (hmesh_lt.le.trans (hδle u)))
      have h1 : (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
            (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1 =
          (countingJump (R k) u.1 : ℝ) *
            (φ (rtcPreJumpState net x₀ R u.1) (inj u) - φ (rtcPreJumpState net x₀ R u.1) u.1) := by
        ring
      rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hle1 : (countingJump (R k) u.1 : ℝ) ≤ (countingJump (R k) u.1 : ℝ) + 1 := by linarith
      calc (countingJump (R k) u.1 : ℝ) *
            |φ (rtcPreJumpState net x₀ R u.1) (inj u) - φ (rtcPreJumpState net x₀ R u.1) u.1|
          ≤ (countingJump (R k) u.1 : ℝ) *
              (ε / (2 * ((J_all.card : ℝ) + 1) * ((countingJump (R k) u.1 : ℝ) + 1))) := by
            gcongr
        _ ≤ ((countingJump (R k) u.1 : ℝ) + 1) *
              (ε / (2 * ((J_all.card : ℝ) + 1) * ((countingJump (R k) u.1 : ℝ) + 1))) := by
            gcongr
        _ = ε / (2 * ((J_all.card : ℝ) + 1)) := by
            have hpos1 : (0 : ℝ) < (countingJump (R k) u.1 : ℝ) + 1 := by positivity
            have hpos2 : (0 : ℝ) < (J_all.card : ℝ) + 1 := by positivity
            field_simp [hpos1.ne', hpos2.ne']
    have hbound : ∑ u : J_all,
        |(countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
          (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1| ≤ ε / 2 := by
      calc ∑ u : J_all,
            |(countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) (inj u) -
              (countingJump (R k) u.1 : ℝ) * φ (rtcPreJumpState net x₀ R u.1) u.1|
          ≤ ∑ _ : J_all, (ε / (2 * ((J_all.card : ℝ) + 1))) :=
            Finset.sum_le_sum fun u _ ↦ hterm_le u
        _ = (J_all.card : ℝ) * (ε / (2 * ((J_all.card : ℝ) + 1))) := by
            simp [Finset.sum_const]
        _ ≤ ((J_all.card : ℝ) + 1) * (ε / (2 * ((J_all.card : ℝ) + 1))) := by
            gcongr
            linarith
        _ = ε / 2 := by
            have hpos2 : (0 : ℝ) < (J_all.card : ℝ) + 1 := by positivity
            field_simp [hpos2.ne']
    linarith

/-- Joint `AEStronglyMeasurable` property of `countingIntegralLeft (R k · ω) (φ (X(·⁻)) ·) a s`
on `(Ioc 0 b) × Ω` when `∀ y, ContinuousOn (φ y) (Set.Icc a b)`. -/
theorem aesm_countingIntegralLeft_state {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ T)
    (φ : (Fin N → ℕ) → ℝ → ℝ) (hφ_cont : ∀ y, ContinuousOn (φ y) (Set.Icc a b)) :
    AEStronglyMeasurable
      (fun p : ℝ × Ω ↦
        if a ≤ p.1 ∧ p.1 ≤ b then
          countingIntegralLeft (R k · p.2)
            (fun u ↦ φ (rtcPreJumpState net x (R · · p.2) u) u) a p.1
        else 0)
      ((volume.restrict (Set.Ioc 0 b)).prod (P x)) := by
  let ψ (y : Fin N → ℕ) : ℝ → ℝ := (Set.Icc a b).piecewise (φ y) (fun _ ↦ 0)
  have hψ_meas : ∀ y, Measurable (ψ y) := fun y ↦
    ContinuousOn.measurable_piecewise (hφ_cont y) continuousOn_const measurableSet_Icc
  let S_n (n : ℕ) (p : ℝ × Ω) : ℝ :=
    if a ≤ p.1 ∧ p.1 ≤ b then
      ∑ j ∈ Finset.range (2 ^ n),
        let tL := a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        let tR := a + (p.1 - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
        ((R k tR p.2 : ℝ) - (R k tL p.2 : ℝ)) * ψ (X tL p.2) tL
    else 0
  have hS_meas : ∀ n : ℕ, Measurable (S_n n) := by
    intro n
    have hset : MeasurableSet {p : ℝ × Ω | a ≤ p.1 ∧ p.1 ≤ b} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    refine Measurable.ite hset ?_ measurable_const
    refine Finset.measurable_sum (Finset.range (2 ^ n)) fun j _ ↦ ?_
    have htL_meas : Measurable (fun p : ℝ × Ω ↦
        a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) :=
      ((measurable_fst.sub measurable_const).mul measurable_const).div_const _ |>.const_add _
    have htR_meas : Measurable (fun p : ℝ × Ω ↦
        a + (p.1 - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) :=
      ((measurable_fst.sub measurable_const).mul measurable_const).div_const _ |>.const_add _
    have hRL : Measurable (fun p : ℝ × Ω ↦
        (R k (a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) p.2 : ℝ)) :=
      (measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
        ((hproc.measurable_count k).comp (htL_meas.prodMk measurable_snd))
    have hRR : Measurable (fun p : ℝ × Ω ↦
        (R k (a + (p.1 - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) p.2 : ℝ)) :=
      (measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
        ((hproc.measurable_count k).comp (htR_meas.prodMk measurable_snd))
    have hX_comp : Measurable (fun p : ℝ × Ω ↦
        X (a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) p.2) :=
      hproc.measurable_state.comp (htL_meas.prodMk measurable_snd)
    have hψ_comp : Measurable (fun p : ℝ × Ω ↦
        ψ (X (a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)) p.2)
          (a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ))) := by
      have hcurried : Measurable (Function.uncurry ψ) := by
        intro U hU
        have hpre : (Function.uncurry ψ) ⁻¹' U = ⋃ y : Fin N → ℕ, ({y} ×ˢ (ψ y ⁻¹' U)) := by
          ext ⟨y, s⟩
          simp
        rw [hpre]
        exact MeasurableSet.iUnion fun y ↦ (MeasurableSet.singleton y).prod ((hψ_meas y) hU)
      exact hcurried.comp (hX_comp.prodMk htL_meas)
    exact (hRR.sub hRL).mul hψ_comp
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hS_meas n).aestronglyMeasurable) ?_
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hprod_ae : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc 0 b)).prod (P x)),
      IsReactionTrajectoryOn net T q x (X · p.2) (fun k' t ↦ R k' t p.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioc 0 b))
      (ν := P x)).ae (hproc.ae_trajectory x)
  refine hprod_ae.mono fun p htraj ↦ ?_
  by_cases hp : a ≤ p.1 ∧ p.1 ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
    have hS_rew : ∀ n : ℕ, S_n n p =
        ∑ j ∈ Finset.range (2 ^ n),
          let tL := a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
          let tR := a + (p.1 - a) * ((j + 1 : ℕ) : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ)
          ((R k tR p.2 : ℝ) - (R k tL p.2 : ℝ)) * φ (X tL p.2) tL := fun n ↦ by
      simp only [S_n, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have htL_mem : a + (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ) ∈ Set.Icc a b := by
        have h2n1 : (0 : ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) := by positivity
        have h1 : (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one h2n1]
          exact_mod_cast (Finset.mem_range.mp hj).le.trans (Nat.le_succ _)
        have h0 : 0 ≤ (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ) := by positivity
        have hmul0 : 0 ≤ (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ) := by
          rw [mul_div_assoc]
          exact mul_nonneg (sub_nonneg.mpr hp.1) h0
        have hmul1 : (p.1 - a) * (j : ℝ) / ((2 ^ n + 1 : ℕ) : ℝ) ≤ p.1 - a := by
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (sub_nonneg.mpr hp.1) h1
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      dsimp only [ψ]
      rw [Set.piecewise_eq_of_mem _ _ _ htL_mem]
    simp_rw [hS_rew]
    exact countingIntegralLeft_tendsto_dyadic htraj k hp.1 (hp.2.trans hb) ha φ
      (fun y ↦ (hφ_cont y).mono (Set.Icc_subset_Icc le_rfl hp.2))
  · simp [S_n, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]

end PredictabilityAndMeasurability

end Papers.arxiv_2512_06294
