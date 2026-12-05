module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_06962.RandomOperators
public import Papers.arxiv_2509_06962.VolterraSchur

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples for Section 4 Applications (`arXiv:2509.06962`)

This module establishes compiling counterexamples on canonical `Mathlib` and `PaperLib`
carriers for the application statements in Sections 4.1 and 4.2 of Elvin Rada, *"Fixed Point
Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric Spaces"*
(`arXiv:2509.06962`):

1. **Proposition 4.1 (`\label{prop:random}`, random operators in `L^p`)**:
   On `Ω = Fin 2` with the uniform probability measure, constructs a global operator
   `T : Lp ℝ 2 μ → Lp ℝ 2 μ` preserving `aeConeSet 2 μ (Set.Ici 0)` and satisfying the pointwise
   a.s. Kannan bound on all of `Lp ℝ 2 μ` with `α = 1 / 4`, together with cone elements `X, Y` for
   which both the `min` union-bound formula at `t / α` and `IsProbKannanContraction (lpDistFun 2 μ)
   α' T` fail for every `α' : ℝ`.
2. **Theorem 4.2 (`\label{thm:integral}`, stochastic Volterra equations)**:
   - `thm42_row_only_bound_fails`: concrete Volterra instance on `Ω = Unit` satisfying
     `∫₀ᵗ |k| ≤ 2 / 5` (`L * M < 1 / 2`) whose solution operator expands the `L²` norm squared
     (`1 / 25 < 96 / 625`), refuting the row-only bound.
   - `thm42_baseline_not_memLp_two_no_fixedPt`: concrete Volterra instance on `Ω = Unit` with
     `f(s, x) = (1 - s)^(-3/2) + x` (`L = 1`, `M = 1 / 4`, cone-nonnegative, finite Bochner
     integral at every `t ∈ (0, 1)`) whose baseline iterate leaves `L²([0, 1])` and which admits no
     nonnegative `L²` fixed point.
   - `thm42_negative_drift_leaves_cone`: negative drift `h = -1` with `L = 1 > 0` sends the
     nonnegative cone element `0` outside `aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)`.

## Main declarations

- `Papers.arxiv_2509_06962.prop41_min_bound_fails`.
- `Papers.arxiv_2509_06962.thm42_row_only_bound_fails`,
  `Papers.arxiv_2509_06962.thm42_baseline_not_memLp_two_no_fixedPt`,
  `Papers.arxiv_2509_06962.thm42_negative_drift_leaves_cone`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 4.1, Proposition 4.1 (`\label{prop:random}`, lines 322–340):
    `Papers.arxiv_2509_06962.prop41_min_bound_fails`.
  - Section 4.2, Theorem 4.2 (`\label{thm:integral}`, lines 350–381):
    `Papers.arxiv_2509_06962.thm42_row_only_bound_fails`,
    `Papers.arxiv_2509_06962.thm42_baseline_not_memLp_two_no_fixedPt`,
    `Papers.arxiv_2509_06962.thm42_negative_drift_leaves_cone`.

## Formalization notes

See `Papers/arxiv_2509_06962/README.md` for full mathematical exposition of each discrepancy.
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric Filter MeasureTheory PaperLib.ProbabilisticMetric Real Set
open scoped ENNReal NNReal Topology

section ApplicationsCounterexamples

private lemma fin2_ae_eq_pointwise {f g : Fin 2 → ℝ}
    (h : f =ᵐ[(1 / 2 : ℝ≥0∞) • Measure.count] g) (i : Fin 2) : f i = g i := by
  by_contra hne
  have hsub : ({i} : Set (Fin 2)) ⊆ {ω | f ω ≠ g ω} := Set.singleton_subset_iff.mpr hne
  have hle : ((1 / 2 : ℝ≥0∞) • Measure.count) ({i} : Set (Fin 2)) ≤
      ((1 / 2 : ℝ≥0∞) • Measure.count) {ω | f ω ≠ g ω} := measure_mono hsub
  rw [ae_iff.mp h] at hle
  simp only [smul_apply, smul_eq_mul, Measure.count_singleton] at hle
  norm_num at hle

private lemma dirac_unit_ae_eval {P : Unit → Prop}
    (h : ∀ᵐ ω ∂Measure.dirac (), P ω) : P () := by
  by_contra hnot
  have hsub : ({()} : Set Unit) ⊆ {ω | ¬ P ω} := Set.singleton_subset_iff.mpr hnot
  have hle : Measure.dirac () ({()} : Set Unit) ≤ Measure.dirac () {ω | ¬ P ω} :=
    measure_mono hsub
  rw [ae_iff.mp h, Measure.dirac_apply' _ (measurableSet_singleton ())] at hle
  simp at hle

private lemma integrableOn_Icc_of_integrable_volterra_dirac {F : ℝ × Unit → ℝ}
    (hF : Integrable F (volterraMeasure (Measure.dirac ()))) :
    IntegrableOn (fun t : ℝ ↦ F (t, ())) (Set.Icc (0 : ℝ) 1) := by
  rw [volterraMeasure_def] at hF
  exact dirac_unit_ae_eval hF.swap.prod_right_ae

/-- Global counterexample to the `min`-bound and `lpDistFun` probabilistic Kannan claim for random
operators in `Lp`: on the two-point uniform probability space `Ω = Fin 2`, the coordinatewise
threshold operator `(T Z) ω = if ‖Z ω‖ ≤ 5 then 1 else 0` satisfies the pointwise a.s. Kannan
inequality on all of `Lp ℝ 2 μ` with `α = 1 / 4` and preserves `aeConeSet 2 μ (Set.Ici 0)`, yet
at `X = ![1, 10]` and `Y = ![10, 1]` both the `min` lower bound at `t / α` and
`IsProbKannanContraction (lpDistFun 2 μ) α' T` fail for every `α' : ℝ`. -/
theorem prop41_min_bound_fails :
    let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    have : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ]
      norm_num [ENNReal.inv_mul_cancel]
    let T : Lp ℝ 2 μ → Lp ℝ 2 μ :=
      fun Z ↦ MemLp.toLp (fun ω ↦ if ‖Z ω‖ ≤ 5 then (1 : ℝ) else 0)
        (MemLp.of_bound AEStronglyMeasurable.of_discrete 1
          (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num))
    let X : Lp ℝ 2 μ := MemLp.toLp ![1, 10] (memLp_of_bounded (p := 2) (a := 0) (b := 10)
      (ae_of_all _ fun i ↦ by fin_cases i <;> simp) Measurable.of_discrete.aestronglyMeasurable)
    let Y : Lp ℝ 2 μ := MemLp.toLp ![10, 1] (memLp_of_bounded (p := 2) (a := 0) (b := 10)
      (ae_of_all _ fun i ↦ by fin_cases i <;> simp) Measurable.of_discrete.aestronglyMeasurable)
    (∀ Z W : Lp ℝ 2 μ, ∀ᵐ ω ∂μ,
      ‖(T Z) ω - (T W) ω‖ ≤ (1 / 4 : ℝ) * max ‖Z ω - (T Z) ω‖ ‖W ω - (T W) ω‖) ∧
      Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) ∧
      (X ∈ aeConeSet 2 μ (Set.Ici 0) ∧ Y ∈ aeConeSet 2 μ (Set.Ici 0)) ∧
      lpDistFun 2 μ (T X) (T Y) 1 <
        min (lpDistFun 2 μ X (T X) (1 / (1 / 4))) (lpDistFun 2 μ Y (T Y) (1 / (1 / 4))) ∧
      ∀ α' : ℝ, ¬ IsProbKannanContraction (lpDistFun 2 μ) α' T := by
  intro μ _ T X Y
  have hmem : ∀ Z : Lp ℝ 2 μ, MemLp (fun ω ↦ if ‖Z ω‖ ≤ 5 then (1 : ℝ) else 0) 2 μ :=
    fun Z ↦ MemLp.of_bound AEStronglyMeasurable.of_discrete 1
      (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  have hT_global : ∀ Z W : Lp ℝ 2 μ, ∀ᵐ ω ∂μ,
      ‖(T Z) ω - (T W) ω‖ ≤ (1 / 4 : ℝ) * max ‖Z ω - (T Z) ω‖ ‖W ω - (T W) ω‖ := by
    intro Z W
    filter_upwards [MemLp.coeFn_toLp (hmem Z), MemLp.coeFn_toLp (hmem W)] with ω hZω hWω
    rw [hZω, hWω]
    split_ifs with hZ hW hW
    · simp only [sub_self, norm_zero]; positivity
    · have hWgt : 5 < ‖W ω‖ := not_le.mp hW
      rw [show ‖(1 : ℝ) - 0‖ = 1 by norm_num, sub_zero]
      linarith [le_max_right ‖Z ω - 1‖ ‖W ω‖]
    · have hZgt : 5 < ‖Z ω‖ := not_le.mp hZ
      rw [show ‖(0 : ℝ) - 1‖ = 1 by norm_num, sub_zero]
      linarith [le_max_left ‖Z ω‖ ‖W ω - 1‖]
    · simp only [sub_self, norm_zero]; positivity
  have hmaps : Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) := by
    intro Z _
    filter_upwards [MemLp.coeFn_toLp (hmem Z)] with ω hZω
    rw [hZω, Set.mem_Ici]
    split_ifs <;> norm_num
  have hX_val : ∀ i : Fin 2, X i = (![1, 10] : Fin 2 → ℝ) i :=
    fin2_ae_eq_pointwise (MemLp.coeFn_toLp _)
  have hY_val : ∀ i : Fin 2, Y i = (![10, 1] : Fin 2 → ℝ) i :=
    fin2_ae_eq_pointwise (MemLp.coeFn_toLp _)
  have hTX_val : ∀ i : Fin 2, (T X) i = (![1, 0] : Fin 2 → ℝ) i := fun i ↦ by
    have h := fin2_ae_eq_pointwise (MemLp.coeFn_toLp (hmem X)) i
    rw [h, hX_val i]
    fin_cases i <;> norm_num
  have hTY_val : ∀ i : Fin 2, (T Y) i = (![0, 1] : Fin 2 → ℝ) i := fun i ↦ by
    have h := fin2_ae_eq_pointwise (MemLp.coeFn_toLp (hmem Y)) i
    rw [h, hY_val i]
    fin_cases i <;> norm_num
  have hXY_cone : X ∈ aeConeSet 2 μ (Set.Ici 0) ∧ Y ∈ aeConeSet 2 μ (Set.Ici 0) := by
    refine ⟨ae_of_all _ fun i ↦ ?_, ae_of_all _ fun i ↦ ?_⟩
    · rw [Set.mem_Ici, hX_val i]; fin_cases i <;> norm_num
    · rw [Set.mem_Ici, hY_val i]; fin_cases i <;> norm_num
  have hTXTY_zero : lpDistFun 2 μ (T X) (T Y) 1 = 0 := by
    simp only [lpDistFun_apply, probDistFun_apply]
    have hS1 : {ω : Fin 2 | ‖(T X) ω - (T Y) ω‖ < 1} = ∅ := by
      ext ω
      fin_cases ω <;> simp [Real.norm_eq_abs, hTX_val, hTY_val]
    rw [hS1, measureReal_empty]
  have hm0 : μ.real ({0} : Set (Fin 2)) = 1 / 2 := by simp [μ, measureReal_def]
  have hm1 : μ.real ({1} : Set (Fin 2)) = 1 / 2 := by simp [μ, measureReal_def]
  have hXTX_ge : ∀ r : ℝ, 0 < r → 1 / 2 ≤ lpDistFun 2 μ X (T X) r := fun r hr ↦ by
    simp only [lpDistFun_apply, probDistFun_apply]
    rw [← hm0]
    refine measureReal_mono (Set.singleton_subset_iff.mpr ?_)
    simp [Real.norm_eq_abs, hX_val, hTX_val, hr]
  have hYTY_ge : ∀ r : ℝ, 0 < r → 1 / 2 ≤ lpDistFun 2 μ Y (T Y) r := fun r hr ↦ by
    simp only [lpDistFun_apply, probDistFun_apply]
    rw [← hm1]
    refine measureReal_mono (Set.singleton_subset_iff.mpr ?_)
    simp [Real.norm_eq_abs, hY_val, hTY_val, hr]
  refine ⟨hT_global, hmaps, hXY_cone, ?_, ?_⟩
  · have h1 := hXTX_ge (1 / (1 / 4 : ℝ)) (by norm_num)
    have h2 := hYTY_ge (1 / (1 / 4 : ℝ)) (by norm_num)
    rw [hTXTY_zero]
    linarith [le_min h1 h2]
  · intro α' ⟨hα0, _, hkan⟩
    have h := hkan X Y 1 zero_lt_one
    have hr : (0 : ℝ) < 1 / (2 * α') := by positivity
    have h1 := hXTX_ge (1 / (2 * α')) hr
    have h2 := hYTY_ge (1 / (2 * α')) hr
    rw [hTXTY_zero] at h
    linarith [le_min h1 h2]

/-- Row-only bound failure for the stochastic Volterra integral operator: on `Ω = Unit`, `h = 0`,
`f(s, x) = x` (`L = 1`), and `k(t, s) = 10` for `s ≤ 1 / 25` (`0` otherwise), we have
`∫₀ᵗ |k(t, s)| ds ≤ 2 / 5` (`L * M < 1 / 2`) for every `t ∈ [0, 1]`, yet for
`X(s, ()) = 1_{s ≤ 1/25}`, the solution operator expands the `L²` norm squared:
`∫₀¹ |X(t)|² dt = 1 / 25 < 96 / 625 ≤ ∫₀¹ |(TX)(t)|² dt`. -/
theorem thm42_row_only_bound_fails :
    let h : ℝ × Unit → ℝ := fun _ ↦ 0
    let k : ℝ → ℝ → Unit → ℝ := fun _ s _ ↦ if s ≤ 1 / 25 then 10 else 0
    let f : ℝ → ℝ → Unit → ℝ := fun _ x _ ↦ x
    let X : ℝ × Unit → ℝ := fun z ↦ if z.1 ≤ 1 / 25 then 1 else 0
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) t, |k t s ()| ≤ (2 / 5 : ℝ)) ∧
      ∫ t in Set.Ioc (0 : ℝ) 1, (X (t, ())) ^ 2 <
        ∫ t in Set.Ioc (0 : ℝ) 1, (stochasticVolterraFun h k f X (t, ())) ^ 2 := by
  intro h k f X
  have hrow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in Set.Ioc (0 : ℝ) t, |k t s ()| ≤ (2 / 5 : ℝ) := fun t _ ↦ by
    have hle : ∀ s ∈ Set.Ioc (0 : ℝ) t, |k t s ()| ≤
        Set.indicator (Set.Ioc (0 : ℝ) (1 / 25)) (fun _ ↦ (10 : ℝ)) s := fun s hs ↦ by
      simp only [k, Set.indicator]
      split_ifs with h1 h2 h2
      · norm_num
      · exact absurd ⟨hs.1, h1⟩ h2
      · simp
      · simp
    have hint1 : IntegrableOn (fun s ↦ |k t s ()|) (Set.Ioc 0 t) := by
      refine (integrableOn_const (C := (10 : ℝ)) (hs := by simp [Real.volume_Ioc])).mono' ?_ ?_
      · exact (continuous_abs.measurable.comp
          (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
      · filter_upwards with s
        simp only [k, Real.norm_eq_abs, abs_abs]
        split_ifs <;> norm_num
    have hint2 : IntegrableOn (Set.indicator (Set.Ioc (0 : ℝ) (1 / 25)) (fun _ ↦ (10 : ℝ)))
        (Set.Ioc 0 t) :=
      ((integrableOn_const (C := (10 : ℝ))
        (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc).mono_set Set.Subset.rfl
    have hvol_le : volume.real (Set.Ioc (0 : ℝ) t ∩ Set.Ioc (0 : ℝ) (1 / 25)) ≤
        volume.real (Set.Ioc (0 : ℝ) (1 / 25)) :=
      measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ioc])
    calc
      ∫ s in Set.Ioc 0 t, |k t s ()|
          ≤ ∫ s in Set.Ioc 0 t,
              Set.indicator (Set.Ioc (0 : ℝ) (1 / 25)) (fun _ ↦ (10 : ℝ)) s :=
            setIntegral_mono_on hint1 hint2 measurableSet_Ioc hle
      _ = volume.real (Set.Ioc (0 : ℝ) t ∩ Set.Ioc (0 : ℝ) (1 / 25)) * 10 := by
            rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
      _ ≤ volume.real (Set.Ioc (0 : ℝ) (1 / 25)) * 10 := by gcongr
      _ = 2 / 5 := by
            rw [Real.volume_real_Ioc_of_le (by norm_num)]
            norm_num
  have hX_norm_sq : ∫ t in Set.Ioc (0 : ℝ) 1, (X (t, ())) ^ 2 = 1 / 25 := by
    have heq : Set.EqOn (fun t : ℝ ↦ (X (t, ())) ^ 2)
        (Set.indicator (Set.Ioc (0 : ℝ) (1 / 25)) (fun _ ↦ (1 : ℝ))) (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      simp only [X, Set.indicator, Set.mem_Ioc] at ht ⊢
      split_ifs with h1 h2 h2
      · norm_num
      · exact absurd ⟨ht.1, h1⟩ h2
      · exact absurd h2.2 h1
      · norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by norm_num)),
      setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, smul_eq_mul]
    norm_num
  have hTX_val : ∀ t ∈ Set.Ioc (1 / 25 : ℝ) 1,
      stochasticVolterraFun h k f X (t, ()) = 2 / 5 := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [stochasticVolterraFun_of_mem ht_Icc]
    have hsub : Set.Ioc (0 : ℝ) (1 / 25) ⊆ Set.Ioc (0 : ℝ) t :=
      Set.Ioc_subset_Ioc_right ht.1.le
    have hcongr : Set.EqOn (fun s ↦ k t s () * f s (X (s, ())) ())
        (Set.indicator (Set.Ioc (0 : ℝ) (1 / 25)) (fun _ ↦ (10 : ℝ))) (Set.Ioc (0 : ℝ) t) := by
      intro s hs
      simp only [k, f, X, Set.indicator, Set.mem_Ioc] at hs ⊢
      split_ifs with h1 h2 h2
      · norm_num
      · exact absurd ⟨hs.1, h1⟩ h2
      · exact absurd h2.2 h1
      · norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, smul_eq_mul]
    dsimp only [h]
    norm_num
  have hTX_int : IntegrableOn (fun t : ℝ ↦ (stochasticVolterraFun h k f X (t, ())) ^ 2)
      (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := (100 : ℝ)) (hs := by simp [Real.volume_Ioc])).mono' ?_ ?_
    · have hmeas_int : Measurable (fun t : ℝ ↦
          ∫ s in Set.Ioc 0 t, k t s () * f s (X (s, ())) ()) := by
        have hker : Measurable (Function.uncurry
            (fun t s : ℝ ↦
              if s ∈ Set.Ioc 0 t then k t s () * f s (X (s, ())) () else 0)) := by
          refine Measurable.ite ?_ ?_ measurable_const
          · exact (measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)
          · have hm1 : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2 ()) :=
              Measurable.ite (measurableSet_le measurable_snd measurable_const)
                measurable_const measurable_const
            have hm2 : Measurable (fun p : ℝ × ℝ ↦ f p.2 (X (p.2, ())) ()) :=
              Measurable.ite (measurableSet_le measurable_snd measurable_const)
                measurable_const measurable_const
            exact hm1.mul hm2
        have hboch := (hker.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
        convert hboch using 1
        ext t
        rw [← integral_indicator (μ := volume)
          (f := fun s : ℝ ↦ k t s () * f s (X (s, ())) ())
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) t))]
        simp only [Set.indicator]
      exact (Measurable.ite measurableSet_Icc
        (measurable_const.add hmeas_int) measurable_const).pow_const 2 |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_sq, stochasticVolterraFun_of_mem ht_Icc]
      dsimp only [h]
      rw [zero_add]
      have habs_int : |∫ s in Set.Ioc 0 t, k t s () * f s (X (s, ())) ()| ≤ 10 := by
        have hle1 : |∫ s in Set.Ioc 0 t, k t s () * f s (X (s, ())) ()| ≤
            ∫ s in Set.Ioc 0 t, |k t s () * f s (X (s, ())) ()| :=
          abs_integral_le_integral_abs
        have hle2 : ∫ s in Set.Ioc 0 t, |k t s () * f s (X (s, ())) ()| ≤
            ∫ _s in Set.Ioc 0 t, (10 : ℝ) := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (C := (10 : ℝ)) (hs := by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun s _ ↦ ?_
          · refine (integrableOn_const (C := (10 : ℝ)) (hs := by simp [Real.volume_Ioc])).mono'
              ?_ ?_
            · exact (continuous_abs.measurable.comp
                ((Measurable.ite (measurableSet_le measurable_id measurable_const)
                  measurable_const measurable_const).mul
                  (Measurable.ite (measurableSet_le measurable_id measurable_const)
                  measurable_const measurable_const))).aestronglyMeasurable
            · filter_upwards with s
              simp only [k, f, X, Real.norm_eq_abs, abs_abs]
              split_ifs <;> norm_num
          · simp only [k, f, X]
            split_ifs <;> norm_num
        have hle3 : ∫ _s in Set.Ioc (0 : ℝ) t, (10 : ℝ) ≤ 10 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le, sub_zero, smul_eq_mul]
          nlinarith [ht.1, ht.2]
        linarith
      have hsq_le : (∫ s in Set.Ioc 0 t, k t s () * f s (X (s, ())) ()) ^ 2 ≤ 10 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_int 2
      linarith
  have hTX_lower : (96 / 625 : ℝ) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, (stochasticVolterraFun h k f X (t, ())) ^ 2 := by
    have hsub : Set.Ioc (1 / 25 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc_left (by norm_num)
    have h1 : ∫ t in Set.Ioc (1 / 25 : ℝ) 1, (stochasticVolterraFun h k f X (t, ())) ^ 2 =
        96 / 625 := by
      have hcongr : Set.EqOn (fun t : ℝ ↦ (stochasticVolterraFun h k f X (t, ())) ^ 2)
          (fun _ : ℝ ↦ (2 / 5 : ℝ) ^ 2) (Set.Ioc (1 / 25 : ℝ) 1) := by
        intro t ht
        dsimp only
        rw [hTX_val t ht]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
        Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
      norm_num
    calc
      (96 / 625 : ℝ) = ∫ t in Set.Ioc (1 / 25 : ℝ) 1,
          (stochasticVolterraFun h k f X (t, ())) ^ 2 := h1.symm
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (stochasticVolterraFun h k f X (t, ())) ^ 2 :=
            setIntegral_mono_set hTX_int (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall hsub)
  refine ⟨hrow, ?_⟩
  linarith

/-- Missing baseline `L²` integrability counterexample for the stochastic Volterra equation: on
`Ω = Unit` with `h = 0`, constant kernel `k = 1 / 4` (`M = 1 / 4`), and Lipschitz nonlinearity
`f(s, x) = (1 - s)^(-3/2) + x` (`L = 1`, `L * M = 1 / 4 < 1 / 2`, nonnegative on `[0, 1] × [0, ∞)`),
the Volterra integral at `X = 0` is finite for every `t ∈ (0, 1)` and equals
`(1 / 2) * ((1 - t)^(-1/2) - 1)`, which fails to lie in `L²([0, 1])`, and consequently no
nonnegative `L²` function can be an a.e. fixed point of `stochasticVolterraFun h k f`. -/
theorem thm42_baseline_not_memLp_two_no_fixedPt :
    let μ : Measure Unit := Measure.dirac ()
    let h : ℝ × Unit → ℝ := fun _ ↦ 0
    let k : ℝ → ℝ → Unit → ℝ := fun _ _ _ ↦ 1 / 4
    let f : ℝ → ℝ → Unit → ℝ :=
      fun s x _ ↦ (if s < 1 then (1 - s) ^ (-(3 / 2 : ℝ)) else 0) + x
    (∀ s x y : ℝ, |f s x () - f s y ()| ≤ 1 * |x - y|) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) t, |k t s ()| ≤ (1 / 4 : ℝ)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ f s x ()) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        stochasticVolterraFun h k f 0 (t, ()) = (1 / 2 : ℝ) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) ∧
      ¬ MemLp (stochasticVolterraFun h k f 0) 2 (volterraMeasure μ) ∧
      ∀ X : ℝ × Unit → ℝ, MemLp X 2 (volterraMeasure μ) →
        (∀ᵐ z ∂volterraMeasure μ, 0 ≤ X z) →
        ¬ (X =ᵐ[volterraMeasure μ] stochasticVolterraFun h k f X) := by
  intro μ h k f
  have hlip : ∀ s x y : ℝ, |f s x () - f s y ()| ≤ 1 * |x - y| := fun s x y ↦ by
    simp only [f]; ring_nf; simp
  have hrow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in Set.Ioc (0 : ℝ) t, |k t s ()| ≤ (1 / 4 : ℝ) := fun t ht ↦ by
    simp only [k, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), setIntegral_const,
      Real.volume_real_Ioc_of_le ht.1, sub_zero, smul_eq_mul]
    nlinarith [ht.1, ht.2]
  have hcone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ f s x () := fun s _ x hx ↦ by
    simp only [f]
    split_ifs with hs
    · exact add_nonneg (Real.rpow_nonneg (by linarith) _) hx
    · linarith
  have hcont_base : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ContinuousOn (fun s : ℝ ↦ (1 / 4 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ))) (Set.Icc 0 t) :=
    fun t ht ↦ continuousOn_const.mul <| ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2, ht.2])
  have hT0_val : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      stochasticVolterraFun h k f 0 (t, ()) =
        (1 / 2 : ℝ) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
    intro t ht
    rw [stochasticVolterraFun_of_mem ⟨ht.1.le, ht.2.le⟩]; dsimp only [h]; rw [zero_add]
    have hcongr : Set.EqOn (fun s ↦ k t s () * f s ((0 : ℝ × Unit → ℝ) (s, ())) ())
        (fun s ↦ (1 / 4 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ))) (Set.Ioc 0 t) := fun s hs ↦ by
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht.2
      simp [k, f, hs1]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht.1.le]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (1 - u) ^ (-(1 / 2 : ℝ)))
          ((1 / 4 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ))) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1.le] at hs
      have hpos : 0 < 1 - s := by linarith [hs.2, ht.2]
      have hd := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp s
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ) :
          HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s)).const_mul (1 / 2 : ℝ)
      exact hd.congr_deriv (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 / 4 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ)))
        volume 0 t :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ht.1.le]; exact hcont_base t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_zero, Real.one_rpow, mul_one]; ring
  have hnot_memLp : ¬ MemLp (stochasticVolterraFun h k f 0) 2 (volterraMeasure μ) := by
    intro hmem
    have hsq_Ioo : IntegrableOn (fun t : ℝ ↦ (stochasticVolterraFun h k f 0 (t, ())) ^ 2)
        (Set.Ioo (3 / 4 : ℝ) 1) :=
      (integrableOn_Icc_of_integrable_volterra_dirac hmem.integrable_sq).mono_set
        fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have hinv_Ioo : IntegrableOn (fun t : ℝ ↦ (1 / 16 : ℝ) * (1 - t) ^ (-1 : ℝ))
        (Set.Ioo (3 / 4 : ℝ) 1) := by
      refine hsq_Ioo.mono' ?_ ?_
      · exact (continuousOn_const.mul <| ContinuousOn.rpow_const
          (f := fun t : ℝ ↦ 1 - t) (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ Or.inl (by linarith [ht.2])).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hpos : 0 < 1 - t := by linarith [ht.2]
        have h1 : (1 - t) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
          have hq : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]; norm_num
          exact (Real.rpow_le_rpow hpos.le (by linarith [ht.1]) (by norm_num)).trans_eq hq
        have hpow_ge : 2 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          calc (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
            _ ≤ ((1 - t) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hpos _) h1
            _ = (1 - t) ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hpos.le _).symm
        have hT_ge : (1 / 4 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) ≤
            stochasticVolterraFun h k f 0 (t, ()) := by
          rw [hT0_val t ⟨by linarith [ht.1], ht.2⟩]; linarith
        have hsq_eq : ((1 / 4 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) ^ 2 =
            (1 / 16 : ℝ) * (1 - t) ^ (-1 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 - t) ^ _), ← Real.rpow_mul hpos.le]; norm_num
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _))]
        exact hsq_eq ▸ pow_le_pow_left₀
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _)) hT_ge 2
    have hinv_shifted : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-1 : ℝ)) (Set.Ioo (3 / 4 : ℝ) 1) :=
      (hinv_Ioo.const_mul (16 : ℝ)).congr (ae_of_all _ fun t ↦ by ring)
    have hinv_u : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 4)) := by
      have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (3 / 4 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 4) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hcomp := ((Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (s := Set.Ioo (3 / 4 : ℝ) 1)).mpr
        hinv_shifted
      rw [hpre] at hcomp
      exact hcomp.congr (ae_of_all _ fun u ↦ by simp)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at hinv_u
    norm_num at hinv_u
  refine ⟨hlip, hrow, hcone, hT0_val, hnot_memLp, fun X hX_mem hX_nonneg hfix ↦ ?_⟩
  have hprob_vol : IsProbabilityMeasure (volterraMeasure μ) := by
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      isProbabilityMeasure_volume_restrict_Icc
    rw [volterraMeasure_def]; infer_instance
  have hX_int : IntegrableOn (fun s : ℝ ↦ X (s, ())) (Set.Icc (0 : ℝ) 1) :=
    integrableOn_Icc_of_integrable_volterra_dirac (memLp_one_iff_integrable.mp
      (hX_mem.mono_exponent one_le_two))
  have hX_nonneg_Icc : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ X (s, ()) := by
    rw [volterraMeasure_def] at hX_nonneg
    exact dirac_unit_ae_eval (Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap).quasiMeasurePreserving.ae hX_nonneg))
  have hle_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ stochasticVolterraFun h k f 0 (t, ()) ∧
        stochasticVolterraFun h k f 0 (t, ()) ≤ stochasticVolterraFun h k f X (t, ()) := by
    intro t ht
    have hT0_nonneg : 0 ≤ stochasticVolterraFun h k f 0 (t, ()) := by
      rw [hT0_val t ht]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hge1 : 1 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hpos _)]
        exact Real.rpow_le_one hpos.le (by linarith [ht.1]) (by norm_num)
      linarith
    refine ⟨hT0_nonneg, ?_⟩
    rw [stochasticVolterraFun_of_mem ⟨ht.1.le, ht.2.le⟩,
      stochasticVolterraFun_of_mem ⟨ht.1.le, ht.2.le⟩]
    dsimp only [h]; rw [zero_add, zero_add]
    have hsplit : ∀ s, k t s () * f s (X (s, ())) () =
        k t s () * f s ((0 : ℝ × Unit → ℝ) (s, ())) () + (1 / 4 : ℝ) * X (s, ()) := fun s ↦ by
      simp only [k, f, Pi.zero_apply, add_zero]; ring
    have hint1 : IntegrableOn (fun s ↦ k t s () * f s ((0 : ℝ × Unit → ℝ) (s, ())) ())
        (Set.Ioc 0 t) :=
      (((hcont_base t ht).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ by have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht.2; simp [k, f, hs1])
        measurableSet_Ioc
    have hsub_t : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2.le⟩
    have hrew : ∫ s in Set.Ioc 0 t, k t s () * f s (X (s, ())) () =
        (∫ s in Set.Ioc 0 t, k t s () * f s ((0 : ℝ × Unit → ℝ) (s, ())) ()) +
          ∫ s in Set.Ioc 0 t, (1 / 4 : ℝ) * X (s, ()) := by
      simp_rw [hsplit]
      exact integral_add hint1 ((hX_int.mono_set hsub_t).const_mul (1 / 4))
    have hnonneg2 : 0 ≤ ∫ s in Set.Ioc 0 t, (1 / 4 : ℝ) * X (s, ()) :=
      integral_nonneg_of_ae <| by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hX_nonneg_Icc] with s hs
        positivity
    linarith
  have hae_Ioo : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h1
  have hT0_meas : AEStronglyMeasurable (stochasticVolterraFun h k f 0) (volterraMeasure μ) := by
    have hm : Measurable (fun z : ℝ × Unit ↦ (1 / 2 : ℝ) * ((1 - z.1) ^ (-(1 / 2 : ℝ)) - 1)) :=
      measurable_const.mul
        ((((measurable_const.sub measurable_fst).pow_const _)).sub measurable_const)
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hae_Ioo] with z hz
    rcases z with ⟨t, ⟨⟩⟩; exact (hT0_val t hz).symm
  refine hnot_memLp (hX_mem.mono' hT0_meas ?_)
  filter_upwards [hae_Ioo, hfix] with z hz hzf
  rcases z with ⟨t, ⟨⟩⟩
  obtain ⟨h0, hle⟩ := hle_pt t hz
  rw [Real.norm_eq_abs, abs_of_nonneg h0, hzf]
  exact hle

/-- Missing nonnegativity for cone invariance in the stochastic Volterra equation: taking
`h = -1`, `k = 0`, `f = 0` with `L = 1 > 0` sends the nonnegative cone element `0` outside
`aeConeSet 2 (volterraMeasure μ) (Set.Ici 0)`. -/
theorem thm42_negative_drift_leaves_cone :
    let μ : Measure Unit := Measure.dirac ()
    have : IsFiniteMeasure (volterraMeasure μ) := by
      have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        isProbabilityMeasure_volume_restrict_Icc
      rw [volterraMeasure_def]
      infer_instance
    let h : ℝ × Unit → ℝ := fun _ ↦ -1
    let k : ℝ → ℝ → Unit → ℝ := fun _ _ _ ↦ 0
    let f : ℝ → ℝ → Unit → ℝ := fun _ _ _ ↦ 0
    let hh_mem : MemLp h 2 (volterraMeasure μ) := memLp_const (-1)
    let hk_meas : Measurable (fun p : (ℝ × ℝ) × Unit ↦ k p.1.1 p.1.2 p.2) := measurable_const
    let hA : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |k t s ω| ≤ (0 : ℝ≥0) :=
      ae_of_all _ fun _ _ _ ↦ by simp [k]
    let hB : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ t in Set.Ioc s 1, ENNReal.ofReal |k t s ω| ≤ (0 : ℝ≥0) :=
      ae_of_all _ fun _ _ _ ↦ by simp [k]
    let hf_zero : MemLp (fun z : ℝ × Unit ↦ f z.1 0 z.2) 2 (volterraMeasure μ) := memLp_const 0
    (0 : Lp ℝ 2 (volterraMeasure μ)) ∈ aeConeSet 2 (volterraMeasure μ) (Set.Ici 0) ∧
      volterraOperator μ hh_mem hk_meas hA hB (L := 1)
        (ae_of_all _ fun _ _ _ x y ↦ by simp [f])
        measurable_const hf_zero 0 ∉ aeConeSet 2 (volterraMeasure μ) (Set.Ici 0) := by
  intro μ _ h k f hh_mem hk_meas hA hB hf_zero
  refine ⟨zero_mem_aeConeSet isCone_Ici, fun hmem ↦ ?_⟩
  have h_ae_t : ∀ᵐ z ∂(volterraMeasure μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [volterraMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hneg : ∀ᵐ z ∂(volterraMeasure μ), False := by
    filter_upwards [hmem, volterraOperator_ae_eq μ hh_mem hk_meas hA hB (L := 1)
      (ae_of_all _ fun _ _ _ x y ↦ by simp [f]) measurable_const hf_zero 0,
      h_ae_t] with z hz1 hz_eq hz_t
    rw [Set.mem_Ici, hz_eq, stochasticVolterraFun_of_mem hz_t] at hz1
    simp [h, k, f] at hz1
    linarith
  have hzero_meas : volterraMeasure μ Set.univ = 0 := by simpa using ae_iff.mp hneg
  have hu : volterraMeasure μ Set.univ = 1 := by
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      isProbabilityMeasure_volume_restrict_Icc
    rw [volterraMeasure_def, Measure.prod_apply MeasurableSet.univ]; simp
  rw [hzero_meas] at hu; norm_num at hu

end ApplicationsCounterexamples

end Papers.arxiv_2509_06962
