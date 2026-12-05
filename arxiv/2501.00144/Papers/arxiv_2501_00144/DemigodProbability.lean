module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Merino, Bernardo Subercaseaux, "A Demigod's Number for the Rubik's Cube",
arXiv:2501.00144v1, https://arxiv.org/abs/2501.00144v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_00144.GraphBounds
public import Papers.arxiv_2501_00144.SolverBound
public import TauCeti.Probability.Moments.SubGaussian
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Diameter Bounds, Hoeffding Concentration, and Plausibility

Formalization of the exact state count, Hoeffding's inequality, Theorem `thm:main-1`, the
close/far pair decomposition (`lem:evidence`, `lem:concentration`, `eq:final-eq`), the
500,000-sample histogram (`fig:hist`) and plausibility bound (`< 10⁻¹⁰` when `diam > 36`), and
compiled-source discrepancy counterexamples from Arturo Merino and Bernardo Subercaseaux, *A
Demigod's
Number for the Rubik's Cube* (`arXiv:2501.00144v1`, https://arxiv.org/abs/2501.00144v1).

1. **Exact state count (`intro.tex` line 2 & `thm:fundamental-thm`)**:
   `card_rubiksGroup` (`|RubiksGroup| = 43252003274489856000`) and
   `forty_three_mul_pow_lt_card_rubiksGroup` (`43 * 10^18 < |RubiksGroup|`).
2. **Hoeffding's inequality (`lem:hoeffding`)**:
   `hoeffding_ineq` and `hoeffding_ineq_identDistrib` via `hasSubgaussianMGF_of_mem_Icc` and
   `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const`.
3. **Single-state sampling bound (`thm:main-1`)**:
   `rubiksSampleMeasure`, `rubiksSampleMeasure_eq_uniformOn`, `rubiksUniformAvgDist`,
   `empiricalDistMean`, and `rubiks_main_one`.
4. **Pair sampling, `lem:evidence`, `lem:concentration`, `eq:final-eq`, `fig:hist`, and
   plausibility bound**: `CubePair`, `pairDist`, `IsFarPair`, `IsClosePair`, `closePairFinset`,
   `card_cubePair`, `meanDist_rubiksGraph_eq_cubePair_avg`, `farPairProportion`,
   `pairSampleMeasure`, `closeSampleMeasure`, `cond_pairSampleMeasure_allClose_eq`,
   `closeMeanDist`, `empiricalCloseMean`, `evidence_lemma`, `concentration_close_lemma`,
   `meanDist_le_closeMeanDist_add_far`, `diam_le_36_of_far_and_close_bound`, `histCounts`,
   and `plausibility_bound_of_diam_gt_36`.
5. **Compiled-source discrepancy counterexamples (`arXiv:2501.00144v1`)**:
   `erratum_uniformAvgDist_lt_meanDist`, `erratum_hoeffding_point_one_false`,
   `intro_L54_and_demigod_L226_counterexamples`, `unnormalizedCloseSum`,
   `erratum_unnormalizedCloseSum_rubiks_gt`, `erratum_unnormalizedCloseSum_concentration_false`,
   and `erratum_beginner_table_sum_ne_205`.

## Main declarations

- `RubiksCube.card_rubiksGroup`, `RubiksCube.forty_three_mul_pow_lt_card_rubiksGroup`.
- `RubiksCube.hoeffding_ineq`, `RubiksCube.hoeffding_ineq_identDistrib`.
- `RubiksCube.instMeasurableSpaceRubiksGroup`, `RubiksCube.rubiksSampleMeasure`,
  `RubiksCube.rubiksSampleMeasure_def`, `RubiksCube.rubiksSampleMeasure_eq_uniformOn`,
  `RubiksCube.rubiksUniformAvgDist`, `RubiksCube.rubiksUniformAvgDist_def`,
  `RubiksCube.empiricalDistMean`, `RubiksCube.empiricalDistMean_def`,
  `RubiksCube.rubiks_main_one`.
- `RubiksCube.CubePair`, `RubiksCube.instNonemptyCubePair`,
  `RubiksCube.instMeasurableSpaceCubePair`, `RubiksCube.pairDist`, `RubiksCube.pairDist_def`,
  `RubiksCube.pairDist_mk`, `RubiksCube.pairDist_pos`, `RubiksCube.pairDist_le_205`,
  `RubiksCube.IsFarPair`, `RubiksCube.isFarPair_def`, `RubiksCube.IsClosePair`,
  `RubiksCube.isClosePair_def`, `RubiksCube.isFarPair_iff_not_isClosePair`,
  `RubiksCube.isClosePair_iff_not_isFarPair`, `RubiksCube.closePairFinset`,
  `RubiksCube.closePairFinset_def`, `RubiksCube.mem_closePairFinset_iff`,
  `RubiksCube.closePairFinset_nonempty`, `RubiksCube.card_cubePair`,
  `RubiksCube.meanDist_rubiksGraph_eq_cubePair_avg`, `RubiksCube.farPairProportion`,
  `RubiksCube.farPairProportion_def`, `RubiksCube.pairSampleMeasure`,
  `RubiksCube.pairSampleMeasure_def`, `RubiksCube.closeSampleMeasure`,
  `RubiksCube.closeSampleMeasure_def`, `RubiksCube.cond_pairSampleMeasure_allClose_eq`,
  `RubiksCube.closeMeanDist`, `RubiksCube.closeMeanDist_def`, `RubiksCube.empiricalCloseMean`,
  `RubiksCube.empiricalCloseMean_def`, `RubiksCube.evidence_lemma`,
  `RubiksCube.concentration_close_lemma`, `RubiksCube.meanDist_le_closeMeanDist_add_far`,
  `RubiksCube.diam_le_36_of_far_and_close_bound`, `RubiksCube.histCounts`,
  `RubiksCube.histCounts_def`, `RubiksCube.histCounts_total`, `RubiksCube.histCounts_mean`,
  `RubiksCube.histCounts_mean_le`, `RubiksCube.pow_one_sub_three_ten_thousandth_lt`,
  `RubiksCube.two_mul_exp_neg_25_lt`, `RubiksCube.two_mul_exp_add_far_lt`,
  `RubiksCube.plausibility_bound_of_diam_gt_36`.
- `RubiksCube.erratum_uniformAvgDist_lt_meanDist`, `RubiksCube.erratum_hoeffding_point_one_false`,
  `RubiksCube.intro_L54_and_demigod_L226_counterexamples`, `RubiksCube.unnormalizedCloseSum`,
  `RubiksCube.unnormalizedCloseSum_def`, `RubiksCube.erratum_unnormalizedCloseSum_rubiks_gt`,
  `RubiksCube.erratum_unnormalizedCloseSum_concentration_false`,
  `RubiksCube.erratum_beginner_table_sum_ne_205`.

## Source correspondence

- `sections/intro.tex` (`arXiv:2501.00144v1`):
  - Line 2: `RubiksCube.card_rubiksGroup`, `RubiksCube.forty_three_mul_pow_lt_card_rubiksGroup`.
  - Lines 46–54: `RubiksCube.rubiks_main_one`.
- `sections/demigod.tex` (`arXiv:2501.00144v1`):
  - Lines 12–18: `RubiksCube.hoeffding_ineq`,
    `RubiksCube.hoeffding_ineq_identDistrib`.
  - Lines 20–33: `RubiksCube.rubiks_main_one`.
  - Lines 175–210: `RubiksCube.histCounts`, `RubiksCube.histCounts_total`,
    `RubiksCube.histCounts_mean`, `RubiksCube.histCounts_mean_le`.
  - Lines 239–242: `RubiksCube.evidence_lemma`.
  - Lines 266–269: `RubiksCube.concentration_close_lemma`.
  - Lines 282–315 (`\label{eq:final-eq}` and plausibility bound):
    `RubiksCube.meanDist_le_closeMeanDist_add_far`, `RubiksCube.diam_le_36_of_far_and_close_bound`,
    `RubiksCube.pow_one_sub_three_ten_thousandth_lt`, `RubiksCube.two_mul_exp_neg_25_lt`,
    `RubiksCube.two_mul_exp_add_far_lt`, `RubiksCube.plausibility_bound_of_diam_gt_36`.
- `sections/beginner.tex` (lines 662–677, `arXiv:2501.00144v1`):
  `RubiksCube.erratum_beginner_table_sum_ne_205`.

## Formalization Notes

- `sections/demigod.tex` line 24 (`arXiv:2501.00144v1`) states
  `𝔼[X_i] = μ`, where `X_i` is the distance from a uniformly random state (including the solved
  state itself at distance `0`) to the solved state; in fact `rubiksUniformAvgDist <
  rubiksGraph.meanDist` (`RubiksCube.erratum_uniformAvgDist_lt_meanDist`). Theorem `thm:main-1`
  (`RubiksCube.rubiks_main_one`) still holds via
  `RubiksCube.rubiksGraph_diam_le_two_mul_uniformAvgDist`.
- `sections/demigod.tex` lines 25–27 (`arXiv:2501.00144v1`) apply
  Hoeffding's inequality with `t = 0.1` instead of `t = 0.18`; with `t = 0.1`, the middle bound
  `2 exp(-2 |S| (0.1)^2 / 205^2) < 2 exp(-|S| / 1541939)` fails for every `|S| ≥ 1`
  (`RubiksCube.erratum_hoeffding_point_one_false`). Replacing `0.1` by `0.18 = 0.36 / 2` makes
  the inequality true and yields `RubiksCube.rubiks_main_one`.
- `sections/intro.tex` line 54 (`arXiv:2501.00144v1`) claims that
  at `|S| = 10^7` the bound of `thm:main-1` is under `10^{-7}`, and `demigod.tex` line 226
  approximates `1541939 log(200) ≈ 3 × 10^8`; in fact `10^{-7} < 2 exp(-10^7 / 1541939)` and
  `1541939 log(200) < 10^7` (`RubiksCube.intro_L54_and_demigod_L226_counterexamples`).
- `sections/demigod.tex` line 254 (`arXiv:2501.00144v1`) defines
  `μ_close` as the unnormalized sum `∑ d(u, v)` over close pairs rather than their average; on
  `rubiksGraph`, that unnormalized sum exceeds `20.1`
  (`RubiksCube.erratum_unnormalizedCloseSum_rubiks_gt`), making the concentration bound with
  `μ_close` fail with probability `1`
  (`RubiksCube.erratum_unnormalizedCloseSum_concentration_false`). Using the normalized average
  `RubiksCube.closeMeanDist` recovers `RubiksCube.concentration_close_lemma`.
- `sections/beginner.tex` lines 662–677 (`arXiv:2501.00144v1`)
  gives a summary table whose step bounds sum to `265 ≠ 205`
  (`RubiksCube.erratum_beginner_table_sum_ne_205`).
-/

@[expose] public section

namespace RubiksCube

open scoped RubiksCube ProbabilityTheory

/-! ### 1. Exact State Count (`intro.tex` line 2 & `thm:fundamental-thm`) -/

/-- The Rubik's cube group `RubiksGroup` has cardinality `43252003274489856000`. -/
theorem card_rubiksGroup : Fintype.card RubiksGroup = 43252003274489856000 := by
  have hsub : RubiksCubieSubgroup = validCubologySubgroup := by
    ext c
    rw [mem_rubiksCubieSubgroup_iff_isValidCubology, mem_validCubologySubgroup_iff]
  have he : RubiksGroup ≃ validCubologySubgroup :=
    rubiksCubieEquiv.symm.toEquiv.trans (MulEquiv.subgroupCongr hsub).toEquiv
  rw [Fintype.card_congr he, card_validCubologySubgroup]

/-- The Rubik's cube has strictly more than `4.3 × 10^{19}` reachable states
(`intro.tex` line 2). -/
theorem forty_three_mul_pow_lt_card_rubiksGroup : 43 * 10 ^ 18 < Fintype.card RubiksGroup := by
  rw [card_rubiksGroup]
  norm_num

/-! ### 2. Hoeffding's Inequality (`lem:hoeffding`) -/

/-- Hoeffding's inequality (`lem:hoeffding`, `demigod.tex` lines 12–18): for `s ≥ 1` independent
random variables `X i : Ω → ℝ` taking values almost surely in `[0, C]` (`0 < C`) with common mean
`m`, the empirical mean `(s : ℝ)⁻¹ * ∑ i, X i` deviates from `m` by at least `t ≥ 0` with
probability at most `2 * Real.exp (-2 * s * t^2 / C^2)`. -/
theorem hoeffding_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {s : ℕ} (hs : 1 ≤ s) {X : Fin s → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {C : ℝ} (hC : 0 < C)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 C) {m : ℝ} (h_mean : ∀ i, μ[X i] = m)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(s : ℝ)⁻¹ * ∑ i : Fin s, X i ω - m|} ≤
      2 * Real.exp (-2 * (s : ℝ) * t ^ 2 / C ^ 2) := by
  let Y : Fin s → Ω → ℝ := fun i ω ↦ X i ω - m
  let c : NNReal := (‖C - 0‖₊ / 2) ^ 2
  have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_id.sub_const m)
  have hY_subG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (Y i) c μ := fun i ↦ by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_range i)
    simpa only [Y, h_mean i] using hsg
  let a : Fin s → ℝ := fun _ ↦ (s : ℝ)⁻¹
  have htail := hY_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const hY_subG a ht
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_ne : C ≠ 0 := hC.ne'
  have hset : {ω | t ≤ |∑ i : Fin s, a i * Y i ω|} =
      {ω | t ≤ |(s : ℝ)⁻¹ * ∑ i : Fin s, X i ω - m|} := by
    ext ω
    have hsum : ∑ i : Fin s, a i * Y i ω = (s : ℝ)⁻¹ * ∑ i : Fin s, X i ω - m := by
      dsimp only [a, Y]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_sub]
      congr 1
      rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    simp only [Set.mem_ofPred_eq, hsum]
  have hc_coe : (c : ℝ) = C ^ 2 / 4 := by
    simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hC.le]
    ring
  have ha_sq : ∑ i : Fin s, (a i) ^ 2 = (s : ℝ)⁻¹ := by
    dsimp only [a]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hs_ne,
      one_mul]
  have hexp : -t ^ 2 / (2 * ((c : ℝ) * ∑ i : Fin s, (a i) ^ 2)) =
      -2 * (s : ℝ) * t ^ 2 / C ^ 2 := by
    rw [hc_coe, ha_sq]
    field_simp [hs_ne, hC_ne]
    ring
  rwa [hset, hexp] at htail

/-- Hoeffding's inequality (`lem:hoeffding`, `demigod.tex` lines 12–18) for identically distributed
independent variables `X i`, deriving the common expectation `μ[X ⟨0, hs⟩]` from
`ProbabilityTheory.IdentDistrib`. -/
theorem hoeffding_ineq_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {s : ℕ} (hs : 1 ≤ s) {X : Fin s → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_ident : ∀ i j, ProbabilityTheory.IdentDistrib (X i) (X j) μ μ)
    {C : ℝ} (hC : 0 < C) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 C) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(s : ℝ)⁻¹ * ∑ i : Fin s, X i ω - μ[X ⟨0, hs⟩]|} ≤
      2 * Real.exp (-2 * (s : ℝ) * t ^ 2 / C ^ 2) :=
  hoeffding_ineq hs h_indep hC h_meas h_range (fun i ↦ (h_ident i ⟨0, hs⟩).integral_eq) ht

/-! ### 3. Theorem 1 (`thm:main-1`, `intro.tex` lines 46–53, `demigod.tex` lines 20–33) -/

private lemma integral_uniformOn_finset {E : Type*} [Finite E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : Finset E) (f : E → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.uniformOn (S : Set E)) =
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hf : MeasureTheory.Integrable f (ProbabilityTheory.uniformOn (S : Set E)) :=
    MeasureTheory.Integrable.of_finite
  rw [MeasureTheory.integral_fintype hf]
  have hreal : ∀ x : E,
      (ProbabilityTheory.uniformOn (S : Set E)).real {x} =
        if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    intro x
    rw [MeasureTheory.Measure.real, ← Finset.coe_singleton x,
      ProbabilityTheory.uniformOn_apply_finset]
    by_cases hx : x ∈ S
    · simp [hx]
    · have hinter : S ∩ {x} = ∅ := Finset.inter_singleton_of_notMem hx
      simp [hinter, hx]
  calc
    ∑ x : E, (ProbabilityTheory.uniformOn (S : Set E)).real {x} • f x
        = ∑ x : E, (if x ∈ S then (S.card : ℝ)⁻¹ * f x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [smul_eq_mul, hreal x]
          by_cases hx : x ∈ S
          · simp [hx]
          · simp [hx]
    _ = ∑ x ∈ S, (S.card : ℝ)⁻¹ * f x := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := (Finset.mul_sum _ _ _).symm

/-- Discrete measurable space structure on `RubiksGroup`. -/
scoped instance instMeasurableSpaceRubiksGroup : MeasurableSpace RubiksGroup := ⊤

/-- All subsets of `RubiksGroup` are measurable under `instMeasurableSpaceRubiksGroup`. -/
scoped instance instDiscreteMeasurableSpaceRubiksGroup : DiscreteMeasurableSpace RubiksGroup :=
  ⟨fun _ ↦ trivial⟩

/-- Product uniform probability measure on `s`-tuples of Rubik's cube states. -/
noncomputable def rubiksSampleMeasure (s : ℕ) : MeasureTheory.Measure (Fin s → RubiksGroup) :=
  MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `RubiksCube.rubiksSampleMeasure`. -/
theorem rubiksSampleMeasure_def (s : ℕ) :
    rubiksSampleMeasure s =
      MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.uniformOn Set.univ := rfl

/-- `rubiksSampleMeasure s` is a probability measure. -/
instance instIsProbabilityMeasureRubiksSampleMeasure (s : ℕ) :
    MeasureTheory.IsProbabilityMeasure (rubiksSampleMeasure s) := by
  rw [rubiksSampleMeasure_def]
  infer_instance

/-- The product sample measure `rubiksSampleMeasure s` coincides with the uniform probability
measure on all `s`-tuples `Fin s → RubiksGroup`. -/
theorem rubiksSampleMeasure_eq_uniformOn (s : ℕ) :
    rubiksSampleMeasure s = ProbabilityTheory.uniformOn Set.univ := by
  rw [rubiksSampleMeasure_def, ← ProbabilityTheory.uniformOn_pi, Set.pi_univ]

/-- The uniform average distance from the solved state `1 : RubiksGroup` (including `1` itself). -/
noncomputable def rubiksUniformAvgDist : ℝ :=
  (Fintype.card RubiksGroup : ℝ)⁻¹ * ∑ v : RubiksGroup, (rubiksGraph.dist 1 v : ℝ)

/-- Definitional unfolding of `RubiksCube.rubiksUniformAvgDist`. -/
theorem rubiksUniformAvgDist_def :
    rubiksUniformAvgDist =
      (Fintype.card RubiksGroup : ℝ)⁻¹ * ∑ v : RubiksGroup, (rubiksGraph.dist 1 v : ℝ) := rfl

/-- Empirical mean distance to the solved state `1` over an `s`-tuple `S : Fin s → RubiksGroup`. -/
noncomputable def empiricalDistMean {s : ℕ} (S : Fin s → RubiksGroup) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i : Fin s, (rubiksGraph.dist 1 (S i) : ℝ)

/-- Definitional unfolding of `RubiksCube.empiricalDistMean`. -/
theorem empiricalDistMean_def {s : ℕ} (S : Fin s → RubiksGroup) :
    empiricalDistMean S = (s : ℝ)⁻¹ * ∑ i : Fin s, (rubiksGraph.dist 1 (S i) : ℝ) := rfl

/-- Theorem `thm:main-1` (`intro.tex` lines 46–53, `demigod.tex` lines 20–33): for `s ≥ 1`
independent uniformly sampled Rubik's cube states, the probability that `rubiksGraph.diam` is at
least `2 * empiricalDistMean S + 0.36` is strictly less than `2 * Real.exp (-s / 1541939)`. -/
theorem rubiks_main_one {s : ℕ} (hs : 1 ≤ s) :
    (rubiksSampleMeasure s).real {S | (rubiksGraph.diam : ℝ) ≥ 2 * empiricalDistMean S + 0.36} <
      2 * Real.exp (-(s : ℝ) / 1541939) := by
  let f : RubiksGroup → ℝ := fun g ↦ (rubiksGraph.dist 1 g : ℝ)
  let X : Fin s → (Fin s → RubiksGroup) → ℝ := fun i S ↦ f (S i)
  have hf_meas : Measurable f := Measurable.of_discrete
  have h_indep : ProbabilityTheory.iIndepFun X (rubiksSampleMeasure s) := by
    rw [rubiksSampleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
  have h_meas : ∀ i, AEMeasurable (X i) (rubiksSampleMeasure s) := fun i ↦
    (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have h_range : ∀ i, ∀ᵐ S ∂(rubiksSampleMeasure s), X i S ∈ Set.Icc 0 205 := fun i ↦
    MeasureTheory.ae_of_all _ fun S ↦
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (rubiksGraph_dist_one_le_205 (S i))⟩
  have h_mean : ∀ i, (rubiksSampleMeasure s)[X i] = rubiksUniformAvgDist := fun i ↦ by
    change ∫ S : Fin s → RubiksGroup, f (S i) ∂(rubiksSampleMeasure s) = rubiksUniformAvgDist
    rw [rubiksSampleMeasure_def,
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin s ↦ ProbabilityTheory.uniformOn Set.univ)
        hf_meas.aestronglyMeasurable,
      ← Finset.coe_univ, integral_uniformOn_finset, Finset.card_univ, rubiksUniformAvgDist_def]
  have hhoeff := hoeffding_ineq hs h_indep (by norm_num : (0 : ℝ) < 205) h_meas h_range h_mean
    (by norm_num : (0 : ℝ) ≤ 0.18)
  have hdiam_le : (rubiksGraph.diam : ℝ) ≤ 2 * rubiksUniformAvgDist := by
    rw [rubiksUniformAvgDist_def]
    exact rubiksGraph_diam_le_two_mul_uniformAvgDist 1
  have hsub : {S : Fin s → RubiksGroup | (rubiksGraph.diam : ℝ) ≥ 2 * empiricalDistMean S + 0.36} ⊆
      {S | 0.18 ≤ |(s : ℝ)⁻¹ * ∑ i : Fin s, X i S - rubiksUniformAvgDist|} := by
    intro S hS
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hS ⊢
    have hdiff : 0.18 ≤ rubiksUniformAvgDist - empiricalDistMean S := by linarith
    have heq : (s : ℝ)⁻¹ * ∑ i : Fin s, X i S = empiricalDistMean S := by
      rw [empiricalDistMean_def]
    rw [heq, abs_sub_comm]
    exact hdiff.trans (le_abs_self _)
  have hprob_le : (rubiksSampleMeasure s).real
      {S | (rubiksGraph.diam : ℝ) ≥ 2 * empiricalDistMean S + 0.36} ≤
      2 * Real.exp (-2 * (s : ℝ) * (0.18 : ℝ) ^ 2 / 205 ^ 2) :=
    (MeasureTheory.measureReal_mono hsub).trans hhoeff
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hexp_lt : -2 * (s : ℝ) * (0.18 : ℝ) ^ 2 / 205 ^ 2 < -(s : ℝ) / 1541939 := by
    have hnum : (1 : ℝ) / 1541939 < 2 * (0.18 : ℝ) ^ 2 / 205 ^ 2 := by norm_num
    have hmul : (s : ℝ) * (1 / 1541939) < (s : ℝ) * (2 * (0.18 : ℝ) ^ 2 / 205 ^ 2) :=
      mul_lt_mul_of_pos_left hnum hs_pos
    linarith
  have hstrict : 2 * Real.exp (-2 * (s : ℝ) * (0.18 : ℝ) ^ 2 / 205 ^ 2) <
      2 * Real.exp (-(s : ℝ) / 1541939) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) (by norm_num)
  exact lt_of_le_of_lt hprob_le hstrict

/-! ### 4. Close/Far Pairs, `lem:evidence`, `lem:concentration`, `eq:final-eq`, and Plausibility -/

/-- Unordered pairs of distinct states of `RubiksGroup`. -/
abbrev CubePair : Type := {p : Sym2 RubiksGroup // ¬ p.IsDiag}

private lemma one_ne_moveR_sub :
    (1 : RubiksGroup) ≠ ⟨moveR, faceMove_mem_rubiksGroup .R⟩ := by
  intro h
  have h1 : (1 : Equiv.Perm (Fin 54)) = moveR := congrArg Subtype.val h
  have h2 : (1 : Equiv.Perm (Fin 54)) 2 = moveR 2 := congrArg (fun p ↦ p 2) h1
  rw [moveR_apply] at h2
  revert h2
  decide

/-- `CubePair` is nonempty, witnessed by `{1, moveR}`. -/
instance instNonemptyCubePair : Nonempty CubePair :=
  ⟨⟨s((1 : RubiksGroup), ⟨moveR, faceMove_mem_rubiksGroup .R⟩),
    by simp [Sym2.mk_isDiag_iff, one_ne_moveR_sub]⟩⟩

/-- Discrete measurable space structure on `CubePair`. -/
scoped instance instMeasurableSpaceCubePair : MeasurableSpace CubePair := ⊤

/-- All subsets of `CubePair` are measurable under `instMeasurableSpaceCubePair`. -/
scoped instance instDiscreteMeasurableSpaceCubePair : DiscreteMeasurableSpace CubePair :=
  ⟨fun _ ↦ trivial⟩

/-- Graph distance in `rubiksGraph` between the two states of a `CubePair`. -/
noncomputable def pairDist (p : CubePair) : ℕ :=
  Sym2.lift ⟨fun u v ↦ rubiksGraph.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p.1

/-- Definitional unfolding of `RubiksCube.pairDist`. -/
theorem pairDist_def (p : CubePair) :
    pairDist p = Sym2.lift ⟨fun u v ↦ rubiksGraph.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p.1 :=
  rfl

/-- Evaluation of `pairDist` on `⟨s(u, v), h⟩`. -/
@[simp, grind =]
theorem pairDist_mk {u v : RubiksGroup} (h : ¬ s(u, v).IsDiag) :
    pairDist ⟨s(u, v), h⟩ = rubiksGraph.dist u v := rfl

/-- Every `CubePair` consists of two distinct states and hence has strictly positive distance. -/
theorem pairDist_pos (p : CubePair) : 0 < pairDist p := by
  rcases p with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hs
    simpa [pairDist_mk] using rubiksGraph_connected.pos_dist_of_ne huv

/-- Every `CubePair` has graph distance at most `205` (`lem:human`). -/
theorem pairDist_le_205 (p : CubePair) : pairDist p ≤ 205 := by
  rcases p with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [pairDist_mk, rubiksGraph_dist_eq_dist_one u v]
    exact rubiksGraph_dist_one_le_205 (u⁻¹ * v)

/-- A pair of cube states is *far apart* if its graph distance is at least `21`. -/
def IsFarPair (p : CubePair) : Prop := 21 ≤ pairDist p

/-- Definitional unfolding of `RubiksCube.IsFarPair`. -/
theorem isFarPair_def (p : CubePair) : IsFarPair p = (21 ≤ pairDist p) := rfl

/-- A pair of cube states is *close* if its graph distance is at most `20`. -/
def IsClosePair (p : CubePair) : Prop := pairDist p ≤ 20

/-- Definitional unfolding of `RubiksCube.IsClosePair`. -/
theorem isClosePair_def (p : CubePair) : IsClosePair p = (pairDist p ≤ 20) := rfl

/-- A `CubePair` is far if and only if it is not close. -/
theorem isFarPair_iff_not_isClosePair (p : CubePair) : IsFarPair p ↔ ¬ IsClosePair p := by
  rw [isFarPair_def, isClosePair_def]
  omega

/-- A `CubePair` is close if and only if it is not far. -/
theorem isClosePair_iff_not_isFarPair (p : CubePair) : IsClosePair p ↔ ¬ IsFarPair p := by
  rw [isFarPair_def, isClosePair_def]
  omega

/-- Classical decidability of `IsFarPair`. -/
noncomputable scoped instance instDecidablePredIsFarPair : DecidablePred IsFarPair :=
  Classical.decPred _

/-- Classical decidability of `IsClosePair`. -/
noncomputable scoped instance instDecidablePredIsClosePair : DecidablePred IsClosePair :=
  Classical.decPred _

/-- The `Finset` of all close pairs of cube states (`pairDist p ≤ 20`). -/
noncomputable def closePairFinset : Finset CubePair :=
  Finset.univ.filter IsClosePair

/-- Definitional unfolding of `RubiksCube.closePairFinset`. -/
theorem closePairFinset_def : closePairFinset = Finset.univ.filter IsClosePair := rfl

/-- Membership characterization for `closePairFinset`. -/
@[simp, grind =]
theorem mem_closePairFinset_iff {p : CubePair} : p ∈ closePairFinset ↔ IsClosePair p := by
  simp [closePairFinset_def]

/-- `closePairFinset` is nonempty, witnessed by `{1, moveR}` at distance `1 ≤ 20`. -/
theorem closePairFinset_nonempty : closePairFinset.Nonempty := by
  let r : RubiksGroup := ⟨moveR, faceMove_mem_rubiksGroup .R⟩
  have hne : (1 : RubiksGroup) ≠ r := one_ne_moveR_sub
  let p : CubePair := ⟨s((1 : RubiksGroup), r), by simpa [Sym2.mk_isDiag_iff] using hne⟩
  have hprod : r.1 = ([(.R, .cw)].map genPerm).prod := by
    simp [r, moveR_def]
  have hdist : pairDist p ≤ 1 := by
    simpa [p, pairDist_mk] using dist_one_le_length_of_eq_prod [(.R, .cw)] r hprod
  refine ⟨p, mem_closePairFinset_iff.mpr ?_⟩
  rw [isClosePair_def]
  omega

/-- There are `(Fintype.card RubiksGroup).choose 2` unordered pairs of distinct cube states. -/
theorem card_cubePair : Fintype.card CubePair = (Fintype.card RubiksGroup).choose 2 :=
  Sym2.card_subtype_not_diag

/-- `rubiksGraph.meanDist` equals the average of `pairDist` over all `CubePair`s. -/
theorem meanDist_rubiksGraph_eq_cubePair_avg :
    rubiksGraph.meanDist = (Fintype.card CubePair : ℝ)⁻¹ * ∑ p : CubePair, (pairDist p : ℝ) := by
  rw [SimpleGraph.meanDist_eq_sum_sym2_div_choose_two, ← card_cubePair, div_eq_inv_mul]
  congr 1
  let f : Sym2 RubiksGroup → ℝ :=
    Sym2.lift ⟨fun u v ↦ (rubiksGraph.dist u v : ℝ), fun _ _ ↦ by simp [SimpleGraph.dist_comm]⟩
  have hsub : ∑ p : CubePair, (pairDist p : ℝ) =
      ∑ s ∈ (Finset.univ : Finset (Sym2 RubiksGroup)).filter (fun s ↦ ¬ s.IsDiag), f s := by
    calc
      ∑ p : CubePair, (pairDist p : ℝ)
          = ∑ p : CubePair, f p.1 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rcases p with ⟨s, hs⟩
            induction s using Sym2.ind with
            | _ u v => simp [pairDist_mk, f]
      _ = ∑ s ∈ (Finset.univ : Finset (Sym2 RubiksGroup)).filter (fun s ↦ ¬ s.IsDiag), f s :=
            Finset.sum_subtype (Finset.univ.filter fun s : Sym2 RubiksGroup ↦ ¬ s.IsDiag)
              (by simp) f |>.symm
  exact hsub.symm

/-- The proportion of all `CubePair`s that are far apart (`pairDist p ≥ 21`). -/
noncomputable def farPairProportion : ℝ :=
  ((Finset.univ.filter IsFarPair).card : ℝ) / (Fintype.card CubePair : ℝ)

/-- Definitional unfolding of `RubiksCube.farPairProportion`. -/
theorem farPairProportion_def :
    farPairProportion =
      ((Finset.univ.filter IsFarPair).card : ℝ) / (Fintype.card CubePair : ℝ) := rfl

/-- Product uniform probability measure on `s`-tuples of `CubePair`s. -/
noncomputable def pairSampleMeasure (s : ℕ) : MeasureTheory.Measure (Fin s → CubePair) :=
  MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.uniformOn (Set.univ : Set CubePair)

/-- Definitional unfolding of `RubiksCube.pairSampleMeasure`. -/
theorem pairSampleMeasure_def (s : ℕ) :
    pairSampleMeasure s =
      MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.uniformOn (Set.univ : Set CubePair) := rfl

/-- `pairSampleMeasure s` is a probability measure. -/
instance instIsProbabilityMeasurePairSampleMeasure (s : ℕ) :
    MeasureTheory.IsProbabilityMeasure (pairSampleMeasure s) := by
  rw [pairSampleMeasure_def]
  infer_instance

/-- Product uniform probability measure on `s`-tuples of close `CubePair`s. -/
noncomputable def closeSampleMeasure (s : ℕ) : MeasureTheory.Measure (Fin s → CubePair) :=
  MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.uniformOn (closePairFinset : Set CubePair)

/-- Definitional unfolding of `RubiksCube.closeSampleMeasure`. -/
theorem closeSampleMeasure_def (s : ℕ) :
    closeSampleMeasure s =
      MeasureTheory.Measure.pi fun _ ↦
        ProbabilityTheory.uniformOn (closePairFinset : Set CubePair) := rfl

/-- `closeSampleMeasure s` is a probability measure. -/
instance instIsProbabilityMeasureCloseSampleMeasure (s : ℕ) :
    MeasureTheory.IsProbabilityMeasure (closeSampleMeasure s) := by
  rw [closeSampleMeasure_def]
  have hprob : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (closePairFinset : Set CubePair)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      closePairFinset.finite_toSet closePairFinset_nonempty
  infer_instance

/-- Conditioning `pairSampleMeasure s` on observing only close pairs gives
`closeSampleMeasure s`. -/
theorem cond_pairSampleMeasure_allClose_eq (s : ℕ) :
    (pairSampleMeasure s)[|Set.univ.pi fun _ ↦ (closePairFinset : Set CubePair)] =
      closeSampleMeasure s := by
  let A : Set (Fin s → CubePair) := Set.univ.pi fun _ ↦ (closePairFinset : Set CubePair)
  have h1 : pairSampleMeasure s =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin s → CubePair)) := by
    rw [pairSampleMeasure_def, ← ProbabilityTheory.uniformOn_pi, Set.pi_univ]
  have h2 : closeSampleMeasure s = ProbabilityTheory.uniformOn A := by
    rw [closeSampleMeasure_def, ← ProbabilityTheory.uniformOn_pi]
  have hA_meas : MeasurableSet A :=
    MeasurableSet.univ_pi fun _ ↦ closePairFinset.measurableSet
  have hcount : (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin s → CubePair)) Set.univ ≠
      ⊤ :=
    (MeasureTheory.Measure.count_apply_lt_top.2 Set.finite_univ).ne
  rw [h1, h2, ProbabilityTheory.uniformOn, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_cond_eq_cond_inter' MeasurableSet.univ hA_meas hcount, Set.univ_inter]

/-- The average distance over all close pairs (`pairDist p ≤ 20`). -/
noncomputable def closeMeanDist : ℝ :=
  (closePairFinset.card : ℝ)⁻¹ * ∑ p ∈ closePairFinset, (pairDist p : ℝ)

/-- Definitional unfolding of `RubiksCube.closeMeanDist`. -/
theorem closeMeanDist_def :
    closeMeanDist = (closePairFinset.card : ℝ)⁻¹ * ∑ p ∈ closePairFinset, (pairDist p : ℝ) := rfl

/-- Empirical mean distance over an `s`-tuple `S : Fin s → CubePair`. -/
noncomputable def empiricalCloseMean {s : ℕ} (S : Fin s → CubePair) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i : Fin s, (pairDist (S i) : ℝ)

/-- Definitional unfolding of `RubiksCube.empiricalCloseMean`. -/
theorem empiricalCloseMean_def {s : ℕ} (S : Fin s → CubePair) :
    empiricalCloseMean S = (s : ℝ)⁻¹ * ∑ i : Fin s, (pairDist (S i) : ℝ) := rfl

private lemma card_closePair_add_farPair :
    closePairFinset.card + (Finset.univ.filter IsFarPair).card = Fintype.card CubePair := by
  have hdisj : Disjoint closePairFinset (Finset.univ.filter IsFarPair) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_closePairFinset_iff] at hp1
    rw [Finset.mem_filter] at hp2
    exact ((isFarPair_iff_not_isClosePair p).mp hp2.2) hp1
  have hunion : closePairFinset ∪ Finset.univ.filter IsFarPair = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_closePairFinset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rw [isFarPair_iff_not_isClosePair]
    exact em (IsClosePair p)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Lemma `lem:evidence` (`demigod.tex` lines 239–242): if at least `0.03%` (`3 / 10000`) of all
`CubePair`s are far apart, then sampling `s` pairs uniformly at random produces zero far pairs with
probability at most `(1 - 3 / 10000)^s`. -/
theorem evidence_lemma (s : ℕ) (hfar : (3 : ℝ) / 10000 ≤ farPairProportion) :
    (pairSampleMeasure s).real {S | ∀ i : Fin s, IsClosePair (S i)} ≤
      (1 - (3 : ℝ) / 10000) ^ s := by
  have hset : {S : Fin s → CubePair | ∀ i : Fin s, IsClosePair (S i)} =
      Set.univ.pi fun _ ↦ (closePairFinset : Set CubePair) := by
    ext S
    simp [Set.mem_pi, mem_closePairFinset_iff]
  rw [hset, MeasureTheory.Measure.real, pairSampleMeasure_def, MeasureTheory.Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  have huniv :
      (ProbabilityTheory.uniformOn (Set.univ : Set CubePair)
        (closePairFinset : Set CubePair)).toReal =
        (closePairFinset.card : ℝ) / (Fintype.card CubePair : ℝ) := by
    rw [← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
      Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [huniv]
  have hcard_pos : (0 : ℝ) < (Fintype.card CubePair : ℝ) := by exact_mod_cast Fintype.card_pos
  have hadd : (closePairFinset.card : ℝ) + ((Finset.univ.filter IsFarPair).card : ℝ) =
      (Fintype.card CubePair : ℝ) := by
    exact_mod_cast card_closePair_add_farPair
  have hcomp :
      (closePairFinset.card : ℝ) / (Fintype.card CubePair : ℝ) = 1 - farPairProportion := by
    rw [farPairProportion_def]
    field_simp [hcard_pos.ne']
    linarith
  have hle : (closePairFinset.card : ℝ) / (Fintype.card CubePair : ℝ) ≤ 1 - (3 : ℝ) / 10000 := by
    linarith
  exact pow_le_pow_left₀ (by positivity) hle s

/-- Lemma `lem:concentration` (`demigod.tex` lines 266–269): for `s ≥ 1` close pairs sampled
uniformly at random, the empirical mean `empiricalCloseMean S` deviates from `closeMeanDist` by
at least `1 / 10` with probability at most `2 * Real.exp (-0.00005 * s)`. -/
theorem concentration_close_lemma {s : ℕ} (hs : 1 ≤ s) :
    (closeSampleMeasure s).real {S | (1 : ℝ) / 10 ≤ |empiricalCloseMean S - closeMeanDist|} ≤
      2 * Real.exp (-0.00005 * (s : ℝ)) := by
  let f : CubePair → ℝ := fun p ↦ (pairDist p : ℝ)
  let X : Fin s → (Fin s → CubePair) → ℝ := fun i S ↦ f (S i)
  let μ₀ := ProbabilityTheory.uniformOn (closePairFinset : Set CubePair)
  have hprob₀ : MeasureTheory.IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      closePairFinset.finite_toSet closePairFinset_nonempty
  have hf_meas : Measurable f := Measurable.of_discrete
  have h_indep : ProbabilityTheory.iIndepFun X (closeSampleMeasure s) := by
    rw [closeSampleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
  have h_meas : ∀ i, AEMeasurable (X i) (closeSampleMeasure s) := fun i ↦
    (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have h_ae₀ : ∀ᵐ p ∂μ₀, p ∈ closePairFinset := by
    rw [MeasureTheory.ae_iff]
    change μ₀ (closePairFinset : Set CubePair)ᶜ = 0
    rw [ProbabilityTheory.uniformOn_eq_zero_iff closePairFinset.finite_toSet, Set.inter_compl_self]
  have h_range : ∀ i, ∀ᵐ S ∂(closeSampleMeasure s), X i S ∈ Set.Icc 0 20 := fun i ↦ by
    rw [closeSampleMeasure_def]
    have hev := (MeasureTheory.Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin s ↦ μ₀) (i := i)).eventually h_ae₀
    refine hev.mono fun S hS ↦ ?_
    have hclose : pairDist (S i) ≤ 20 := (isClosePair_def _).mp (mem_closePairFinset_iff.mp hS)
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hclose⟩
  have h_mean : ∀ i, (closeSampleMeasure s)[X i] = closeMeanDist := fun i ↦ by
    change ∫ S : Fin s → CubePair, f (S i) ∂(closeSampleMeasure s) = closeMeanDist
    rw [closeSampleMeasure_def,
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin s ↦ μ₀) hf_meas.aestronglyMeasurable,
      integral_uniformOn_finset, closeMeanDist_def]
  have hhoeff := hoeffding_ineq hs h_indep (by norm_num : (0 : ℝ) < 20) h_meas h_range h_mean
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
  have hexp : -2 * (s : ℝ) * ((1 : ℝ) / 10) ^ 2 / 20 ^ 2 = -0.00005 * (s : ℝ) := by ring
  simpa only [X, f, empiricalCloseMean_def, hexp] using hhoeff

/-- Decomposition `eq:final-eq` (`demigod.tex` line 306): if at most `0.03%` (`3 / 10000`) of all
`CubePair`s are far apart, then `rubiksGraph.meanDist ≤ closeMeanDist + (3 / 10000) * 205`. -/
theorem meanDist_le_closeMeanDist_add_far (hfar : farPairProportion ≤ (3 : ℝ) / 10000) :
    rubiksGraph.meanDist ≤ closeMeanDist + (3 : ℝ) / 10000 * 205 := by
  rw [meanDist_rubiksGraph_eq_cubePair_avg]
  have hdisj : Disjoint closePairFinset (Finset.univ.filter IsFarPair) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_closePairFinset_iff] at hp1
    rw [Finset.mem_filter] at hp2
    exact ((isFarPair_iff_not_isClosePair p).mp hp2.2) hp1
  have hunion : closePairFinset ∪ Finset.univ.filter IsFarPair = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_closePairFinset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rw [isFarPair_iff_not_isClosePair]
    exact em (IsClosePair p)
  have hsplit : ∑ p : CubePair, (pairDist p : ℝ) =
      (∑ p ∈ closePairFinset, (pairDist p : ℝ)) +
        ∑ p ∈ Finset.univ.filter IsFarPair, (pairDist p : ℝ) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hclose_pos : (0 : ℝ) < (closePairFinset.card : ℝ) := by
    exact_mod_cast closePairFinset_nonempty.card_pos
  have huniv_pos : (0 : ℝ) < (Fintype.card CubePair : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hclose_le_univ : (closePairFinset.card : ℝ) ≤ (Fintype.card CubePair : ℝ) := by
    exact_mod_cast Finset.card_le_univ closePairFinset
  have hinv_le : (Fintype.card CubePair : ℝ)⁻¹ ≤ (closePairFinset.card : ℝ)⁻¹ :=
    (inv_le_inv₀ huniv_pos hclose_pos).mpr hclose_le_univ
  have hsum_close_nonneg : 0 ≤ ∑ p ∈ closePairFinset, (pairDist p : ℝ) :=
    Finset.sum_nonneg fun p _ ↦ Nat.cast_nonneg _
  have hpart1 : (Fintype.card CubePair : ℝ)⁻¹ * ∑ p ∈ closePairFinset, (pairDist p : ℝ) ≤
      closeMeanDist := by
    rw [closeMeanDist_def]
    exact mul_le_mul_of_nonneg_right hinv_le hsum_close_nonneg
  have hsum_far_le : ∑ p ∈ Finset.univ.filter IsFarPair, (pairDist p : ℝ) ≤
      ((Finset.univ.filter IsFarPair).card : ℝ) * 205 := by
    calc
      ∑ p ∈ Finset.univ.filter IsFarPair, (pairDist p : ℝ)
          ≤ ∑ _p ∈ Finset.univ.filter IsFarPair, (205 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ by exact_mod_cast pairDist_le_205 p
      _ = ((Finset.univ.filter IsFarPair).card : ℝ) * 205 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hpart2 : (Fintype.card CubePair : ℝ)⁻¹ *
      ∑ p ∈ Finset.univ.filter IsFarPair, (pairDist p : ℝ) ≤ (3 : ℝ) / 10000 * 205 := by
    calc
      (Fintype.card CubePair : ℝ)⁻¹ * ∑ p ∈ Finset.univ.filter IsFarPair, (pairDist p : ℝ)
          ≤ (Fintype.card CubePair : ℝ)⁻¹ * (((Finset.univ.filter IsFarPair).card : ℝ) * 205) :=
            mul_le_mul_of_nonneg_left hsum_far_le (by positivity)
      _ = farPairProportion * 205 := by
            rw [farPairProportion_def, div_eq_inv_mul, mul_assoc]
      _ ≤ (3 : ℝ) / 10000 * 205 := mul_le_mul_of_nonneg_right hfar (by norm_num)
  rw [hsplit, mul_add]
  exact add_le_add hpart1 hpart2

/-- Demigod's-number reduction (`demigod.tex` lines 304–321): if at most `0.03%` of pairs are far
apart and `closeMeanDist ≤ 18.4189`, then `rubiksGraph.diam ≤ 36`. -/
theorem diam_le_36_of_far_and_close_bound (hfar : farPairProportion ≤ 0.0003)
    (hclose : closeMeanDist ≤ 18.4189) : rubiksGraph.diam ≤ 36 := by
  have hfar' : farPairProportion ≤ (3 : ℝ) / 10000 := by norm_num at hfar ⊢; exact hfar
  have hmean := meanDist_le_closeMeanDist_add_far hfar'
  exact rubiksGraph_diam_le_36_of_meanDist_le (by linarith)

/-- Histogram counts `(moves, samples)` from `fig:hist` (`demigod.tex` lines 193–204). -/
def histCounts : List (ℕ × ℕ) :=
  [(11, 1), (12, 0), (13, 7), (14, 67), (15, 956), (16, 7896),
    (17, 53613), (18, 215575), (19, 211746), (20, 10139)]

/-- Definitional unfolding of `RubiksCube.histCounts`. -/
theorem histCounts_def :
    histCounts =
      [(11, 1), (12, 0), (13, 7), (14, 67), (15, 956), (16, 7896),
        (17, 53613), (18, 215575), (19, 211746), (20, 10139)] := rfl

/-- The histogram `histCounts` aggregates `500000` samples (`fig:hist`). -/
theorem histCounts_total : (histCounts.map Prod.snd).sum = 500000 := by
  rw [histCounts_def]
  decide

/-- The exact empirical mean of the `fig:hist` distribution is `9159441 / 500000 = 18.318882`. -/
theorem histCounts_mean :
    (((histCounts.map fun p : ℕ × ℕ ↦ p.1 * p.2).sum : ℕ) : ℝ) / 500000 = 9159441 / 500000 := by
  have hsum : (histCounts.map fun p : ℕ × ℕ ↦ p.1 * p.2).sum = 9159441 := by
    rw [histCounts_def]
    decide
  rw [hsum]
  norm_num

/-- The exact empirical mean `9159441 / 500000` of `fig:hist` is at most `18.3189`. -/
theorem histCounts_mean_le : (9159441 : ℝ) / 500000 ≤ 18.3189 := by
  norm_num

/-- Numerical bound `(1 - 3 / 10000) ^ 500000 < 7.02e-66` (`demigod.tex` line 284). -/
theorem pow_one_sub_three_ten_thousandth_lt :
    (1 - (3 : ℝ) / 10000) ^ 500000 < 7.02e-66 := by
  have h1 : (1 - (3 : ℝ) / 10000) ^ 20 ≤ (0.99401707 : ℝ) := by norm_num
  have h2 : (0.99401707 : ℝ) ^ 25 ≤ (0.86068863 : ℝ) := by norm_num
  have h3 : (0.86068863 : ℝ) ^ 25 ≤ (0.0235045341 : ℝ) := by norm_num
  have h4 : (0.0235045341 : ℝ) ^ 8 ≤ (9.316e-14 : ℝ) := by norm_num
  have h5 : (9.316e-14 : ℝ) ^ 5 < (7.02e-66 : ℝ) := by norm_num
  have h500 : (1 - (3 : ℝ) / 10000) ^ 500 ≤ (0.86068863 : ℝ) := by
    have hmul : (500 : ℕ) = 20 * 25 := by decide
    rw [hmul, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) h1 25).trans h2
  have h12500 : (1 - (3 : ℝ) / 10000) ^ 12500 ≤ (0.0235045341 : ℝ) := by
    have hmul : (12500 : ℕ) = 500 * 25 := by decide
    rw [hmul, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) h500 25).trans h3
  have h100000 : (1 - (3 : ℝ) / 10000) ^ 100000 ≤ (9.316e-14 : ℝ) := by
    have hmul : (100000 : ℕ) = 12500 * 8 := by decide
    rw [hmul, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) h12500 8).trans h4
  have hmul : (500000 : ℕ) = 100000 * 5 := by decide
  rw [hmul, pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) h100000 5) h5

/-- Numerical bound `2 * Real.exp (-0.00005 * 500000) < 2.778e-11` (`demigod.tex` line 296). -/
theorem two_mul_exp_neg_25_lt : 2 * Real.exp (-0.00005 * 500000) < 2.778e-11 := by
  have heq : Real.exp (-0.00005 * 500000) = (Real.exp (-1) ^ 5) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp (-1) ^ 5 ≤ (0.36788 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) 5
  have h1' : Real.exp (-1) ^ 5 ≤ (0.006738 : ℝ) := h1.trans (by norm_num)
  have h2 : (Real.exp (-1) ^ 5) ^ 5 ≤ (0.006738 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h1' 5
  have h3 : 2 * (0.006738 : ℝ) ^ 5 < 2.778e-11 := by norm_num
  rw [heq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3

/-- Combined numerical plausibility bound `< 1e-10` (`demigod.tex` line 312). -/
theorem two_mul_exp_add_far_lt :
    2 * Real.exp (-0.00005 * 500000) + (1 - (3 : ℝ) / 10000) ^ 500000 < 1e-10 := by
  have hsum : (2.778e-11 : ℝ) + 7.02e-66 < 1e-10 := by norm_num
  exact (add_lt_add two_mul_exp_neg_25_lt pow_one_sub_three_ten_thousandth_lt).trans hsum

private theorem plausibility_bound_of_diam_gt_36_aux {s : ℕ} (hs : 1 ≤ s)
    (hpow_lt : (1 - (3 : ℝ) / 10000) ^ s < 7.02e-66)
    (hexp_lt : 2 * Real.exp (-0.00005 * (s : ℝ)) < 2.778e-11)
    (hdiam : 36 < rubiksGraph.diam) :
    (pairSampleMeasure s).real
        {S | (∀ i, IsClosePair (S i)) ∧ empiricalCloseMean S ≤ 18.3189} < 1e-10 := by
  let E : Set (Fin s → CubePair) :=
    {S | (∀ i, IsClosePair (S i)) ∧ empiricalCloseMean S ≤ 18.3189}
  let A : Set (Fin s → CubePair) :=
    Set.univ.pi fun _ ↦ (closePairFinset : Set CubePair)
  have hA_eq : A = {S | ∀ i, IsClosePair (S i)} := by
    ext S
    simp [A, Set.mem_pi, mem_closePairFinset_iff]
  have hsum_lt : (2.778e-11 : ℝ) + 7.02e-66 < 1e-10 := by norm_num
  by_cases hfar : (3 : ℝ) / 10000 ≤ farPairProportion
  · have hsub : E ⊆ {S | ∀ i, IsClosePair (S i)} := fun _ hS ↦ hS.1
    have h1 := (MeasureTheory.measureReal_mono hsub).trans (evidence_lemma s hfar)
    have h2 : (1 - (3 : ℝ) / 10000) ^ s < 1e-10 := by linarith
    exact lt_of_le_of_lt h1 h2
  · have hfar_le : farPairProportion ≤ 0.0003 := by
      have : farPairProportion < (3 : ℝ) / 10000 := lt_of_not_ge hfar
      norm_num at this ⊢
      exact this.le
    have hclose_gt : 18.4189 < closeMeanDist := by
      by_contra hle
      push Not at hle
      have h36 := diam_le_36_of_far_and_close_bound hfar_le hle
      omega
    let B : Set (Fin s → CubePair) :=
      {S | (1 : ℝ) / 10 ≤ |empiricalCloseMean S - closeMeanDist|}
    have hsub : E ⊆ A ∩ B := by
      intro S hS
      refine ⟨?_, ?_⟩
      · rw [hA_eq]; exact hS.1
      · simp only [B, Set.mem_ofPred_eq]
        have h1 : (1 : ℝ) / 10 ≤ closeMeanDist - empiricalCloseMean S := by linarith [hS.2]
        rw [abs_sub_comm]
        exact h1.trans (le_abs_self _)
    have hA_meas : MeasurableSet A :=
      MeasurableSet.univ_pi fun _ ↦ closePairFinset.measurableSet
    have hcond := ProbabilityTheory.cond_mul_eq_inter hA_meas B (pairSampleMeasure s)
    rw [cond_pairSampleMeasure_allClose_eq] at hcond
    have hmul_real : (pairSampleMeasure s).real (A ∩ B) =
        (closeSampleMeasure s).real B * (pairSampleMeasure s).real A := by
      simp only [MeasureTheory.Measure.real, ← hcond, ENNReal.toReal_mul]
    have hA_le : (pairSampleMeasure s).real A ≤ 1 := by
      simpa only [MeasureTheory.Measure.real, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top
          (MeasureTheory.prob_le_one (μ := pairSampleMeasure s))
    have hconc := concentration_close_lemma hs
    have hE_le : (pairSampleMeasure s).real E ≤ 2 * Real.exp (-0.00005 * (s : ℝ)) := by
      calc
        (pairSampleMeasure s).real E
            ≤ (pairSampleMeasure s).real (A ∩ B) := MeasureTheory.measureReal_mono hsub
        _ = (closeSampleMeasure s).real B * (pairSampleMeasure s).real A := hmul_real
        _ ≤ (closeSampleMeasure s).real B * 1 :=
              mul_le_mul_of_nonneg_left hA_le MeasureTheory.measureReal_nonneg
        _ = (closeSampleMeasure s).real B := mul_one _
        _ ≤ 2 * Real.exp (-0.00005 * (s : ℝ)) := hconc
    have h2 : 2 * Real.exp (-0.00005 * (s : ℝ)) < 1e-10 := by linarith
    exact lt_of_le_of_lt hE_le h2

/-- Full plausibility theorem (`demigod.tex` lines 282–315): if `36 < rubiksGraph.diam`, then
sampling `500000` independent uniform `CubePair`s yields all close pairs with empirical mean at
most `18.3189` with probability strictly less than `1e-10`. -/
theorem plausibility_bound_of_diam_gt_36 (hdiam : 36 < rubiksGraph.diam) :
    (pairSampleMeasure 500000).real
        {S | (∀ i, IsClosePair (S i)) ∧ empiricalCloseMean S ≤ 18.3189} < 1e-10 :=
  plausibility_bound_of_diam_gt_36_aux (by decide) pow_one_sub_three_ten_thousandth_lt
    (by simpa using two_mul_exp_neg_25_lt) hdiam

/-! ### 5. Compiled-Source Discrepancy Counterexamples and Proofs (`arXiv:2501.00144v1`) -/

/-- Counterexample to `demigod.tex` line 24 (`𝔼[X_i] = μ`): the uniform average distance
`rubiksUniformAvgDist` from `1` (which includes `1` at distance `0`) is strictly smaller than
`rubiksGraph.meanDist`. -/
theorem erratum_uniformAvgDist_lt_meanDist :
    rubiksUniformAvgDist < rubiksGraph.meanDist ∧ rubiksUniformAvgDist ≠ rubiksGraph.meanDist := by
  have heq : rubiksUniformAvgDist =
      ((Fintype.card RubiksGroup : ℝ) - 1) / (Fintype.card RubiksGroup : ℝ) *
        rubiksGraph.meanDist := by
    rw [rubiksUniformAvgDist_def]
    exact rubiksGraph_uniformAvgDist_eq 1
  have hcard_pos : (0 : ℝ) < (Fintype.card RubiksGroup : ℝ) := by
    have : 2 ≤ Fintype.card RubiksGroup := two_le_card_rubiksGroup
    positivity
  have hfrac_lt : ((Fintype.card RubiksGroup : ℝ) - 1) / (Fintype.card RubiksGroup : ℝ) < 1 := by
    rw [div_lt_one hcard_pos]
    linarith
  have hlt : rubiksUniformAvgDist < rubiksGraph.meanDist := by
    rw [heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac_lt rubiksGraph_meanDist_pos
  exact ⟨hlt, hlt.ne⟩

/-- Counterexample to `demigod.tex` lines 25–27: substituting `t = 0.1` instead of `t = 0.18`
makes the middle inequality `2 exp(-2 s (0.1)^2 / 205^2) < 2 exp(-s / 1541939)` false for every
`s ≥ 1`. -/
theorem erratum_hoeffding_point_one_false {s : ℕ} (hs : 1 ≤ s) :
    2 * Real.exp (-(s : ℝ) / 1541939) < 2 * Real.exp (-2 * (s : ℝ) * (0.1 : ℝ) ^ 2 / 205 ^ 2) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcoef : -(1 : ℝ) / 1541939 < -2 * (0.1 : ℝ) ^ 2 / 205 ^ 2 := by norm_num
  have hexp : -(s : ℝ) / 1541939 < -2 * (s : ℝ) * (0.1 : ℝ) ^ 2 / 205 ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hcoef hs_pos
    linarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) (by norm_num)

/-- Counterexamples to `intro.tex` line 54 (`< 10^{-7}` at `|S| = 10^7`) and `demigod.tex`
line 226 (`1541939 log(200) ≈ 3 * 10^8`): in fact `10^{-7} < 2 exp(-10^7 / 1541939)` and
`1541939 log(200) < 10^7`. -/
theorem intro_L54_and_demigod_L226_counterexamples :
    1e-7 < 2 * Real.exp (-10 ^ 7 / 1541939) ∧ 1541939 * Real.log 200 < 10 ^ 7 := by
  constructor
  · have hpow : (0.36787944116 : ℝ) ^ 7 < Real.exp (-1) ^ 7 :=
      pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by decide)
    have hexp7 : Real.exp (-1) ^ 7 = Real.exp (-7) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp_lt : Real.exp (-7) < Real.exp (-10 ^ 7 / 1541939) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hnum : (1e-7 : ℝ) < 2 * (0.36787944116 : ℝ) ^ 7 := by norm_num
    linarith
  · have hexp6 : (200 : ℝ) < Real.exp 6 := by
      have hpow : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
      have hexp : Real.exp 1 ^ 6 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h200 : (200 : ℝ) < (2.7182818283 : ℝ) ^ 6 := by norm_num
      linarith
    have hlog : Real.log 200 < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6
    linarith

/-- Literal unnormalized sum over close unordered vertex pairs, matching the formula written in
`demigod.tex` line 254 (`μ_close := ∑_{u, v ∈ binom(V, 2), close} d(u, v)`). -/
noncomputable def unnormalizedCloseSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  @Finset.sum (Sym2 V) ℝ _
    (@Finset.filter (Sym2 V)
      (fun p ↦ ¬ p.IsDiag ∧
        Sym2.lift ⟨fun u v ↦ G.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p ≤ 20)
      (Classical.decPred _) Finset.univ)
    (fun p ↦ ((Sym2.lift ⟨fun u v ↦ G.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p : ℕ) : ℝ))

/-- Definitional unfolding of `RubiksCube.unnormalizedCloseSum`. -/
theorem unnormalizedCloseSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    unnormalizedCloseSum G =
      @Finset.sum (Sym2 V) ℝ _
        (@Finset.filter (Sym2 V)
          (fun p ↦ ¬ p.IsDiag ∧
            Sym2.lift ⟨fun u v ↦ G.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p ≤ 20)
          (Classical.decPred _) Finset.univ)
        (fun p ↦ ((Sym2.lift ⟨fun u v ↦ G.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩ p : ℕ) : ℝ)) :=
  rfl

private lemma moveR_mul_moveU_ne_one : moveR * moveU ≠ 1 := by
  intro h
  have h0 : (moveR * moveU) 0 = (1 : Equiv.Perm (Fin 54)) 0 := congrArg (fun p ↦ p 0) h
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, moveR_apply, moveU_apply] at h0
  revert h0
  decide

private lemma moveR_mul_moveD_ne_one : moveR * moveD ≠ 1 := by
  intro h
  have h2 : (moveR * moveD) 2 = (1 : Equiv.Perm (Fin 54)) 2 := congrArg (fun p ↦ p 2) h
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, moveR_apply, moveD_apply] at h2
  revert h2
  decide

private lemma moveR_mul_moveL_ne_one : moveR * moveL ≠ 1 := by
  intro h
  have h2 : (moveR * moveL) 2 = (1 : Equiv.Perm (Fin 54)) 2 := congrArg (fun p ↦ p 2) h
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, moveR_apply, moveL_apply] at h2
  revert h2
  decide

private lemma moveR_mul_moveU_notMem_genSet : moveR * moveU ∉ rubiksGenSet := by
  rw [mem_rubiksGenSet_iff]
  rintro ⟨m, hm⟩
  have h0 : ∀ g : RubiksGen, genPerm g 0 ≠ (moveR * moveU) 0 := by decide
  exact h0 m (DFunLike.congr_fun hm 0)

private lemma moveR_mul_moveD_notMem_genSet : moveR * moveD ∉ rubiksGenSet := by
  rw [mem_rubiksGenSet_iff]
  rintro ⟨m, hm⟩
  have h215 : ∀ g : RubiksGen,
      genPerm g 2 ≠ (moveR * moveD) 2 ∨ genPerm g 15 ≠ (moveR * moveD) 15 := by decide
  rcases h215 m with h2 | h15
  · exact h2 (DFunLike.congr_fun hm 2)
  · exact h15 (DFunLike.congr_fun hm 15)

private lemma moveR_mul_moveL_notMem_genSet : moveR * moveL ∉ rubiksGenSet := by
  rw [mem_rubiksGenSet_iff]
  rintro ⟨m, hm⟩
  have h02 : ∀ g : RubiksGen,
      genPerm g 0 ≠ (moveR * moveL) 0 ∨ genPerm g 2 ≠ (moveR * moveL) 2 := by decide
  rcases h02 m with h0 | h2
  · exact h0 (DFunLike.congr_fun hm 0)
  · exact h2 (DFunLike.congr_fun hm 2)

private lemma sym2_one_pair_inj {a b : RubiksGroup} (hb : b ≠ 1) :
    s((1 : RubiksGroup), a) = s((1 : RubiksGroup), b) → a = b := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨_, hab⟩ | ⟨h1, _⟩
  · exact hab
  · exact absurd h1.symm hb

/-- Counterexample to `demigod.tex` line 254: the unnormalized close-pair sum on `rubiksGraph`
strictly exceeds `20.1` (already the `18` generator pairs from `1` plus `{1, RU}`, `{1, RD}`,
`{1, RL}` contribute at least `21`). -/
theorem erratum_unnormalizedCloseSum_rubiks_gt : 20.1 < unnormalizedCloseSum rubiksGraph := by
  let genPair : RubiksGen → Sym2 RubiksGroup := fun m ↦
    s((1 : RubiksGroup), ⟨genPerm m, genPerm_mem_rubiksGroup m⟩)
  let ru : RubiksGroup := ⟨moveR * moveU,
    RubiksGroup.mul_mem (faceMove_mem_rubiksGroup .R) (faceMove_mem_rubiksGroup .U)⟩
  let rd : RubiksGroup := ⟨moveR * moveD,
    RubiksGroup.mul_mem (faceMove_mem_rubiksGroup .R) (faceMove_mem_rubiksGroup .D)⟩
  let rl : RubiksGroup := ⟨moveR * moveL,
    RubiksGroup.mul_mem (faceMove_mem_rubiksGroup .R) (faceMove_mem_rubiksGroup .L)⟩
  have hgen_ne : ∀ m : RubiksGen, (⟨genPerm m, genPerm_mem_rubiksGroup m⟩ : RubiksGroup) ≠ 1 := by
    intro m h
    have hval : genPerm m = 1 := congrArg Subtype.val h
    exact one_notMem_rubiksGenSet (hval ▸ mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)
  have hru_ne : ru ≠ 1 := fun h ↦ moveR_mul_moveU_ne_one (congrArg Subtype.val h)
  have hrd_ne : rd ≠ 1 := fun h ↦ moveR_mul_moveD_ne_one (congrArg Subtype.val h)
  have hrl_ne : rl ≠ 1 := fun h ↦ moveR_mul_moveL_ne_one (congrArg Subtype.val h)
  have hgen_inj : Function.Injective genPair := fun m₁ m₂ h ↦
    genPerm_injective <| congrArg Subtype.val <| sym2_one_pair_inj (hgen_ne m₂) h
  let G0 : Finset (Sym2 RubiksGroup) := Finset.univ.image genPair
  let S : Finset (Sym2 RubiksGroup) := insert s(1, ru) (insert s(1, rd) (insert s(1, rl) G0))
  have hru_not_G0 : s((1 : RubiksGroup), ru) ∉ G0 := by
    rw [Finset.mem_image]
    rintro ⟨m, _, hm⟩
    have hval : genPerm m = moveR * moveU := congrArg Subtype.val (sym2_one_pair_inj hru_ne hm)
    exact moveR_mul_moveU_notMem_genSet (hval ▸ mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)
  have hrd_not_G0 : s((1 : RubiksGroup), rd) ∉ G0 := by
    rw [Finset.mem_image]
    rintro ⟨m, _, hm⟩
    have hval : genPerm m = moveR * moveD := congrArg Subtype.val (sym2_one_pair_inj hrd_ne hm)
    exact moveR_mul_moveD_notMem_genSet (hval ▸ mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)
  have hrl_not_G0 : s((1 : RubiksGroup), rl) ∉ G0 := by
    rw [Finset.mem_image]
    rintro ⟨m, _, hm⟩
    have hval : genPerm m = moveR * moveL := congrArg Subtype.val (sym2_one_pair_inj hrl_ne hm)
    exact moveR_mul_moveL_notMem_genSet (hval ▸ mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)
  have hru_rd : s((1 : RubiksGroup), ru) ≠ s((1 : RubiksGroup), rd) := fun h ↦ by
    have hval := congrArg (fun p ↦ p 0) (congrArg Subtype.val (sym2_one_pair_inj hrd_ne h))
    simp only [ru, rd, Equiv.Perm.mul_apply, moveR_apply, moveU_apply, moveD_apply] at hval
    revert hval; decide
  have hru_rl : s((1 : RubiksGroup), ru) ≠ s((1 : RubiksGroup), rl) := fun h ↦ by
    have hval := congrArg (fun p ↦ p 0) (congrArg Subtype.val (sym2_one_pair_inj hrl_ne h))
    simp only [ru, rl, Equiv.Perm.mul_apply, moveR_apply, moveU_apply, moveL_apply] at hval
    revert hval; decide
  have hrd_rl : s((1 : RubiksGroup), rd) ≠ s((1 : RubiksGroup), rl) := fun h ↦ by
    have hval := congrArg (fun p ↦ p 15) (congrArg Subtype.val (sym2_one_pair_inj hrl_ne h))
    simp only [rd, rl, Equiv.Perm.mul_apply, moveR_apply, moveD_apply, moveL_apply] at hval
    revert hval; decide
  have hS_card : S.card = 21 := by
    have hG0 : G0.card = 18 := by
      rw [Finset.card_image_of_injective _ hgen_inj, Finset.card_univ, card_rubiksGen]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem hrl_not_G0, hG0]
    · simp [hrd_rl, hrd_not_G0]
    · simp [hru_rd, hru_rl, hru_not_G0]
  let dSym : Sym2 RubiksGroup → ℕ :=
    Sym2.lift ⟨fun u v ↦ rubiksGraph.dist u v, fun _ _ ↦ SimpleGraph.dist_comm⟩
  have hS_prop : ∀ p ∈ S, ¬ p.IsDiag ∧ 1 ≤ dSym p ∧ dSym p ≤ 20 := by
    intro p hp
    have hmem_pair : ∀ (x : RubiksGroup) (hx : x ≠ 1) (hx2 : rubiksGraph.dist 1 x ≤ 20),
        ¬ s((1 : RubiksGroup), x).IsDiag ∧
          1 ≤ dSym s((1 : RubiksGroup), x) ∧ dSym s((1 : RubiksGroup), x) ≤ 20 := by
      intro x hx hx2
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using hx.symm, ?_, ?_⟩
      · change 1 ≤ rubiksGraph.dist 1 x
        exact rubiksGraph_connected.pos_dist_of_ne hx.symm
      · change rubiksGraph.dist 1 x ≤ 20
        exact hx2
    simp only [S, Finset.mem_insert, G0, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | rfl | rfl | ⟨m, rfl⟩
    · refine hmem_pair ru hru_ne ?_
      exact (dist_one_le_length_of_eq_prod [(.R, .cw), (.U, .cw)] ru
        (by simp [ru, moveR_def, moveU_def])).trans (by decide)
    · refine hmem_pair rd hrd_ne ?_
      exact (dist_one_le_length_of_eq_prod [(.R, .cw), (.D, .cw)] rd
        (by simp [rd, moveR_def, moveD_def])).trans (by decide)
    · refine hmem_pair rl hrl_ne ?_
      exact (dist_one_le_length_of_eq_prod [(.R, .cw), (.L, .cw)] rl
        (by simp [rl, moveR_def, moveL_def])).trans (by decide)
    · refine hmem_pair ⟨genPerm m, genPerm_mem_rubiksGroup m⟩ (hgen_ne m) ?_
      have h1 : rubiksGraph.dist 1 ⟨genPerm m, genPerm_mem_rubiksGroup m⟩ ≤ [m].length :=
        dist_one_le_length_of_eq_prod [m] _ (by simp)
      simpa using h1.trans (by decide : 1 ≤ 20)
  have hsum_ge : (21 : ℝ) ≤ ∑ p ∈ S, (dSym p : ℝ) := by
    calc
      (21 : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp [hS_card]
      _ ≤ ∑ p ∈ S, (dSym p : ℝ) :=
            Finset.sum_le_sum fun p hp ↦ by exact_mod_cast (hS_prop p hp).2.1
  have hsub_sum : ∑ p ∈ S, (dSym p : ℝ) ≤ unnormalizedCloseSum rubiksGraph := by
    rw [unnormalizedCloseSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
    intro p hp
    rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ p]
    exact ⟨Finset.mem_univ p, (hS_prop p hp).1, (hS_prop p hp).2.2⟩
  linarith

/-- Counterexample to `demigod.tex` line 254 combined with `lem:concentration`: replacing the
normalized average `closeMeanDist` by `unnormalizedCloseSum rubiksGraph` makes the concentration
event `{S | 0.1 ≤ |empiricalCloseMean S - unnormalizedCloseSum rubiksGraph|}` hold with
probability `1` rather than `≤ 2 * exp(-0.00005 * 500000)`. -/
theorem erratum_unnormalizedCloseSum_concentration_false :
    (closeSampleMeasure 500000).real
      {S | (0.1 : ℝ) ≤ |empiricalCloseMean S - unnormalizedCloseSum rubiksGraph|} = 1 := by
  let A : Set (Fin 500000 → CubePair) := Set.univ.pi fun _ ↦ (closePairFinset : Set CubePair)
  let B : Set (Fin 500000 → CubePair) :=
    {S | (0.1 : ℝ) ≤ |empiricalCloseMean S - unnormalizedCloseSum rubiksGraph|}
  have hsub : A ⊆ B := by
    intro S hS
    have hemp_le : empiricalCloseMean S ≤ 20 := by
      rw [empiricalCloseMean_def]
      have hsum : ∑ i : Fin 500000, (pairDist (S i) : ℝ) ≤ ∑ _i : Fin 500000, (20 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hclose := (isClosePair_def _).mp (mem_closePairFinset_iff.mp (hS i (Set.mem_univ i)))
          exact Nat.cast_le.mpr hclose
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      calc
        ((500000 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 500000, (pairDist (S i) : ℝ)
            ≤ ((500000 : ℕ) : ℝ)⁻¹ * ((500000 : ℝ) * 20) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 20 := by norm_num
    have hgt := erratum_unnormalizedCloseSum_rubiks_gt
    have hdiff : (0.1 : ℝ) ≤ unnormalizedCloseSum rubiksGraph - empiricalCloseMean S := by linarith
    simp only [B, Set.mem_ofPred_eq]
    rw [abs_sub_comm]
    exact hdiff.trans (le_abs_self _)
  have hA_one : closeSampleMeasure 500000 A = 1 := by
    rw [closeSampleMeasure_def, MeasureTheory.Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    exact ProbabilityTheory.uniformOn_self closePairFinset.finite_toSet closePairFinset_nonempty
  have hB_one : closeSampleMeasure 500000 B = 1 :=
    le_antisymm MeasureTheory.prob_le_one (hA_one ▸ MeasureTheory.measure_mono hsub)
  change ((closeSampleMeasure 500000) B).toReal = 1
  rw [hB_one, ENNReal.toReal_one]

/-- Counterexample to the beginner's-method summary table (`beginner.tex` lines 662–677): the
listed step bounds `20, 60, 80, 18, 21, 24, 42` sum to `265` rather than `205`. -/
theorem erratum_beginner_table_sum_ne_205 :
    20 + 60 + 80 + 18 + 21 + 24 + 42 = 265 ∧ 20 + 60 + 80 + 18 + 21 + 24 + 42 ≠ 205 := by
  decide

end RubiksCube
