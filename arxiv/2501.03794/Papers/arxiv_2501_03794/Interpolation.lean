module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03794.Defs

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Density

/-!
# Fractional-Age Interpolation Realizations, Calculus, and Expectation Bridges

Concrete Lebesgue-density probability space realizations of arbitrary discrete survival tables
under uniform distribution of deaths (`uddTableMeasure`) and Balducci harmonic interpolation
(`balducciTableMeasure`), together with fractional-age differentiation, conditional densities,
force of mortality monotonicity, expectation-integral bridges against conditional densities, and
Wittstein's mortality identity under both interpolation laws, following Section 1 of
Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
*Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single
premiums under their mortality assumption* (`arXiv:2501.03794v1`).

## Main declarations

- `Papers.arxiv_2501_03794.uddTablePDF`, `Papers.arxiv_2501_03794.uddTableMeasure`,
  `Papers.arxiv_2501_03794.isProbabilityMeasure_uddTableMeasure`,
  `Papers.arxiv_2501_03794.hasPDF_id_uddTableMeasure`,
  `Papers.arxiv_2501_03794.ae_nonneg_uddTableMeasure`,
  `Papers.arxiv_2501_03794.lifetimeSurvival_uddTableMeasure_nat`,
  `Papers.arxiv_2501_03794.isUDDInterpolated_uddTableMeasure`: UDD probability realization on
  `(ℝ, id)`.
- `Papers.arxiv_2501_03794.balducciTablePDF`, `Papers.arxiv_2501_03794.balducciTableMeasure`,
  `Papers.arxiv_2501_03794.isProbabilityMeasure_balducciTableMeasure`,
  `Papers.arxiv_2501_03794.hasPDF_id_balducciTableMeasure`,
  `Papers.arxiv_2501_03794.ae_nonneg_balducciTableMeasure`,
  `Papers.arxiv_2501_03794.lifetimeSurvival_balducciTableMeasure_nat`,
  `Papers.arxiv_2501_03794.isBalducciInterpolated_balducciTableMeasure`: Balducci probability
  realization on `(ℝ, id)`.
- `Papers.arxiv_2501_03794.hasDerivAt_condSurvival_add_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.condDensity_add_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.condDensity_add_of_isBalducciInterpolated'`,
  `Papers.arxiv_2501_03794.hasDerivAt_lifetimeSurvival_add_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.forceOfMortality_add_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.antitoneOn_forceOfMortality_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.strictAntiOn_forceOfMortality_of_isBalducciInterpolated`: Balducci
  conditional density and decreasing force of mortality on `(x, x + 1)`.
- `Papers.arxiv_2501_03794.hasDerivAt_condSurvival_add_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.condDensity_add_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.condDensity_add_of_isUDDInterpolated_eq_cohort`,
  `Papers.arxiv_2501_03794.hasDerivAt_lifetimeSurvival_add_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.forceOfMortality_add_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.monotoneOn_forceOfMortality_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.strictMonoOn_forceOfMortality_of_isUDDInterpolated`: UDD conditional
  density and increasing force of mortality on `(x, x + 1)`.
- `Papers.arxiv_2501_03794.integral_condAtAge_Ico_eq_balducci`,
  `Papers.arxiv_2501_03794.integral_condAtAge_indicator_Ico_eq_sum_balducci`,
  `Papers.arxiv_2501_03794.integral_condAtAge_eq_tsum_balducci`,
  `Papers.arxiv_2501_03794.integral_condAtAge_eq_integral_Ioi_balducci`,
  `Papers.arxiv_2501_03794.integral_condAtAge_Ico_eq_udd`,
  `Papers.arxiv_2501_03794.integral_condAtAge_indicator_Ico_eq_sum_udd`,
  `Papers.arxiv_2501_03794.integral_condAtAge_eq_tsum_udd`,
  `Papers.arxiv_2501_03794.integral_condAtAge_eq_integral_Ioi_udd`: expectation-density bridges on
  unit intervals, finite deferred windows, and `[0, ∞)`.
- `Papers.arxiv_2501_03794.condMort_one_sub_add_of_isBalducciInterpolated`,
  `Papers.arxiv_2501_03794.isBalducciInterpolated_iff_condMort_one_sub`,
  `Papers.arxiv_2501_03794.condMort_one_sub_add_of_isUDDInterpolated`,
  `Papers.arxiv_2501_03794.isUDDInterpolated_iff_condMort_one_sub`: Wittstein's fractional-age
  mortality identity under Balducci and UDD interpolation.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`, Section 1):
- Eqs. (1)–(2) (`sn-article.tex:95-115`): `uddTablePDF`, `uddTableMeasure`, `balducciTablePDF`,
  `balducciTableMeasure`, and discrete survival table realizations.
- Eq. (4) (`sn-article.tex:128-131`): `hasDerivAt_condSurvival_add_of_isBalducciInterpolated`,
  `condDensity_add_of_isBalducciInterpolated`, `condDensity_add_of_isBalducciInterpolated'`.
- Eq. (5) (`sn-article.tex:134-137`): `hasDerivAt_condSurvival_add_of_isUDDInterpolated`,
  `condDensity_add_of_isUDDInterpolated`, `condDensity_add_of_isUDDInterpolated_eq_cohort`.
- Eq. (6) (`sn-article.tex:139-142`): `integral_condAtAge_Ico_eq_balducci`,
  `integral_condAtAge_indicator_Ico_eq_sum_balducci`, `integral_condAtAge_eq_tsum_balducci`,
  `integral_condAtAge_eq_integral_Ioi_balducci`, `integral_condAtAge_Ico_eq_udd`,
  `integral_condAtAge_indicator_Ico_eq_sum_udd`, `integral_condAtAge_eq_tsum_udd`,
  `integral_condAtAge_eq_integral_Ioi_udd`.
- Eq. (7) (`sn-article.tex:156-158`): `hasDerivAt_lifetimeSurvival_add_of_isBalducciInterpolated`,
  `forceOfMortality_add_of_isBalducciInterpolated`,
  `antitoneOn_forceOfMortality_of_isBalducciInterpolated`,
  `strictAntiOn_forceOfMortality_of_isBalducciInterpolated`.
- Eq. (8) (`sn-article.tex:160-162`): `hasDerivAt_lifetimeSurvival_add_of_isUDDInterpolated`,
  `forceOfMortality_add_of_isUDDInterpolated`,
  `monotoneOn_forceOfMortality_of_isUDDInterpolated`,
  `strictMonoOn_forceOfMortality_of_isUDDInterpolated`.
- Section 1 (`sn-article.tex:170-173`): `condMort_one_sub_add_of_isBalducciInterpolated`,
  `isBalducciInterpolated_iff_condMort_one_sub`,
  `condMort_one_sub_add_of_isUDDInterpolated`, `isUDDInterpolated_iff_condMort_one_sub`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2501_03794

/-! ### Concrete UDD and Balducci realizations of discrete survival tables -/

section DiscreteTableRealizations

private lemma set_Ici_nat_eq_iUnion_Ico (k : ℕ) :
    Set.Ici (k : ℝ) = ⋃ n : ℕ, Set.Ico ((k + n : ℕ) : ℝ) (((k + n : ℕ) : ℝ) + 1) := by
  ext u
  simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
  refine ⟨fun hu ↦ ?_, fun ⟨n, hn1, _⟩ ↦ le_trans (by exact_mod_cast Nat.le_add_right k n) hn1⟩
  refine ⟨⌊u⌋₊ - k, ?_, ?_⟩ <;> rw [Nat.add_sub_of_le (Nat.le_floor hu)]
  · exact Nat.floor_le ((Nat.cast_nonneg k).trans hu)
  · exact Nat.lt_floor_add_one u

private lemma pairwise_disjoint_Ico_nat :
    Pairwise (Disjoint on fun n : ℕ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro u ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact (ha.2.trans_le (by exact_mod_cast hlt)).not_ge hb.1
  · exact (hb.2.trans_le (by exact_mod_cast hlt)).not_ge ha.1

private lemma measureReal_Ici_add_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω : ℝ | (m : ℝ) + t ≤ id ω} =
      μ.real (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1)) + μ.real (Set.Ici (((m + 1 : ℕ) : ℝ))) := by
  have hset : ({ω : ℝ | (m : ℝ) + t ≤ id ω} : Set ℝ) =
      Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1) ∪ Set.Ici (((m + 1 : ℕ) : ℝ)) := by
    ext u
    simp only [Set.mem_ofPred_eq, id_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ici,
      Nat.cast_add, Nat.cast_one]
    exact ⟨fun hu ↦ (lt_or_ge u ((m : ℝ) + 1)).imp (fun hlt ↦ ⟨hu, hlt⟩) id,
      fun h ↦ h.elim And.left (fun hge ↦ by linarith [ht.2])⟩
  have hdisj : Disjoint (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1))
      (Set.Ici (((m + 1 : ℕ) : ℝ))) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_Ico, Set.mem_Ici, Nat.cast_add, Nat.cast_one] at hu1 hu2
    exact hu1.2.not_ge hu2
  rw [hset, measureReal_union hdisj measurableSet_Ici]

private lemma tsum_ofReal_sub_succ_eq {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) (k : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal (S (k + n) - S (k + n + 1)) = ENNReal.ofReal (S k) := by
  have hanti := (isDiscreteSurvivalTable_iff.mp hS).2.1
  have htend := (isDiscreteSurvivalTable_iff.mp hS).2.2.2
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ENNReal.ofReal (S (k + n) - S (k + n + 1))) =
        ENNReal.ofReal (S k - S (k + N)) := fun N ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ sub_nonneg.mpr (hanti (Nat.le_succ _)))]
    congr 1; simpa [Nat.add_assoc] using (Finset.sum_range_sub' (fun n ↦ S (k + n)) N)
  have ht : Tendsto (fun N : ℕ ↦ S k - S (k + N)) atTop (𝓝 (S k)) := by
    simpa using tendsto_const_nhds.sub
      (htend.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat k))
  exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _)
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr fun N ↦ (hpart N).symm)

private lemma measure_Ici_nat_of_withDensity {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S)
    {ρ : ℝ → ℝ} (hIco : ∀ m : ℕ,
      (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) (Set.Ico (m : ℝ) ((m : ℝ) + 1)) =
        ENNReal.ofReal (S m - S (m + 1))) (k : ℕ) :
    (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) (Set.Ici (k : ℝ)) =
      ENNReal.ofReal (S k) := by
  rw [set_Ici_nat_eq_iUnion_Ico k, measure_iUnion
    (fun a b hab ↦ @pairwise_disjoint_Ico_nat (k + a) (k + b) (by omega))
    (fun _ ↦ measurableSet_Ico)]
  simp_rw [hIco]
  exact tsum_ofReal_sub_succ_eq hS k

private lemma isProbabilityMeasure_of_tableWithDensity {S : ℕ → ℝ}
    (hS : IsDiscreteSurvivalTable S) {ρ : ℝ → ℝ} (hneg : ∀ u < 0, ρ u = 0)
    (hIco : ∀ m : ℕ,
      (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) (Set.Ico (m : ℝ) ((m : ℝ) + 1)) =
        ENNReal.ofReal (S m - S (m + 1))) :
    IsProbabilityMeasure (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) := by
  refine ⟨?_⟩
  have hIio : (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) (Set.Iio 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    exact setLIntegral_eq_zero measurableSet_Iio fun u hu ↦ by
      rw [hneg u hu, ENNReal.ofReal_zero, Pi.zero_apply]
  have hIci : (volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)) (Set.Ici 0) = 1 := by
    simpa [(isDiscreteSurvivalTable_iff.mp hS).1] using measure_Ici_nat_of_withDensity hS hIco 0
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2
  rw [← Set.Iio_union_Ici, measure_union hdisj measurableSet_Ici, hIio, hIci, zero_add]

private lemma ae_nonneg_of_neg_eq_zero {ρ : ℝ → ℝ} (hneg : ∀ u < 0, ρ u = 0) :
    0 ≤ᵐ[volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)] id := by
  change ∀ᵐ u ∂(volume.withDensity fun u ↦ ENNReal.ofReal (ρ u)), (0 : ℝ) ≤ id u
  rw [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ id u} = Set.Iio (0 : ℝ) by ext u; simp [not_le],
    withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun u hu ↦ by
    rw [hneg u hu, ENNReal.ofReal_zero, Pi.zero_apply]

/-- Probability density on `ℝ` realizing UDD fractional-age interpolation of a discrete survival
table `S`. -/
@[nolint defsWithUnderscore]
noncomputable def uddTablePDF (S : ℕ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then S ⌊u⌋₊ - S (⌊u⌋₊ + 1) else 0

/-- Definitional expansion of `uddTablePDF`. -/
theorem uddTablePDF_def (S : ℕ → ℝ) (u : ℝ) :
    uddTablePDF S u = if 0 ≤ u then S ⌊u⌋₊ - S (⌊u⌋₊ + 1) else 0 := by rfl

/-- Below zero, `uddTablePDF` vanishes identically. -/
@[simp]
theorem uddTablePDF_of_neg {S : ℕ → ℝ} {u : ℝ} (hu : u < 0) : uddTablePDF S u = 0 := by
  rw [uddTablePDF_def, ite_eq_right (not_le.mpr hu)]

/-- On `[0, ∞)`, `uddTablePDF S u` equals `S ⌊u⌋₊ - S (⌊u⌋₊ + 1)`. -/
theorem uddTablePDF_of_nonneg {S : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    uddTablePDF S u = S ⌊u⌋₊ - S (⌊u⌋₊ + 1) := by
  rw [uddTablePDF_def, ite_eq_left hu]

/-- On `[m, m + 1)`, `uddTablePDF S` is constant and equal to `S m - S (m + 1)`. -/
theorem uddTablePDF_of_mem_Ico {S : ℕ → ℝ} {m : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) : uddTablePDF S u = S m - S (m + 1) := by
  have hu0 : 0 ≤ u := (Nat.cast_nonneg m).trans hu.1
  rw [uddTablePDF_of_nonneg hu0, (Nat.floor_eq_iff hu0).mpr hu]

/-- For any discrete survival table `S`, `uddTablePDF S` is everywhere nonnegative. -/
theorem uddTablePDF_nonneg {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) (u : ℝ) :
    0 ≤ uddTablePDF S u := by
  rw [uddTablePDF_def]
  split_ifs
  · exact sub_nonneg.mpr ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ _))
  · exact le_rfl

/-- `uddTablePDF S` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_uddTablePDF (S : ℕ → ℝ) : Measurable (uddTablePDF S) := by
  have h1 : Measurable fun u : ℝ ↦ S ⌊u⌋₊ - S (⌊u⌋₊ + 1) :=
    (Measurable.of_discrete.comp Nat.measurable_floor).sub
      (Measurable.of_discrete.comp ((measurable_id.add_const 1).comp Nat.measurable_floor))
  rw [funext (uddTablePDF_def S)]
  exact h1.ite measurableSet_Ici measurable_const

/-- Lebesgue-density probability measure on `ℝ` realizing UDD interpolation of a discrete survival
table `S`. -/
@[nolint defsWithUnderscore]
noncomputable def uddTableMeasure (S : ℕ → ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (uddTablePDF S u)

/-- Definitional expansion of `uddTableMeasure`. -/
theorem uddTableMeasure_def (S : ℕ → ℝ) :
    uddTableMeasure S = volume.withDensity fun u ↦ ENNReal.ofReal (uddTablePDF S u) := by rfl

private lemma uddTableMeasure_Ico_sub {S : ℕ → ℝ} (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uddTableMeasure S (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1)) =
      ENNReal.ofReal ((1 - t) * (S m - S (m + 1))) := by
  rw [uddTableMeasure_def, withDensity_apply _ measurableSet_Ico]
  have heq : ∀ u ∈ Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1),
      ENNReal.ofReal (uddTablePDF S u) = ENNReal.ofReal (S m - S (m + 1)) := fun u hu ↦ by
    rw [uddTablePDF_of_mem_Ico ⟨(le_add_of_nonneg_right ht.1).trans hu.1, hu.2⟩]
  rw [setLIntegral_congr_fun measurableSet_Ico heq, setLIntegral_const, Real.volume_Ico,
    show (m : ℝ) + 1 - ((m : ℝ) + t) = 1 - t by ring, mul_comm,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]

/-- Under `uddTableMeasure S`, the identity random variable has a Lebesgue density. -/
theorem hasPDF_id_uddTableMeasure (S : ℕ → ℝ) : HasPDF id (uddTableMeasure S) volume := by
  rw [uddTableMeasure_def]
  exact hasPDF_of_map_eq_withDensity aemeasurable_id _
    (measurable_uddTablePDF S).ennreal_ofReal.aemeasurable Measure.map_id

/-- For any discrete survival table `S`, `uddTableMeasure S` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uddTableMeasure {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) :
    IsProbabilityMeasure (uddTableMeasure S) := by
  rw [uddTableMeasure_def]
  refine isProbabilityMeasure_of_tableWithDensity hS (fun _ hu ↦ uddTablePDF_of_neg hu) fun m ↦ ?_
  have h := uddTableMeasure_Ico_sub (S := S) m ⟨le_rfl, zero_le_one⟩
  rwa [uddTableMeasure_def, add_zero, sub_zero, one_mul] at h

/-- Under `uddTableMeasure S`, the identity random variable is almost surely nonnegative. -/
theorem ae_nonneg_uddTableMeasure (S : ℕ → ℝ) : 0 ≤ᵐ[uddTableMeasure S] id := by
  rw [uddTableMeasure_def]; exact ae_nonneg_of_neg_eq_zero (fun _ hu ↦ uddTablePDF_of_neg hu)

/-- At integer ages `m : ℕ`, `lifetimeSurvival (uddTableMeasure S) id m` recovers `S m`. -/
theorem lifetimeSurvival_uddTableMeasure_nat {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S)
    (m : ℕ) : lifetimeSurvival (uddTableMeasure S) id m = S m := by
  rw [lifetimeSurvival_def, measureReal_def, uddTableMeasure_def]
  have hIco : ∀ k : ℕ,
      (volume.withDensity fun u ↦ ENNReal.ofReal (uddTablePDF S u))
        (Set.Ico (k : ℝ) ((k : ℝ) + 1)) = ENNReal.ofReal (S k - S (k + 1)) := fun k ↦ by
    have h := uddTableMeasure_Ico_sub (S := S) k ⟨le_rfl, zero_le_one⟩
    rwa [uddTableMeasure_def, add_zero, sub_zero, one_mul] at h
  change ((volume.withDensity fun u ↦ ENNReal.ofReal (uddTablePDF S u)) (Set.Ici (m : ℝ))).toReal =
    S m
  rw [measure_Ici_nat_of_withDensity hS hIco m,
    ENNReal.toReal_ofReal ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 m)]

/-- `uddTableMeasure S` satisfies UDD fractional-age interpolation for any discrete survival table
`S`. -/
theorem isUDDInterpolated_uddTableMeasure {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) :
    IsUDDInterpolated (uddTableMeasure S) id := by
  rw [isUDDInterpolated_iff]
  intro m t ht
  have _ : IsProbabilityMeasure (uddTableMeasure S) := isProbabilityMeasure_uddTableMeasure hS
  have hSanti := (isDiscreteSurvivalTable_iff.mp hS).2.1
  have hm1 : (uddTableMeasure S).real (Set.Ici (((m + 1 : ℕ) : ℝ))) = S (m + 1) := by
    have h := lifetimeSurvival_uddTableMeasure_nat hS (m + 1); rwa [lifetimeSurvival_def] at h
  rw [lifetimeSurvival_uddTableMeasure_nat hS m,
    show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_uddTableMeasure_nat hS (m + 1), lifetimeSurvival_def,
    measureReal_Ici_add_eq (uddTableMeasure S) m ht, measureReal_def, uddTableMeasure_Ico_sub m ht,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_nonneg.mpr (hSanti (Nat.le_succ m)))), hm1]
  ring

/-- Probability density on `ℝ` realizing Balducci harmonic fractional-age interpolation of a
discrete survival table `S`. -/
@[nolint defsWithUnderscore]
noncomputable def balducciTablePDF (S : ℕ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then
    let m : ℕ := ⌊u⌋₊
    let t : ℝ := u - m
    if 0 < S (m + 1) then
      S m * S (m + 1) * (S m - S (m + 1)) / (t * S m + (1 - t) * S (m + 1)) ^ 2
    else if 0 < S m then S m else 0
  else 0

/-- Definitional expansion of `balducciTablePDF`. -/
theorem balducciTablePDF_def (S : ℕ → ℝ) (u : ℝ) :
    balducciTablePDF S u =
      if 0 ≤ u then
        let m : ℕ := ⌊u⌋₊
        let t : ℝ := u - m
        if 0 < S (m + 1) then
          S m * S (m + 1) * (S m - S (m + 1)) / (t * S m + (1 - t) * S (m + 1)) ^ 2
        else if 0 < S m then S m else 0
      else 0 := by rfl

/-- Below zero, `balducciTablePDF` vanishes identically. -/
@[simp]
theorem balducciTablePDF_of_neg {S : ℕ → ℝ} {u : ℝ} (hu : u < 0) : balducciTablePDF S u = 0 := by
  rw [balducciTablePDF_def, ite_eq_right (not_le.mpr hu)]

/-- On `[0, ∞)`, `balducciTablePDF S u` evaluates its piecewise Balducci density formula. -/
theorem balducciTablePDF_of_nonneg {S : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    balducciTablePDF S u =
      let m : ℕ := ⌊u⌋₊
      let t : ℝ := u - m
      if 0 < S (m + 1) then
        S m * S (m + 1) * (S m - S (m + 1)) / (t * S m + (1 - t) * S (m + 1)) ^ 2
      else if 0 < S m then S m else 0 := by
  rw [balducciTablePDF_def, ite_eq_left hu]

/-- For any discrete survival table `S`, `balducciTablePDF S` is everywhere nonnegative. -/
theorem balducciTablePDF_nonneg {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) (u : ℝ) :
    0 ≤ balducciTablePDF S u := by
  by_cases hu : 0 ≤ u
  · rw [balducciTablePDF_of_nonneg hu]; dsimp only
    by_cases h1 : 0 < S (⌊u⌋₊ + 1)
    · rw [ite_eq_left h1]
      exact div_nonneg (mul_nonneg (mul_nonneg ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 _) h1.le)
        (sub_nonneg.mpr ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ _)))) (sq_nonneg _)
    · rw [ite_eq_right h1]
      by_cases h0 : 0 < S ⌊u⌋₊
      · rw [ite_eq_left h0]; exact h0.le
      · rw [ite_eq_right h0]
  · rw [balducciTablePDF_of_neg (not_le.mp hu)]

/-- `balducciTablePDF S` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_balducciTablePDF (S : ℕ → ℝ) : Measurable (balducciTablePDF S) := by
  have hm0 : Measurable fun u : ℝ ↦ S ⌊u⌋₊ := Measurable.of_discrete.comp Nat.measurable_floor
  have hm1 : Measurable fun u : ℝ ↦ S (⌊u⌋₊ + 1) :=
    Measurable.of_discrete.comp ((measurable_id.add_const 1).comp Nat.measurable_floor)
  have ht : Measurable fun u : ℝ ↦ u - (⌊u⌋₊ : ℝ) :=
    measurable_id.sub (Measurable.of_discrete.comp Nat.measurable_floor)
  have hfrac : Measurable fun u : ℝ ↦
      S ⌊u⌋₊ * S (⌊u⌋₊ + 1) * (S ⌊u⌋₊ - S (⌊u⌋₊ + 1)) /
        ((u - (⌊u⌋₊ : ℝ)) * S ⌊u⌋₊ + (1 - (u - (⌊u⌋₊ : ℝ))) * S (⌊u⌋₊ + 1)) ^ 2 :=
    ((hm0.mul hm1).mul (hm0.sub hm1)).div
      (((ht.mul hm0).add ((measurable_const.sub ht).mul hm1)).pow_const 2)
  have hinner : Measurable fun u : ℝ ↦
      if 0 < S (⌊u⌋₊ + 1) then
        S ⌊u⌋₊ * S (⌊u⌋₊ + 1) * (S ⌊u⌋₊ - S (⌊u⌋₊ + 1)) /
          ((u - (⌊u⌋₊ : ℝ)) * S ⌊u⌋₊ + (1 - (u - (⌊u⌋₊ : ℝ))) * S (⌊u⌋₊ + 1)) ^ 2
      else if 0 < S ⌊u⌋₊ then S ⌊u⌋₊ else 0 :=
    hfrac.ite (hm1 measurableSet_Ioi) (hm0.ite (hm0 measurableSet_Ioi) measurable_const)
  rw [funext (balducciTablePDF_def S)]
  exact hinner.ite measurableSet_Ici measurable_const

/-- Lebesgue-density probability measure on `ℝ` realizing Balducci interpolation of a discrete
survival table `S`. -/
@[nolint defsWithUnderscore]
noncomputable def balducciTableMeasure (S : ℕ → ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (balducciTablePDF S u)

/-- Definitional expansion of `balducciTableMeasure`. -/
theorem balducciTableMeasure_def (S : ℕ → ℝ) :
    balducciTableMeasure S =
      volume.withDensity fun u ↦ ENNReal.ofReal (balducciTablePDF S u) := by rfl

private lemma balducciTable_denom_pos {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) {m : ℕ}
    (hs1 : 0 < S (m + 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < s * S m + (1 - s) * S (m + 1) := by
  have hle : S (m + 1) ≤ S m := (isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ m)
  linarith [add_le_add_left (mul_le_mul_of_nonneg_left hle hs.1) ((1 - s) * S (m + 1)),
    show s * S (m + 1) + (1 - s) * S (m + 1) = S (m + 1) by ring]

private lemma balducciTableMeasure_Ico_sub_of_pos {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S)
    {m : ℕ} (hs1 : 0 < S (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    balducciTableMeasure S (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1)) =
      ENNReal.ofReal (S m * S (m + 1) / (t * S m + (1 - t) * S (m + 1)) - S (m + 1)) := by
  rw [balducciTableMeasure_def, withDensity_apply _ measurableSet_Ico]
  let D : ℝ → ℝ := fun u ↦ (u - (m : ℝ)) * S m + (1 - (u - (m : ℝ))) * S (m + 1)
  let φ : ℝ → ℝ := fun u ↦ S m * S (m + 1) * (S m - S (m + 1)) / D u ^ 2
  have hDpos : ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), 0 < D u := fun u hu ↦
    balducciTable_denom_pos hS hs1 ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
  have hFderiv : ∀ u ∈ Set.uIcc ((m : ℝ) + t) ((m : ℝ) + 1),
      HasDerivAt (fun x ↦ -(S m * S (m + 1)) / D x) (φ u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith [ht.2])] at hu
    have hD : HasDerivAt D (S m - S (m + 1)) u :=
      ((((hasDerivAt_id u).sub_const (m : ℝ)).mul_const (S m)).add
        ((((hasDerivAt_id u).sub_const (m : ℝ)).const_sub 1).mul_const (S (m + 1)))).congr_deriv
        (by ring)
    convert (hasDerivAt_const u (-(S m * S (m + 1)))).div hD
      (hDpos u ⟨by linarith [ht.1, hu.1], hu.2⟩).ne' using 1; ring
  have hφcont : ContinuousOn φ (Set.Icc ((m : ℝ) + t) ((m : ℝ) + 1)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      pow_ne_zero 2 (hDpos u ⟨by linarith [ht.1, hu.1], hu.2⟩).ne'
  have hint_φ : IntervalIntegrable φ volume ((m : ℝ) + t) ((m : ℝ) + 1) :=
    hφcont.intervalIntegrable_of_Icc (by linarith [ht.2])
  have hint_eq : ∫ u in ((m : ℝ) + t)..((m : ℝ) + 1), φ u =
      S m * S (m + 1) / (t * S m + (1 - t) * S (m + 1)) - S (m + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hint_φ]
    have hs0 : 0 < S m := hs1.trans_le ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ m))
    simp only [D, add_sub_cancel_left, sub_self, one_mul, zero_mul, add_zero]
    field_simp [hs0.ne']; ring
  have hφnn : 0 ≤ᵐ[volume.restrict (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1))] φ :=
    ae_restrict_of_forall_mem measurableSet_Ico fun _ _ ↦ div_nonneg
      (mul_nonneg (mul_nonneg ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 m) hs1.le)
        (sub_nonneg.mpr ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ m)))) (sq_nonneg _)
  have hintOn_φ : IntegrableOn φ (Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.2])).mp hint_φ
  have hpdf_eq : ∀ u ∈ Set.Ico ((m : ℝ) + t) ((m : ℝ) + 1),
      ENNReal.ofReal (balducciTablePDF S u) = ENNReal.ofReal (φ u) := fun u hu ↦ by
    have hu0 : 0 ≤ u := (Nat.cast_nonneg m).trans (by linarith [ht.1, hu.1])
    have hfl : ⌊u⌋₊ = m := (Nat.floor_eq_iff hu0).mpr ⟨by linarith [ht.1, hu.1], hu.2⟩
    rw [balducciTablePDF_of_nonneg hu0]; simp [hfl, hs1, φ, D]
  rw [setLIntegral_congr_fun measurableSet_Ico hpdf_eq,
    ← ofReal_integral_eq_lintegral_ofReal hintOn_φ hφnn,
    setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [ht.2]),
    hint_eq]

private lemma balducciTableMeasure_Ico {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) (m : ℕ) :
    balducciTableMeasure S (Set.Ico (m : ℝ) ((m : ℝ) + 1)) = ENNReal.ofReal (S m - S (m + 1)) := by
  by_cases hs1 : 0 < S (m + 1)
  · have h := balducciTableMeasure_Ico_sub_of_pos hS hs1 ⟨le_rfl, zero_le_one⟩
    rwa [add_zero, zero_mul, sub_zero, one_mul, zero_add, mul_div_cancel_right₀ _ hs1.ne'] at h
  · have hs10 : S (m + 1) = 0 :=
      le_antisymm (not_lt.mp hs1) ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 (m + 1))
    rw [balducciTableMeasure_def, withDensity_apply _ measurableSet_Ico]
    have hpdf_eq : ∀ u ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1),
        ENNReal.ofReal (balducciTablePDF S u) = ENNReal.ofReal (S m) := fun u hu ↦ by
      have hu0 : 0 ≤ u := (Nat.cast_nonneg m).trans hu.1
      rw [balducciTablePDF_of_nonneg hu0]; dsimp only
      rw [(Nat.floor_eq_iff hu0).mpr hu, ite_eq_right hs1]
      split_ifs with hsm
      · rfl
      · rw [le_antisymm (not_lt.mp hsm) ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 m)]
    rw [setLIntegral_congr_fun measurableSet_Ico hpdf_eq, setLIntegral_const, Real.volume_Ico,
      add_sub_cancel_left, ENNReal.ofReal_one, mul_one, hs10, sub_zero]

/-- Under `balducciTableMeasure S`, the identity random variable has a Lebesgue density. -/
theorem hasPDF_id_balducciTableMeasure (S : ℕ → ℝ) : HasPDF id (balducciTableMeasure S) volume := by
  rw [balducciTableMeasure_def]
  exact hasPDF_of_map_eq_withDensity aemeasurable_id _
    (measurable_balducciTablePDF S).ennreal_ofReal.aemeasurable Measure.map_id

/-- For any discrete survival table `S`, `balducciTableMeasure S` is a probability measure on `ℝ`.
-/
theorem isProbabilityMeasure_balducciTableMeasure {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) :
    IsProbabilityMeasure (balducciTableMeasure S) := by
  rw [balducciTableMeasure_def]
  exact isProbabilityMeasure_of_tableWithDensity hS (fun _ hu ↦ balducciTablePDF_of_neg hu)
    (fun m ↦ balducciTableMeasure_Ico hS m)

/-- Under `balducciTableMeasure S`, the identity random variable is almost surely nonnegative. -/
theorem ae_nonneg_balducciTableMeasure (S : ℕ → ℝ) : 0 ≤ᵐ[balducciTableMeasure S] id := by
  rw [balducciTableMeasure_def]
  exact ae_nonneg_of_neg_eq_zero (fun _ hu ↦ balducciTablePDF_of_neg hu)

/-- At integer ages `m : ℕ`, `lifetimeSurvival (balducciTableMeasure S) id m` recovers `S m`. -/
theorem lifetimeSurvival_balducciTableMeasure_nat {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S)
    (m : ℕ) : lifetimeSurvival (balducciTableMeasure S) id m = S m := by
  rw [lifetimeSurvival_def, measureReal_def, balducciTableMeasure_def]
  change ((volume.withDensity fun u ↦ ENNReal.ofReal (balducciTablePDF S u))
    (Set.Ici (m : ℝ))).toReal = S m
  rw [measure_Ici_nat_of_withDensity hS (fun k ↦ balducciTableMeasure_Ico hS k) m,
    ENNReal.toReal_ofReal ((isDiscreteSurvivalTable_iff.mp hS).2.2.1 m)]

/-- `balducciTableMeasure S` satisfies Balducci harmonic fractional-age interpolation for any
discrete survival table `S`. -/
theorem isBalducciInterpolated_balducciTableMeasure {S : ℕ → ℝ} (hS : IsDiscreteSurvivalTable S) :
    IsBalducciInterpolated (balducciTableMeasure S) id := by
  rw [isBalducciInterpolated_iff]
  intro m hs1 t ht
  have _ : IsProbabilityMeasure (balducciTableMeasure S) :=
    isProbabilityMeasure_balducciTableMeasure hS
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_balducciTableMeasure_nat hS (m + 1)] at hs1
  rw [lifetimeSurvival_balducciTableMeasure_nat hS m,
    show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_balducciTableMeasure_nat hS (m + 1), lifetimeSurvival_def]
  have hs0 : 0 < S m := hs1.trans_le ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ m))
  have hden : 0 < t * S m + (1 - t) * S (m + 1) := balducciTable_denom_pos hS hs1 ht
  have hdiff_nn : 0 ≤ S m * S (m + 1) / (t * S m + (1 - t) * S (m + 1)) - S (m + 1) := by
    rw [sub_nonneg, le_div_iff₀ hden]
    have h1 : (1 - t) * S (m + 1) ≤ (1 - t) * S m :=
      mul_le_mul_of_nonneg_left ((isDiscreteSurvivalTable_iff.mp hS).2.1 (Nat.le_succ m))
        (sub_nonneg.mpr ht.2)
    nlinarith [hs1.le]
  have hm1 : (balducciTableMeasure S).real (Set.Ici (((m + 1 : ℕ) : ℝ))) = S (m + 1) := by
    have h := lifetimeSurvival_balducciTableMeasure_nat hS (m + 1); rwa [lifetimeSurvival_def] at h
  rw [measureReal_Ici_add_eq (balducciTableMeasure S) m ht, measureReal_def,
    balducciTableMeasure_Ico_sub_of_pos hS hs1 ht, ENNReal.toReal_ofReal hdiff_nn, hm1,
    sub_add_cancel, inv_div]
  field_simp [hs0.ne', hs1.ne']; ring

end DiscreteTableRealizations

/-! ### Fractional-age derivatives, conditional densities, and force of mortality -/

section FractionalAgeCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

private lemma hasDerivAt_balducci_inv {f : ℝ → ℝ} {k : ℕ} {c q t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hden : 0 < 1 - (1 - t) * q)
    (heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, f ((k : ℝ) + s) = c / (1 - (1 - s) * q)) :
    HasDerivAt f (-(c * q / (1 - (1 - t) * q) ^ 2)) ((k : ℝ) + t) := by
  have hd_u : HasDerivAt (fun u : ℝ ↦ 1 - (1 - (u - (k : ℝ))) * q) q ((k : ℝ) + t) := by
    have h1 := (((hasDerivAt_id ((k : ℝ) + t)).sub_const (k : ℝ)).const_sub 1).mul_const q
    simpa using h1.const_sub 1
  have hφ := (hasDerivAt_const ((k : ℝ) + t) c).div hd_u (by simpa using hden.ne')
  have heq_nhds : f =ᶠ[𝓝 ((k : ℝ) + t)] fun u : ℝ ↦ c / (1 - (1 - (u - (k : ℝ))) * q) := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (k : ℝ) < (k : ℝ) + t)
      (by linarith [ht.2] : (k : ℝ) + t < (k : ℝ) + 1)] with u hu
    simpa [add_sub_cancel] using heq (u - (k : ℝ)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine hφ.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
  simp only [zero_mul, zero_sub, add_sub_cancel_left]; ring

private lemma hasDerivAt_udd_affine {f : ℝ → ℝ} {k : ℕ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, f ((k : ℝ) + s) = (1 - s) * a + s * b) :
    HasDerivAt f (-(a - b)) ((k : ℝ) + t) := by
  have hφ := (((((hasDerivAt_id ((k : ℝ) + t)).sub_const (k : ℝ)).const_sub 1).mul_const a).add
    (((hasDerivAt_id ((k : ℝ) + t)).sub_const (k : ℝ)).mul_const b))
  have heq_nhds : f =ᶠ[𝓝 ((k : ℝ) + t)]
      fun u : ℝ ↦ (1 - (u - (k : ℝ))) * a + (u - (k : ℝ)) * b := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (k : ℝ) < (k : ℝ) + t)
      (by linarith [ht.2] : (k : ℝ) + t < (k : ℝ) + 1)] with u hu
    simpa [add_sub_cancel] using heq (u - (k : ℝ)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine hφ.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_; ring

/-- Derivative of `condSurvival P X x` at `k + t` for `t ∈ (0, 1)` under Balducci interpolation
when `0 < oneYrSurv P X (x + k)`. -/
theorem hasDerivAt_condSurvival_add_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (condSurvival P X x)
      (-(condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (1 - (1 - t) * oneYrMort P X (x + k)) ^ 2)) ((k : ℝ) + t) :=
  hasDerivAt_balducci_inv ht
    (pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht))
    fun _ hs ↦ condSurvival_add_of_isBalducciInterpolated h hp hs

/-- Conditional density formula under Balducci interpolation when `0 < oneYrSurv P X (x + k)`. -/
theorem condDensity_add_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condDensity P X x ((k : ℝ) + t) =
      condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (1 - (1 - t) * oneYrMort P X (x + k)) ^ 2 := by
  rw [condDensity_def, (hasDerivAt_condSurvival_add_of_isBalducciInterpolated h hp ht).deriv,
    neg_neg]

/-- Alternate conditional density formula under Balducci interpolation with denominator
`(p_{x+k} + t q_{x+k}) ^ 2`. -/
theorem condDensity_add_of_isBalducciInterpolated'
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condDensity P X x ((k : ℝ) + t) =
      condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (oneYrSurv P X (x + k) + t * oneYrMort P X (x + k)) ^ 2 := by
  rw [condDensity_add_of_isBalducciInterpolated h hp ht]; congr 2; rw [oneYrMort_def]; ring

/-- Derivative of `lifetimeSurvival P X` at `x + t` for `t ∈ (0, 1)` under Balducci
interpolation when `0 < oneYrSurv P X x`. -/
theorem hasDerivAt_lifetimeSurvival_add_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x : ℕ} (hp : 0 < oneYrSurv P X x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (lifetimeSurvival P X)
      (-(lifetimeSurvival P X ((x : ℝ) + 1) * oneYrMort P X x /
        (1 - (1 - t) * oneYrMort P X x) ^ 2)) ((x : ℝ) + t) :=
  hasDerivAt_balducci_inv ht
    (pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht))
    fun _ hs ↦ lifetimeSurvival_nat_add_of_isBalducciInterpolated h hp hs

/-- Force of mortality formula on `(x, x + 1)` under Balducci interpolation when
`0 < oneYrSurv P X x`. -/
theorem forceOfMortality_add_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x : ℕ} (hp : 0 < oneYrSurv P X x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    forceOfMortality P X ((x : ℝ) + t) =
      oneYrMort P X x / (1 - (1 - t) * oneYrMort P X x) := by
  have hs1 := lifetimeSurvival_add_one_pos_of_oneYrSurv_pos hp
  have hden := pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht)
  rw [forceOfMortality_def,
    (hasDerivAt_lifetimeSurvival_add_of_isBalducciInterpolated h hp ht).deriv,
    neg_neg, lifetimeSurvival_nat_add_of_isBalducciInterpolated h hp (Set.Ioo_subset_Icc_self ht)]
  field_simp [hs1.ne', hden.ne']

/-- Under Balducci interpolation with `0 < oneYrSurv P X x` on a finite measure space, the force
of mortality is antitone on `(x, x + 1)`. -/
theorem antitoneOn_forceOfMortality_of_isBalducciInterpolated [IsFiniteMeasure P]
    (h : IsBalducciInterpolated P X) {x : ℕ} (hp : 0 < oneYrSurv P X x) :
    AntitoneOn (forceOfMortality P X) (Set.Ioo (x : ℝ) ((x : ℝ) + 1)) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have ht₁ : u₁ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have ht₂ : u₂ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have h1 := forceOfMortality_add_of_isBalducciInterpolated h hp ht₁
  have h2 := forceOfMortality_add_of_isBalducciInterpolated h hp ht₂
  rw [add_sub_cancel] at h1 h2; rw [h1, h2]
  have hq0 := oneYrMort_nonneg P X x
  exact div_le_div_of_nonneg_left hq0
    (pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht₁))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - (u₂ - x) ≤ 1 - (u₁ - x)) hq0])

/-- Under Balducci interpolation with `0 < oneYrMort P X x < 1`, the force of mortality is strictly
antitone on `(x, x + 1)`. -/
theorem strictAntiOn_forceOfMortality_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x : ℕ} (hq0 : 0 < oneYrMort P X x)
    (hq1 : oneYrMort P X x < 1) :
    StrictAntiOn (forceOfMortality P X) (Set.Ioo (x : ℝ) ((x : ℝ) + 1)) := by
  have hp := oneYrMort_lt_one_iff.mp hq1
  intro u₁ hu₁ u₂ hu₂ hlt
  have ht₁ : u₁ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have ht₂ : u₂ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have h1 := forceOfMortality_add_of_isBalducciInterpolated h hp ht₁
  have h2 := forceOfMortality_add_of_isBalducciInterpolated h hp ht₂
  rw [add_sub_cancel] at h1 h2; rw [h1, h2]
  exact div_lt_div_of_pos_left hq0
    (pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht₁))
    (by linarith [mul_lt_mul_of_pos_right (by linarith : 1 - (u₂ - x) < 1 - (u₁ - x)) hq0])

/-- Derivative of `condSurvival P X x` at `k + t` for `t ∈ (0, 1)` under UDD interpolation. -/
theorem hasDerivAt_condSurvival_add_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) (x k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (condSurvival P X x) (-deferredOneYrMort P X x k) ((k : ℝ) + t) := by
  rw [deferredOneYrMort_def]
  exact hasDerivAt_udd_affine ht fun _ hs ↦ condSurvival_add_of_isUDDInterpolated h x k hs

/-- Conditional density formula on `(k, k + 1)` under UDD interpolation. -/
theorem condDensity_add_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) (x k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condDensity P X x ((k : ℝ) + t) = deferredOneYrMort P X x k := by
  rw [condDensity_def, (hasDerivAt_condSurvival_add_of_isUDDInterpolated h x k ht).deriv, neg_neg]

/-- Cohort ratio representation `d_{x+k} / l_x` of the UDD conditional density on `(k, k + 1)`.
-/
theorem condDensity_add_of_isUDDInterpolated_eq_cohort
    (h : IsUDDInterpolated P X) (x k : ℕ) {l₀ : ℝ} (hl₀ : l₀ ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condDensity P X x ((k : ℝ) + t) =
      expectedDeaths P X l₀ (x + k) / expectedSurvivors P X l₀ x := by
  rw [condDensity_add_of_isUDDInterpolated h x k ht, expectedDeaths_div_expectedSurvivors hl₀ x k]

/-- Derivative of `lifetimeSurvival P X` at `x + t` for `t ∈ (0, 1)` under UDD interpolation. -/
theorem hasDerivAt_lifetimeSurvival_add_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (lifetimeSurvival P X)
      (-(lifetimeSurvival P X x - lifetimeSurvival P X ((x : ℝ) + 1))) ((x : ℝ) + t) :=
  hasDerivAt_udd_affine ht fun _ hs ↦ isUDDInterpolated_iff.mp h x _ hs

private lemma pos_one_sub_mul_oneYrMort_of_UDD {P : Measure Ω} {X : Ω → ℝ} {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - t * oneYrMort P X x := by
  have heq : 1 - t * oneYrMort P X x =
      ((1 - t) * lifetimeSurvival P X x + t * lifetimeSurvival P X ((x : ℝ) + 1)) /
        lifetimeSurvival P X x := by
    rw [oneYrMort_def, oneYrSurv_eq_div]; field_simp [hx.ne']; ring
  rw [heq]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hx)
    (mul_nonneg ht.1.le (lifetimeSurvival_nonneg P X _))) hx

/-- Force of mortality formula on `(x, x + 1)` under UDD interpolation when
`0 < lifetimeSurvival P X x`. -/
theorem forceOfMortality_add_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    forceOfMortality P X ((x : ℝ) + t) =
      oneYrMort P X x / (1 - t * oneYrMort P X x) := by
  have hls := isUDDInterpolated_iff.mp h x t (Set.Ioo_subset_Icc_self ht)
  have hls_pos : 0 < lifetimeSurvival P X ((x : ℝ) + t) := by
    rw [hls]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hx)
      (mul_nonneg ht.1.le (lifetimeSurvival_nonneg P X _))
  rw [forceOfMortality_def, (hasDerivAt_lifetimeSurvival_add_of_isUDDInterpolated h x ht).deriv,
    neg_neg, hls, oneYrMort_def, oneYrSurv_eq_div]
  set s0 := lifetimeSurvival P X x; set s1 := lifetimeSurvival P X ((x : ℝ) + 1)
  have hs' : (1 - t) * s0 + t * s1 ≠ 0 := by rw [← hls]; exact hls_pos.ne'
  field_simp [hx.ne', hs']; ring

/-- Under UDD interpolation on a finite measure space, the force of mortality is monotone on
`(x, x + 1)`. -/
theorem monotoneOn_forceOfMortality_of_isUDDInterpolated [IsFiniteMeasure P]
    (h : IsUDDInterpolated P X) (x : ℕ) :
    MonotoneOn (forceOfMortality P X) (Set.Ioo (x : ℝ) ((x : ℝ) + 1)) := by
  rcases (lifetimeSurvival_nonneg P X x).eq_or_lt with hzero | hx
  · intro u₁ hu₁ u₂ hu₂ _
    have hs0 : ∀ u ∈ Set.Ioo (x : ℝ) ((x : ℝ) + 1), lifetimeSurvival P X u = 0 := fun u hu ↦
      le_antisymm ((antitone_lifetimeSurvival P X hu.1.le).trans hzero.symm.le)
        (lifetimeSurvival_nonneg P X u)
    rw [forceOfMortality_def, forceOfMortality_def, hs0 u₁ hu₁, hs0 u₂ hu₂, div_zero, div_zero]
  · intro u₁ hu₁ u₂ hu₂ hle
    have ht₁ : u₁ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have ht₂ : u₂ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
    have h1 := forceOfMortality_add_of_isUDDInterpolated h hx ht₁
    have h2 := forceOfMortality_add_of_isUDDInterpolated h hx ht₂
    rw [add_sub_cancel] at h1 h2; rw [h1, h2]
    have hq0 := oneYrMort_nonneg P X x
    exact div_le_div_of_nonneg_left hq0 (pos_one_sub_mul_oneYrMort_of_UDD hx ht₂)
      (by linarith [mul_le_mul_of_nonneg_right (by linarith : u₁ - x ≤ u₂ - x) hq0])

/-- Under UDD interpolation with `0 < oneYrMort P X x < 1`, the force of mortality is strictly
monotone on `(x, x + 1)`. -/
theorem strictMonoOn_forceOfMortality_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) {x : ℕ} (hq0 : 0 < oneYrMort P X x)
    (hq1 : oneYrMort P X x < 1) :
    StrictMonoOn (forceOfMortality P X) (Set.Ioo (x : ℝ) ((x : ℝ) + 1)) := by
  have hx := lifetimeSurvival_pos_of_oneYrSurv_pos (oneYrMort_lt_one_iff.mp hq1)
  intro u₁ hu₁ u₂ hu₂ hlt
  have ht₁ : u₁ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have ht₂ : u₂ - (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have h1 := forceOfMortality_add_of_isUDDInterpolated h hx ht₁
  have h2 := forceOfMortality_add_of_isUDDInterpolated h hx ht₂
  rw [add_sub_cancel] at h1 h2; rw [h1, h2]
  exact div_lt_div_of_pos_left hq0 (pos_one_sub_mul_oneYrMort_of_UDD hx ht₂)
    (by linarith [mul_lt_mul_of_pos_right (by linarith : u₁ - x < u₂ - x) hq0])

end FractionalAgeCalculus

/-! ### Expectation-density bridges on intervals and `[0, ∞)` -/

section ExpectationBridges

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Under `condAtAge P X x`, the residual future lifetime `futureLifetime X x` is almost everywhere
nonnegative when `X` has a Lebesgue density. -/
theorem ae_nonneg_futureLifetime_condAtAge (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume]
    (x : ℕ) : 0 ≤ᵐ[condAtAge P X x] futureLifetime X x := by
  have hnm : NullMeasurableSet {ω | (x : ℝ) ≤ X ω} P :=
    (HasPDF.aemeasurable X P volume).nullMeasurable measurableSet_Ici
  rw [condAtAge_def, ProbabilityTheory.cond]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem₀ hnm] with ω hω
  rw [futureLifetime_apply]; exact sub_nonneg.mpr hω

/-- Pushforward of `condAtAge P X x` along `futureLifetime X x` is absolutely continuous with
respect to Lebesgue measure whenever `X` has a Lebesgue density. -/
theorem absolutelyContinuous_map_futureLifetime_condAtAge_volume (P : Measure Ω) (X : Ω → ℝ)
    [HasPDF X P volume] (x : ℕ) :
    (condAtAge P X x).map (futureLifetime X x) ≪ volume := by
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x) htm]
  refine condAtAge_absolutelyContinuous P X x ?_
  have hpre : futureLifetime X x ⁻¹' t = X ⁻¹' ((· + -(x : ℝ)) ⁻¹' t) := by
    ext ω; simp [futureLifetime_apply, sub_eq_add_neg]
  have ht0' : volume ((· + -(x : ℝ)) ⁻¹' t) = 0 := by rwa [measure_preimage_add_right]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X P volume)
    (htm.preimage (by fun_prop : Measurable fun y : ℝ ↦ y + -(x : ℝ)))]
  exact HasPDF.absolutelyContinuous ht0'

private lemma map_futureLifetime_condAtAge_restrict_Ico_eq [IsFiniteMeasure P]
    [HasPDF X P volume] {x k : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {ρ : ℝ → ℝ} (hρcont : ContinuousOn ρ (Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    (hρnn : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤ ρ t)
    (hρint : ∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ t in a..b, ρ t = condSurvival P X x a - condSurvival P X x b) :
    ((condAtAge P X x).map (futureLifetime X x)).restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1)) =
      (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))).withDensity
        fun t ↦ ENNReal.ofReal (ρ t) := by
  let μ := (condAtAge P X x).map (futureLifetime X x)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_map_futureLifetime_condAtAge hx
  have _ : IsLocallyFiniteMeasure (μ.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := inferInstance
  refine Measure.ext_of_Ico _ _ fun a b _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ico, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, Set.Ico_inter_Ico]
  set a' := max a (k : ℝ); set b' := min b ((k : ℝ) + 1)
  rcases le_or_gt b' a' with hle | hlt
  · rw [Set.Ico_eq_empty (not_lt.mpr hle), measure_empty, Measure.restrict_empty,
      lintegral_zero_measure]
  · have hka' : (k : ℝ) ≤ a' := le_max_right _ _
    have hb'k : b' ≤ (k : ℝ) + 1 := min_le_right _ _
    have hμ_apply : μ (Set.Ico a' b') =
        ENNReal.ofReal (condSurvival P X x a' - condSurvival P X x b') := by
      have hprob := prob_futureLifetime_Ico_eq_sub x ((Nat.cast_nonneg k).trans hka') hlt.le
        (P := P) (X := X)
      have hpre : (condAtAge P X x).real
          {ω | a' ≤ futureLifetime X x ω ∧ futureLifetime X x ω < b'} = μ.real (Set.Ico a' b') := by
        dsimp only [μ]
        rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable
          (aemeasurable_futureLifetime_condAtAge P X x) measurableSet_Ico]; rfl
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← hpre, hprob]
    have hint_on : IntegrableOn ρ (Set.Ico a' b') volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
        ((hρcont.mono (Set.Icc_subset_Icc hka' hb'k)).intervalIntegrable_of_Icc hlt.le)
    rw [hμ_apply, ← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦
          hρnn t ⟨hka'.trans ht.1, ht.2.trans_le hb'k⟩),
      setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt.le,
      hρint hka' hlt.le hb'k]

private lemma integral_condAtAge_Ico_eq_of_density [IsFiniteMeasure P] [HasPDF X P volume]
    {x k : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {ρ : ℝ → ℝ} (hρcont : ContinuousOn ρ (Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    (hρnn : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤ ρ t)
    (hρint : ∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ t in a..b, ρ t = condSurvival P X x a - condSurvival P X x b)
    {u v : ℝ} (hku : (k : ℝ) ≤ u) (hvk : v ≤ (k : ℝ) + 1)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico u v))) :
    ∫ ω in {ω | u ≤ futureLifetime X x ω ∧ futureLifetime X x ω < v},
        g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ico u v, g t * ρ t := by
  let T := futureLifetime X x
  let μ := (condAtAge P X x).map T
  have hsub : Set.Ico u v ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun t ht ↦
    ⟨hku.trans ht.1, ht.2.trans_le hvk⟩
  have hpre : {ω | u ≤ T ω ∧ T ω < v} = T ⁻¹' Set.Ico u v := by ext ω; simp [Set.mem_Ico]
  have hac : μ.restrict (Set.Ico u v) ≪ volume.restrict (Set.Ico u v) :=
    (absolutelyContinuous_map_futureLifetime_condAtAge_volume P X x).restrict _
  have h1 : ∫ ω in T ⁻¹' Set.Ico u v, g (T ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ico u v, g t ∂μ := by
    rw [Measure.restrict_map_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
      measurableSet_Ico]
    exact (integral_map ((aemeasurable_futureLifetime_condAtAge P X x).mono_measure
      Measure.restrict_le_self) (hg.mono_ac (by
        rw [← Measure.restrict_map_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
          measurableSet_Ico]
        exact hac))).symm
  have hres : μ.restrict (Set.Ico u v) =
      (volume.restrict (Set.Ico u v)).withDensity fun t ↦ ENNReal.ofReal (ρ t) := by
    rw [← Set.inter_eq_left.mpr hsub, ← Measure.restrict_restrict measurableSet_Ico,
      map_futureLifetime_condAtAge_restrict_Ico_eq hx hρcont hρnn hρint,
      restrict_withDensity measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr hsub]
  have hρmeas : AEMeasurable ρ (volume.restrict (Set.Ico u v)) :=
    ((hρcont.mono (Set.Icc_subset_Icc hku hvk)).aestronglyMeasurable
      measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).aemeasurable
  rw [hpre, h1]
  change ∫ t, g t ∂(μ.restrict (Set.Ico u v)) = ∫ t in Set.Ico u v, g t * ρ t
  rw [hres, TauCeti.Probability.integral_withDensity_ofReal hρmeas
    (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ hρnn t (hsub ht)) g]
  exact setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by simp [mul_comm]

private lemma balducci_density_props [IsFiniteMeasure P] (h : IsBalducciInterpolated P X)
    {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k)) :
    ContinuousOn (fun t : ℝ ↦
      condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2)
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) ∧
    (∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤
      condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) ∧
    (∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ t in a..b, condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2 =
        condSurvival P X x a - condSurvival P X x b) := by
  let c := condSurvival P X x ((k : ℝ) + 1); let q := oneYrMort P X (x + k)
  let ρ : ℝ → ℝ := fun t ↦ c * q / (1 - ((k : ℝ) + 1 - t) * q) ^ 2
  have hden : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), 0 < 1 - ((k : ℝ) + 1 - t) * q := fun t ht ↦ by
    simpa [show 1 - (t - (k : ℝ)) = (k : ℝ) + 1 - t by ring] using
      pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (t := t - (k : ℝ))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ContinuousOn.div continuousOn_const (by fun_prop)
      (fun t ht ↦ pow_ne_zero 2 (hden t ht).ne'),
    fun _ _ ↦ div_nonneg (mul_nonneg (condSurvival_nonneg _ _ _ _) (oneYrMort_nonneg _ _ _))
      (sq_nonneg _), fun a b hka hab hbk ↦ ?_⟩
  let F : ℝ → ℝ := fun t ↦ -c / (1 - ((k : ℝ) + 1 - t) * q)
  have hFderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (ρ t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - ((k : ℝ) + 1 - s) * q) q t := by
      simpa using (((hasDerivAt_id t).const_sub ((k : ℝ) + 1)).mul_const q).const_sub 1
    convert (hasDerivAt_const t (-c)).div hd (hden t ⟨hka.trans ht.1, ht.2.trans hbk⟩).ne'
      using 1; ring
  have hcont : ContinuousOn ρ (Set.Icc a b) := ContinuousOn.div continuousOn_const (by fun_prop)
    fun t ht ↦ pow_ne_zero 2 (hden t ⟨hka.trans ht.1, ht.2.trans hbk⟩).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hcont.intervalIntegrable_of_Icc hab)]
  have hcs : ∀ u, (k : ℝ) ≤ u → u ≤ (k : ℝ) + 1 →
      condSurvival P X x u = c / (1 - ((k : ℝ) + 1 - u) * q) := fun u hu1 hu2 ↦ by
    simpa [add_sub_cancel, show 1 - (u - (k : ℝ)) = (k : ℝ) + 1 - u by ring] using
      condSurvival_add_of_isBalducciInterpolated h hp (t := u - (k : ℝ)) ⟨by linarith, by linarith⟩
  simp only [F, hcs a hka (hab.trans hbk), hcs b (hka.trans hab) hbk]; ring

private lemma udd_density_props [IsFiniteMeasure P] (h : IsUDDInterpolated P X) (x k : ℕ) :
    ContinuousOn (fun _ : ℝ ↦ deferredOneYrMort P X x k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) ∧
    (∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤ deferredOneYrMort P X x k) ∧
    (∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ _ in a..b, deferredOneYrMort P X x k = condSurvival P X x a - condSurvival P X x b) := by
  refine ⟨continuousOn_const, fun _ _ ↦ deferredOneYrMort_nonneg P X x k, fun a b hka hab hbk ↦ ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have ha := condSurvival_add_of_isUDDInterpolated h x k (t := a - (k : ℝ))
    ⟨by linarith, by linarith⟩
  have hb := condSurvival_add_of_isUDDInterpolated h x k (t := b - (k : ℝ))
    ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at ha hb
  rw [ha, hb, deferredOneYrMort_def]; ring

/-- Unit-interval expectation bridge under Balducci interpolation: for `[u, v) ⊆ [k, k + 1]`
with `0 < oneYrSurv P X (x + k)`, the conditional expectation on `{u ≤ T_x < v}` equals the
Lebesgue integral against the Balducci conditional density. -/
theorem integral_condAtAge_Ico_eq_balducci [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hx : 0 < lifetimeSurvival P X x)
    (hp : 0 < oneYrSurv P X (x + k)) {u v : ℝ} (hku : (k : ℝ) ≤ u) (hvk : v ≤ (k : ℝ) + 1)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico u v))) :
    ∫ ω in {ω | u ≤ futureLifetime X x ω ∧ futureLifetime X x ω < v},
        g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ico u v,
        g t * (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
          (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) :=
  let ⟨hc, hnn, hint⟩ := balducci_density_props h hp
  integral_condAtAge_Ico_eq_of_density hx hc hnn hint hku hvk hg

/-- Unit-interval expectation bridge under UDD interpolation: for `[u, v) ⊆ [k, k + 1]`, the
conditional expectation on `{u ≤ T_x < v}` equals `_{k|1}q_x * ∫ t in [u, v), g t`. -/
theorem integral_condAtAge_Ico_eq_udd [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsUDDInterpolated P X) {x : ℕ} (k : ℕ) (hx : 0 < lifetimeSurvival P X x)
    {u v : ℝ} (hku : (k : ℝ) ≤ u) (hvk : v ≤ (k : ℝ) + 1)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico u v))) :
    ∫ ω in {ω | u ≤ futureLifetime X x ω ∧ futureLifetime X x ω < v},
        g (futureLifetime X x ω) ∂(condAtAge P X x) =
      deferredOneYrMort P X x k * ∫ t in Set.Ico u v, g t := by
  have ⟨hc, hnn, hint⟩ := udd_density_props h x k
  rw [integral_condAtAge_Ico_eq_of_density hx hc hnn hint hku hvk hg,
    integral_mul_const, mul_comm]

private lemma set_Ico_nat_add_eq_biUnion (l n : ℕ) :
    Set.Ico (l : ℝ) ((l : ℝ) + n) =
      ⋃ k ∈ Finset.Ico l (l + n), Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
  ext u
  simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_Ico, exists_prop]
  refine ⟨fun ⟨hlu, hun⟩ ↦ ?_, fun ⟨k, ⟨hlk, hkn⟩, hku, huk⟩ ↦ ?_⟩
  · have hu0 : 0 ≤ u := (Nat.cast_nonneg l).trans hlu
    exact ⟨⌊u⌋₊, ⟨Nat.le_floor hlu, by exact_mod_cast (Nat.floor_le hu0).trans_lt hun⟩,
      Nat.floor_le hu0, Nat.lt_floor_add_one u⟩
  · exact ⟨(Nat.cast_le.mpr hlk).trans hku, huk.trans_le (by exact_mod_cast (hkn : k + 1 ≤ l + n))⟩

private lemma indicator_Ico_eq_sum_condAtAge [HasPDF X P volume] (x l n : ℕ) {g : ℝ → ℝ}
    (hint : Integrable
      (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n),
        ∫ ω in {ω | (k : ℝ) ≤ futureLifetime X x ω ∧ futureLifetime X x ω < (k : ℝ) + 1},
          g (futureLifetime X x ω) ∂(condAtAge P X x) := by
  have hsum_ind : ∀ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω) =
      ∑ k ∈ Finset.Ico l (l + n),
        (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g (futureLifetime X x ω) := fun ω ↦ by
    rw [set_Ico_nat_add_eq_biUnion l n, Finset.indicator_biUnion_apply]
    exact fun a _ b _ hab ↦ pairwise_disjoint_Ico_nat hab
  have hint_k : ∀ k ∈ Finset.Ico l (l + n),
      Integrable (fun ω ↦ (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g (futureLifetime X x ω))
        (condAtAge P X x) := fun k hk ↦ by
    have hsub : Set.Ico (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ico (l : ℝ) ((l : ℝ) + n) := fun t ht ↦
      ⟨(Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1).trans ht.1,
        ht.2.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).2)⟩
    have hind : (fun ω ↦ (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g (futureLifetime X x ω)) =
        (futureLifetime X x ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator
          (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω)) := by
      funext ω
      by_cases hω : futureLifetime X x ω ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω),
          Set.indicator_of_mem (hsub hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt Set.mem_preimage.mp hω)]
    rw [hind]
    exact hint.indicator₀
      ((aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico)
  simp_rw [hsum_ind]
  rw [integral_finsetSum _ hint_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnm : NullMeasurableSet (futureLifetime X x ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1))
      (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  rw [show {ω | (k : ℝ) ≤ futureLifetime X x ω ∧ futureLifetime X x ω < (k : ℝ) + 1} =
      futureLifetime X x ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) by ext ω; simp [Set.mem_Ico],
    ← integral_indicator₀ hnm]
  rfl

/-- Finite-window expectation bridge under Balducci interpolation over `l ≤ T_x < l + n`. -/
theorem integral_condAtAge_indicator_Ico_eq_sum_balducci [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsBalducciInterpolated P X) {x : ℕ} (l n : ℕ) (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k)) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico (l : ℝ) ((l : ℝ) + n))))
    (hint : Integrable
      (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n),
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          g t * (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) := by
  rw [indicator_Ico_eq_sum_condAtAge x l n hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Set.Ico (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ico (l : ℝ) ((l : ℝ) + n) := fun t ht ↦
    ⟨(Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1).trans ht.1,
      ht.2.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).2)⟩
  exact integral_condAtAge_Ico_eq_balducci h hx (hp k hk) le_rfl le_rfl
    (hg.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- Finite-window expectation bridge under UDD interpolation over `l ≤ T_x < l + n`. -/
theorem integral_condAtAge_indicator_Ico_eq_sum_udd [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsUDDInterpolated P X) {x : ℕ} (l n : ℕ) (hx : 0 < lifetimeSurvival P X x) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico (l : ℝ) ((l : ℝ) + n))))
    (hint : Integrable
      (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n),
        deferredOneYrMort P X x k * ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), g t := by
  rw [indicator_Ico_eq_sum_condAtAge x l n hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Set.Ico (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ico (l : ℝ) ((l : ℝ) + n) := fun t ht ↦
    ⟨(Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1).trans ht.1,
      ht.2.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).2)⟩
  exact integral_condAtAge_Ico_eq_udd h k hx le_rfl le_rfl
    (hg.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- Passage to the infinite horizon `n → ∞` for finite-window conditional expectations on
`[l, l + n)`. -/
theorem tendsto_integral_condAtAge_indicator_Ico (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume]
    (x l : ℕ) {g : ℝ → ℝ}
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω)
          ∂(condAtAge P X x))
      atTop
      (𝓝 (∫ ω, (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x))) := by
  have hpre_eq : ∀ n : ℕ,
      (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω)) =
        (futureLifetime X x ⁻¹' Set.Iio ((l : ℝ) + n)).indicator
          (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω)) := fun n ↦ by
    funext ω
    by_cases h1 : (l : ℝ) ≤ futureLifetime X x ω <;>
      by_cases h2 : futureLifetime X x ω < (l : ℝ) + n
    · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨h1, h2⟩),
        Set.indicator_of_mem (Set.mem_preimage.mpr h2), Set.indicator_of_mem (Set.mem_Ici.mpr h1)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico (l : ℝ) ((l : ℝ) + n)
          from fun h ↦ h2 h.2), Set.indicator_of_notMem (mt Set.mem_preimage.mp h2)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico (l : ℝ) ((l : ℝ) + n)
          from fun h ↦ h1 h.1), Set.indicator_of_mem (Set.mem_preimage.mpr h2),
        Set.indicator_of_notMem (mt Set.mem_Ici.mp h1)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico (l : ℝ) ((l : ℝ) + n)
          from fun h ↦ h1 h.1), Set.indicator_of_notMem (mt Set.mem_preimage.mp h2)]
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖(Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω)‖)
    (fun n ↦ hpre_eq n ▸ hint.aestronglyMeasurable.indicator₀
      ((aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Iio))
    hint.norm
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [congrFun (hpre_eq n) ω]; exact norm_indicator_le_norm_self _ _)
    (ae_of_all _ fun ω ↦ ?_)
  by_cases h1 : (l : ℝ) ≤ futureLifetime X x ω
  · obtain ⟨N, hN⟩ := exists_nat_gt (futureLifetime X x ω - (l : ℝ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ico.mpr
      ⟨h1, by linarith [hN.trans_le (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]⟩)]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp h1),
      Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico (l : ℝ) ((l : ℝ) + n)
        from fun h ↦ h1 h.1)]

private lemma integrable_indicator_Ici_of_integrable [HasPDF X P volume] {x : ℕ} (l : ℕ)
    {g : ℝ → ℝ}
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω))
      (condAtAge P X x) :=
  hint.indicator₀ ((aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ici)

private lemma integral_condAtAge_indicator_Ici_eq_tsum_pieces [HasPDF X P volume]
    (x l : ℕ) {g : ℝ → ℝ}
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑' k : ℕ,
        ∫ ω in {ω | ((l + k : ℕ) : ℝ) ≤ futureLifetime X x ω ∧
            futureLifetime X x ω < ((l + k : ℕ) : ℝ) + 1},
          g (futureLifetime X x ω) ∂(condAtAge P X x) := by
  let T := futureLifetime X x
  let s : ℕ → Set Ω := fun k ↦ T ⁻¹' Set.Ico ((l + k : ℕ) : ℝ) (((l + k : ℕ) : ℝ) + 1)
  have hs_nm : ∀ k, NullMeasurableSet (s k) (condAtAge P X x) := fun k ↦
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  have hs_disj : Pairwise (AEDisjoint (condAtAge P X x) on s) := fun a b hab ↦
    ((pairwise_disjoint_Ico_nat (by omega)).preimage T).aedisjoint
  have hunion : (⋃ k : ℕ, s k) = T ⁻¹' Set.Ici (l : ℝ) := by
    rw [← Set.preimage_iUnion, ← set_Ici_nat_eq_iUnion_Ico l]
  have hunion_nm : NullMeasurableSet (T ⁻¹' Set.Ici (l : ℝ)) (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ici
  have hind : (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (T ω)) =
      (T ⁻¹' Set.Ici (l : ℝ)).indicator (fun ω ↦ g (T ω)) := by
    ext ω; by_cases hω : T ω ∈ Set.Ici (l : ℝ) <;> simp [hω]
  have hint_on : IntegrableOn (fun ω ↦ g (T ω)) (⋃ k : ℕ, s k) (condAtAge P X x) := by
    rw [hunion, IntegrableOn]
    have hae : (fun ω ↦ g (T ω)) =ᵐ[(condAtAge P X x).restrict (T ⁻¹' Set.Ici (l : ℝ))]
        fun ω ↦ (Set.Ici (l : ℝ)).indicator g (T ω) := by
      filter_upwards [ae_restrict_mem₀ hunion_nm] with ω hω
      exact (Set.indicator_of_mem (Set.mem_preimage.mp hω) g).symm
    refine ⟨hint.aestronglyMeasurable.restrict.congr hae.symm, ?_⟩
    change ∫⁻ ω in T ⁻¹' Set.Ici (l : ℝ), ‖g (T ω)‖ₑ ∂(condAtAge P X x) < ⊤
    rw [lintegral_congr_ae (hae.mono fun _ h ↦ congrArg (‖·‖ₑ) h)]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hint.2
  rw [show (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (T ω)) =
      (T ⁻¹' Set.Ici (l : ℝ)).indicator (fun ω ↦ g (T ω)) from hind, integral_indicator₀ hunion_nm]
  change ∫ ω in T ⁻¹' Set.Ici (l : ℝ), g (T ω) ∂(condAtAge P X x) = _
  rw [← hunion, integral_iUnion_ae hs_nm hs_disj hint_on]
  exact tsum_congr fun k ↦ by
    rw [show {ω | ((l + k : ℕ) : ℝ) ≤ T ω ∧ T ω < ((l + k : ℕ) : ℝ) + 1} = s k by
      ext ω; simp [s, Set.mem_Ico]]

private lemma integral_condAtAge_indicator_Ici_zero_eq [HasPDF X P volume] (x : ℕ) {g : ℝ → ℝ} :
    ∫ ω, (Set.Ici (0 : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) :=
  integral_congr_ae (by
    filter_upwards [ae_nonneg_futureLifetime_condAtAge P X x] with ω hω
    exact Set.indicator_of_mem hω g)

private lemma set_Ioi_zero_ae_eq_iUnion_Ioo :
    Set.Ioi (0 : ℝ) =ᵐ[volume] ⋃ k : ℕ, Set.Ioo (k : ℝ) ((k : ℝ) + 1) := by
  have hdiff : (Set.Ioi (0 : ℝ) \ ⋃ k : ℕ, Set.Ioo (k : ℝ) ((k : ℝ) + 1)) ⊆
      Set.range ((↑) : ℕ → ℝ) := fun t ⟨ht0, htU⟩ ↦
    ⟨⌊t⌋₊, le_antisymm (Nat.floor_le ht0.le)
      (not_lt.mp fun hlt ↦ htU (Set.mem_iUnion.mpr ⟨⌊t⌋₊, hlt, Nat.lt_floor_add_one t⟩))⟩
  have hsub : (⋃ k : ℕ, Set.Ioo (k : ℝ) ((k : ℝ) + 1)) ⊆ Set.Ioi (0 : ℝ) :=
    Set.iUnion_subset fun k _ ht ↦ (Nat.cast_nonneg k).trans_lt ht.1
  exact ae_eq_set.mpr
    ⟨measure_mono_null hdiff ((Set.countable_range _).measure_zero volume),
      by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩

/-- Infinite-horizon tail expectation bridge under Balducci interpolation on `[l, ∞)`. -/
theorem integral_condAtAge_indicator_Ici_eq_tsum_balducci [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsBalducciInterpolated P X) {x : ℕ} (l : ℕ) (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k : ℕ, l ≤ k → 0 < oneYrSurv P X (x + k)) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ici (l : ℝ))))
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑' k : ℕ,
        ∫ t in Set.Ico ((l + k : ℕ) : ℝ) (((l + k : ℕ) : ℝ) + 1),
          g t * (condSurvival P X x (((l + k : ℕ) : ℝ) + 1) * oneYrMort P X (x + (l + k : ℕ)) /
            (1 - (((l + k : ℕ) : ℝ) + 1 - t) * oneYrMort P X (x + (l + k : ℕ))) ^ 2) := by
  rw [integral_condAtAge_indicator_Ici_eq_tsum_pieces x l hint]
  refine tsum_congr fun k ↦ ?_
  have hsub : Set.Ico ((l + k : ℕ) : ℝ) (((l + k : ℕ) : ℝ) + 1) ⊆ Set.Ici (l : ℝ) := fun t ht ↦
    (Nat.cast_le.mpr (Nat.le_add_right l k)).trans ht.1
  simpa [Nat.cast_add, add_assoc] using
    integral_condAtAge_Ico_eq_balducci h hx (hp (l + k) (Nat.le_add_right l k)) le_rfl le_rfl
      (hg.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- Infinite-horizon tail expectation bridge under UDD interpolation on `[l, ∞)`. -/
theorem integral_condAtAge_indicator_Ici_eq_tsum_udd [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsUDDInterpolated P X) {x : ℕ} (l : ℕ) (hx : 0 < lifetimeSurvival P X x) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ici (l : ℝ))))
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    ∫ ω, (Set.Ici (l : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑' k : ℕ,
        deferredOneYrMort P X x (l + k) *
          ∫ t in Set.Ico ((l + k : ℕ) : ℝ) (((l + k : ℕ) : ℝ) + 1), g t := by
  rw [integral_condAtAge_indicator_Ici_eq_tsum_pieces x l hint]
  refine tsum_congr fun k ↦ ?_
  have hsub : Set.Ico ((l + k : ℕ) : ℝ) (((l + k : ℕ) : ℝ) + 1) ⊆ Set.Ici (l : ℝ) := fun t ht ↦
    (Nat.cast_le.mpr (Nat.le_add_right l k)).trans ht.1
  exact integral_condAtAge_Ico_eq_udd h (l + k) hx le_rfl le_rfl
    (hg.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- Global expectation bridge as a countable unit-interval series under Balducci interpolation. -/
theorem integral_condAtAge_eq_tsum_balducci [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsBalducciInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k)) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑' k : ℕ,
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          g t * (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) := by
  have hgIci : AEStronglyMeasurable g (volume.restrict (Set.Ici ((0 : ℕ) : ℝ))) := by
    rw [Nat.cast_zero, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hg
  rw [← integral_condAtAge_indicator_Ici_zero_eq x]
  simpa using integral_condAtAge_indicator_Ici_eq_tsum_balducci h 0 hx (fun k _ ↦ hp k) hgIci
    (integrable_indicator_Ici_of_integrable 0 hint)

private lemma integrableOn_mul_of_density [IsFiniteMeasure P] [HasPDF X P volume]
    {x k : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {ρ : ℝ → ℝ} (hρcont : ContinuousOn ρ (Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    (hρnn : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤ ρ t)
    (hρint : ∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ t in a..b, ρ t = condSurvival P X x a - condSurvival P X x b)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo (k : ℝ) ((k : ℝ) + 1))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    IntegrableOn (fun t ↦ g t * ρ t) (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) volume := by
  let μ := (condAtAge P X x).map (futureLifetime X x)
  have hIco : AEStronglyMeasurable g (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have hac : μ.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≪
      volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
    (absolutelyContinuous_map_futureLifetime_condAtAge_volume P X x).restrict _
  have hint_res : Integrable g (μ.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
    rw [Measure.restrict_map_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
      measurableSet_Ico]
    exact (integrable_map_measure (hIco.mono_ac (by
      rw [← Measure.restrict_map_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
        measurableSet_Ico]
      exact hac)) ((aemeasurable_futureLifetime_condAtAge P X x).mono_measure
        Measure.restrict_le_self)).mpr (hint.mono_measure Measure.restrict_le_self)
  rw [map_futureLifetime_condAtAge_restrict_Ico_eq hx hρcont hρnn hρint] at hint_res
  have hρmeas : AEMeasurable ρ (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) :=
    (hρcont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).aemeasurable
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρmeas
    (ae_restrict_of_forall_mem measurableSet_Ico hρnn)] at hint_res
  have hint_mul : Integrable (fun t ↦ g t * ρ t)
      (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by simpa [mul_comm] using hint_res
  rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico]

private lemma integral_condAtAge_eq_integral_Ioi_of_piecewise [IsFiniteMeasure P]
    [HasPDF X P volume] {x : ℕ} (hx : 0 < lifetimeSurvival P X x) (ρ : ℕ → ℝ → ℝ)
    (hρcont : ∀ k : ℕ, ContinuousOn (ρ k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    (hρnn : ∀ k : ℕ, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), 0 ≤ ρ k t)
    (hρint : ∀ k : ℕ, ∀ ⦃a b : ℝ⦄, (k : ℝ) ≤ a → a ≤ b → b ≤ (k : ℝ) + 1 →
      ∫ t in a..b, ρ k t = condSurvival P X x a - condSurvival P X x b)
    (hρcd : ∀ k : ℕ, ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), condDensity P X x t = ρ k t)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ioi (0 : ℝ), g t * condDensity P X x t := by
  let T := futureLifetime X x
  let f : ℝ → ℝ := fun t ↦ g t * condDensity P X x t
  have hsub_Ioo : ∀ k : ℕ, Set.Ioo (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) := fun k _ ht ↦
    (Nat.cast_nonneg k).trans_lt ht.1
  have hf_piece : ∀ k : ℕ, IntegrableOn f (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) volume := fun k ↦
    (integrableOn_mul_of_density hx (hρcont k) (hρnn k) (hρint k)
      (hg.mono_measure (Measure.restrict_mono (hsub_Ioo k) le_rfl)) hint).congr_fun
      (fun t ht ↦ by simp [f, hρcd k t ht]) measurableSet_Ioo
  have hf_sum : Summable fun k : ℕ ↦ ∫ t in Set.Ioo (k : ℝ) ((k : ℝ) + 1), ‖f t‖ := by
    have hsum_ω := (hasSum_integral_iUnion_ae
      (fun k ↦ (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico)
      (fun a b hab ↦ ((pairwise_disjoint_Ico_nat hab).preimage T).aedisjoint)
      hint.norm.integrableOn).summable
    refine hsum_ω.congr fun k ↦ ?_
    have hg_k : AEStronglyMeasurable (fun t ↦ ‖g t‖)
        (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
      exact hg.norm.mono_measure (Measure.restrict_mono (hsub_Ioo k) le_rfl)
    have hbridge := integral_condAtAge_Ico_eq_of_density hx (hρcont k) (hρnn k) (hρint k)
      le_rfl le_rfl hg_k
    rw [show T ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) =
        {ω | (k : ℝ) ≤ T ω ∧ T ω < (k : ℝ) + 1} by ext ω; simp [Set.mem_Ico],
      hbridge, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      simp only [f, hρcd k t ht, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hρnn k t ⟨ht.1.le, ht.2⟩)]
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set set_Ioi_zero_ae_eq_iUnion_Ioo]
    exact integrableOn_iUnion_of_summable_integral_norm hf_piece hf_sum
  rw [← integral_condAtAge_indicator_Ici_zero_eq x]
  simpa only [Nat.cast_zero] using (by
    rw [integral_condAtAge_indicator_Ici_eq_tsum_pieces x 0
        (integrable_indicator_Ici_of_integrable 0 hint),
      setIntegral_congr_set set_Ioi_zero_ae_eq_iUnion_Ioo,
      integral_iUnion (fun _ ↦ measurableSet_Ioo)
        (fun a b hab ↦ (pairwise_disjoint_Ico_nat hab).mono
          Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self)
        (by rwa [IntegrableOn, ← Measure.restrict_congr_set set_Ioi_zero_ae_eq_iUnion_Ioo])]
    refine tsum_congr fun k ↦ ?_
    have hg_k : AEStronglyMeasurable g (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
      exact hg.mono_measure (Measure.restrict_mono (hsub_Ioo k) le_rfl)
    have hbridge := integral_condAtAge_Ico_eq_of_density hx (hρcont k) (hρnn k) (hρint k)
      le_rfl le_rfl hg_k
    simp only [Nat.zero_add]; rw [hbridge, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp only [hρcd k t ht] :
    ∫ ω, (Set.Ici ((0 : ℕ) : ℝ)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ioi (0 : ℝ), g t * condDensity P X x t)

/-- Global expectation bridge as an improper Lebesgue integral over `(0, ∞)` against
`condDensity P X x` under Balducci interpolation. -/
theorem integral_condAtAge_eq_integral_Ioi_balducci [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsBalducciInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k)) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ioi (0 : ℝ), g t * condDensity P X x t := by
  let ρ : ℕ → ℝ → ℝ := fun k t ↦
    condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
      (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2
  refine integral_condAtAge_eq_integral_Ioi_of_piecewise hx ρ
    (fun k ↦ (balducci_density_props h (hp k)).1) (fun k ↦ (balducci_density_props h (hp k)).2.1)
    (fun k ↦ (balducci_density_props h (hp k)).2.2) ?_ hg hint
  intro k t ht
  have hcd := condDensity_add_of_isBalducciInterpolated h (hp k) (t := t - (k : ℝ))
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_sub_cancel] at hcd
  simpa [ρ, show 1 - (t - (k : ℝ)) = (k : ℝ) + 1 - t by ring] using hcd

/-- Global expectation bridge as a countable unit-interval series under UDD interpolation. -/
theorem integral_condAtAge_eq_tsum_udd [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsUDDInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑' k : ℕ, deferredOneYrMort P X x k * ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), g t := by
  have hgIci : AEStronglyMeasurable g (volume.restrict (Set.Ici ((0 : ℕ) : ℝ))) := by
    rw [Nat.cast_zero, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hg
  rw [← integral_condAtAge_indicator_Ici_zero_eq x]
  simpa using integral_condAtAge_indicator_Ici_eq_tsum_udd h 0 hx hgIci
    (integrable_indicator_Ici_of_integrable 0 hint)

/-- Global expectation bridge as an improper Lebesgue integral over `(0, ∞)` against
`condDensity P X x` under UDD interpolation. -/
theorem integral_condAtAge_eq_integral_Ioi_udd [IsFiniteMeasure P] [HasPDF X P volume]
    (h : IsUDDInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : Integrable (fun ω ↦ g (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∫ t in Set.Ioi (0 : ℝ), g t * condDensity P X x t := by
  refine integral_condAtAge_eq_integral_Ioi_of_piecewise hx (fun k _ ↦ deferredOneYrMort P X x k)
    (fun k ↦ (udd_density_props h x k).1) (fun k ↦ (udd_density_props h x k).2.1)
    (fun k ↦ (udd_density_props h x k).2.2) ?_ hg hint
  intro k t ht
  have hcd := condDensity_add_of_isUDDInterpolated h x k (t := t - (k : ℝ))
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rwa [add_sub_cancel] at hcd

end ExpectationBridges

/-! ### Wittstein's fractional-age identity under Balducci and UDD interpolation -/

section WittsteinIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Under Balducci interpolation with `0 < oneYrSurv P X x`, the residual one-year mortality
probability satisfies `${}_{1-t}q_{x+t} = (1 - t) q_x` for `t ∈ (0, 1)`. -/
theorem condMort_one_sub_add_of_isBalducciInterpolated
    (h : IsBalducciInterpolated P X) {x : ℕ} (hp : 0 < oneYrSurv P X x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condMort P X ((x : ℝ) + t) (1 - t) = (1 - t) * oneYrMort P X x := by
  have hs1 := lifetimeSurvival_add_one_pos_of_oneYrSurv_pos hp
  have hden := pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp (Set.Ioo_subset_Icc_self ht)
  rw [condMort_def, condSurvival_def, show (x : ℝ) + t + (1 - t) = (x : ℝ) + 1 by ring,
    lifetimeSurvival_nat_add_of_isBalducciInterpolated h hp (Set.Ioo_subset_Icc_self ht)]
  field_simp [hs1.ne', hden.ne']; ring

/-- On a finite measure space, Balducci interpolation is equivalent to the fractional-age identity
`${}_{1-t}q_{m+t} = (1 - t) q_m` for all `m ∈ ℕ` with `p_m > 0` and `t ∈ (0, 1)`. -/
theorem isBalducciInterpolated_iff_condMort_one_sub [IsFiniteMeasure P] :
    IsBalducciInterpolated P X ↔
      ∀ m : ℕ, 0 < oneYrSurv P X m → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        condMort P X ((m : ℝ) + t) (1 - t) = (1 - t) * oneYrMort P X m := by
  refine ⟨fun h m hp t ht ↦ condMort_one_sub_add_of_isBalducciInterpolated h hp ht, fun h ↦ ?_⟩
  rw [isBalducciInterpolated_iff]
  intro m hs1 t ht
  have hs0 : 0 < lifetimeSurvival P X m :=
    hs1.trans_le (antitone_lifetimeSurvival P X (by linarith))
  have hp : 0 < oneYrSurv P X m := by rw [oneYrSurv_eq_div]; exact div_pos hs1 hs0
  rcases ht.1.eq_or_lt with rfl | ht0; · simp
  rcases ht.2.eq_or_lt with rfl | ht1; · simp
  have hcm := h m hp t ⟨ht0, ht1⟩
  rw [condMort_def, condSurvival_def, show (m : ℝ) + t + (1 - t) = (m : ℝ) + 1 by ring] at hcm
  have hinv : (lifetimeSurvival P X ((m : ℝ) + t))⁻¹ =
      (1 - (1 - t) * oneYrMort P X m) / lifetimeSurvival P X ((m : ℝ) + 1) := by
    rw [← show lifetimeSurvival P X ((m : ℝ) + 1) / lifetimeSurvival P X ((m : ℝ) + t) =
        1 - (1 - t) * oneYrMort P X m by linarith, div_div_cancel_left₀ hs1.ne']
  rw [hinv, oneYrMort_def, oneYrSurv_eq_div]
  set s0 := lifetimeSurvival P X (m : ℝ); set s1 := lifetimeSurvival P X ((m : ℝ) + 1)
  field_simp [hs0.ne', hs1.ne']; ring

/-- Under UDD interpolation with `0 < lifetimeSurvival P X x`, the residual one-year mortality
probability satisfies `${}_{1-t}q_{x+t} = q_x (1 - t) / (1 - t q_x)` for `t ∈ (0, 1)`. -/
theorem condMort_one_sub_add_of_isUDDInterpolated
    (h : IsUDDInterpolated P X) {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    condMort P X ((x : ℝ) + t) (1 - t) =
      oneYrMort P X x * (1 - t) / (1 - t * oneYrMort P X x) := by
  have hden := pos_one_sub_mul_oneYrMort_of_UDD hx ht
  have hls := isUDDInterpolated_iff.mp h x t (Set.Ioo_subset_Icc_self ht)
  rw [condMort_def, condSurvival_def, show (x : ℝ) + t + (1 - t) = (x : ℝ) + 1 by ring, hls]
  set s0 := lifetimeSurvival P X (x : ℝ); set s1 := lifetimeSurvival P X ((x : ℝ) + 1)
  have hls_pos : 0 < (1 - t) * s0 + t * s1 := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr ht.2) hx) (mul_nonneg ht.1.le (lifetimeSurvival_nonneg P X _))
  rw [oneYrMort_def, oneYrSurv_eq_div, show lifetimeSurvival P X ((x : ℝ) + 1) = s1 by rfl,
    show lifetimeSurvival P X (x : ℝ) = s0 by rfl]
  have hden' : 1 - t * (1 - s1 / s0) ≠ 0 := by
    simpa [oneYrMort_def, oneYrSurv_eq_div] using hden.ne'
  rw [one_sub_div hls_pos.ne', div_eq_div_iff hls_pos.ne' hden']
  field_simp [hx.ne']; ring

/-- On a finite measure space where `0 < s(m) → 0 < s(m + 1)` for every `m ∈ ℕ`, UDD
interpolation is equivalent to Wittstein's identity
`${}_{1-t}q_{m+t} = q_m (1 - t) / (1 - t q_m)` for all `m ∈ ℕ` with `s(m) > 0` and
`t ∈ (0, 1)`. -/
theorem isUDDInterpolated_iff_condMort_one_sub [IsFiniteMeasure P]
    (hpos : ∀ m : ℕ, 0 < lifetimeSurvival P X m → 0 < lifetimeSurvival P X (m + 1)) :
    IsUDDInterpolated P X ↔
      ∀ m : ℕ, 0 < lifetimeSurvival P X m → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        condMort P X ((m : ℝ) + t) (1 - t) =
          oneYrMort P X m * (1 - t) / (1 - t * oneYrMort P X m) := by
  refine ⟨fun h m hm t ht ↦ condMort_one_sub_add_of_isUDDInterpolated h hm ht, fun h ↦ ?_⟩
  rw [isUDDInterpolated_iff]
  intro m t ht
  rcases (lifetimeSurvival_nonneg P X m).eq_or_lt with hm0 | hm
  · have hm_le : lifetimeSurvival P X ((m : ℝ) + t) = 0 := le_antisymm
      ((antitone_lifetimeSurvival P X (le_add_of_nonneg_right ht.1)).trans hm0.symm.le)
      (lifetimeSurvival_nonneg P X _)
    have hm1 : lifetimeSurvival P X ((m : ℝ) + 1) = 0 := le_antisymm
      ((antitone_lifetimeSurvival P X (by linarith)).trans hm0.symm.le)
      (lifetimeSurvival_nonneg P X _)
    rw [hm_le, ← hm0, hm1]; ring
  · rcases ht.1.eq_or_lt with rfl | ht0; · simp
    rcases ht.2.eq_or_lt with rfl | ht1; · simp
    have hm1 : 0 < lifetimeSurvival P X ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hpos m hm
    have hst_pos : 0 < lifetimeSurvival P X ((m : ℝ) + t) :=
      hm1.trans_le (antitone_lifetimeSurvival P X (by linarith))
    have hden := pos_one_sub_mul_oneYrMort_of_UDD hm ⟨ht0, ht1⟩
    have hcm := h m hm t ⟨ht0, ht1⟩
    rw [condMort_def, condSurvival_def,
      show (m : ℝ) + t + (1 - t) = (m : ℝ) + 1 by ring] at hcm
    set s0 := lifetimeSurvival P X (m : ℝ); set s1 := lifetimeSurvival P X ((m : ℝ) + 1)
    set st := lifetimeSurvival P X ((m : ℝ) + t)
    have hlin_pos : 0 < (1 - t) * s0 + t * s1 :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hm) (mul_nonneg ht0.le hm1.le)
    have hden' : 1 - t * (1 - s1 / s0) ≠ 0 := by
      simpa [oneYrMort_def, oneYrSurv_eq_div, s0, s1] using hden.ne'
    have hsurv : s1 / st = s1 / ((1 - t) * s0 + t * s1) := by
      rw [show s1 / st = 1 - oneYrMort P X m * (1 - t) / (1 - t * oneYrMort P X m) by linarith,
        oneYrMort_def, oneYrSurv_eq_div, show lifetimeSurvival P X ((m : ℝ) + 1) = s1 by rfl,
        show lifetimeSurvival P X (m : ℝ) = s0 by rfl, one_sub_div hden',
        div_eq_div_iff hden' hlin_pos.ne']
      field_simp [hm.ne']; ring
    exact ((mul_left_cancel₀ hm1.ne')
      (by linarith [(div_eq_div_iff hst_pos.ne' hlin_pos.ne').mp hsurv])).symm

end WittsteinIdentity

end Papers.arxiv_2501_03794
