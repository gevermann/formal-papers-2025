module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2510_18367.CircleWasserstein
public import Papers.arxiv_2510_18367.CircleWassersteinL1
public import Papers.arxiv_2510_18367.QuantileDiscretization

/-!
# Grid Discretization and Median Formula for Circular `L^1` Wasserstein Projection

Formalization of Algorithm 2 (`p = 1`) from Section 2.2 of Otani and Matsuda,
*Wasserstein projection estimators for circular distributions* (`arXiv:2510.18367v2`).

## Main definitions and statements

* `Papers.arxiv_2510_18367.wassersteinEDist_addCircle_one_eq_of_isMinOn`: evaluation of circular
  `L^1` Wasserstein distance at any minimizer `m` of the shifted CDF `L^1` objective.
* `Papers.arxiv_2510_18367.gridWeight`, `gridDiscretization`: Algorithm 2 (`p = 1`) `D`-point
  uniform grid discretization with CDF-increment weights `P(2π (k + 1) / D) - P(2π k / D)`.
* `Papers.arxiv_2510_18367.integral_abs_periodicCdf_gridDiscretization_sub_eq_sum`,
  `Papers.arxiv_2510_18367.wassersteinEDist_one_gridDiscretization_eq_of_isMinOn`,
  `Papers.arxiv_2510_18367.sampleMedian`,
  `Papers.arxiv_2510_18367.isMinOn_sum_abs_sub_sampleMedian`, and
  `Papers.arxiv_2510_18367.wassersteinEDist_one_gridDiscretization_eq_median`: constructive
  sample-median `W_1` formula (`West_circle_arxiv_v2.tex`, lines 180–184).
* `Papers.arxiv_2510_18367.wassersteinEDist_one_gridDiscretization_le`,
  `Papers.arxiv_2510_18367.abs_wassersteinEDist_one_gridDiscretization_sub_le`, and
  `Papers.arxiv_2510_18367.tendsto_abs_wassersteinEDist_one_gridDiscretization_sub`: `2 * π / D`
  and `4 * π / D` discretization bounds and vanishing error as `D = n → ∞` (`lines 185–189`).
* `Papers.arxiv_2510_18367.sum_periodicQuantile_increment_ne_one_of_continuous`: counterexample
  verifying that quantile increments `P⁻¹(k/D) - P⁻¹((k-1)/D)` sum to `2π ≠ 1` on any continuous
  circular measure with `P⁻¹(0) = 0` and `P⁻¹(1) = 2π`, confirming the CDF-increment formula
  `gridWeight`.

## Source correspondence

* Section 2.2 (`West_circle_arxiv_v2.tex`, lines 178–189): Algorithm 2 `D`-point grid
  discretization, median `W_1` formula, and `O(1/D)` discretization error bounds.

## Formalization notes

* In `West_circle_arxiv_v2.tex` line 178, the grid weights are printed as
  `P^{-1}(k/D) - P^{-1}((k-1)/D)` instead of the CDF increments `P(2π k/D) - P(2π (k-1)/D)`.
* In `West_circle_arxiv_v2.tex` line 184, the argument of `\tilde{Q} - \tilde{P}` in the median
  description is printed as `k/D` instead of `2π k/D` (as in line 182).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosGridAlgo : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private theorem finset_sum_measure_apply_grid {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem periodicCdf_two_pi_grid (ρ : Measure (AddCircle (2 * π))) :
    periodicCdf ρ (2 * π) = periodicCdf ρ 0 + 1 := by
  simpa only [zero_add] using periodicCdf_add_two_pi ρ 0

private theorem periodicCdf_abs_le_two_of_mem_Icc
    (ρ : Measure (AddCircle (2 * π)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * π) : |periodicCdf ρ x| ≤ 2 := by
  rcases lt_or_eq_of_le hx2 with hlt | rfl
  · rw [periodicCdf_eq_cdf_of_mem_Ico ρ hx0 hlt, abs_of_nonneg (cdf_nonneg _ _)]
    linarith [cdf_le_one (liftCircleMeasure ρ) x]
  · have h0 := periodicCdf_two_pi_grid ρ
    rw [periodicCdf_eq_cdf_of_mem_Ico ρ le_rfl Real.two_pi_pos] at h0
    rw [h0, abs_of_nonneg (by linarith [cdf_nonneg (liftCircleMeasure ρ) 0])]
    linarith [cdf_le_one (liftCircleMeasure ρ) 0]

/-! ### Circular `L^1` Wasserstein evaluation at a shift minimizer -/

/-- Upper bound for circular `W_1` by the `L^1(0, 2π)` distance of shifted periodic CDFs. -/
theorem wassersteinEDist_addCircle_one_le_integral_cdf_sub
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : ℝ) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      ∫ s in (0 : ℝ)..(2 * π), |periodicCdf μ s - periodicCdf ν s - α| := by
  rw [wassersteinEDist_addCircle_one_eq_iInf_cdf μ ν]
  refine ciInf_le ⟨0, ?_⟩ α
  rintro _ ⟨β, rfl⟩
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _

/-- **Circular `L^1` Wasserstein shift identity.** At any minimizer `m` of
`α ↦ ∫ s in 0..(2 * π), |periodicCdf μ s - periodicCdf ν s - α|`,
`W_1(μ, ν) = ∫ s in 0..(2 * π), |periodicCdf μ s - periodicCdf ν s - m|`. -/
theorem wassersteinEDist_addCircle_one_eq_of_isMinOn
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : ℝ}
    (hm : IsMinOn (fun α : ℝ ↦
      ∫ s in (0 : ℝ)..(2 * π), |periodicCdf μ s - periodicCdf ν s - α|) Set.univ m) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ s in (0 : ℝ)..(2 * π), |periodicCdf μ s - periodicCdf ν s - m| := by
  rw [wassersteinEDist_addCircle_one_eq_iInf_cdf μ ν]
  refine le_antisymm (ciInf_le ⟨0, ?_⟩ m) (le_ciInf fun α ↦ hm (Set.mem_univ α))
  rintro _ ⟨β, rfl⟩
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _

/-! ### Algorithm 2 (`p = 1`): `D`-point uniform grid discretization -/

/-- Grid bin weight `P(2π (k + 1) / D) - P(2π k / D)` for the `D`-point uniform grid
discretization on `AddCircle (2 * π)`. -/
def gridWeight (ν : Measure (AddCircle (2 * π))) (D : ℕ) (k : ℕ) : ℝ :=
  periodicCdf ν (2 * π * ((k + 1 : ℝ) / D)) - periodicCdf ν (2 * π * ((k : ℝ) / D))

/-- Defining formula for `gridWeight`. -/
theorem gridWeight_def (ν : Measure (AddCircle (2 * π))) (D : ℕ) (k : ℕ) :
    gridWeight ν D k =
      periodicCdf ν (2 * π * ((k + 1 : ℝ) / D)) - periodicCdf ν (2 * π * ((k : ℝ) / D)) := by
  rw [gridWeight]

/-- Each grid bin weight of a circular measure is non-negative. -/
theorem gridWeight_nonneg (ν : Measure (AddCircle (2 * π)))
    (D : ℕ) (k : ℕ) : 0 ≤ gridWeight ν D k := by
  rw [gridWeight_def, sub_nonneg]; apply monotone_periodicCdf ν
  by_cases hD : D = 0
  · subst hD; simp
  · have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD); gcongr; linarith

/-- The `D` grid bin weights of a circular measure sum to `1` for `0 < D`. -/
theorem sum_gridWeight (ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) : ∑ k ∈ Finset.range D, gridWeight ν D k = 1 := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  simp_rw [show ∀ k : ℕ, gridWeight ν D k =
    periodicCdf ν (2 * π * (((k + 1 : ℕ) : ℝ) / D)) - periodicCdf ν (2 * π * ((k : ℝ) / D)) from
    fun k ↦ by rw [gridWeight_def, Nat.cast_add, Nat.cast_one]]
  rw [Finset.sum_range_sub (fun k : ℕ ↦ periodicCdf ν (2 * π * ((k : ℝ) / D))) D,
    Nat.cast_zero, zero_div, mul_zero, div_self hD_pos.ne', mul_one, periodicCdf_two_pi_grid,
    add_sub_cancel_left]

/-- `D`-point uniform grid discretization of a circular distribution `ν`, placing weight
`gridWeight ν D k` at `(2 * π * ((k + 1) / D) : AddCircle (2 * π))` for `k = 0, ..., D - 1`. -/
def gridDiscretization (ν : Measure (AddCircle (2 * π))) (D : ℕ) :
    Measure (AddCircle (2 * π)) :=
  ∑ k ∈ Finset.range D, ENNReal.ofReal (gridWeight ν D k) •
    Measure.dirac ((2 * π * ((k + 1 : ℝ) / D) : ℝ) : AddCircle (2 * π))

/-- Defining formula for `gridDiscretization`. -/
theorem gridDiscretization_def (ν : Measure (AddCircle (2 * π))) (D : ℕ) :
    gridDiscretization ν D = ∑ k ∈ Finset.range D, ENNReal.ofReal (gridWeight ν D k) •
      Measure.dirac ((2 * π * ((k + 1 : ℝ) / D) : ℝ) : AddCircle (2 * π)) := by
  rw [gridDiscretization]

/-- For `0 < D`, `gridDiscretization ν D` is a probability measure. -/
theorem isProbabilityMeasure_gridDiscretization (ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) :
    IsProbabilityMeasure (gridDiscretization ν D) := by
  refine ⟨?_⟩; rw [gridDiscretization_def, finset_sum_measure_apply_grid]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ gridWeight_nonneg ν D k),
    sum_gridWeight ν hD, ENNReal.ofReal_one]

instance instIsProbabilityMeasureGridDiscretization (ν : Measure (AddCircle (2 * π)))
    (D : ℕ) [NeZero D] :
    IsProbabilityMeasure (gridDiscretization ν D) :=
  isProbabilityMeasure_gridDiscretization ν (NeZero.pos D)

/-- Chart coordinate of the `k`-th grid point `2 * π * ((k + 1) / D)` in `[0, 2 * π)`. -/
private theorem equivIco_gridPoint {D : ℕ} (hD : 0 < D) {k : ℕ} (hk : k < D) :
    (AddCircle.equivIco (2 * π) 0
      ((2 * π * ((k + 1 : ℝ) / D) : ℝ) : AddCircle (2 * π)) : ℝ) =
      if k = D - 1 then 0 else 2 * π * ((k + 1 : ℝ) / D) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  split_ifs with hlast
  · subst hlast
    rw [show 2 * π * (((D - 1 : ℕ) + 1 : ℝ) / D) = 2 * π by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hD), Nat.cast_one, sub_add_cancel,
            div_self hD_pos.ne', mul_one],
        show ((2 * π : ℝ) : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) from
          (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨1, by simp⟩]
    exact AddCircle.equivIco_coe_of_mem ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
  · have hdiv : ((k + 1 : ℝ)) / D < 1 :=
      (div_lt_one hD_pos).mpr (by exact_mod_cast lt_of_le_of_ne (Nat.succ_le_of_lt hk) (by omega))
    exact AddCircle.equivIco_coe_of_mem
      ⟨by positivity, by rw [zero_add]; nlinarith [Real.two_pi_pos]⟩

/-- On the `i`-th grid subinterval `[2π i / D, 2π (i + 1) / D)`,
`periodicCdf (gridDiscretization ν D)` is constant and equals
`periodicCdf ν (2π i / D) + (1 - periodicCdf ν (2π (D - 1) / D))`. -/
theorem periodicCdf_gridDiscretization_eq_of_mem_Ico
    (ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) {i : ℕ} (hi : i < D) {x : ℝ}
    (hx0 : 2 * π * ((i : ℝ) / D) ≤ x) (hx1 : x < 2 * π * (((i + 1 : ℝ)) / D)) :
    periodicCdf (gridDiscretization ν D) x =
      periodicCdf ν (2 * π * ((i : ℝ) / D)) +
        (1 - periodicCdf ν (2 * π * (((D - 1 : ℕ) : ℝ) / D))) := by
  classical
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hx_ge0 : 0 ≤ x := le_trans (by positivity) hx0
  have hx_lt2pi : x < 2 * π := by
    have hdiv : ((i + 1 : ℝ)) / D ≤ 1 :=
      (div_le_one hD_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hi)
    exact lt_of_lt_of_le hx1 (by nlinarith [Real.two_pi_pos])
  have := isProbabilityMeasure_gridDiscretization ν hD
  have hmeas_pre : MeasurableSet ((fun θ : AddCircle (2 * π) ↦
      (AddCircle.equivIco (2 * π) 0 θ : ℝ)) ⁻¹' Iic x) :=
    measurableSet_Iic.preimage measurable_equivIco_addCircle
  rw [periodicCdf_eq_cdf_of_mem_Ico _ hx_ge0 hx_lt2pi, cdf_eq_real, liftCircleMeasure_def,
    Measure.real, Measure.map_apply measurable_equivIco_addCircle measurableSet_Iic,
    gridDiscretization_def, finset_sum_measure_apply_grid]
  have hterm : ∀ k ∈ Finset.range D,
      (ENNReal.ofReal (gridWeight ν D k) •
        Measure.dirac ((2 * π * ((k + 1 : ℝ) / D) : ℝ) : AddCircle (2 * π)))
        ((fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) ⁻¹' Iic x) =
      ENNReal.ofReal (if k = D - 1 ∨ k < i then gridWeight ν D k else 0) := fun k hk ↦ by
    rw [Finset.mem_range] at hk; rw [smul_apply, Measure.dirac_apply' _ hmeas_pre,
      Set.indicator_apply, Pi.one_apply, Set.mem_preimage, Set.mem_Iic, equivIco_gridPoint hD hk]
    have hcond : (if k = D - 1 then 0 else 2 * π * ((k + 1 : ℝ) / D)) ≤ x ↔ k = D - 1 ∨ k < i := by
      split_ifs with hlast
      · simp [hlast, hx_ge0]
      · simp only [hlast, false_or]; refine ⟨fun hle ↦ ?_, fun hki ↦ ?_⟩
        · by_contra hge; push Not at hge
          have hle_i : ((i + 1 : ℝ)) / D ≤ ((k + 1 : ℝ)) / D := by
            have : (i : ℝ) ≤ k := by exact_mod_cast hge
            gcongr
          linarith [mul_le_mul_of_nonneg_left hle_i Real.two_pi_pos.le]
        · have hle_i : ((k + 1 : ℝ)) / D ≤ (i : ℝ) / D :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hki) hD_pos.le
          linarith [mul_le_mul_of_nonneg_left hle_i Real.two_pi_pos.le]
    by_cases hc : k = D - 1 ∨ k < i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hc) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h), smul_eq_mul, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc), smul_eq_mul, mul_zero, ENNReal.ofReal_zero]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
      split_ifs <;> [exact gridWeight_nonneg ν D k; exact le_rfl]),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact gridWeight_nonneg ν D k; exact le_rfl])]
  have hfilter : (∑ k ∈ Finset.range D, if k = D - 1 ∨ k < i then gridWeight ν D k else 0) =
      gridWeight ν D (D - 1) + ∑ k ∈ Finset.range i, gridWeight ν D k := by
    rw [← Finset.sum_filter]
    have hset : (Finset.range D).filter (fun k ↦ k = D - 1 ∨ k < i) =
        insert (D - 1) (Finset.range i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by rw [Finset.mem_range]; omega)]
  have htele : (∑ k ∈ Finset.range i, gridWeight ν D k) =
      periodicCdf ν (2 * π * ((i : ℝ) / D)) - periodicCdf ν 0 := by
    simp_rw [show ∀ k : ℕ, gridWeight ν D k =
      periodicCdf ν (2 * π * (((k + 1 : ℕ) : ℝ) / D)) - periodicCdf ν (2 * π * ((k : ℝ) / D)) from
      fun k ↦ by rw [gridWeight_def, Nat.cast_add, Nat.cast_one]]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ periodicCdf ν (2 * π * ((k : ℝ) / D))) i]; simp
  rw [hfilter, htele, gridWeight_def, show 2 * π * ((((D - 1 : ℕ) : ℝ) + 1) / D) = 2 * π by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hD), Nat.cast_one, sub_add_cancel,
        div_self hD_pos.ne', mul_one], periodicCdf_two_pi_grid]; ring

/-- Value of `periodicCdf (gridDiscretization ν D)` at the grid nodes
`2 * π * ((i + 1) / D)` for `i ∈ Finset.range D`. -/
theorem periodicCdf_gridDiscretization_gridPoint
    (ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) {i : ℕ} (hi : i < D) :
    periodicCdf (gridDiscretization ν D) (2 * π * (((i + 1 : ℝ)) / D)) =
      periodicCdf ν (2 * π * (((i + 1 : ℝ)) / D)) +
        (1 - periodicCdf ν (2 * π * (((D - 1 : ℕ) : ℝ) / D))) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  by_cases hlast : i = D - 1
  · subst hlast
    have h0 := periodicCdf_gridDiscretization_eq_of_mem_Ico ν hD hD (i := 0) (x := 0)
      (by simp) (by positivity)
    simp only [Nat.cast_zero, zero_div, mul_zero] at h0
    rw [show 2 * π * ((((D - 1 : ℕ) : ℝ) + 1) / D) = 2 * π by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hD), Nat.cast_one, sub_add_cancel,
            div_self hD_pos.ne', mul_one], periodicCdf_two_pi_grid, h0,
      periodicCdf_two_pi_grid]; ring
  · have hi1 : i + 1 < D := lt_of_le_of_ne (Nat.succ_le_of_lt hi) (by omega)
    rw [show 2 * π * (((i + 1 : ℝ)) / D) = 2 * π * (((i + 1 : ℕ) : ℝ) / D) by
      rw [Nat.cast_add, Nat.cast_one]]
    exact periodicCdf_gridDiscretization_eq_of_mem_Ico ν hD hi1 le_rfl
      (mul_lt_mul_of_pos_left (by gcongr; linarith) Real.two_pi_pos)

/-- Interval integrability of `|periodicCdf μ x - periodicCdf ν x - c|` on each grid bin. -/
private theorem intervalIntegrable_abs_periodicCdf_sub
    (μ ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) (c : ℝ) {i : ℕ} (hi : i < D) :
    IntervalIntegrable (fun x ↦ |periodicCdf μ x - periodicCdf ν x - c|) volume
      (2 * π * ((i : ℝ) / D)) (2 * π * (((i + 1 : ℝ)) / D)) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hle : 2 * π * ((i : ℝ) / D) ≤ 2 * π * (((i + 1 : ℝ)) / D) := by gcongr; linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine Integrable.mono' (integrableOn_const (C := 4 + |c|) (hs := measure_Ioc_lt_top.ne))
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1.le
  have hx2 : x ≤ 2 * π := by
    have : ((i + 1 : ℝ)) / D ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hi)
    exact hx.2.trans (by nlinarith [Real.two_pi_pos])
  have h1 := abs_sub (periodicCdf μ x - periodicCdf ν x) c
  have h2 := abs_sub (periodicCdf μ x) (periodicCdf ν x)
  linarith [periodicCdf_abs_le_two_of_mem_Icc μ hx0 hx2,
    periodicCdf_abs_le_two_of_mem_Icc ν hx0 hx2]

/-- Partitioning `∫ x in 0..(2 * π), f x` over the `D` uniform grid subintervals. -/
private theorem sum_adjacent_grid_intervals {D : ℕ} (hD : 0 < D) (f : ℝ → ℝ)
    (hf : ∀ i < D, IntervalIntegrable f volume
      (2 * π * ((i : ℝ) / D)) (2 * π * (((i + 1 : ℝ)) / D))) :
    (∑ i ∈ Finset.range D,
      ∫ x in (2 * π * ((i : ℝ) / D))..(2 * π * (((i + 1 : ℝ)) / D)), f x) =
    ∫ x in (0 : ℝ)..(2 * π), f x := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h1 := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ 2 * π * ((i : ℝ) / D)) (fun k hk ↦ by
      rw [show 2 * π * (((k + 1 : ℕ) : ℝ) / D) = 2 * π * (((k + 1 : ℝ)) / D) by
        rw [Nat.cast_add, Nat.cast_one]]; exact hf k hk)
  simp only [Nat.cast_zero, zero_div, mul_zero, div_self hD_pos.ne', mul_one] at h1
  convert h1 using 2 with i _; rw [Nat.cast_add, Nat.cast_one]

/-- Exact piecewise-constant evaluation of `∫ x in 0..(2 * π), |Qtilde x - Ptilde x - α|`
for two `D`-grid circular distributions `qtilde` and `ptilde`. -/
theorem integral_abs_periodicCdf_gridDiscretization_sub_eq_sum
    (qhat pθ : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) (α : ℝ) :
    (∫ x in (0 : ℝ)..(2 * π),
      |periodicCdf (gridDiscretization qhat D) x -
        periodicCdf (gridDiscretization pθ D) x - α|) =
      (2 * π / D) * ∑ i ∈ Finset.range D,
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - α| := by
  set qtilde := gridDiscretization qhat D; set ptilde := gridDiscretization pθ D
  have := isProbabilityMeasure_gridDiscretization qhat hD
  have := isProbabilityMeasure_gridDiscretization pθ hD
  let f : ℝ → ℝ := fun x ↦ |periodicCdf qtilde x - periodicCdf ptilde x - α|
  rw [← sum_adjacent_grid_intervals hD f
    (fun _ hi ↦ intervalIntegrable_abs_periodicCdf_sub qtilde ptilde hD α hi)]
  have hconst_i : ∀ i ∈ Finset.range D,
      (∫ x in (2 * π * ((i : ℝ) / D))..(2 * π * (((i + 1 : ℝ)) / D)), f x) =
      (2 * π / D) * |periodicCdf qtilde (2 * π * ((i : ℝ) / D)) -
        periodicCdf ptilde (2 * π * ((i : ℝ) / D)) - α| := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hle : 2 * π * ((i : ℝ) / D) ≤ 2 * π * (((i + 1 : ℝ)) / D) := by gcongr; linarith
    have hfun : EqOn f (fun _ ↦ |periodicCdf qtilde (2 * π * ((i : ℝ) / D)) -
        periodicCdf ptilde (2 * π * ((i : ℝ) / D)) - α|)
        (Ioo (2 * π * ((i : ℝ) / D)) (2 * π * (((i + 1 : ℝ)) / D))) := fun x hx ↦ by
      dsimp only [f]
      rw [periodicCdf_gridDiscretization_eq_of_mem_Ico qhat hD hi hx.1.le hx.2,
        periodicCdf_gridDiscretization_eq_of_mem_Ico pθ hD hi hx.1.le hx.2,
        periodicCdf_gridDiscretization_eq_of_mem_Ico qhat hD hi le_rfl (by gcongr; linarith),
        periodicCdf_gridDiscretization_eq_of_mem_Ico pθ hD hi le_rfl (by gcongr; linarith)]
    rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_congr_fun measurableSet_Ioo hfun,
      setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hconst_i, ← Finset.mul_sum]; congr 1
  rcases Nat.exists_eq_succ_of_ne_zero hD.ne' with ⟨m, rfl⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.cast_zero, zero_div, mul_zero]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_add, Nat.cast_one]
  · rw [show 2 * π * (((m : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) = 2 * π by
          rw [Nat.cast_add, Nat.cast_one, div_self (by positivity), mul_one],
        periodicCdf_two_pi_grid, periodicCdf_two_pi_grid]; ring_nf

/-- **Algorithm 2 discrete `W_1` median formula (`West_circle_arxiv_v2.tex`, lines 180–184).**
For two `D`-grid circular distributions `qtilde = gridDiscretization qhat D` and
`ptilde = gridDiscretization pθ D` (`0 < D`), if `m : ℝ` minimizes the sum of absolute grid CDF
differences (i.e. `m` is a sample median of the `D` grid differences), then `W_1(qtilde, ptilde)`
equals `(2 * π / D) * ∑ i ∈ Finset.range D, |Qtilde(2π(i+1)/D) - Ptilde(2π(i+1)/D) - m|`. -/
theorem wassersteinEDist_one_gridDiscretization_eq_of_isMinOn
    (qhat pθ : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) {m : ℝ}
    (hm : IsMinOn (fun α : ℝ ↦ ∑ i ∈ Finset.range D,
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - α|)
      Set.univ m) :
    (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) (gridDiscretization pθ D)).toReal =
      (2 * π / D) * ∑ i ∈ Finset.range D,
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - m| := by
  have := isProbabilityMeasure_gridDiscretization qhat hD
  have := isProbabilityMeasure_gridDiscretization pθ hD
  have hm_int : IsMinOn (fun α : ℝ ↦ ∫ x in (0 : ℝ)..(2 * π),
      |periodicCdf (gridDiscretization qhat D) x -
        periodicCdf (gridDiscretization pθ D) x - α|) Set.univ m := by
    intro α _
    change (∫ x in (0 : ℝ)..(2 * π),
        |periodicCdf (gridDiscretization qhat D) x -
          periodicCdf (gridDiscretization pθ D) x - m|) ≤
      ∫ x in (0 : ℝ)..(2 * π),
        |periodicCdf (gridDiscretization qhat D) x -
          periodicCdf (gridDiscretization pθ D) x - α|
    rw [integral_abs_periodicCdf_gridDiscretization_sub_eq_sum qhat pθ hD m,
      integral_abs_periodicCdf_gridDiscretization_sub_eq_sum qhat pθ hD α]
    exact mul_le_mul_of_nonneg_left (hm (Set.mem_univ α)) (by positivity)
  rw [wassersteinEDist_addCircle_one_eq_of_isMinOn
    (gridDiscretization qhat D) (gridDiscretization pθ D) hm_int,
    integral_abs_periodicCdf_gridDiscretization_sub_eq_sum qhat pθ hD m]

/-- Constructive sample median of a nonempty finite real vector `d : Fin D → ℝ` (`0 < D`). -/
def sampleMedian {D : ℕ} (hD : 0 < D) (d : Fin D → ℝ) : ℝ :=
  d (Tuple.sort d ⟨D / 2, by omega⟩)

/-- Defining formula for `sampleMedian`. -/
theorem sampleMedian_def {D : ℕ} (hD : 0 < D) (d : Fin D → ℝ) :
    sampleMedian hD d = d (Tuple.sort d ⟨D / 2, by omega⟩) := by
  rw [sampleMedian]

/-- Any sample median of `d : Fin D → ℝ` (`0 < D`) minimizes `α ↦ ∑ i : Fin D, |d i - α|`
over `ℝ`. -/
theorem isMinOn_sum_abs_sub_sampleMedian {D : ℕ} (hD : 0 < D) (d : Fin D → ℝ) :
    IsMinOn (fun α : ℝ ↦ ∑ i : Fin D, |d i - α|) Set.univ (sampleMedian hD d) := by
  intro α _
  change (∑ i : Fin D, |d i - sampleMedian hD d|) ≤ ∑ i : Fin D, |d i - α|
  let σ := Tuple.sort d
  let s : Fin D → ℝ := fun k ↦ d (σ k)
  have hs_mono : Monotone s := Tuple.monotone_sort d
  have hrew : ∀ c : ℝ, (∑ i : Fin D, |d i - c|) = ∑ k : Fin D, |s k - c| := fun c ↦
    (Equiv.sum_comp σ (fun i : Fin D ↦ |d i - c|)).symm
  rw [hrew (sampleMedian hD d), hrew α, sampleMedian_def]
  let rev : Fin D ≃ Fin D :=
    { toFun := fun k ↦ ⟨D - 1 - k.1, by omega⟩
      invFun := fun k ↦ ⟨D - 1 - k.1, by omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  have hsum_pair : ∀ c : ℝ, 2 * ∑ k : Fin D, |s k - c| =
      ∑ k : Fin D, (|s k - c| + |s (rev k) - c|) := fun c ↦ by
    rw [Finset.sum_add_distrib, Equiv.sum_comp rev (fun k : Fin D ↦ |s k - c|), two_mul]
  let mIdx : Fin D := ⟨D / 2, by omega⟩
  suffices hpt : ∀ k : Fin D,
      |s k - s mIdx| + |s (rev k) - s mIdx| ≤ |s k - α| + |s (rev k) - α| by
    have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    rw [← hsum_pair, ← hsum_pair] at hle
    linarith
  intro k
  have hpair_eq : ∀ {a b : ℝ}, a ≤ s mIdx → s mIdx ≤ b →
      |a - s mIdx| + |b - s mIdx| ≤ |a - α| + |b - α| := by
    intro a b ha hb
    rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb), neg_sub,
      show (s mIdx - a) + (b - s mIdx) = b - a by ring]
    calc b - a ≤ |b - a| := le_abs_self _
      _ = |(b - α) - (a - α)| := by ring_nf
      _ ≤ |b - α| + |a - α| := abs_sub _ _
      _ = |a - α| + |b - α| := add_comm _ _
  rcases le_total k.1 (D - 1 - k.1) with hk_le | hk_ge
  · have h1 : k ≤ mIdx := Fin.mk_le_mk.mpr (by omega)
    have h2 : mIdx ≤ rev k := Fin.le_iff_val_le_val.mpr (by dsimp [rev, mIdx]; omega)
    exact hpair_eq (hs_mono h1) (hs_mono h2)
  · have h1 : rev k ≤ mIdx := Fin.le_iff_val_le_val.mpr (by dsimp [rev, mIdx]; omega)
    have h2 : mIdx ≤ k := Fin.mk_le_mk.mpr (by omega)
    rw [add_comm (|s k - s mIdx|), add_comm (|s k - α|)]
    exact hpair_eq (hs_mono h1) (hs_mono h2)

/-- **Algorithm 2 constructive sample-median `W_1` formula (`West_circle_arxiv_v2.tex`,
lines 180–184).** For two `D`-grid circular distributions `gridDiscretization qhat D` and
`gridDiscretization pθ D` (`0 < D`), `W_1(gridDiscretization qhat D, gridDiscretization pθ D)`
equals `(2 * π / D) * ∑ i ∈ Finset.range D, |Qtilde(2π(i+1)/D) - Ptilde(2π(i+1)/D) - m|`,
where `m` is the constructive sample median of the `D` grid differences. -/
theorem wassersteinEDist_one_gridDiscretization_eq_median
    (qhat pθ : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D) :
    (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) (gridDiscretization pθ D)).toReal =
      (2 * π / D) * ∑ i ∈ Finset.range D,
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) -
          sampleMedian hD (fun j : Fin D ↦
            periodicCdf (gridDiscretization qhat D) (2 * π * ((j.1 + 1 : ℝ) / D)) -
              periodicCdf (gridDiscretization pθ D) (2 * π * ((j.1 + 1 : ℝ) / D)))| := by
  let d : Fin D → ℝ := fun j ↦
    periodicCdf (gridDiscretization qhat D) (2 * π * ((j.1 + 1 : ℝ) / D)) -
      periodicCdf (gridDiscretization pθ D) (2 * π * ((j.1 + 1 : ℝ) / D))
  have hm_range : IsMinOn (fun α : ℝ ↦ ∑ i ∈ Finset.range D,
      |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
        periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - α|)
      Set.univ (sampleMedian hD d) := by
    have hmin := isMinOn_sum_abs_sub_sampleMedian hD d
    have hsum_eq : ∀ α : ℝ, (∑ i ∈ Finset.range D,
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - α|) =
        ∑ j : Fin D, |d j - α| := fun α ↦
      (Fin.sum_univ_eq_sum_range (fun i ↦
        |periodicCdf (gridDiscretization qhat D) (2 * π * (((i + 1 : ℝ)) / D)) -
          periodicCdf (gridDiscretization pθ D) (2 * π * (((i + 1 : ℝ)) / D)) - α|) D).symm
    intro α _
    change (∑ i ∈ Finset.range D, _) ≤ ∑ i ∈ Finset.range D, _
    rw [hsum_eq (sampleMedian hD d), hsum_eq α]
    exact hmin (Set.mem_univ α)
  exact wassersteinEDist_one_gridDiscretization_eq_of_isMinOn qhat pθ hD hm_range

/-- **Algorithm 2 `2 * π / D` discretization bound (`West_circle_arxiv_v2.tex`, line 185).**
For every circular probability measure `ν` and `0 < D`,
`W_1(gridDiscretization ν D, ν) ≤ 2 * π / D`. -/
theorem wassersteinEDist_one_gridDiscretization_le
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν]
    {D : ℕ} (hD : 0 < D) :
    (TauCeti.wassersteinEDist 1 (gridDiscretization ν D) ν).toReal ≤ 2 * π / D := by
  have := isProbabilityMeasure_gridDiscretization ν hD
  set c : ℝ := 1 - periodicCdf ν (2 * π * (((D - 1 : ℕ) : ℝ) / D))
  refine (wassersteinEDist_addCircle_one_le_integral_cdf_sub (gridDiscretization ν D) ν c).trans ?_
  let f : ℝ → ℝ := fun x ↦ |periodicCdf (gridDiscretization ν D) x - periodicCdf ν x - c|
  have hf_int : ∀ i < D, IntervalIntegrable f volume
      (2 * π * ((i : ℝ) / D)) (2 * π * (((i + 1 : ℝ)) / D)) :=
    fun _ hi ↦ intervalIntegrable_abs_periodicCdf_sub (gridDiscretization ν D) ν hD c hi
  rw [← sum_adjacent_grid_intervals hD f hf_int]
  have hbin : ∀ i ∈ Finset.range D,
      (∫ x in (2 * π * ((i : ℝ) / D))..(2 * π * (((i + 1 : ℝ)) / D)), f x) ≤
      (2 * π / D) * gridWeight ν D i := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hle : 2 * π * ((i : ℝ) / D) ≤ 2 * π * (((i + 1 : ℝ)) / D) := by gcongr; linarith
    rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp (hf_int i hi))
      (integrableOn_const (C := gridWeight ν D i) (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun x hx ↦ by
        dsimp only [f]; rw [periodicCdf_gridDiscretization_eq_of_mem_Ico ν hD hi hx.1.le hx.2,
          show periodicCdf ν (2 * π * ((i : ℝ) / D)) + c - periodicCdf ν x - c =
            -(periodicCdf ν x - periodicCdf ν (2 * π * ((i : ℝ) / D))) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (monotone_periodicCdf ν hx.1.le)), gridWeight_def]
        linarith [monotone_periodicCdf ν hx.2.le]).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]; congr 1; ring
  exact (Finset.sum_le_sum hbin).trans_eq
    (by rw [← Finset.mul_sum, sum_gridWeight ν hD, mul_one])

/-- **Algorithm 2 `4 * π / D` total discretization error bound (`West_circle_arxiv_v2.tex`,
line 185).** For circular probability measures `qhat, pθ` and `0 < D`,
`|W_1(gridDiscretization qhat D, gridDiscretization pθ D) - W_1(qhat, pθ)| ≤ 4 * π / D`. -/
theorem abs_wassersteinEDist_one_gridDiscretization_sub_le
    (qhat pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure pθ]
    {D : ℕ} (hD : 0 < D) :
    |(TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) (gridDiscretization pθ D)).toReal -
      (TauCeti.wassersteinEDist 1 qhat pθ).toReal| ≤ 4 * π / D := by
  have := isProbabilityMeasure_gridDiscretization qhat hD
  have := isProbabilityMeasure_gridDiscretization pθ hD
  have h1 : |(TauCeti.wassersteinEDist 1 (gridDiscretization qhat D)
        (gridDiscretization pθ D)).toReal -
      (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) pθ).toReal| ≤
      (TauCeti.wassersteinEDist 1 (gridDiscretization pθ D) pθ).toReal := by
    simpa [ENNReal.ofReal_one] using abs_wassersteinEDist_sub_le
      (gridDiscretization qhat D) (gridDiscretization pθ D) pθ (p := 1) le_rfl
  have h2 : |(TauCeti.wassersteinEDist 1 pθ (gridDiscretization qhat D)).toReal -
      (TauCeti.wassersteinEDist 1 pθ qhat).toReal| ≤
      (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) qhat).toReal := by
    simpa [ENNReal.ofReal_one] using
      abs_wassersteinEDist_sub_le pθ (gridDiscretization qhat D) qhat (p := 1) le_rfl
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1 pθ (gridDiscretization qhat D),
    TauCeti.wassersteinEDist_comm measurable_edist 1 pθ qhat] at h2
  have hb1 := wassersteinEDist_one_gridDiscretization_le pθ hD
  have hb2 := wassersteinEDist_one_gridDiscretization_le qhat hD
  have htri := abs_sub_le
    (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) (gridDiscretization pθ D)).toReal
    (TauCeti.wassersteinEDist 1 (gridDiscretization qhat D) pθ).toReal
    (TauCeti.wassersteinEDist 1 qhat pθ).toReal
  have h4 : 2 * π / (D : ℝ) + 2 * π / (D : ℝ) = 4 * π / (D : ℝ) := by ring
  linarith

/-- **Algorithm 2 asymptotic convergence (`D → ∞`).** For any circular probability measure `ν`,
`W_1(gridDiscretization ν D, ν) → 0` as `D → ∞`. -/
theorem tendsto_wassersteinEDist_one_gridDiscretization
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν] :
    Tendsto (fun D ↦ (TauCeti.wassersteinEDist 1 (gridDiscretization ν D) ν).toReal)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (by filter_upwards [eventually_gt_atTop 0] with D hD
        exact wassersteinEDist_one_gridDiscretization_le ν hD)

/-- **Algorithm 2 vanishing discretization error for `D = n → ∞` (`West_circle_arxiv_v2.tex`,
lines 186–189).** Setting the grid size `D = n`,
`|W_1(gridDiscretization qhat n, gridDiscretization pθ n) - W_1(qhat, pθ)| → 0` as `n → ∞`. -/
theorem tendsto_abs_wassersteinEDist_one_gridDiscretization_sub
    (qhat pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure pθ] :
    Tendsto (fun n ↦
      |(TauCeti.wassersteinEDist 1 (gridDiscretization qhat n) (gridDiscretization pθ n)).toReal -
        (TauCeti.wassersteinEDist 1 qhat pθ).toReal|) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (by filter_upwards [eventually_gt_atTop 0] with n hn
        exact abs_wassersteinEDist_one_gridDiscretization_sub_le qhat pθ hn)

/-! ### Grid-weight counterexample (`West_circle_arxiv_v2.tex`, line 178) -/

/-- Counterexample confirming that the quantile increments `P⁻¹(k/D) - P⁻¹((k-1)/D)` printed in
`West_circle_arxiv_v2.tex` line 178 sum to `2 * π ≠ 1` (e.g., for `AddCircle.haarAddCircle` and
any `0 < D`), whereas the CDF increments `gridWeight ν D k` sum to `1` (`sum_gridWeight`). -/
theorem sum_periodicQuantile_increment_ne_one_of_continuous
    (ν : Measure (AddCircle (2 * π)))
    {D : ℕ} (hD : 0 < D)
    (h0 : periodicQuantile ν 0 = 0) (h1 : periodicQuantile ν 1 = 2 * π) :
    ∑ k ∈ Finset.range D,
      (periodicQuantile ν (((k + 1 : ℕ) : ℝ) / D) - periodicQuantile ν ((k : ℝ) / D)) ≠ 1 := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [Finset.sum_range_sub (fun k : ℕ ↦ periodicQuantile ν ((k : ℝ) / D)) D,
    Nat.cast_zero, zero_div, h0, sub_zero, div_self hD_pos.ne', h1]
  linarith [Real.two_le_pi]

/-- Concrete witness of `sum_periodicQuantile_increment_ne_one_of_continuous` on the normalized
Haar measure `AddCircle.haarAddCircle` for any `0 < D`. -/
theorem sum_periodicQuantile_increment_haarAddCircle_ne_one {D : ℕ} (hD : 0 < D) :
    ∑ k ∈ Finset.range D,
      (periodicQuantile AddCircle.haarAddCircle (((k + 1 : ℕ) : ℝ) / D) -
        periodicQuantile AddCircle.haarAddCircle ((k : ℝ) / D)) ≠ 1 :=
  sum_periodicQuantile_increment_ne_one_of_continuous AddCircle.haarAddCircle hD
    (by simp [periodicQuantile_haarAddCircle]) (by simp [periodicQuantile_haarAddCircle])

end Papers.arxiv_2510_18367
