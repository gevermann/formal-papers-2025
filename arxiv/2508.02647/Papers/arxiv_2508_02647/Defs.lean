module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Discrete `p`-Value Laws, Wasserstein-2 Distance, and Quantile-Cell Adjustments

This module defines the discrete `p`-value cumulative sequences and probability laws, measurable
step-function encodings, general additive `p`-value combination statistics, the real-valued
`2`-Wasserstein distance wrapper on `Measure ℝ`, and the minimum-distance quantile-cell
adjustments studied in Contador and Wu, *Optimal Adjustment and Combination of Independent
Discrete `p`-Values* (`arXiv:2508.02647v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_02647.IsDiscretePValueSeq` and
  `Papers.arxiv_2508_02647.discretePValueMeasure`: cumulative support sequence
  `0 = F 0 < F 1 < ... ≤ 1` and canonical discrete `p`-value law on `ℝ`.
* `Papers.arxiv_2508_02647.stepFromSeq`: measurable step map assigning `z k` to `(F k, F (k + 1)]`
  (and hence to each active support atom `F (k + 1)`).
* `Papers.arxiv_2508_02647.combStatLower`, `combStatUpper`: general additive `p`-value
  combination statistics `∑ j, G⁻¹(P_j)` and `∑ j, G⁻¹(1 - P_j)`.
* `Papers.arxiv_2508_02647.wasserstein2Dist`: real-valued `2`-Wasserstein distance on `Measure ℝ`
  built on `TauCeti.wassersteinEDist`, with its `L²(0, 1)` quantile representation.
* `Papers.arxiv_2508_02647.optLowerCell`, `optUpperCell`, `optLowerMap`, `optUpperMap`:
  Wasserstein-optimal quantile-cell adjustments of `G⁻¹(P)` and `G⁻¹(1 - P)`.

## Source correspondence

* `main.tex:145-151`: general additive `p`-value combination statistics.
* `main.tex:174-180`: discrete `p`-value support and PMF/CDF structure.
* `main.tex:235-246, 250-253`:
  `2`-Wasserstein distance and minimum-distance quantile-cell adjustment formulas.

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for the
paper-level note on Gaussian versus location-scale surrogates in the upper-bound lemma.
-/

public section

namespace Papers.arxiv_2508_02647

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### Discrete `p`-value cumulative sequences and laws -/

/-- A sequence `F : ℕ → ℝ` specifies the cumulative probabilities `0 = F 0 < F 1 < ... ≤ 1` of a
discrete `p`-value distribution: `F 0 = 0`, `F` is monotone nondecreasing, `F k → 1` as `k → ∞`,
and `F` strictly increases at every step before reaching `1` (so finite supports stabilize at `1`
and countably infinite supports satisfy `F k < F (k + 1)` for all `k`). -/
def IsDiscretePValueSeq (F : ℕ → ℝ) : Prop :=
  F 0 = 0 ∧ Monotone F ∧ Tendsto F atTop (𝓝 1) ∧ ∀ k, F k < 1 → F k < F (k + 1)

theorem isDiscretePValueSeq_def (F : ℕ → ℝ) :
    IsDiscretePValueSeq F =
      (F 0 = 0 ∧ Monotone F ∧ Tendsto F atTop (𝓝 1) ∧ ∀ k, F k < 1 → F k < F (k + 1)) := by
  rfl

theorem isDiscretePValueSeq_iff {F : ℕ → ℝ} :
    IsDiscretePValueSeq F ↔
      F 0 = 0 ∧ Monotone F ∧ Tendsto F atTop (𝓝 1) ∧ ∀ k, F k < 1 → F k < F (k + 1) := by
  rfl

namespace IsDiscretePValueSeq

theorem zero {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) : F 0 = 0 := hF.1

theorem monotone {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) : Monotone F := hF.2.1

theorem tendsto {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) : Tendsto F atTop (𝓝 1) := hF.2.2.1

theorem lt_succ_of_lt_one {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k : ℕ} (hk : F k < 1) :
    F k < F (k + 1) :=
  hF.2.2.2 k hk

theorem nonneg {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) : 0 ≤ F k := by
  rw [← hF.zero]
  exact hF.monotone (Nat.zero_le k)

theorem le_one {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) : F k ≤ 1 :=
  ge_of_tendsto hF.tendsto (eventually_ge_atTop k |>.mono fun _ hm ↦ hF.monotone hm)

theorem mem_Icc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) : F k ∈ Icc (0 : ℝ) 1 :=
  ⟨hF.nonneg k, hF.le_one k⟩

theorem diff_nonneg {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) : 0 ≤ F (k + 1) - F k :=
  sub_nonneg.mpr (hF.monotone (Nat.le_succ k))

theorem lt_succ_iff {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) :
    F k < F (k + 1) ↔ F k < 1 :=
  ⟨fun h ↦ h.trans_le (hF.le_one (k + 1)), hF.lt_succ_of_lt_one⟩

theorem diff_pos_iff {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) :
    0 < F (k + 1) - F k ↔ F k < 1 := by
  rw [sub_pos, hF.lt_succ_iff]

theorem eq_one_of_le {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k m : ℕ} (hk : F k = 1)
    (hkm : k ≤ m) : F m = 1 :=
  le_antisymm (hF.le_one m) (hk ▸ hF.monotone hkm)

theorem eq_succ_of_eq_one {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k : ℕ} (hk : F k = 1) :
    F (k + 1) = F k := by
  rw [hF.eq_one_of_le hk (Nat.le_succ k), hk]

theorem pos_one {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) : 0 < F 1 := by
  have h0 : F 0 < 1 := by simp [hF.zero]
  simpa [hF.zero] using hF.lt_succ_of_lt_one h0

theorem pos_of_succ {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) : 0 < F (k + 1) :=
  hF.pos_one.trans_le (hF.monotone (Nat.succ_le_succ (Nat.zero_le k)))

theorem atom_strictMono {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {j k : ℕ}
    (hk : F k < 1) (hjk : j < k) : F (j + 1) < F (k + 1) :=
  (hF.monotone (Nat.succ_le_of_lt hjk)).trans_lt (hF.lt_succ_of_lt_one hk)

theorem atom_inj {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {j k : ℕ}
    (hj : F j < 1) (hk : F k < 1) (heq : F (j + 1) = F (k + 1)) : j = k := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd heq (hF.atom_strictMono hk hlt).ne
  · rfl
  · exact absurd heq.symm (hF.atom_strictMono hj hgt).ne

theorem hasSum_mass {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    HasSum (fun k : ℕ ↦ F (k + 1) - F k) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hF.diff_nonneg]
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (F (k + 1) - F k) = F n := by
    intro n
    rw [Finset.sum_range_sub, hF.zero, sub_zero]
  simpa [htel] using hF.tendsto

theorem summable_mass {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Summable (fun k : ℕ ↦ F (k + 1) - F k) :=
  hF.hasSum_mass.summable

theorem tsum_mass {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    (∑' k : ℕ, (F (k + 1) - F k)) = 1 :=
  hF.hasSum_mass.tsum_eq

theorem exists_mem_Ioc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) : ∃ k : ℕ, x ∈ Ioc (F k) (F (k + 1)) := by
  classical
  have hex : ∃ n : ℕ, x ≤ F n := by
    obtain ⟨n, hn⟩ := (tendsto_order.1 hF.tendsto).1 x hx1 |>.exists
    exact ⟨n, hn.le⟩
  let n := Nat.find hex
  have hn_spec : x ≤ F n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    linarith [hn0 ▸ hn_spec, hF.zero]
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · simpa [Nat.sub_add_cancel hn_pos] using hn_spec

end IsDiscretePValueSeq

/-- Canonical probability measure on `ℝ` of a discrete `p`-value with cumulative sequence `F`:
it assigns mass `F (k + 1) - F k` to the atom `F (k + 1)` for each `k : ℕ`. -/
noncomputable def discretePValueMeasure (F : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (F (k + 1) - F k) • Measure.dirac (F (k + 1))

theorem discretePValueMeasure_def (F : ℕ → ℝ) :
    discretePValueMeasure F =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (F (k + 1) - F k) • Measure.dirac (F (k + 1)) := by
  rfl

namespace IsDiscretePValueSeq

theorem isProbabilityMeasure {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    IsProbabilityMeasure (discretePValueMeasure F) where
  measure_univ := by
    rw [discretePValueMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hF.diff_nonneg hF.summable_mass, hF.tsum_mass,
      ENNReal.ofReal_one]

theorem measure_singleton {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k : ℕ} (hk : F k < 1) :
    discretePValueMeasure F {F (k + 1)} = ENNReal.ofReal (F (k + 1) - F k) := by
  rw [discretePValueMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp only [smul_apply, smul_eq_mul]
    by_cases hFj : F j < 1
    · have hne : F (k + 1) ≠ F (j + 1) := fun h ↦ hj (hF.atom_inj hFj hk h.symm)
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
    · have h1 : F j = 1 := le_antisymm (hF.le_one j) (not_lt.mp hFj)
      rw [hF.eq_succ_of_eq_one h1, sub_self, ENNReal.ofReal_zero, zero_mul]

theorem measureReal_singleton {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k : ℕ} (hk : F k < 1) :
    (discretePValueMeasure F).real {F (k + 1)} = F (k + 1) - F k := by
  rw [Measure.real, hF.measure_singleton hk, ENNReal.toReal_ofReal (hF.diff_nonneg k)]

theorem cdf_eq_of_mem_Ico {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ico (F k) (F (k + 1))) : cdf (discretePValueMeasure F) x = F k := by
  have hprob := hF.isProbabilityMeasure
  rw [cdf_eq_real, Measure.real, discretePValueMeasure_def, Measure.sum_apply _ measurableSet_Iic]
  have hsplit :
      (∑' j : ℕ, (ENNReal.ofReal (F (j + 1) - F j) • Measure.dirac (F (j + 1))) (Iic x)) =
        ∑ j ∈ Finset.range k, ENNReal.ofReal (F (j + 1) - F j) := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : F (j + 1) ≤ x :=
        (hF.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hx.1
      simp [Measure.dirac_apply' _ measurableSet_Iic, hjle]
    · intro j hj
      have hkj : k ≤ j := not_lt.mp (mt Finset.mem_range.mpr hj)
      by_cases hFj : F j < 1
      · have hgt : x < F (j + 1) := by
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact hx.2
          · exact hx.2.trans_le (hF.monotone (Nat.succ_le_succ (Nat.le_of_lt_succ (by omega))))
        have hnle : ¬ F (j + 1) ≤ x := not_le.mpr hgt
        simp [Measure.dirac_apply' _ measurableSet_Iic, hnle]
      · have h1 : F j = 1 := le_antisymm (hF.le_one j) (not_lt.mp hFj)
        simp [hF.eq_succ_of_eq_one h1]
  rw [hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hF.diff_nonneg j)]
  rw [Finset.sum_range_sub, hF.zero, sub_zero, ENNReal.toReal_ofReal (hF.nonneg k)]

@[simp]
theorem cdf_at_level {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) :
    cdf (discretePValueMeasure F) (F k) = F k := by
  by_cases hk : F k < 1
  · exact hF.cdf_eq_of_mem_Ico ⟨le_rfl, hF.lt_succ_of_lt_one hk⟩
  · have h1 : F k = 1 := le_antisymm (hF.le_one k) (not_lt.mp hk)
    have hprob := hF.isProbabilityMeasure
    rw [h1, cdf_eq_real]
    have huniv : (discretePValueMeasure F) (Iic (1 : ℝ)) = 1 := by
      rw [← measure_univ (μ := discretePValueMeasure F)]
      rw [discretePValueMeasure_def, Measure.sum_apply _ measurableSet_Iic,
        Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun j ↦ ?_
      have hj1 : F (j + 1) ≤ 1 := hF.le_one (j + 1)
      simp [Measure.dirac_apply' _ measurableSet_Iic,
        Measure.dirac_apply' _ MeasurableSet.univ, hj1]
    simp [Measure.real, huniv]

end IsDiscretePValueSeq

/-! ### Step-function encoding of discrete adjustments -/

private def cellPiece (F : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  Ioc (F k) (F (k + 1)) \ ⋃ j ∈ Finset.range k, Ioc (F j) (F (j + 1))

private lemma disjoint_Ioc_of_monotone {F : ℕ → ℝ} (hmono : Monotone F) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Ioc (F j) (F (j + 1))) (Ioc (F k) (F (k + 1))) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · linarith [hxj.2, hxk.1, hmono (Nat.succ_le_of_lt hlt)]
  · exact hjk rfl
  · linarith [hxk.2, hxj.1, hmono (Nat.succ_le_of_lt hgt)]

private lemma subsingleton_mem_cellPiece (F : ℕ → ℝ) (x : ℝ) :
    {k : ℕ | x ∈ cellPiece F k}.Subsingleton := by
  intro j hj k hk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hlt, hj.1⟩) hk.2
  · rfl
  · exact absurd (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hgt, hk.1⟩) hj.2

/-- Step function on `ℝ` taking value `z k` on `(F k, F (k + 1)]` (for the least matching `k : ℕ`)
and `0` outside `⋃ k, (F k, F (k + 1)]`. When `F` is monotone, the intervals `(F k, F (k + 1)]`
are pairwise disjoint, so `stepFromSeq F z` takes value `z k` on all of `(F k, F (k + 1)]` and in
particular at every active atom `F (k + 1)`. -/
noncomputable def stepFromSeq (F z : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (cellPiece F k).indicator (fun _ ↦ z k) x

theorem stepFromSeq_def (F z : ℕ → ℝ) :
    stepFromSeq F z = fun x ↦
      ∑' k : ℕ,
        (Ioc (F k) (F (k + 1)) \ ⋃ j ∈ Finset.range k, Ioc (F j) (F (j + 1))).indicator
          (fun _ ↦ z k) x := by
  rfl

theorem stepFromSeq_of_mem_Ioc {F : ℕ → ℝ} (hmono : Monotone F) (z : ℕ → ℝ) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioc (F k) (F (k + 1))) : stepFromSeq F z x = z k := by
  have hxk : x ∈ cellPiece F k := by
    refine ⟨hx, ?_⟩
    simp only [mem_iUnion, Finset.mem_range, not_exists]
    intro j hj hxj
    exact Set.disjoint_left.mp (disjoint_Ioc_of_monotone hmono hj.ne) hxj hx
  change ∑' m : ℕ, (cellPiece F m).indicator (fun _ ↦ z m) x = z k
  rw [tsum_eq_single k]
  · exact Set.indicator_of_mem hxk _
  · intro m hm
    have hnot : x ∉ cellPiece F m := fun hxm ↦ hm (subsingleton_mem_cellPiece F x hxm hxk)
    exact Set.indicator_of_notMem hnot _

@[simp]
theorem stepFromSeq_atom {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (z : ℕ → ℝ) {k : ℕ}
    (hk : F k < 1) : stepFromSeq F z (F (k + 1)) = z k :=
  stepFromSeq_of_mem_Ioc hF.monotone z ⟨hF.lt_succ_of_lt_one hk, le_rfl⟩

theorem stepFromSeq_of_nonpos {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (z : ℕ → ℝ) {x : ℝ}
    (hx : x ≤ 0) : stepFromSeq F z x = 0 := by
  change ∑' m : ℕ, (cellPiece F m).indicator (fun _ ↦ z m) x = 0
  have hnot : ∀ m, x ∉ cellPiece F m := by
    intro m hxm
    linarith [hxm.1.1, hF.nonneg m]
  simp [Set.indicator_of_notMem (hnot _)]

@[fun_prop]
theorem measurable_stepFromSeq (F z : ℕ → ℝ) : Measurable (stepFromSeq F z) := by
  have hS_meas : ∀ k, MeasurableSet (cellPiece F k) := fun k ↦
    measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)
  let fn : ℕ → ℝ → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, (cellPiece F k).indicator (fun _ ↦ z k) x
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hS_meas k)
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hex : ∃ k : ℕ, x ∈ cellPiece F k
  · rcases hex with ⟨k₀, hk₀⟩
    have hnot : ∀ k ≠ k₀, x ∉ cellPiece F k :=
      fun k hk hxk ↦ hk (subsingleton_mem_cellPiece F x hxk hk₀)
    have hval : stepFromSeq F z x = z k₀ := by
      change ∑' k : ℕ, (cellPiece F k).indicator (fun _ ↦ z k) x = z k₀
      rw [tsum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀ _
      · exact fun k hk ↦ Set.indicator_of_notMem (hnot k hk) _
    rw [hval]
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
    change ∑ k ∈ Finset.range n, (cellPiece F k).indicator (fun _ ↦ z k) x = z k₀
    rw [Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hk₀ _
    · exact fun k _ hk ↦ Set.indicator_of_notMem (hnot k hk) _
    · exact fun hk₀_mem ↦ absurd (Finset.mem_range.mpr hn) hk₀_mem
  · push Not at hex
    have hval : stepFromSeq F z x = 0 := by
      change ∑' k : ℕ, (cellPiece F k).indicator (fun _ ↦ z k) x = 0
      simp [Set.indicator_of_notMem (hex _)]
    rw [hval]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
    change ∑ k ∈ Finset.range n, (cellPiece F k).indicator (fun _ ↦ z k) x = 0
    exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _

/-- Pushing forward `discretePValueMeasure F` along `stepFromSeq F z` yields the exact same law as
pushing forward the uniform Lebesgue restriction on `(0, 1)` along `stepFromSeq F z`. -/
theorem IsDiscretePValueSeq.map_stepFromSeq_eq_volume_map {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (z : ℕ → ℝ) :
    (discretePValueMeasure F).map (stepFromSeq F z) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (stepFromSeq F z) := by
  ext s hs
  rw [Measure.map_apply (measurable_stepFromSeq F z) hs,
    Measure.map_apply (measurable_stepFromSeq F z) hs,
    discretePValueMeasure_def, Measure.sum_apply _ ((measurable_stepFromSeq F z) hs)]
  have hpart :
      stepFromSeq F z ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
        ⋃ k : ℕ, stepFromSeq F z ⁻¹' s ∩ (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hxs, hx01⟩
      obtain ⟨k, hxk⟩ := hF.exists_mem_Ioc hx01.1 hx01.2
      exact ⟨k, hxs, hxk, hx01⟩
    · rintro ⟨_, hxs, _, hx01⟩
      exact ⟨hxs, hx01⟩
  have hdisj : Pairwise fun j k ↦
      Disjoint (stepFromSeq F z ⁻¹' s ∩ (Ioc (F j) (F (j + 1)) ∩ Ioo (0 : ℝ) 1))
        (stepFromSeq F z ⁻¹' s ∩ (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1)) := by
    intro j k hjk
    exact (disjoint_Ioc_of_monotone hF.monotone hjk).mono
      (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.1)
  have hmeas_piece : ∀ k : ℕ,
      MeasurableSet (stepFromSeq F z ⁻¹' s ∩ (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1)) :=
    fun k ↦ ((measurable_stepFromSeq F z) hs).inter (measurableSet_Ioc.inter measurableSet_Ioo)
  rw [Measure.restrict_apply ((measurable_stepFromSeq F z) hs), hpart,
    measure_iUnion hdisj hmeas_piece]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : F k < 1
  · have hatom : stepFromSeq F z (F (k + 1)) = z k := stepFromSeq_atom hF z hk
    have hconst : ∀ x ∈ Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1, stepFromSeq F z x = z k :=
      fun x hx ↦ stepFromSeq_of_mem_Ioc hF.monotone z hx.1
    have hvol :
        volume (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal (F (k + 1) - F k) := by
      have hsub : Ioo (F k) (F (k + 1)) ⊆ Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1 := by
        intro x hx
        exact ⟨⟨hx.1, hx.2.le⟩, (hF.nonneg k).trans_lt hx.1, hx.2.trans_le (hF.le_one (k + 1))⟩
      have hsup : Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (F k) (F (k + 1)) :=
        fun _ hx ↦ hx.1
      refine le_antisymm ?_ ?_
      · simpa [Real.volume_Ioc] using measure_mono (μ := volume) hsup
      · simpa [Real.volume_Ioo] using measure_mono (μ := volume) hsub
    by_cases hzk : z k ∈ s
    · have hinter :
          stepFromSeq F z ⁻¹' s ∩ (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1) =
            Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1 :=
        Set.inter_eq_self_of_subset_right fun x hx ↦ by simpa [mem_preimage, hconst x hx] using hzk
      rw [hinter, hvol]
      simp [smul_apply, Measure.dirac_apply' _ ((measurable_stepFromSeq F z) hs), hatom, hzk]
    · have hinter :
          stepFromSeq F z ⁻¹' s ∩ (Ioc (F k) (F (k + 1)) ∩ Ioo (0 : ℝ) 1) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hxs hx1 hx2
        exact hzk (hconst x ⟨hx1, hx2⟩ ▸ hxs)
      rw [hinter, measure_empty]
      simp [smul_apply, Measure.dirac_apply' _ ((measurable_stepFromSeq F z) hs), hatom, hzk]
  · have h1 : F k = 1 := le_antisymm (hF.le_one k) (not_lt.mp hk)
    have heq : F (k + 1) = F k := hF.eq_succ_of_eq_one h1
    simp [heq]

/-! ### General additive `p`-value combination statistics -/

/-- General lower-tail `p`-value combination statistic `T = ∑ j, G⁻¹(P_j)` associated with a
reference law `μ : Measure ℝ`. -/
noncomputable def combStatLower (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, μ.quantile (p j)

theorem combStatLower_def (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) :
    combStatLower μ p = ∑ j, μ.quantile (p j) := by
  rfl

@[simp]
theorem combStatLower_apply (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) :
    combStatLower μ p = ∑ j, μ.quantile (p j) := by
  rfl

/-- General upper-tail `p`-value combination statistic `T = ∑ j, G⁻¹(1 - P_j)` associated with a
reference law `μ : Measure ℝ`. -/
noncomputable def combStatUpper (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, μ.quantile (1 - p j)

theorem combStatUpper_def (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) :
    combStatUpper μ p = ∑ j, μ.quantile (1 - p j) := by
  rfl

@[simp]
theorem combStatUpper_apply (μ : Measure ℝ) {n : ℕ} (p : Fin n → ℝ) :
    combStatUpper μ p = ∑ j, μ.quantile (1 - p j) := by
  rfl

/-! ### Real-valued `2`-Wasserstein distance on `Measure ℝ` -/

/-- Real-valued order-`2` Wasserstein distance `W_2(μ, ν)` between probability laws on `ℝ`,
defined as `(TauCeti.wassersteinEDist 2 μ ν).toReal`. -/
noncomputable def wasserstein2Dist (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal

theorem wasserstein2Dist_def (μ ν : Measure ℝ) :
    wasserstein2Dist μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  rfl

@[simp]
theorem wasserstein2Dist_nonneg (μ ν : Measure ℝ) : 0 ≤ wasserstein2Dist μ ν := by
  rw [wasserstein2Dist_def]
  exact ENNReal.toReal_nonneg

@[simp]
theorem wasserstein2Dist_self (μ : Measure ℝ) : wasserstein2Dist μ μ = 0 := by
  rw [wasserstein2Dist_def, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist,
    ENNReal.toReal_zero]

theorem wasserstein2Dist_comm (μ ν : Measure ℝ) :
    wasserstein2Dist μ ν = wasserstein2Dist ν μ := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def,
    TauCeti.wassersteinEDist_comm measurable_edist]

theorem memLp_quantile_two_of_memLp_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) : MemLp μ.quantile 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  hμ.comp_measurePreserving μ.measurePreserving_quantile

theorem wassersteinEDist_two_ne_top {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ := by
  rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub (by norm_num) μ ν]
  exact ((memLp_quantile_two_of_memLp_id hμ).sub (memLp_quantile_two_of_memLp_id hν)).eLpNorm_ne_top

theorem wasserstein2Dist_triangle {μ ν ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (hρ : MemLp id 2 ρ) :
    wasserstein2Dist μ ρ ≤ wasserstein2Dist μ ν + wasserstein2Dist ν ρ := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2Dist_def]
  have htri := TauCeti.wassersteinEDist_triangle (μ := μ) (ν := ν) (ρ := ρ)
    measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1 := wassersteinEDist_two_ne_top hμ hν
  have h2 := wassersteinEDist_two_ne_top hν hρ
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri

theorem wasserstein2Dist_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wasserstein2Dist μ ν = 0 ↔ μ = ν := by
  rw [wasserstein2Dist_def,
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (wassersteinEDist_two_ne_top hμ hν),
    TauCeti.wassersteinEDist_eq_zero_iff (by norm_num) (by simp) μ ν]

/-- One-dimensional quantile representation of the squared `2`-Wasserstein distance:
`W_2(μ, ν)^2 = ∫ t in (0, 1), (μ.quantile t - ν.quantile t)^2 dt`. -/
theorem wasserstein2Dist_sq_eq_setIntegral_quantile_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wasserstein2Dist μ ν ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (μ.quantile t - ν.quantile t) ^ 2 := by
  have hmem := (memLp_quantile_two_of_memLp_id hμ).sub (memLp_quantile_two_of_memLp_id hν)
  have hrpow := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (p := 2) (by norm_num) μ ν
  simp only [ENNReal.toReal_ofNat] at hrpow
  have hsq_int : Integrable (fun t ↦ (μ.quantile t - ν.quantile t) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := hmem.integrable_sq
  have hlin : (∫⁻ t in Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, (μ.quantile t - ν.quantile t) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hpow : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℕ) =
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
    simp
  rw [wasserstein2Dist_def, ← ENNReal.toReal_pow, hpow, hrpow, hlin,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-! ### Minimum-distance adjustment cells and maps -/

/-- Optimal cell-average sequence `(∫_{F k}^{F (k + 1)} G⁻¹(w) dw) / (F (k + 1) - F k)` for the
order-preserving modification of `G⁻¹(P)`. -/
noncomputable def optLowerCell (μ : Measure ℝ) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∫ w in F k..F (k + 1), μ.quantile w) / (F (k + 1) - F k)

theorem optLowerCell_def (μ : Measure ℝ) (F : ℕ → ℝ) (k : ℕ) :
    optLowerCell μ F k = (∫ w in F k..F (k + 1), μ.quantile w) / (F (k + 1) - F k) := by
  rfl

/-- Optimal cell-average sequence `(∫_{F k}^{F (k + 1)} G⁻¹(1 - w) dw) / (F (k + 1) - F k)` for the
order-reversing modification of `G⁻¹(1 - P)`. -/
noncomputable def optUpperCell (μ : Measure ℝ) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∫ w in F k..F (k + 1), μ.quantile (1 - w)) / (F (k + 1) - F k)

theorem optUpperCell_def (μ : Measure ℝ) (F : ℕ → ℝ) (k : ℕ) :
    optUpperCell μ F k = (∫ w in F k..F (k + 1), μ.quantile (1 - w)) / (F (k + 1) - F k) := by
  rfl

/-- Measurable transformation mapping a discrete `p`-value `P` with cumulative sequence `F` to its
Wasserstein-optimal adjustment of `G⁻¹(P)`. -/
noncomputable def optLowerMap (μ : Measure ℝ) (F : ℕ → ℝ) : ℝ → ℝ :=
  stepFromSeq F (optLowerCell μ F)

theorem optLowerMap_def (μ : Measure ℝ) (F : ℕ → ℝ) :
    optLowerMap μ F = stepFromSeq F (optLowerCell μ F) := by
  rfl

/-- Measurable transformation mapping a discrete `p`-value `P` with cumulative sequence `F` to its
Wasserstein-optimal adjustment of `G⁻¹(1 - P)`. -/
noncomputable def optUpperMap (μ : Measure ℝ) (F : ℕ → ℝ) : ℝ → ℝ :=
  stepFromSeq F (optUpperCell μ F)

theorem optUpperMap_def (μ : Measure ℝ) (F : ℕ → ℝ) :
    optUpperMap μ F = stepFromSeq F (optUpperCell μ F) := by
  rfl

end Papers.arxiv_2508_02647
