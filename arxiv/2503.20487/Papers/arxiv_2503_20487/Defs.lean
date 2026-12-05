module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
public import PaperLib.Probability.Independence.IIDSample

import Mathlib.Algebra.Field.GeomSum
import PaperLib.Probability.BorelCantelli.KochenStone

/-!
# Discrete Tail Hazards, Characteristic Levels, and Second-Moment Auxiliary Lemmas

This module develops the foundational definitions and Section 2 auxiliary results for the almost
sure asymptotic theory of partial maxima of independent identically distributed discrete random
variables supported on $\mathbb{N}$, under standard Lean axioms.

Given a probability measure $\nu$ on $\mathbb{N}$ assigning strictly positive mass to every
singleton $\{i\}$ ($i \ge 0$), we define the cumulative negative log-tail $R(n)$, the step hazard
increment $r(n) = R(n) - R(n - 1)$, the characteristic quantile level $a_n$, the level blocks
$I_k = \{n \ge 1 : a_n = k\}$ and minimal block indices $n_k = \lceil \exp(R(k)) \rceil$, and the
sample partial maxima $\bar{\xi}_n = \max_{0 \le i < n} \xi_i$. We establish monotonicity,
telescoping, block-partition, `EReal` integer `limsup`/`liminf`, and Hewitt–Savage zero-one law
identities, followed by the Borel–Cantelli / Kochen–Stone lower bound and zero-one upgrade
criteria.

## Main declarations

* `Papers.arxiv_2503_20487.cumLogTail`, `Papers.arxiv_2503_20487.stepLogTail`,
  `Papers.arxiv_2503_20487.charLevel`, `Papers.arxiv_2503_20487.sampleMax`,
  `Papers.arxiv_2503_20487.levelSet`, `Papers.arxiv_2503_20487.firstIndex`: core discrete
  tail hazard, characteristic level, partial maximum, and level-block definitions.
* `Papers.arxiv_2503_20487.measureReal_singleton_pos`,
  `Papers.arxiv_2503_20487.charLevel_eq_iff`, `Papers.arxiv_2503_20487.levelSet_eq_Ico_real`,
  `Papers.arxiv_2503_20487.levelSet_eq_coe_Ico_firstIndex`,
  `Papers.arxiv_2503_20487.charLevel_firstIndex_eq`,
  `Papers.arxiv_2503_20487.monotone_stepLogTail_of_monotoneOn_or_antitoneOn_of_tendsto`:
  positivity, order, block-interval, and monotonicity properties of $\nu$, $R(n)$, $r(n)$, $a_n$,
  $I_k$, and $n_k$.
* `Papers.arxiv_2503_20487.ereal_limsup_intCast_eq_coe_iff`,
  `Papers.arxiv_2503_20487.ereal_liminf_intCast_eq_coe_iff`,
  `Papers.arxiv_2503_20487.measure_frequently_sampleMax_sub_eq_zero_or_one`,
  `Papers.arxiv_2503_20487.measure_frequently_sampleMax_le_eq_zero_or_one`: integer `EReal`
  extremal characterizations and Hewitt–Savage zero-one laws for partial maxima.
* `Papers.arxiv_2503_20487.lemma1_borel_cantelli_zero`,
  `Papers.arxiv_2503_20487.lemma1_kochen_stone_lower_bound`,
  `Papers.arxiv_2503_20487.remark2_tail_zero_one`,
  `Papers.arxiv_2503_20487.remark2_exchangeable_zero_one`: quantitative Borel–Cantelli and
  zero-one criteria.

## Source correspondence

* `main.tex`:
  - Section 1, Eq. (1) and Eq. (4): `sampleMax`, `cumLogTail`,
    `stepLogTail`, `charLevel`.
  - Section 2, Lemma 1: `lemma1_borel_cantelli_zero`,
    `lemma1_kochen_stone_lower_bound`.
  - Section 2, Remark 2: `remark2_tail_zero_one`, `remark2_exchangeable_zero_one`.
  - Section 2, Eq. (22), Eq. (24):
    `mul_stepLogTail_le_cumLogTail_sub_and_le`, `sum_Icc_measureReal_inter_eq`.
  - Sections 3–4 block notation: `levelSet`, `firstIndex`, `levelSet_eq_Ico_real`,
    `levelSet_eq_coe_Ico_firstIndex`, `charLevel_firstIndex_eq`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

section Definitions

/-- Cumulative negative log-tail hazard `R(n) = -log(ν([n, ∞)))` of a measure `ν` on `ℕ`. -/
noncomputable def cumLogTail (ν : Measure ℕ) (n : ℕ) : ℝ :=
  -Real.log (ν.real (Set.Ici n))

/-- Definitional unfolding of `cumLogTail`. -/
lemma cumLogTail_def (ν : Measure ℕ) (n : ℕ) :
    cumLogTail ν n = -Real.log (ν.real (Set.Ici n)) := by
  rfl

/-- At `0`, the cumulative negative log-tail of any probability measure on `ℕ` vanishes. -/
@[simp, grind =]
theorem cumLogTail_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    cumLogTail ν 0 = 0 := by
  simp [cumLogTail]

/-- Stepwise negative log-tail hazard increment `r(n) = R(n) - R(n - 1)` for `ν` on `ℕ`. -/
noncomputable def stepLogTail (ν : Measure ℕ) (n : ℕ) : ℝ :=
  cumLogTail ν n - cumLogTail ν (n - 1)

/-- Definitional unfolding of `stepLogTail`. -/
lemma stepLogTail_def (ν : Measure ℕ) (n : ℕ) :
    stepLogTail ν n = cumLogTail ν n - cumLogTail ν (n - 1) := by
  rfl

/-- At `0`, `stepLogTail ν 0` vanishes unconditionally by natural-number subtraction `0 - 1 = 0`. -/
@[simp, grind =]
theorem stepLogTail_zero (ν : Measure ℕ) :
    stepLogTail ν 0 = 0 := by
  simp [stepLogTail]

/-- Successor formula `stepLogTail ν (n + 1) = cumLogTail ν (n + 1) - cumLogTail ν n`. -/
theorem stepLogTail_succ (ν : Measure ℕ) (n : ℕ) :
    stepLogTail ν (n + 1) = cumLogTail ν (n + 1) - cumLogTail ν n := by
  simp [stepLogTail]

/-- Characteristic upper-tail quantile level `a_n = sup {k : ℕ | 1 / n ≤ ν([k, ∞))}`. -/
noncomputable def charLevel (ν : Measure ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k)}

/-- Definitional unfolding of `charLevel`. -/
lemma charLevel_def (ν : Measure ℕ) (n : ℕ) :
    charLevel ν n = sSup {k : ℕ | (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k)} := by
  rfl

/-- Partial maximum `(Finset.range n).sup (fun i ↦ ξ i ω)` of the first `n` coordinates of a
sequence `ξ : ℕ → Ω → ℕ`. -/
def sampleMax {Ω : Type*} (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.range n).sup (fun i ↦ ξ i ω)

/-- Definitional unfolding of `sampleMax`. -/
lemma sampleMax_def {Ω : Type*} (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    sampleMax ξ n ω = (Finset.range n).sup (fun i ↦ ξ i ω) := by
  rfl

/-- At sample size `0`, `sampleMax ξ 0 ω = 0`. -/
@[simp, grind =]
theorem sampleMax_zero {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    sampleMax ξ 0 ω = 0 := by
  simp [sampleMax]

/-- At sample size `1`, `sampleMax ξ 1 ω = ξ 0 ω`. -/
@[simp, grind =]
theorem sampleMax_one {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    sampleMax ξ 1 ω = ξ 0 ω := by
  simp [sampleMax]

/-- Stepwise recursion `sampleMax ξ (n + 1) ω = max (sampleMax ξ n ω) (ξ n ω)`. -/
theorem sampleMax_succ {Ω : Type*} (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    sampleMax ξ (n + 1) ω = max (sampleMax ξ n ω) (ξ n ω) := by
  simp [sampleMax, Finset.range_add_one, max_comm]

/-- Measurability of `sampleMax ξ n` whenever every coordinate `ξ i` (`i < n`) is measurable. -/
theorem measurable_sampleMax {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i : ℕ, Measurable (ξ i)) (n : ℕ) :
    Measurable (sampleMax ξ n) := by
  induction n with
  | zero => exact measurable_const
  | succ m ih =>
    have heq : sampleMax ξ (m + 1) = fun ω ↦ max (sampleMax ξ m ω) (ξ m ω) :=
      funext (sampleMax_succ ξ m)
    rw [heq]
    exact ih.max (hξ m)

/-- Upper-bound characterization of `sampleMax ξ n ω ≤ k` in `ℕ`. -/
theorem sampleMax_le_iff {Ω : Type*} {ξ : ℕ → Ω → ℕ} {n k : ℕ} {ω : Ω} :
    sampleMax ξ n ω ≤ k ↔ ∀ i < n, ξ i ω ≤ k := by
  simp [sampleMax, Finset.sup_le_iff]

/-- Integer-cast upper-bound characterization `(sampleMax ξ n ω : ℤ) ≤ m` for `1 ≤ n`. -/
theorem intCast_sampleMax_le_iff {Ω : Type*} {ξ : ℕ → Ω → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {m : ℤ} {ω : Ω} :
    (sampleMax ξ n ω : ℤ) ≤ m ↔ ∀ i < n, (ξ i ω : ℤ) ≤ m := by
  constructor
  · intro h i hi
    exact Int.le_trans (Int.ofNat_le.mpr
      (Finset.le_sup (f := fun j ↦ ξ j ω) (Finset.mem_range.mpr hi))) h
  · intro h
    have h0 : (0 : ℤ) ≤ m := Int.le_trans (Int.natCast_nonneg (ξ 0 ω)) (h 0 hn)
    have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg h0
    rw [← hm, Int.ofNat_le, sampleMax_le_iff]
    exact fun i hi ↦ Int.ofNat_le.mp (hm.symm ▸ h i hi)

/-- Level block `I_k = {n : ℕ | 1 ≤ n ∧ charLevel ν n = k}` where the characteristic level
equals `k`. -/
def levelSet (ν : Measure ℕ) (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ charLevel ν n = k}

/-- Definitional unfolding of `levelSet`. -/
lemma levelSet_def (ν : Measure ℕ) (k : ℕ) :
    levelSet ν k = {n : ℕ | 1 ≤ n ∧ charLevel ν n = k} := by
  rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
theorem mem_levelSet_iff {ν : Measure ℕ} {k n : ℕ} :
    n ∈ levelSet ν k ↔ 1 ≤ n ∧ charLevel ν n = k := by
  rfl

/-- Minimal sample index `n_k = ⌈exp(R(k))⌉₊` associated with level `k`. -/
noncomputable def firstIndex (ν : Measure ℕ) (k : ℕ) : ℕ :=
  Nat.ceil (Real.exp (cumLogTail ν k))

/-- Definitional unfolding of `firstIndex`. -/
lemma firstIndex_def (ν : Measure ℕ) (k : ℕ) :
    firstIndex ν k = Nat.ceil (Real.exp (cumLogTail ν k)) := by
  rfl

/-- At `k = 0`, `firstIndex ν 0 = 1` for any probability measure `ν` on `ℕ`. -/
@[simp, grind =]
theorem firstIndex_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    firstIndex ν 0 = 1 := by
  simp [firstIndex]

/-- Every `firstIndex ν k` is at least `1`. -/
theorem firstIndex_pos (ν : Measure ℕ) (k : ℕ) :
    1 ≤ firstIndex ν k :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.exp_pos (cumLogTail ν k)))

end Definitions

section TailHazardAndCharLevel

/-- Positive singleton real mass `0 < ν.real {i}` under full support on `ℕ`. -/
theorem measureReal_singleton_pos {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (i : ℕ) :
    0 < ν.real {i} :=
  ENNReal.toReal_pos (hpos i) (measure_ne_top ν {i})

/-- Strict positivity `0 < ν.real (Set.Ici n)` of every upper tail under full support on `ℕ`. -/
theorem measureReal_Ici_pos {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (n : ℕ) :
    0 < ν.real (Set.Ici n) :=
  (measureReal_singleton_pos hpos n).trans_le
    (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
      (measure_ne_top ν _))

/-- For `1 ≤ n`, the upper tail `ν.real (Set.Ici n)` is strictly less than `1`. -/
theorem measureReal_Ici_lt_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ν.real (Set.Ici n) < 1 := by
  have hsub : Set.Ici n ⊆ ({0} : Set ℕ)ᶜ := fun k hk h0 ↦ by
    have h0' : k = 0 := Set.mem_singleton_iff.mp h0
    have hk' : n ≤ k := Set.mem_Ici.mp hk
    omega
  have hle : ν.real (Set.Ici n) ≤ ν.real ({0} : Set ℕ)ᶜ :=
    measureReal_mono hsub (measure_ne_top ν _)
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 0)] at hle
  linarith [measureReal_singleton_pos hpos 0]

/-- Upper-tail decomposition `ν.real (Set.Ici n) = ν.real {n} + ν.real (Set.Ici (n + 1))`. -/
theorem measureReal_Ici_eq_add_succ (ν : Measure ℕ) [IsFiniteMeasure ν] (n : ℕ) :
    ν.real (Set.Ici n) = ν.real {n} + ν.real (Set.Ici (n + 1)) := by
  have hunion : Set.Ici n = ({n} : Set ℕ) ∪ Set.Ici (n + 1) := by
    ext k
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr (by simp))
    MeasurableSet.of_discrete]

/-- The real upper tail `ν.real (Set.Ici n)` tends to `0` as `n → ∞` for any finite measure on
`ℕ`. -/
theorem tendsto_measureReal_Ici_zero (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Tendsto (fun n : ℕ ↦ ν.real (Set.Ici n)) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici n) := fun _ _ hmn ↦ Set.Ici_subset_Ici.mpr hmn
  have hinter : (⋂ n : ℕ, Set.Ici n) = ∅ := by
    ext k
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨k + 1, by omega⟩
  have hmeas := tendsto_measure_iInter_atTop
    (fun n ↦ (MeasurableSet.of_discrete : MeasurableSet (Set.Ici n)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter, measure_empty] at hmeas
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas).trans (by simp)

/-- Identity `exp(-R(n)) = ν.real (Set.Ici n)` under positive singleton masses. -/
theorem exp_neg_cumLogTail {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (n : ℕ) :
    Real.exp (-cumLogTail ν n) = ν.real (Set.Ici n) := by
  rw [cumLogTail_def, neg_neg, Real.exp_log (measureReal_Ici_pos hpos n)]

/-- Reciprocal identity `exp(R(n)) = (ν.real (Set.Ici n))⁻¹` under positive singleton masses. -/
theorem exp_cumLogTail {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (n : ℕ) :
    Real.exp (cumLogTail ν n) = (ν.real (Set.Ici n))⁻¹ := by
  rw [← neg_neg (cumLogTail ν n), Real.exp_neg, exp_neg_cumLogTail hpos n]

/-- Nonnegativity `0 ≤ cumLogTail ν n` for any probability measure `ν` on `ℕ`. -/
theorem cumLogTail_nonneg (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    0 ≤ cumLogTail ν n := by
  rw [cumLogTail_def, neg_nonneg]
  exact Real.log_nonpos measureReal_nonneg measureReal_le_one

/-- Strict positivity `0 < cumLogTail ν n` for `1 ≤ n` under positive singleton masses. -/
theorem cumLogTail_pos {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < cumLogTail ν n := by
  rw [cumLogTail_def, neg_pos]
  exact Real.log_neg (measureReal_Ici_pos hpos n) (measureReal_Ici_lt_one hpos hn)

/-- Strict monotonicity of `cumLogTail ν` under positive singleton masses. -/
theorem strictMono_cumLogTail {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    StrictMono (cumLogTail ν) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hlt : ν.real (Set.Ici (n + 1)) < ν.real (Set.Ici n) := by
    rw [measureReal_Ici_eq_add_succ ν n]
    linarith [measureReal_singleton_pos hpos n]
  rw [cumLogTail_def, cumLogTail_def, neg_lt_neg_iff]
  exact Real.log_lt_log (measureReal_Ici_pos hpos (n + 1)) hlt

/-- Divergence `cumLogTail ν n → ∞` as `n → ∞` under positive singleton masses. -/
theorem tendsto_cumLogTail_atTop {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    Tendsto (cumLogTail ν) atTop atTop := by
  have hnhds : Tendsto (fun n : ℕ ↦ ν.real (Set.Ici n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_measureReal_Ici_zero ν,
      Eventually.of_forall fun n ↦ measureReal_Ici_pos hpos n⟩
  exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnhds)

/-- Strict positivity `0 < stepLogTail ν n` for `1 ≤ n` under positive singleton masses. -/
theorem stepLogTail_pos {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < stepLogTail ν n := by
  rw [stepLogTail_def, sub_pos]
  exact strictMono_cumLogTail hpos (Nat.sub_one_lt_of_le hn le_rfl)

/-- Nonnegativity `0 ≤ stepLogTail ν n` for all `n : ℕ` under positive singleton masses. -/
theorem stepLogTail_nonneg {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (n : ℕ) :
    0 ≤ stepLogTail ν n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (stepLogTail_pos hpos (Nat.one_le_iff_ne_zero.mpr hn)).le

/-- Telescoping difference identity `cumLogTail ν n - cumLogTail ν m = ∑ k ∈ Icc (m + 1) n, r(k)`
for `m ≤ n`. -/
theorem cumLogTail_sub_cumLogTail_eq_sum (ν : Measure ℕ) {m n : ℕ} (hmn : m ≤ n) :
    cumLogTail ν n - cumLogTail ν m = ∑ k ∈ Finset.Icc (m + 1) n, stepLogTail ν k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hmk), ← ih, stepLogTail_succ]
    ring

/-- Prefix telescoping identity `∑ k ∈ Finset.Icc 1 n, stepLogTail ν k = cumLogTail ν n`. -/
theorem sum_Icc_stepLogTail_eq_cumLogTail (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, stepLogTail ν k = cumLogTail ν n := by
  rw [← cumLogTail_sub_cumLogTail_eq_sum ν (Nat.zero_le n), cumLogTail_zero, sub_zero]

/-- Equivalence `Monotone (stepLogTail ν) ↔ MonotoneOn (stepLogTail ν) (Set.Ici 1)` under
positive singleton masses, since `stepLogTail ν 0 = 0` and `0 < stepLogTail ν k` for `k ≥ 1`. -/
theorem monotone_stepLogTail_iff_monotoneOn {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    Monotone (stepLogTail ν) ↔ MonotoneOn (stepLogTail ν) (Set.Ici 1) := by
  refine ⟨fun h ↦ h.monotoneOn _, fun h a b hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [stepLogTail_zero]
    exact stepLogTail_nonneg hpos b
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    exact h ha1 (ha1.trans hab) hab

/-- Any step hazard `stepLogTail ν` that is monotonic on `[1, ∞)` (either non-decreasing or
non-increasing) and diverges to `∞` must be non-decreasing on all of `ℕ`. -/
theorem monotone_stepLogTail_of_monotoneOn_or_antitoneOn_of_tendsto {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : MonotoneOn (stepLogTail ν) (Set.Ici 1) ∨ AntitoneOn (stepLogTail ν) (Set.Ici 1))
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    Monotone (stepLogTail ν) := by
  rcases hmono with hinc | hdec
  · exact (monotone_stepLogTail_iff_monotoneOn hpos).mpr hinc
  · exfalso
    obtain ⟨n, hn1, hgt⟩ :=
      ((eventually_ge_atTop 1).and (htend.eventually_gt_atTop (stepLogTail ν 1))).exists
    have hle : stepLogTail ν n ≤ stepLogTail ν 1 :=
      hdec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn1) hn1
    linarith

/-- Sharp monotonicity sandwich for `cumLogTail ν b - cumLogTail ν a` (`a ≤ b`) when
`stepLogTail ν` is non-decreasing. -/
theorem mul_stepLogTail_succ_le_cumLogTail_sub_and_le {ν : Measure ℕ}
    (hmono : Monotone (stepLogTail ν)) {a b : ℕ} (hab : a ≤ b) :
    ((b : ℝ) - (a : ℝ)) * stepLogTail ν (a + 1) ≤ cumLogTail ν b - cumLogTail ν a ∧
      cumLogTail ν b - cumLogTail ν a ≤ ((b : ℝ) - (a : ℝ)) * stepLogTail ν b := by
  rw [cumLogTail_sub_cumLogTail_eq_sum ν hab]
  have hcard : ((Finset.Icc (a + 1) b).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Nat.card_Icc, show b + 1 - (a + 1) = b - a by omega, Nat.cast_sub hab]
  constructor
  · calc ((b : ℝ) - (a : ℝ)) * stepLogTail ν (a + 1)
        = ∑ _j ∈ Finset.Icc (a + 1) b, stepLogTail ν (a + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.Icc (a + 1) b, stepLogTail ν j :=
            Finset.sum_le_sum fun j hj ↦ hmono (Finset.mem_Icc.mp hj).1
  · calc ∑ j ∈ Finset.Icc (a + 1) b, stepLogTail ν j
        ≤ ∑ _j ∈ Finset.Icc (a + 1) b, stepLogTail ν b :=
            Finset.sum_le_sum fun j hj ↦ hmono (Finset.mem_Icc.mp hj).2
      _ = ((b : ℝ) - (a : ℝ)) * stepLogTail ν b := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Monotonicity sandwich `(l - 1) * r(k + 1) ≤ R(k + l) - R(k + 1) ≤ (l - 1) * r(k + l)`
for `1 ≤ l` when `stepLogTail ν` is non-decreasing. -/
theorem mul_stepLogTail_le_cumLogTail_sub_and_le {ν : Measure ℕ}
    (hmono : Monotone (stepLogTail ν)) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (l - 1 : ℝ) * stepLogTail ν (k + 1) ≤ cumLogTail ν (k + l) - cumLogTail ν (k + 1) ∧
      cumLogTail ν (k + l) - cumLogTail ν (k + 1) ≤ (l - 1 : ℝ) * stepLogTail ν (k + l) := by
  obtain ⟨hlo, hhi⟩ :=
    mul_stepLogTail_succ_le_cumLogTail_sub_and_le hmono (show k + 1 ≤ k + l by omega)
  have hdiff : ((k + l : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by push_cast; ring
  rw [hdiff] at hlo hhi
  have hnonneg : 0 ≤ (l : ℝ) - 1 := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left (hmono (Nat.le_succ (k + 1))) hnonneg).trans hlo, hhi⟩

/-- Under `Monotone (stepLogTail ν)` and `1 ≤ l`, summability of
`exp(-cumLogTail ν (k + l) + cumLogTail ν (k + 1))` is equivalent to summability of
`exp(-(l - 1) * stepLogTail ν k)`. -/
theorem summable_exp_neg_cumLogTail_add_iff {ν : Measure ℕ}
    (hmono : Monotone (stepLogTail ν)) {l : ℕ} (hl : 1 ≤ l) :
    Summable (fun k : ℕ ↦ Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1))) ↔
      Summable (fun k : ℕ ↦ Real.exp (-(l - 1 : ℝ) * stepLogTail ν k)) := by
  constructor
  · intro hsum
    rw [← summable_nat_add_iff l]
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hsum
    have hhi := (mul_stepLogTail_le_cumLogTail_sub_and_le hmono k hl).2
    exact Real.exp_le_exp.mpr (by linarith)
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr hsum)
    have hlo := (mul_stepLogTail_le_cumLogTail_sub_and_le hmono k hl).1
    exact Real.exp_le_exp.mpr (by linarith)

private lemma nonempty_and_bddAbove_charLevel_set (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    ({k : ℕ | (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k)}).Nonempty ∧
      BddAbove {k : ℕ | (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k)} := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · have hIci : Set.Ici (0 : ℕ) = Set.univ := by ext k; simp
    simp only [Set.mem_ofPred_eq, hIci, probReal_univ]
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg (α := ℝ) n)
  · have hpos_inv : 0 < (1 : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    obtain ⟨K, hK⟩ :=
      ((tendsto_measureReal_Ici_zero ν).eventually (gt_mem_nhds hpos_inv)).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra! hlt
    have hk_mem : (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k) := hk
    linarith [hk_mem, hK k hlt.le]

/-- For `1 ≤ n`, `charLevel ν n` is the greatest element of
`{k : ℕ | 1 / n ≤ ν.real (Set.Ici k)}`. -/
theorem isGreatest_charLevel (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k)} (charLevel ν n) := by
  obtain ⟨hne, hbdd⟩ := nonempty_and_bddAbove_charLevel_set ν hn
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hk ↦ le_csSup hbdd hk⟩

/-- Exact characterization `charLevel ν n = k ↔ exp(R(k)) ≤ n ∧ n < exp(R(k + 1))` for `1 ≤ n`. -/
theorem charLevel_eq_iff {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} :
    charLevel ν n = k ↔
      Real.exp (cumLogTail ν k) ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp (cumLogTail ν (k + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : 0 < ν.real (Set.Ici k) := measureReal_Ici_pos hpos k
  have hk1_pos : 0 < ν.real (Set.Ici (k + 1)) := measureReal_Ici_pos hpos (k + 1)
  have hgreat := isGreatest_charLevel ν hn
  have hmem_iff : ∀ m : ℕ, 0 < ν.real (Set.Ici m) →
      ((1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici m) ↔ (ν.real (Set.Ici m))⁻¹ ≤ (n : ℝ)) := by
    intro m hm
    rw [one_div, inv_le_comm₀ hn_pos hm]
  rw [exp_cumLogTail hpos k, exp_cumLogTail hpos (k + 1)]
  constructor
  · rintro rfl
    refine ⟨(hmem_iff _ hk_pos).mp hgreat.1, ?_⟩
    by_contra! hle
    have habs : charLevel ν n + 1 ≤ charLevel ν n :=
      hgreat.2 ((hmem_iff _ hk1_pos).mpr hle)
    omega
  · rintro ⟨hlo, hhi⟩
    have hmem : (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici k) := (hmem_iff k hk_pos).mpr hlo
    have hnot : ¬ ((1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici (k + 1))) := by
      rw [hmem_iff (k + 1) hk1_pos]
      exact not_le.mpr hhi
    refine le_antisymm ?_ (hgreat.2 hmem)
    by_contra! hgt
    exact hnot (hgreat.1.trans (measureReal_mono (Set.Ici_subset_Ici.mpr hgt) (measure_ne_top ν _)))

/-- At `n = 1`, `charLevel ν 1 = 0` under positive singleton masses. -/
theorem charLevel_one_eq_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    charLevel ν 1 = 0 := by
  rw [charLevel_eq_iff hpos le_rfl]
  simp only [cumLogTail_zero, Real.exp_zero, Nat.cast_one, le_refl, true_and]
  exact Real.one_lt_exp_iff.mpr (cumLogTail_pos hpos le_rfl)

/-- Monotonicity of `charLevel ν` on `Set.Ici 1`. -/
theorem monotoneOn_charLevel (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MonotoneOn (charLevel ν) (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm_great := isGreatest_charLevel ν hm
  have hn_great := isGreatest_charLevel ν hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact hn_great.2 ((one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr hmn)).trans hm_great.1)

/-- Divergence `charLevel ν n → ∞` as `n → ∞` under positive singleton masses. -/
theorem tendsto_charLevel_atTop {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    Tendsto (charLevel ν) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun K ↦ ⟨firstIndex ν K, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (firstIndex_pos ν K).trans hn
  have hK_pos : 0 < ν.real (Set.Ici K) := measureReal_Ici_pos hpos K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp_le : (ν.real (Set.Ici K))⁻¹ ≤ (n : ℝ) := by
    rw [← exp_cumLogTail hpos K]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hmem : (1 : ℝ) / (n : ℝ) ≤ ν.real (Set.Ici K) := by
    rw [one_div, inv_le_comm₀ hn_pos hK_pos]
    exact hexp_le
  exact (isGreatest_charLevel ν hn1).2 hmem

/-- Representation of `levelSet ν k` as the preimage of the real half-open interval
`Set.Ico (Real.exp (cumLogTail ν k)) (Real.exp (cumLogTail ν (k + 1)))` under `Nat.cast`. -/
theorem levelSet_eq_Ico_real {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (k : ℕ) :
    levelSet ν k =
      (Nat.cast : ℕ → ℝ) ⁻¹'
        Set.Ico (Real.exp (cumLogTail ν k)) (Real.exp (cumLogTail ν (k + 1))) := by
  ext n
  simp only [mem_levelSet_iff, Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro ⟨hn1, hchar⟩
    exact (charLevel_eq_iff hpos hn1).mp hchar
  · rintro ⟨hlo, hhi⟩
    have hn1 : 1 ≤ n := Nat.one_le_cast.mp
      ((Real.one_le_exp (cumLogTail_nonneg ν k)).trans hlo)
    exact ⟨hn1, (charLevel_eq_iff hpos hn1).mpr ⟨hlo, hhi⟩⟩

/-- Pointwise exponential sandwich characterization of `n ∈ levelSet ν k`. -/
theorem mem_levelSet_iff_exp {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {k n : ℕ} :
    n ∈ levelSet ν k ↔
      Real.exp (cumLogTail ν k) ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp (cumLogTail ν (k + 1)) := by
  rw [levelSet_eq_Ico_real hpos k]
  rfl

/-- Exact discrete interval identity
`levelSet ν k = ↑(Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)))`. -/
theorem levelSet_eq_coe_Ico_firstIndex {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (k : ℕ) :
    levelSet ν k = ↑(Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))) := by
  ext n
  rw [mem_levelSet_iff_exp hpos, Finset.mem_coe, Finset.mem_Ico, firstIndex_def, firstIndex_def,
    Nat.ceil_le, Nat.lt_ceil]

/-- Finiteness of every level block `levelSet ν k` under positive singleton masses. -/
theorem finite_levelSet {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (k : ℕ) :
    (levelSet ν k).Finite := by
  rw [levelSet_eq_coe_Ico_firstIndex hpos k]
  exact Finset.finite_toSet _

/-- Monotonicity of `firstIndex ν` under positive singleton masses. -/
theorem monotone_firstIndex {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    Monotone (firstIndex ν) := fun _ _ hab ↦
  Nat.ceil_mono (Real.exp_le_exp.mpr ((strictMono_cumLogTail hpos).monotone hab))

/-- Divergence `firstIndex ν k → ∞` as `k → ∞` under positive singleton masses. -/
theorem tendsto_firstIndex_atTop {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) :
    Tendsto (firstIndex ν) atTop atTop := by
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (cumLogTail ν k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_cumLogTail_atTop hpos)
  refine tendsto_atTop_atTop.mpr fun N ↦ ?_
  obtain ⟨K, hK⟩ := (hexp.eventually_ge_atTop (N : ℝ)).exists_forall_of_atTop
  exact ⟨K, fun k hk ↦ Nat.cast_le.mp ((hK k hk).trans (Nat.le_ceil _))⟩

/-- Whenever `1 ≤ exp(R(k + 1)) - exp(R(k))`, `charLevel ν (firstIndex ν k) = k`. -/
theorem charLevel_firstIndex_eq {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {k : ℕ}
    (hgap : 1 ≤ Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k)) :
    charLevel ν (firstIndex ν k) = k := by
  rw [charLevel_eq_iff hpos (firstIndex_pos ν k)]
  have hceil : (firstIndex ν k : ℝ) < Real.exp (cumLogTail ν k) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  exact ⟨Nat.le_ceil _, by linarith⟩

/-- Whenever `1 ≤ exp(R(k + 1)) - exp(R(k))`, `firstIndex ν k` is the least element of
`levelSet ν k`. -/
theorem isLeast_levelSet_firstIndex {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {k : ℕ}
    (hgap : 1 ≤ Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k)) :
    IsLeast (levelSet ν k) (firstIndex ν k) := by
  refine ⟨⟨firstIndex_pos ν k, charLevel_firstIndex_eq hpos hgap⟩, fun n hn ↦ ?_⟩
  rw [levelSet_eq_coe_Ico_firstIndex hpos k, Finset.mem_coe, Finset.mem_Ico] at hn
  exact hn.1

/-- If `stepLogTail ν k ≥ c` eventually for some `c > 0`, then eventually
`1 ≤ exp(R(k + 1)) - exp(R(k))`. -/
theorem eventually_one_le_exp_cumLogTail_succ_sub_of_eventually_pos_le_stepLogTail {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ stepLogTail ν k) :
    ∀ᶠ k in atTop, 1 ≤ Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k) := by
  obtain ⟨c, hc_pos, hev⟩ := hc
  have hexp_top : Tendsto (fun k : ℕ ↦ Real.exp (cumLogTail ν k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_cumLogTail_atTop hpos)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hev,
    hexp_top.eventually_ge_atTop c⁻¹] with k hstep hexp_ge
  have hfactor :
      Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k) =
        Real.exp (cumLogTail ν k) * (Real.exp (stepLogTail ν (k + 1)) - 1) := by
    rw [show cumLogTail ν (k + 1) = cumLogTail ν k + stepLogTail ν (k + 1) by
      rw [stepLogTail_succ]; ring, Real.exp_add]
    ring
  have hc_le : c ≤ Real.exp (stepLogTail ν (k + 1)) - 1 := by
    linarith [Real.add_one_le_exp c, Real.exp_le_exp.mpr hstep]
  rw [hfactor]
  calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc_pos.ne').symm
    _ ≤ Real.exp (cumLogTail ν k) * (Real.exp (stepLogTail ν (k + 1)) - 1) :=
          mul_le_mul hexp_ge hc_le hc_pos.le (Real.exp_pos _).le

/-- If `stepLogTail ν k → ∞`, then eventually `1 ≤ exp(R(k + 1)) - exp(R(k))`. -/
theorem eventually_one_le_exp_cumLogTail_succ_sub_of_tendsto_stepLogTail {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    ∀ᶠ k in atTop, 1 ≤ Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k) :=
  eventually_one_le_exp_cumLogTail_succ_sub_of_eventually_pos_le_stepLogTail hpos
    ⟨1, zero_lt_one, htend.eventually_ge_atTop 1⟩

/-- Telescoping block-sum identity partitioning `Finset.Ico 1 (firstIndex ν K)` into the disjoint
level intervals `Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))` for `k < K`. -/
theorem sum_range_sum_Ico_firstIndex {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), f n =
      ∑ n ∈ Finset.Ico 1 (firstIndex ν K), f n := by
  have hmono := monotone_firstIndex hpos
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ firstIndex ν K := (firstIndex_zero ν) ▸ hmono (Nat.zero_le K)
    exact Finset.sum_Ico_consecutive f h1 (hmono (Nat.le_succ K))

/-- For any nonnegative sequence `f : ℕ → ℝ`, summability of `n ↦ f (n + 1)` is equivalent to
summability of the level-block sums `k ↦ ∑ n ∈ Ico (firstIndex ν k) (firstIndex ν (k + 1)), f n`. -/
theorem summable_iff_summable_sum_Ico_firstIndex {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) :
    Summable (fun n : ℕ ↦ f (n + 1)) ↔
      Summable (fun k : ℕ ↦ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), f n) := by
  let B : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), f n
  have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun _ ↦ Finset.sum_nonneg fun n _ ↦ hf n
  have hshift : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Ico 1 N, f n = ∑ m ∈ Finset.range (N - 1), f (m + 1) := by
    intro N hN
    have hmap : Finset.Ico 1 N =
        (Finset.range (N - 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hx1, hxN⟩ ↦ ⟨x - 1, by omega, by omega⟩,
        fun ⟨m, hm, hmx⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hmap, Finset.sum_map]
    rfl
  constructor
  · intro hsum
    refine summable_of_sum_range_le (c := ∑' m : ℕ, f (m + 1)) hB_nn fun K ↦ ?_
    change ∑ k ∈ Finset.range K, B k ≤ ∑' m : ℕ, f (m + 1)
    rw [sum_range_sum_Ico_firstIndex hpos f K, hshift (firstIndex ν K) (firstIndex_pos ν K)]
    exact hsum.sum_le_tsum _ fun m _ ↦ hf (m + 1)
  · intro hsum
    refine summable_of_sum_range_le (c := ∑' k : ℕ, B k) (fun m ↦ hf (m + 1)) fun M ↦ ?_
    obtain ⟨K, hK⟩ := ((tendsto_firstIndex_atTop hpos).eventually_ge_atTop (M + 1)).exists
    have hsub : Finset.range M ⊆ Finset.range (firstIndex ν K - 1) := Finset.range_mono (by omega)
    calc ∑ m ∈ Finset.range M, f (m + 1)
        ≤ ∑ m ∈ Finset.range (firstIndex ν K - 1), f (m + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf (m + 1)
      _ = ∑ n ∈ Finset.Ico 1 (firstIndex ν K), f n :=
          (hshift (firstIndex ν K) (firstIndex_pos ν K)).symm
      _ = ∑ k ∈ Finset.range K, B k := (sum_range_sum_Ico_firstIndex hpos f K).symm
      _ ≤ ∑' k : ℕ, B k := hsum.sum_le_tsum _ fun k _ ↦ hB_nn k

end TailHazardAndCharLevel

section ERealAndZeroOneLaws

/-- For an integer sequence `u : ℕ → ℤ`, `limsup ((u n : ℝ) : EReal) = ((m : ℝ) : EReal)` holds if
and only if `u n ≤ m` eventually and `m ≤ u n` frequently. -/
theorem ereal_limsup_intCast_eq_coe_iff_le (u : ℕ → ℤ) (m : ℤ) :
    Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop = ((m : ℝ) : EReal) ↔
      (∀ᶠ n in atTop, u n ≤ m) ∧ (∃ᶠ n in atTop, m ≤ u n) := by
  constructor
  · intro h
    have hlt_up : Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop <
        (((m : ℝ) + 1 / 2 : ℝ) : EReal) := by
      rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hlt_lo : (((m : ℝ) - 1 / 2 : ℝ) : EReal) <
        Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop := by
      rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    refine ⟨(Filter.eventually_lt_of_limsup_lt hlt_up).mono fun n hn ↦ ?_,
      (Filter.frequently_lt_of_lt_limsup (hu := by isBoundedDefault) hlt_lo).mono fun n hn ↦ ?_⟩
    · have hreal : (u n : ℝ) < (m : ℝ) + 1 / 2 := EReal.coe_lt_coe_iff.mp hn
      by_contra! hgt
      have hge1 : (m : ℝ) + 1 ≤ (u n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
    · have hreal : (m : ℝ) - 1 / 2 < (u n : ℝ) := EReal.coe_lt_coe_iff.mp hn
      by_contra! hlt
      have hle1 : (u n : ℝ) ≤ (m : ℝ) - 1 := by
        have : u n ≤ m - 1 := by omega
        exact_mod_cast this
      linarith
  · rintro ⟨hev, hfreq⟩
    refine le_antisymm ?_ ?_
    · exact Filter.limsup_le_of_le
        (h := hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr hn))
    · exact Filter.le_limsup_of_frequently_le
        (hu := hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr hn))

/-- For an integer sequence `u : ℕ → ℤ`, `limsup ((u n : ℝ) : EReal) = ((m : ℝ) : EReal)` holds if
and only if `u n ≤ m` eventually and `u n = m` frequently. -/
theorem ereal_limsup_intCast_eq_coe_iff (u : ℕ → ℤ) (m : ℤ) :
    Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop = ((m : ℝ) : EReal) ↔
      (∀ᶠ n in atTop, u n ≤ m) ∧ (∃ᶠ n in atTop, u n = m) := by
  rw [ereal_limsup_intCast_eq_coe_iff_le]
  exact ⟨fun ⟨hev, hfreq⟩ ↦
      ⟨hev, (hfreq.and_eventually hev).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩,
    fun ⟨hev, hfreq⟩ ↦ ⟨hev, hfreq.mono fun _ h ↦ h.symm.le⟩⟩

/-- For an integer sequence `u : ℕ → ℤ`, `liminf ((u n : ℝ) : EReal) = ((m : ℝ) : EReal)` holds if
and only if `m ≤ u n` eventually and `u n ≤ m` frequently. -/
theorem ereal_liminf_intCast_eq_coe_iff_le (u : ℕ → ℤ) (m : ℤ) :
    Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop = ((m : ℝ) : EReal) ↔
      (∀ᶠ n in atTop, m ≤ u n) ∧ (∃ᶠ n in atTop, u n ≤ m) := by
  constructor
  · intro h
    have hgt_lo : (((m : ℝ) - 1 / 2 : ℝ) : EReal) <
        Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop := by
      rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hlt_up : Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop <
        (((m : ℝ) + 1 / 2 : ℝ) : EReal) := by
      rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    refine ⟨(Filter.eventually_lt_of_lt_liminf hgt_lo).mono fun n hn ↦ ?_,
      (Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hlt_up).mono fun n hn ↦ ?_⟩
    · have hreal : (m : ℝ) - 1 / 2 < (u n : ℝ) := EReal.coe_lt_coe_iff.mp hn
      by_contra! hlt
      have hle1 : (u n : ℝ) ≤ (m : ℝ) - 1 := by
        have : u n ≤ m - 1 := by omega
        exact_mod_cast this
      linarith
    · have hreal : (u n : ℝ) < (m : ℝ) + 1 / 2 := EReal.coe_lt_coe_iff.mp hn
      by_contra! hgt
      have hge1 : (m : ℝ) + 1 ≤ (u n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  · rintro ⟨hev, hfreq⟩
    refine le_antisymm ?_ ?_
    · exact Filter.liminf_le_of_frequently_le
        (hu := hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr hn))
    · exact Filter.le_liminf_of_le
        (h := hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr hn))

/-- For an integer sequence `u : ℕ → ℤ`, `liminf ((u n : ℝ) : EReal) = ((m : ℝ) : EReal)` holds if
and only if `m ≤ u n` eventually and `u n = m` frequently. -/
theorem ereal_liminf_intCast_eq_coe_iff (u : ℕ → ℤ) (m : ℤ) :
    Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop = ((m : ℝ) : EReal) ↔
      (∀ᶠ n in atTop, m ≤ u n) ∧ (∃ᶠ n in atTop, u n = m) := by
  rw [ereal_liminf_intCast_eq_coe_iff_le]
  exact ⟨fun ⟨hev, hfreq⟩ ↦
      ⟨hev, (hfreq.and_eventually hev).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩,
    fun ⟨hev, hfreq⟩ ↦ ⟨hev, hfreq.mono fun _ h ↦ h.le⟩⟩

/-- Exact upper-bound distribution formula `μ.real {ω | sampleMax ξ n ω ≤ k} = (1 - ν([k+1, ∞)))^n`
for an `IsIIDSample` sequence on `ℕ`. -/
theorem measureReal_sampleMax_le_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (n k : ℕ) :
    μ.real {ω : Ω | sampleMax ξ n ω ≤ k} = (1 - ν.real (Set.Ici (k + 1))) ^ n := by
  have hset : {ω : Ω | sampleMax ξ n ω ≤ k} = ⋂ i < n, ξ i ⁻¹' (Set.Ici (k + 1))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleMax_le_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_Ici]
    exact forall₂_congr fun _ _ ↦ by omega
  rw [hset]
  exact hξ.measureReal_iInter_preimage_compl_eq MeasurableSet.of_discrete n

/-- Exact integer-threshold distribution formula
`μ.real {ω | (sampleMax ξ n ω : ℤ) ≤ m} = (1 - ν {i | m < (i : ℤ)}) ^ n` for `1 ≤ n`. -/
theorem measureReal_intCast_sampleMax_le_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    μ.real {ω : Ω | (sampleMax ξ n ω : ℤ) ≤ m} =
      (1 - ν.real {i : ℕ | m < (i : ℤ)}) ^ n := by
  have hset :
      {ω : Ω | (sampleMax ξ n ω : ℤ) ≤ m} = ⋂ i < n, ξ i ⁻¹' ({j : ℕ | m < (j : ℤ)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, intCast_sampleMax_le_iff hn, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, not_lt]
  rw [hset]
  exact hξ.measureReal_iInter_preimage_compl_eq MeasurableSet.of_discrete n

private lemma sampleMax_coord_permReindex_eq_of_ge {π : Equiv.Perm ℕ} {N : ℕ}
    (hπ : ∀ k : ℕ, N ≤ k → π k = k) {n : ℕ} (hn : N ≤ n) (x : ℕ → ℕ) :
    sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n (TauCeti.Probability.permReindex π x) =
      sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n x := by
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
  · have hi_lt : i < n := Finset.mem_range.mp hi
    have hπi_lt : π i < n := by
      by_contra! hge
      have heq : π i = i := π.injective (hπ (π i) (hn.trans hge))
      omega
    exact Finset.le_sup (f := fun k ↦ x k) (Finset.mem_range.mpr hπi_lt)
  · have hj_lt : j < n := Finset.mem_range.mp hj
    have hsymm_lt : π.symm j < n := by
      by_contra! hge
      have hfix : π (π.symm j) = π.symm j := hπ (π.symm j) (hn.trans hge)
      rw [π.apply_symm_apply] at hfix
      omega
    have hle := Finset.le_sup (f := fun k ↦ x (π k)) (Finset.mem_range.mpr hsymm_lt)
    change x j ≤ (Finset.range n).sup (fun k ↦ x (π k))
    simpa only [Equiv.apply_symm_apply] using hle

/-- Path-space measurability in `exchangeableSigma ℕ` of any `Frequently` event depending at step
`n` only on `n` and the coordinate partial maximum `sampleMax`. -/
theorem measurableSet_exchangeableSigma_frequently_sampleMax (P : ℕ → ℕ → Prop) :
    MeasurableSet[TauCeti.Probability.exchangeableSigma ℕ]
      {x : ℕ → ℕ | ∃ᶠ n in atTop, P n (sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n x)} := by
  let coord : ℕ → (ℕ → ℕ) → ℕ := fun i p ↦ p i
  let E : ℕ → Set (ℕ → ℕ) := fun n ↦ sampleMax coord n ⁻¹' {m : ℕ | P n m}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    MeasurableSet.of_discrete.preimage (measurable_sampleMax (fun i ↦ measurable_pi_apply i) n)
  have hset : {x : ℕ → ℕ | ∃ᶠ n in atTop, P n (sampleMax coord n x)} = Filter.limsup E atTop := by
    ext x
    change (∃ᶠ n in atTop, x ∈ E n) ↔ x ∈ Filter.limsup E atTop
    exact mem_limsup_iff_frequently_mem.symm
  have hs_meas : MeasurableSet {x : ℕ → ℕ | ∃ᶠ n in atTop, P n (sampleMax coord n x)} := by
    rw [hset, limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦ hE_meas n
  refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex hs_meas
    fun π hπ ↦ ?_
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hπ
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact frequently_congr ((eventually_ge_atTop N).mono fun n hn ↦ by
    rw [sampleMax_coord_permReindex_eq_of_ge hN hn x])

/-- Hewitt–Savage zero-one law for any `Frequently` predicate of `(n, sampleMax ξ n ω)` of an
`IsIIDSample` sequence on `ℕ`. -/
theorem measure_frequently_sampleMax_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (P : ℕ → ℕ → Prop) :
    μ {ω : Ω | ∃ᶠ n in atTop, P n (sampleMax ξ n ω)} = 0 ∨
      μ {ω : Ω | ∃ᶠ n in atTop, P n (sampleMax ξ n ω)} = 1 := by
  let s : Set (ℕ → ℕ) :=
    {x : ℕ → ℕ | ∃ᶠ n in atTop, P n (sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n x)}
  have hs : MeasurableSet[TauCeti.Probability.exchangeableSigma ℕ] s :=
    measurableSet_exchangeableSigma_frequently_sampleMax P
  have hs_meas : MeasurableSet s := TauCeti.Probability.exchangeableSigma_le s hs
  have h01 := TauCeti.Probability.hewittSavage_trivial_of_iIndep hξ.iIndepFun
    (fun i ↦ hξ.identDistrib i 0) hs
  have hΦ : Measurable (fun ω i ↦ ξ i ω) := Measurable.of_eval hξ.measurable
  rw [TauCeti.Probability.pathLaw_def, Measure.map_apply hΦ hs_meas] at h01
  exact h01

/-- Hewitt–Savage zero-one law for `{ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = a_n + l}`. -/
theorem measure_frequently_sampleMax_sub_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (l : ℤ) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 0 ∨
      μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 :=
  measure_frequently_sampleMax_eq_zero_or_one hξ
    (fun n m ↦ (m : ℤ) = (charLevel ν n : ℤ) + l)

/-- Hewitt–Savage zero-one law for `{ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ a_n + l}`. -/
theorem measure_frequently_sampleMax_le_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (l : ℤ) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) + l} = 0 ∨
      μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) + l} = 1 :=
  measure_frequently_sampleMax_eq_zero_or_one hξ
    (fun n m ↦ (m : ℤ) ≤ (charLevel ν n : ℤ) + l)

end ERealAndZeroOneLaws

section Section2LemmasPart1

/-- Set-theoretic identity identifying `⋂ n ≥ 1, ⋃ k ≥ n, A k` with `Filter.limsup A atTop`. -/
theorem iInter_Ici_one_iUnion_ge_eq_limsup {Ω : Type*} (A : ℕ → Set Ω) :
    (⋂ n ≥ 1, ⋃ k ≥ n, A k) = Filter.limsup A atTop := by
  rw [limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion]
  ext ω
  simp only [Set.mem_iInter, Set.mem_iUnion]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨k, _, hω⟩ := h 1 le_rfl
    exact ⟨k, Nat.zero_le k, hω⟩
  · exact h n (Nat.one_le_iff_ne_zero.mpr hn)

/-- First Borel–Cantelli lemma for `1`-indexed event sequences: if `∑_{n ≥ 1} μ.real (A n) < ∞`,
then `μ (Filter.limsup A atTop) = 0`. -/
theorem lemma1_borel_cantelli_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) :
    μ (Filter.limsup A atTop) = 0 :=
  ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal
    ((summable_nat_add_iff 1).mp hsum)

/-- Reindexing identity `∑ j ∈ Icc 1 n, f j = ∑ i ∈ range n, f (i + 1)`. -/
lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ i ∈ Finset.range n, f (i + 1) := by
  have hmap : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hx1, hxn⟩ ↦ ⟨x - 1, by omega, by omega⟩,
      fun ⟨i, hi, hix⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hmap, Finset.sum_map]
  rfl

private lemma limsup_shift_one {Ω : Type*} (A : ℕ → Set Ω) :
    Filter.limsup (fun k : ℕ ↦ A (k + 1)) atTop = Filter.limsup A atTop := by
  ext ω
  rw [mem_limsup_iff_frequently_mem, mem_limsup_iff_frequently_mem,
    Nat.frequently_atTop_iff_infinite, Nat.frequently_atTop_iff_infinite]
  refine ⟨fun h ↦ (h.image ((add_left_injective 1).injOn)).mono fun _ hx ↦ ?_,
    fun h ↦ ((h.sdiff (Set.finite_singleton 0)).preimage
      (fun y hy ↦ by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hy
        exact ⟨y - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hy.2)⟩)).mono
      fun k hk ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hx
    exact hk
  · simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk
    exact hk.1

/-- Kochen–Stone lower bound for `1`-indexed event sequences: if `∑_{n ≥ 1} μ.real (A n) = ∞` and
the `EReal` `liminf` of the prefix correlation inverse ratio is at most `K` (`0 < K`), then
`1 / K ≤ μ.real (Filter.limsup A atTop)`. -/
theorem lemma1_kochen_stone_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ℕ → Set Ω} (hA : ∀ n : ℕ, 1 ≤ n → MeasurableSet (A n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) {K : ℝ} (hK : 0 < K)
    (hliminf : Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (A j)) ^ 2 : ℝ) : EReal)) atTop ≤ (K : EReal)) :
    1 / K ≤ μ.real (Filter.limsup A atTop) := by
  let E : ℕ → Set Ω := fun k ↦ A (k + 1)
  have hE : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ hA (k + 1) (Nat.succ_pos k)
  let M : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, μ.real (E i)
  let V : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, μ.real (E i ∩ E j)
  have hM_eq : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, μ.real (A j) = M n := fun n ↦
    sum_Icc_one_eq_sum_range (fun j ↦ μ.real (A j)) n
  have hV_eq : ∀ n : ℕ,
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k) = V n := fun n ↦ by
    rw [sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦
      sum_Icc_one_eq_sum_range (fun k ↦ μ.real (A (i + 1) ∩ A k)) n
  have hM_top : Tendsto M atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hdiag : ∀ n : ℕ, M n ≤ V n := fun n ↦ by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simpa only [Set.inter_self] using
      Finset.single_le_sum (f := fun j ↦ μ.real (E i ∩ E j)) (fun _ _ ↦ measureReal_nonneg) hi
  have hbound_r : ∀ r : ℕ, (K + 1 / ((r : ℝ) + 1))⁻¹ ≤
      Filter.limsup (ProbabilityTheory.prefixCorrelationRatio μ E) atTop := fun r ↦ by
    set ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hliminf' :
        Filter.liminf (fun n : ℕ ↦ ((V n / (M n) ^ 2 : ℝ) : EReal)) atTop ≤ (K : EReal) := by
      simpa only [← hV_eq, ← hM_eq] using hliminf
    have hlt : Filter.liminf (fun n : ℕ ↦ ((V n / (M n) ^ 2 : ℝ) : EReal)) atTop <
        ((K + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hliminf' (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hfreq := (Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hlt).and_eventually
      (hM_top.eventually_gt_atTop 0)
    refine Filter.le_limsup_of_frequently_le ?_
      (ProbabilityTheory.isBoundedUnder_le_prefixCorrelationRatio μ hE)
    refine hfreq.mono fun n ⟨hn_lt, hMn_pos⟩ ↦ ?_
    have hVn_pos : 0 < V n := hMn_pos.trans_le (hdiag n)
    have hrat_pos : 0 < V n / (M n) ^ 2 := div_pos hVn_pos (sq_pos_of_pos hMn_pos)
    have hrat_lt : V n / (M n) ^ 2 < K + ε := EReal.coe_lt_coe_iff.mp hn_lt
    have hinv_le : (K + ε)⁻¹ ≤ (V n / (M n) ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) hrat_pos).mpr hrat_lt.le
    simpa only [ProbabilityTheory.prefixCorrelationRatio_def, inv_div] using hinv_le
  have hlim_r : Tendsto (fun r : ℕ ↦ (K + 1 / ((r : ℝ) + 1))⁻¹) atTop (𝓝 (1 / K)) := by
    have h0 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hK0 : K + 0 ≠ 0 := by linarith
    simpa only [add_zero, one_div] using ((tendsto_const_nhds (x := K)).add h0).inv₀ hK0
  have hks := ProbabilityTheory.limsup_prefixCorrelationRatio_le_measureReal_limsup hE hdiv
  rw [limsup_shift_one A] at hks
  exact (le_of_tendsto hlim_r (Eventually.of_forall hbound_r)).trans hks

/-- Symmetric decomposition of the `1..n` pair-correlation double sum into twice the strict
upper-triangular sum plus the diagonal sum. -/
theorem sum_Icc_measureReal_inter_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : ℕ → Set Ω) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k) =
      2 * (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)) +
        ∑ k ∈ Finset.Icc 1 n, μ.real (A k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hIcc_eq_Ico : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    rw [Finset.sum_Icc_succ_top hm1]
    have hinner : ∀ j ∈ Finset.Icc 1 m,
        ∑ k ∈ Finset.Icc 1 (m + 1), μ.real (A j ∩ A k) =
          (∑ k ∈ Finset.Icc 1 m, μ.real (A j ∩ A k)) + μ.real (A j ∩ A (m + 1)) :=
      fun j _ ↦ Finset.sum_Icc_succ_top hm1 (fun k ↦ μ.real (A j ∩ A k))
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih,
      Finset.sum_Icc_succ_top hm1 (fun k ↦ μ.real (A (m + 1) ∩ A k)), Set.inter_self,
      Finset.sum_Icc_succ_top hm1 (fun k ↦ ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)),
      Finset.sum_Icc_succ_top hm1 (fun k ↦ μ.real (A k))]
    have hsymm :
        ∑ k ∈ Finset.Icc 1 m, μ.real (A (m + 1) ∩ A k) =
          ∑ j ∈ Finset.Ico 1 (m + 1), μ.real (A j ∩ A (m + 1)) := by
      rw [hIcc_eq_Ico]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Set.inter_comm]
    rw [hsymm, hIcc_eq_Ico]
    ring

/-- Bridge from an `EReal` `limsup` bound `S_{2,n} / S_{1,n}^2 ≤ K` (`K > 0`) and divergence of
`S_{1,n}` to the `liminf` hypothesis `doubleSum / S_{1,n}^2 ≤ 2 * K` of Lemma 1(ii). -/
theorem liminf_doubleSum_div_sq_le_two_mul_of_limsup_pairSum_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : ℕ → Set Ω}
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) {K : ℝ}
    (hlimsup : Filter.limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)) /
        (∑ k ∈ Finset.Icc 1 n, μ.real (A k)) ^ 2 : ℝ) : EReal)) atTop ≤ (K : EReal)) :
    Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (A j)) ^ 2 : ℝ) : EReal)) atTop ≤
      ((2 * K : ℝ) : EReal) := by
  let S₁ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, μ.real (A k)
  let S₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)
  let D : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)
  have hS₁_top : Tendsto S₁ atTop atTop := by
    have hEq : S₁ = fun n ↦ ∑ i ∈ Finset.range n, μ.real (A (i + 1)) :=
      funext fun n ↦ sum_Icc_one_eq_sum_range (fun j ↦ μ.real (A j)) n
    rw [hEq]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / S₁ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS₁_top
  have hle_r : ∀ r : ℕ,
      Filter.liminf (fun n : ℕ ↦ ((D n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop ≤
        ((2 * K + 1 / ((r : ℝ) + 1) : ℝ) : EReal) := fun r ↦ by
    set ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε4 : 0 < ε / 4 := by positivity
    have hε2 : 0 < ε / 2 := by positivity
    have hlt_sup : Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop <
        ((K + ε / 4 : ℝ) : EReal) :=
      lt_of_le_of_lt hlimsup (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev : ∀ᶠ n in atTop,
        ((D n / (S₁ n) ^ 2 : ℝ) : EReal) ≤ ((2 * K + ε : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_sup,
        hS₁_top.eventually_gt_atTop 0,
        hinv_zero.eventually (gt_mem_nhds hε2)] with n hn_sup hS₁_pos hn_inv
      have hS₂_lt : S₂ n / (S₁ n) ^ 2 < K + ε / 4 := EReal.coe_lt_coe_iff.mp hn_sup
      have hS₁_ne : S₁ n ≠ 0 := hS₁_pos.ne'
      have hD_eq : D n / (S₁ n) ^ 2 = 2 * (S₂ n / (S₁ n) ^ 2) + 1 / S₁ n := by
        dsimp only [D, S₁, S₂]
        rw [sum_Icc_measureReal_inter_eq]
        field_simp [hS₁_ne]
      exact EReal.coe_le_coe_iff.mpr (by rw [hD_eq]; linarith)
    exact (Filter.liminf_le_limsup).trans (Filter.limsup_le_of_le (h := hev))
  set z : EReal := Filter.liminf (fun n : ℕ ↦ ((D n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop
  rcases eq_or_ne z ⊥ with hbot | hnbot
  · rw [hbot]; exact bot_le
  rcases eq_or_ne z ⊤ with htop | hntop
  · exfalso
    have h0 := hle_r 0
    have h0' : z ≤ (((2 * K + 1 / ((0 : ℝ) + 1)) : ℝ) : EReal) := by simpa using h0
    rw [htop] at h0'
    exact (not_le_of_gt (EReal.coe_lt_top _)) h0'
  · have h_real : ∃ y : ℝ, (y : EReal) = z := by
      by_cases hb : z = ⊥
      · exact absurd hb hnbot
      · by_cases ht : z = ⊤
        · exact absurd ht hntop
        · exact ⟨z.toReal, EReal.coe_toReal ht hb⟩
    obtain ⟨y, hy⟩ := h_real
    rw [← hy, EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun r : ℕ ↦ 2 * K + 1 / ((r : ℝ) + 1)) atTop (𝓝 (2 * K)) := by
      have h0 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds (x := 2 * K)).add h0
    exact ge_of_tendsto hlim (Eventually.of_forall fun r ↦ EReal.coe_le_coe_iff.mp (hy ▸ hle_r r))

/-- Tail σ-algebra zero-one upgrade: if `η` is a mutually independent sequence of measurable random
variables, `Filter.limsup A atTop` is measurable with respect to the tail σ-algebra of `η`, and
the Kochen–Stone hypotheses hold, then `μ (Filter.limsup A atTop) = 1`. -/
theorem remark2_tail_zero_one {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {η : ℕ → Ω → E} (hη_indep : ProbabilityTheory.iIndepFun η μ)
    (hη_meas : ∀ n : ℕ, Measurable (η n)) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, 1 ≤ n → MeasurableSet (A n))
    (htail : MeasurableSet[Filter.limsup (fun n ↦ MeasurableSpace.comap (η n) inferInstance) atTop]
      (Filter.limsup A atTop))
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) {K : ℝ} (hK : 0 < K)
    (hliminf : Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (A j)) ^ 2 : ℝ) : EReal)) atTop ≤ (K : EReal)) :
    μ (Filter.limsup A atTop) = 1 := by
  have : IsProbabilityMeasure μ := hη_indep.isProbabilityMeasure
  have hpos : 0 < μ.real (Filter.limsup A atTop) :=
    (one_div_pos.mpr hK).trans_le (lemma1_kochen_stone_lower_bound hA hdiv hK hliminf)
  have hne0 : μ (Filter.limsup A atTop) ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos
  have h01 :=
    ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
      (m0 := mΩ) (fun n ↦ (hη_meas n).comap_le) hη_indep htail
  exact h01.resolve_left hne0

/-- Hewitt–Savage exchangeable σ-algebra zero-one upgrade: if `η` is an `IsIIDSample` sequence,
`Filter.limsup A atTop` is the preimage under `ω ↦ (i ↦ η i ω)` of an event in
`exchangeableSigma E`, and the Kochen–Stone hypotheses hold, then
`μ (Filter.limsup A atTop) = 1`. -/
theorem remark2_exchangeable_zero_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} {η : ℕ → Ω → E}
    (hη : ProbabilityTheory.IsIIDSample η ν μ) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, 1 ≤ n → MeasurableSet (A n)) {s : Set (ℕ → E)}
    (hs : MeasurableSet[TauCeti.Probability.exchangeableSigma E] s)
    (heq : Filter.limsup A atTop = (fun ω i ↦ η i ω) ⁻¹' s)
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) {K : ℝ} (hK : 0 < K)
    (hliminf : Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (A j)) ^ 2 : ℝ) : EReal)) atTop ≤ (K : EReal)) :
    μ (Filter.limsup A atTop) = 1 := by
  have : IsProbabilityMeasure μ := hη.isProbabilityMeasure_left
  have hpos : 0 < μ.real (Filter.limsup A atTop) :=
    (one_div_pos.mpr hK).trans_le (lemma1_kochen_stone_lower_bound hA hdiv hK hliminf)
  have hne0 : μ (Filter.limsup A atTop) ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos
  have hs_meas : MeasurableSet s := TauCeti.Probability.exchangeableSigma_le s hs
  have h01 := TauCeti.Probability.hewittSavage_trivial_of_iIndep hη.iIndepFun
    (fun i ↦ hη.identDistrib i 0) hs
  have hΦ : Measurable (fun ω i ↦ η i ω) := Measurable.of_eval hη.measurable
  rw [TauCeti.Probability.pathLaw_def, Measure.map_apply hΦ hs_meas, ← heq] at h01
  exact h01.resolve_left hne0

end Section2LemmasPart1

end Papers.arxiv_2503_20487
