module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2512_09940.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Formal Counterexamples for Source Statement Discrepancies

This module provides machine-checked counterexamples for the boundary-convention, monotonicity,
and hypothesis discrepancies in William Johnston, *Totalities of Infinite Sets*
(`arXiv:2512.09940v2`), documented in `Papers/arxiv_2512_09940/README.md`.

## Main declarations

- `Papers.arxiv_2512_09940.naiveHausdorffOuterMeasure_eq_zero`: setting `d_H(∅, T) = 0` for all
  `T : Set X` (Section 3, line 236) makes `B_r(∅) = Set.univ` for every `r > 0` and collapses the
  resulting outer measure identically to `0`.
- `Papers.arxiv_2512_09940.hausdorffEDist_not_definite_on_powerset`: on `Set ℝ`,
  `Metric.hausdorffEDist (Set.Ioo 0 1) (Set.Icc 0 1) = 0` despite `Set.Ioo 0 1 ≠ Set.Icc 0 1`,
  and `Metric.hausdorffEDist {0} Set.univ = ⊤`.
- `Papers.arxiv_2512_09940.metricOuterMeasure_discrete_ball_lt`,
  `Papers.arxiv_2512_09940.metricOuterMeasure_discrete_metricBall_lt`, and
  `Papers.arxiv_2512_09940.hausdorffOuterMeasure_empty_ball_lt`: on `ℕ` with its standard
  Euclidean metric `d(m, n) = |m - n|`,
  `metricOuterMeasure ℕ (Metric.eball 0 (ENNReal.ofReal 1)) = 0 < ENNReal.ofReal (2 * 1)` (and
  likewise for `Metric.ball 0 1`), and on `Set ℝ`,
  `hausdorffOuterMeasure ℝ (hausdorffBall ∅ 1) = 0 < ENNReal.ofReal (2 * 1)`.
- `Papers.arxiv_2512_09940.literalStep2_not_monotone` and
  `Papers.arxiv_2512_09940.not_isTotality_literalStep2Totality`: requiring a closed interval
  `[a, b]` containing the entire set `A` with `[a, b] \ A` countable (Definition 2, line 195)
  breaks monotonicity on `(0, 1) ⊆ (0, 1) ∪ {2}`, so `literalStep2Totality` fails `IsTotality`.
- `Papers.arxiv_2512_09940.discreteNat_not_strategicTotalityPair`: on `ℕ` with its standard
  Euclidean metric `d(m, n) = |m - n|`, `metricTotality Set.univ = .omega (-1)` whereas
  `hausdorffTotality Set.univ = .omega ⊤`, violating Theorem 1 (Section 3, lines 221–246).
- `Papers.arxiv_2512_09940.section3Example_ball_ne_powerset`: for `A = (-1, 1)` and
  `P = {T : Set ℝ | T ⊆ A}`, both `A ∈ P` and `∅ ∈ P`, yet `Metric.hausdorffEDist {0} A = 1`
  and `Metric.hausdorffEDist {0} ∅ = ⊤`, so `hausdorffBall {0} 1 ⊂ P` (Section 3 Example,
  line 248).

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex` (`arXiv:2512.09940v2`), Section 2 (line 195) and Section 3
  (lines 221–248).
-/

public section

namespace Papers.arxiv_2512_09940

open scoped Cardinal ENNReal

open Set MeasureTheory Metric

private theorem metricOuterMeasure_singleton_eq_zero {X : Type*} [PseudoEMetricSpace X] (x : X) :
    metricOuterMeasure X {x} = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hr : 0 < (ε : ℝ) / 2 := by linarith
  have hsub : ({x} : Set X) ⊆ Metric.eball x (ENNReal.ofReal ((ε : ℝ) / 2)) :=
    Set.singleton_subset_iff.mpr (Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hr))
  calc
    metricOuterMeasure X {x}
      ≤ metricOuterMeasure X (Metric.eball x (ENNReal.ofReal ((ε : ℝ) / 2))) :=
        (metricOuterMeasure X).mono hsub
    _ ≤ ballDiameterPremeasure X (Metric.eball x (ENNReal.ofReal ((ε : ℝ) / 2))) := by
        rw [metricOuterMeasure_def]
        exact MeasureTheory.OuterMeasure.ofFunction_le _
    _ ≤ ENNReal.ofReal (2 * ((ε : ℝ) / 2)) := ballDiameterPremeasure_eball_le X x hr
    _ = (ε : ℝ≥0∞) := by
        have h2 : 2 * ((ε : ℝ) / 2) = (ε : ℝ) := by ring
        rw [h2, ENNReal.ofReal_coe_nnreal]
    _ = 0 + (ε : ℝ≥0∞) := by simp

private theorem metricOuterMeasure_countable_eq_zero {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : A.Countable) : metricOuterMeasure X A = 0 := by
  have : Countable A := hA.to_subtype
  have hcov : A = ⋃ x : A, ({(x : X)} : Set X) := by
    ext y
    simp
  rw [hcov]
  refine le_antisymm ?_ zero_le
  calc
    metricOuterMeasure X (⋃ x : A, ({(x : X)} : Set X))
      ≤ ∑' x : A, metricOuterMeasure X {(x : X)} :=
        MeasureTheory.measure_iUnion_le _
    _ = 0 := by simp [metricOuterMeasure_singleton_eq_zero]

private theorem exists_hausdorffBall_of_hausdorffBallPremeasure_lt {X : Type*}
    [PseudoEMetricSpace X] {P : Set (Set X)} (hne : P ≠ ∅) {c : ℝ≥0∞}
    (hlt : hausdorffBallPremeasure X P < c) :
    ∃ (S : Set X) (r : ℝ), 0 < r ∧ P = hausdorffBall S r ∧ ENNReal.ofReal (2 * r) < c := by
  rw [hausdorffBallPremeasure_def,
    @ballDiameterPremeasure_eq_of_nonempty (Set X) PseudoEMetricSpace.hausdorff P hne] at hlt
  obtain ⟨S, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨r, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hr, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hball, hlt⟩ := iInf_lt_iff.mp hlt
  rw [hausdorff_eball_eq_hausdorffBall] at hball
  exact ⟨S, r, hr, hball, hlt⟩

/-- Naive Hausdorff extended distance adopting the literal convention `d_H(∅, T) = 0` and
`d_H(S, ∅) = 0` for all `S, T : Set X` (Section 3, line 236). -/
noncomputable def naiveHausdorffEDist {X : Type*} [MetricSpace X] (S T : Set X) : ℝ≥0∞ := by
  classical
  exact if S = ∅ ∨ T = ∅ then 0 else Metric.hausdorffEDist S T

/-- Open ball under `naiveHausdorffEDist`. -/
def naiveHausdorffBall {X : Type*} [MetricSpace X] (S : Set X) (r : ℝ) : Set (Set X) :=
  {T : Set X | naiveHausdorffEDist S T < ENNReal.ofReal r}

/-- Premeasure under `naiveHausdorffBall`. -/
noncomputable def naiveHausdorffPremeasure (X : Type*) [MetricSpace X]
    (P : Set (Set X)) : ℝ≥0∞ := by
  classical
  exact if P = ∅ then 0 else
    ⨅ (S : Set X) (r : ℝ) (_ : 0 < r) (_ : P = naiveHausdorffBall S r), ENNReal.ofReal (2 * r)

@[simp]
theorem naiveHausdorffPremeasure_empty (X : Type*) [MetricSpace X] :
    naiveHausdorffPremeasure X ∅ = 0 := by
  classical
  simp [naiveHausdorffPremeasure]

/-- Outer measure generated by `naiveHausdorffBall` with gauge `2r`. -/
noncomputable def naiveHausdorffOuterMeasure (X : Type*) [MetricSpace X] :
    MeasureTheory.OuterMeasure (Set X) :=
  MeasureTheory.OuterMeasure.ofFunction (naiveHausdorffPremeasure X)
    (naiveHausdorffPremeasure_empty X)

/-- **Formalization note 1 counterexample**: setting `d_H(∅, T) = 0` for all `T` makes
`naiveHausdorffBall ∅ r = Set.univ` for every `r > 0`, forcing `naiveHausdorffOuterMeasure X P = 0`
for every `P : Set (Set X)`. -/
theorem naiveHausdorffOuterMeasure_eq_zero (X : Type*) [MetricSpace X] (P : Set (Set X)) :
    naiveHausdorffOuterMeasure X P = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hr : 0 < (ε : ℝ) / 2 := by linarith
  have huniv : naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2) = Set.univ := by
    ext T
    classical
    simp [naiveHausdorffBall, naiveHausdorffEDist, ENNReal.ofReal_pos.mpr hr]
  have hsub : P ⊆ naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2) := by
    rw [huniv]
    exact Set.subset_univ _
  have hne : naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2) ≠ ∅ := by
    rw [huniv]
    exact Set.univ_nonempty.ne_empty
  have hpre :
      naiveHausdorffPremeasure X (naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2)) ≤
        ENNReal.ofReal (2 * ((ε : ℝ) / 2)) := by
    classical
    simp only [naiveHausdorffPremeasure, hne, ↓reduceIte]
    exact iInf_le_of_le ∅ (iInf_le_of_le ((ε : ℝ) / 2) (iInf_le_of_le hr (iInf_le _ rfl)))
  calc
    naiveHausdorffOuterMeasure X P
      ≤ naiveHausdorffOuterMeasure X (naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2)) :=
        (naiveHausdorffOuterMeasure X).mono hsub
    _ ≤ naiveHausdorffPremeasure X (naiveHausdorffBall (∅ : Set X) ((ε : ℝ) / 2)) :=
        MeasureTheory.OuterMeasure.ofFunction_le _
    _ ≤ ENNReal.ofReal (2 * ((ε : ℝ) / 2)) := hpre
    _ = (ε : ℝ≥0∞) := by
        have h2 : 2 * ((ε : ℝ) / 2) = (ε : ℝ) := by ring
        rw [h2, ENNReal.ofReal_coe_nnreal]
    _ = 0 + (ε : ℝ≥0∞) := by simp

/-- **Formalization note 2a counterexample**: on `Set ℝ`, `Metric.hausdorffEDist` does not separate
distinct non-closed sets (`(0, 1)` vs `[0, 1]`) and takes the infinite value `⊤` on unbounded sets
(`{0}` vs `Set.univ`). -/
theorem hausdorffEDist_not_definite_on_powerset :
    Set.Ioo (0 : ℝ) 1 ≠ Set.Icc (0 : ℝ) 1 ∧
      Metric.hausdorffEDist (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 ∧
      Metric.hausdorffEDist ({(0 : ℝ)} : Set ℝ) Set.univ = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := h ▸ Set.left_mem_Icc.mpr zero_le_one
    exact lt_irrefl 0 h0.1
  · calc
      Metric.hausdorffEDist (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        = Metric.hausdorffEDist (closure (Set.Ioo (0 : ℝ) 1))
            (closure (Set.Icc (0 : ℝ) 1)) :=
          Metric.hausdorffEDist_closure.symm
      _ = Metric.hausdorffEDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one, isClosed_Icc.closure_eq]
      _ = 0 := Metric.hausdorffEDist_self
  · rw [eq_top_iff]
    by_contra hne
    obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp (not_le.mp hne))
    have hle : Metric.hausdorffEDist ({(0 : ℝ)} : Set ℝ) Set.univ ≤ (C : ℝ≥0∞) :=
      le_of_eq hC.symm
    have hpt : (C : ℝ) + 1 ∈ (Set.univ : Set ℝ) := Set.mem_univ _
    have hdist_le :
        Metric.infEDist ((C : ℝ) + 1) ({(0 : ℝ)} : Set ℝ) ≤ (C : ℝ≥0∞) := by
      calc
        Metric.infEDist ((C : ℝ) + 1) ({(0 : ℝ)} : Set ℝ)
          ≤ Metric.hausdorffEDist Set.univ ({(0 : ℝ)} : Set ℝ) :=
            Metric.infEDist_le_hausdorffEDist_of_mem hpt
        _ = Metric.hausdorffEDist ({(0 : ℝ)} : Set ℝ) Set.univ :=
            Metric.hausdorffEDist_comm
        _ ≤ (C : ℝ≥0∞) := hle
    simp only [Metric.infEDist_singleton, edist_dist, Real.dist_eq, sub_zero] at hdist_le
    have habs : |(C : ℝ) + 1| ≤ (C : ℝ) := by
      have hpos : 0 ≤ (C : ℝ) := C.coe_nonneg
      exact (ENNReal.ofReal_le_ofReal_iff hpos).mp (by simpa using hdist_le)
    have : (C : ℝ) + 1 ≤ (C : ℝ) := (le_abs_self _).trans habs
    linarith

/-- **Formalization note 2b counterexample (`Metric.eball` version)**: on `ℕ` with its standard
Euclidean metric `d(m, n) = |m - n|`, `metricOuterMeasure ℕ (Metric.eball 0 (ENNReal.ofReal 1)) = 0`
is strictly smaller than the diameter gauge `ENNReal.ofReal (2 * 1)`. -/
theorem metricOuterMeasure_discrete_ball_lt :
    metricOuterMeasure ℕ (Metric.eball (0 : ℕ) (ENNReal.ofReal 1)) = 0 ∧
      metricOuterMeasure ℕ (Metric.eball (0 : ℕ) (ENNReal.ofReal 1)) < ENNReal.ofReal (2 * 1) := by
  have hm : metricOuterMeasure ℕ (Metric.eball (0 : ℕ) (ENNReal.ofReal 1)) = 0 :=
    metricOuterMeasure_countable_eq_zero
      (Set.Countable.mono (Set.subset_univ _) Set.countable_univ)
  refine ⟨hm, ?_⟩
  rw [hm]
  norm_num

/-- **Formalization note 2b counterexample (`Metric.ball` version)**: on `ℕ` with its standard
Euclidean metric `d(m, n) = |m - n|`,
`metricOuterMeasure ℕ (Metric.ball 0 1) = 0 < ENNReal.ofReal (2 * 1)`. -/
theorem metricOuterMeasure_discrete_metricBall_lt :
    metricOuterMeasure ℕ (Metric.ball (0 : ℕ) 1) = 0 ∧
      metricOuterMeasure ℕ (Metric.ball (0 : ℕ) 1) < ENNReal.ofReal (2 * 1) := by
  have hm : metricOuterMeasure ℕ (Metric.ball (0 : ℕ) 1) = 0 :=
    metricOuterMeasure_countable_eq_zero
      (Set.Countable.mono (Set.subset_univ _) Set.countable_univ)
  refine ⟨hm, ?_⟩
  rw [hm]
  norm_num

/-- **Formalization note 2b counterexample (Hausdorff empty-set ball)**: on `Set ℝ`, the open
Hausdorff ball `hausdorffBall ∅ 1` is the singleton `{∅}`, so its Hausdorff outer measure is `0`,
strictly less than the diameter gauge `ENNReal.ofReal (2 * 1)`. -/
theorem hausdorffOuterMeasure_empty_ball_lt :
    hausdorffOuterMeasure ℝ (hausdorffBall (∅ : Set ℝ) 1) = 0 ∧
      hausdorffOuterMeasure ℝ (hausdorffBall (∅ : Set ℝ) 1) < ENNReal.ofReal (2 * 1) := by
  have hsing : hausdorffBall (∅ : Set ℝ) 1 = {(∅ : Set ℝ)} := by
    ext T
    simp only [mem_hausdorffBall_iff, Set.mem_singleton_iff]
    constructor
    · intro hlt
      by_contra hne
      have htop : Metric.hausdorffEDist (∅ : Set ℝ) T = ⊤ := by
        rw [Metric.hausdorffEDist_comm]
        exact Metric.hausdorffEDist_empty (Set.nonempty_iff_ne_empty.mpr hne)
      rw [htop] at hlt
      exact not_top_lt hlt
    · rintro rfl
      rw [Metric.hausdorffEDist_self]
      norm_num
  have hm : hausdorffOuterMeasure ℝ (hausdorffBall (∅ : Set ℝ) 1) = 0 := by
    rw [hsing, hausdorffOuterMeasure_def]
    exact @metricOuterMeasure_singleton_eq_zero (Set ℝ) PseudoEMetricSpace.hausdorff ∅
  refine ⟨hm, ?_⟩
  rw [hm]
  norm_num

/-- Literal Step 2 predicate from Definition 2 (line 195): there exists a closed interval `[a, b]`
*containing* `A` such that `[a, b] \ A` is countable. -/
def LiteralClosedIntervalCoCountable (A : Set ℝ) : Prop :=
  ∃ a b : ℝ, A ⊆ Set.Icc a b ∧ (Set.Icc a b \ A).Countable

/-- Literal Step 2 totality assignment from Definition 2 (line 195), partitioning uncountable sets
with uncountable complement by `LiteralClosedIntervalCoCountable`. -/
noncomputable def literalStep2Totality (A : Set ℝ) : TotalityVal ℚ := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega 0
    else if Aᶜ.Countable then .omega 1
    else if LiteralClosedIntervalCoCountable A then .omega (2 / 3)
    else .omega (1 / 3)

/-- **Formalization note 3 counterexample**: `LiteralClosedIntervalCoCountable` holds for `(0, 1)`
(via `[0, 1]`), yet fails for the superset `(0, 1) ∪ {2}`, showing that requiring `[a, b]` to
contain all of `A` breaks monotonicity under `A ⊆ B`. -/
theorem literalStep2_not_monotone :
    Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 ∪ {2} ∧
      LiteralClosedIntervalCoCountable (Set.Ioo (0 : ℝ) 1) ∧
      ¬ LiteralClosedIntervalCoCountable (Set.Ioo (0 : ℝ) 1 ∪ {2}) := by
  refine ⟨Set.subset_union_left, ?_, ?_⟩
  · refine ⟨0, 1, Set.Ioo_subset_Icc_self, ?_⟩
    have hdiff : Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, not_and_or, not_lt] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hx.2 with h1 | h2
      · exact Or.inl (le_antisymm h1 hx.1.1)
      · exact Or.inr (le_antisymm hx.1.2 h2)
    exact (Set.toFinite ({0, 1} : Set ℝ)).countable.mono hdiff
  · rintro ⟨a, b, hsub, hcnt⟩
    have ha : a ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hx : min a 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := by
        refine Or.inl ⟨?_, ?_⟩
        · have : 0 < min a 1 := lt_min hpos zero_lt_one
          linarith
        · have : min a 1 ≤ 1 := min_le_right a 1
          linarith
      have hax : a ≤ min a 1 / 2 := (hsub hx).1
      have hmin : min a 1 ≤ a := min_le_left a 1
      linarith
    have hb : 2 ≤ b := (hsub (Or.inr rfl)).2
    have hioo_sub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc a b \ (Set.Ioo (0 : ℝ) 1 ∪ {2}) := by
      intro x hx
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, not_or, not_and_or, not_lt]
      exact ⟨Or.inr hx.1.le, hx.2.ne⟩
    have hvol0 : MeasureTheory.volume (Set.Ioo (1 : ℝ) 2) = 0 :=
      (hcnt.mono hioo_sub).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at hvol0
    norm_num at hvol0

private theorem not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hvol0 : MeasureTheory.volume (Set.Ioo a b) = 0 := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
  linarith

/-- **Formalization note 3 refutation**: the literal Step 2 totality function from Definition 2
(line 195) fails `IsTotality` because `(0, 1) ⊆ (0, 1) ∪ {2}` maps to `Ω_{2/3} > Ω_{1/3}`. -/
theorem not_isTotality_literalStep2Totality : ¬ IsTotality literalStep2Totality := by
  intro htot
  obtain ⟨hsub, hA_lit, hB_nlit⟩ := literalStep2_not_monotone
  let A : Set ℝ := Set.Ioo (0 : ℝ) 1
  let B : Set ℝ := Set.Ioo (0 : ℝ) 1 ∪ {2}
  have hAu : ¬ A.Countable := not_countable_Ioo_real zero_lt_one
  have hAf : ¬ A.Finite := fun hf ↦ hAu hf.countable
  have hAcu : ¬ Aᶜ.Countable := fun hc ↦
    not_countable_Ioo_real (by norm_num : (1 : ℝ) < 2)
      (hc.mono fun x hx ↦ by simp [A, not_lt.mpr hx.1.le])
  have hBu : ¬ B.Countable := fun hc ↦ hAu (hc.mono hsub)
  have hBf : ¬ B.Finite := fun hf ↦ hBu hf.countable
  have hBcu : ¬ Bᶜ.Countable := fun hc ↦
    not_countable_Ioo_real (by norm_num : (2 : ℝ) < 3)
      (hc.mono fun x hx ↦ by
        simp only [B, Set.mem_compl_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff,
          not_or, not_and_or, not_lt]
        exact ⟨Or.inr (by linarith [hx.1]), ne_of_gt hx.1⟩)
  have hA_val : literalStep2Totality A = .omega (2 / 3) := by
    simp only [literalStep2Totality, hAf, hAu, hAcu, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd hA_lit h
  have hB_val : literalStep2Totality B = .omega (1 / 3) := by
    simp only [literalStep2Totality, hBf, hBu, hBcu, ↓reduceIte]
    split_ifs with h
    · exact absurd h hB_nlit
    · rfl
  have hle : literalStep2Totality A ≤ literalStep2Totality B := htot.monotone hsub
  rw [hA_val, hB_val, TotalityVal.omega_le_omega_iff] at hle
  norm_num at hle

/-- **Formalization note 4 counterexample**: on `ℕ` equipped with its standard Euclidean metric
`d(m, n) = |m - n|`, `metricTotality` assigns `.omega (-1)` to `Set.univ : Set ℕ` while
`hausdorffTotality` assigns `.omega ⊤` to `Set.univ : Set (Set ℕ)`, violating Theorem 1 (Section 3,
lines 221–246) so `(metricTotality, hausdorffTotality)` is not a strategic totality pair without
non-degeneracy hypotheses on the metric space. -/
theorem discreteNat_not_strategicTotalityPair :
    metricTotality (Set.univ : Set ℕ) = .omega (-1) ∧
      hausdorffTotality (Set.univ : Set (Set ℕ)) = .omega ⊤ ∧
      ¬ IsStrategicTotalityPair (metricTotality (X := ℕ)) (hausdorffTotality (X := ℕ)) := by
  have htot_base : metricTotality (Set.univ : Set ℕ) = .omega (-1) :=
    metricTotality_of_countable_infinite Set.infinite_univ Set.countable_univ
  have huniv_uncountable : ¬ (Set.univ : Set (Set ℕ)).Countable := by
    intro hcnt
    have hle : (#(Set.univ : Set (Set ℕ))) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_denumerable] at hle
    exact not_lt_of_ge hle (Cardinal.cantor Cardinal.aleph0)
  have hμ_univ : hausdorffOuterMeasure ℕ (Set.univ : Set (Set ℕ)) = ⊤ := by
    rw [eq_top_iff, hausdorffOuterMeasure_def, metricOuterMeasure_def,
      MeasureTheory.OuterMeasure.ofFunction_apply]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ ?_
    simp_rw [← hausdorffBallPremeasure_def]
    by_contra hlt
    rw [not_le] at hlt
    have hfin_large : {n : ℕ | (2 : ℝ≥0∞) ≤ hausdorffBallPremeasure ℕ (t n)}.Finite := by
      by_contra hinf
      have hinf' : {n : ℕ | (2 : ℝ≥0∞) ≤ hausdorffBallPremeasure ℕ (t n)}.Infinite := hinf
      have htop : (∑' n : ℕ, hausdorffBallPremeasure ℕ (t n)) = ⊤ := by
        rw [eq_top_iff]
        refine ENNReal.le_of_forall_pos_le_add fun _ _ _ ↦ ?_
        have hlarge : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' n : ℕ, hausdorffBallPremeasure ℕ (t n) := by
          intro M
          obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq M
          calc
            (M : ℝ≥0∞) ≤ (M : ℝ≥0∞) * 2 := le_mul_of_one_le_right' (by norm_num)
            _ = ∑ _i ∈ F, (2 : ℝ≥0∞) := by
              rw [Finset.sum_const, hF_card, nsmul_eq_mul]
            _ ≤ ∑ i ∈ F, hausdorffBallPremeasure ℕ (t i) :=
              Finset.sum_le_sum fun i hi ↦ hF_sub hi
            _ ≤ ∑' n : ℕ, hausdorffBallPremeasure ℕ (t n) :=
              sum_le_tsum F
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
        exact False.elim (not_lt_of_ge (hlarge M) hM)
      exact hlt.ne htop
    obtain ⟨N, hN⟩ := hfin_large.bddAbove
    have hsmall_tail : ∀ n : ℕ, N < n → hausdorffBallPremeasure ℕ (t n) < 2 := by
      intro n hn
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (hN hge) hn
    have hK_exists : ∀ M : ℕ, ∃ K : ℕ, 2 ≤ K ∧
        ∀ n < M, hausdorffBallPremeasure ℕ (t n) < (K : ℝ≥0∞) := by
      intro M
      induction M with
      | zero =>
        exact ⟨2, le_rfl, fun n hn ↦ by omega⟩
      | succ m ih =>
        obtain ⟨K₀, hK₀2, hK₀⟩ := ih
        have hlt_m : hausdorffBallPremeasure ℕ (t m) < ⊤ :=
          (le_tsum (fun k ↦ hausdorffBallPremeasure ℕ (t k)) m).trans_lt hlt
        obtain ⟨K₁, hK₁⟩ := ENNReal.exists_nat_gt hlt_m.ne
        refine ⟨max K₀ K₁, hK₀2.trans (le_max_left _ _), fun n hn ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnm | rfl
        · exact (hK₀ n hnm).trans_le (Nat.cast_le.mpr (le_max_left _ _))
        · exact hK₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    obtain ⟨K, hK2, hK⟩ := hK_exists (N + 1)
    have hKpos : 0 < K := by omega
    let embed : Set ℕ → Set ℕ := fun A ↦ (fun m ↦ K * m) '' A
    have hembed_inj : Function.Injective embed := by
      intro A B hAB
      ext m
      constructor
      · intro hm
        have hmem : K * m ∈ embed B := hAB ▸ ⟨m, hm, rfl⟩
        rcases hmem with ⟨m', hm', hmm'⟩
        exact Nat.mul_left_cancel hKpos hmm' ▸ hm'
      · intro hm
        have hmem : K * m ∈ embed A := hAB.symm ▸ ⟨m, hm, rfl⟩
        rcases hmem with ⟨m', hm', hmm'⟩
        exact Nat.mul_left_cancel hKpos hmm' ▸ hm'
    have hembed_sep : ∀ A B : Set ℕ, A ≠ B →
        (K : ℝ≥0∞) ≤ Metric.hausdorffEDist (embed A) (embed B) := by
      intro A B hAB
      have hne_em : embed A ≠ embed B := fun h ↦ hAB (hembed_inj h)
      have hsymm : (∃ x ∈ embed A, x ∉ embed B) ∨ (∃ y ∈ embed B, y ∉ embed A) := by
        by_contra hall
        push Not at hall
        obtain ⟨h1, h2⟩ := hall
        exact hne_em (Set.Subset.antisymm h1 h2)
      have hed_mul : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
          (K : ℝ≥0∞) ≤ edist (K * m₁) (K * m₂) := by
        intro m₁ m₂ hm12
        have hnat_cast : (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := by simp
        rw [hnat_cast, edist_dist, Nat.dist_eq,
          ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), le_abs]
        rcases lt_or_gt_of_ne hm12 with hlt12 | hgt12
        · have hm_step : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt12
          have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          have hmul_le : (K : ℝ) * ((m₁ : ℝ) + 1) ≤ (K : ℝ) * (m₂ : ℝ) :=
            mul_le_mul_of_nonneg_left hm_step hKnonneg
          push_cast
          exact Or.inr (by linarith)
        · have hm_step : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt12
          have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          have hmul_le : (K : ℝ) * ((m₂ : ℝ) + 1) ≤ (K : ℝ) * (m₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hm_step hKnonneg
          push_cast
          exact Or.inl (by linarith)
      rcases hsymm with ⟨_, ⟨m₁, hm₁, rfl⟩, hxB⟩ | ⟨_, ⟨m₂, hm₂, rfl⟩, hyA⟩
      · calc
          (K : ℝ≥0∞) ≤ Metric.infEDist (K * m₁) (embed B) := by
            refine le_iInf fun z ↦ le_iInf fun hzB ↦ ?_
            rcases hzB with ⟨m₂, hm₂, rfl⟩
            exact hed_mul m₁ m₂ (fun h ↦ hxB ⟨m₂, hm₂, congrArg (K * ·) h.symm⟩)
          _ ≤ Metric.hausdorffEDist (embed A) (embed B) :=
            Metric.infEDist_le_hausdorffEDist_of_mem ⟨m₁, hm₁, rfl⟩
      · calc
          (K : ℝ≥0∞) ≤ Metric.infEDist (K * m₂) (embed A) := by
            refine le_iInf fun z ↦ le_iInf fun hzA ↦ ?_
            rcases hzA with ⟨m₁, hm₁, rfl⟩
            exact hed_mul m₂ m₁ (fun h ↦ hyA ⟨m₁, hm₁, congrArg (K * ·) h.symm⟩)
          _ ≤ Metric.hausdorffEDist (embed B) (embed A) :=
            Metric.infEDist_le_hausdorffEDist_of_mem ⟨m₂, hm₂, rfl⟩
          _ = Metric.hausdorffEDist (embed A) (embed B) := Metric.hausdorffEDist_comm
    have hpre_subsing : ∀ n : ℕ, {A : Set ℕ | embed A ∈ t n}.Subsingleton := by
      intro n A₁ hA₁ A₂ hA₂
      by_contra hne12
      have hne_n : (t n).Nonempty := ⟨embed A₁, hA₁⟩
      have hsep := hembed_sep A₁ A₂ hne12
      have hlt_bound : ∃ (S : Set ℕ) (r : ℝ), 0 < r ∧ t n = hausdorffBall S r ∧
          ENNReal.ofReal (2 * r) < (K : ℝ≥0∞) := by
        by_cases hn_le : n ≤ N
        · obtain ⟨S, r, hr, hball, hltK⟩ :=
            exists_hausdorffBall_of_hausdorffBallPremeasure_lt hne_n.ne_empty
              (hK n (Nat.lt_succ_of_le hn_le))
          exact ⟨S, r, hr, hball, hltK⟩
        · push Not at hn_le
          obtain ⟨S, r, hr, hball, hlt2⟩ :=
            exists_hausdorffBall_of_hausdorffBallPremeasure_lt hne_n.ne_empty
              (hsmall_tail n hn_le)
          have h2K : (2 : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by exact_mod_cast hK2
          exact ⟨S, r, hr, hball, hlt2.trans_le h2K⟩
      obtain ⟨S, r, hr, hball, hltK⟩ := hlt_bound
      have hd1 : Metric.hausdorffEDist (embed A₁) S < ENNReal.ofReal r := by
        rw [Metric.hausdorffEDist_comm, ← mem_hausdorffBall_iff, ← hball]
        exact hA₁
      have hd2 : Metric.hausdorffEDist S (embed A₂) < ENNReal.ofReal r := by
        rw [← mem_hausdorffBall_iff, ← hball]
        exact hA₂
      have htri : Metric.hausdorffEDist (embed A₁) (embed A₂) < ENNReal.ofReal (2 * r) := by
        have h2r : ENNReal.ofReal (2 * r) = ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [two_mul, ENNReal.ofReal_add hr.le hr.le]
        rw [h2r]
        exact (Metric.hausdorffEDist_triangle).trans_lt (ENNReal.add_lt_add hd1 hd2)
      exact not_lt_of_ge hsep (htri.trans hltK)
    have huniv_sub : (Set.univ : Set (Set ℕ)) ⊆ ⋃ n, {A : Set ℕ | embed A ∈ t n} := by
      intro A _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (embed A)))
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have huniv_count : (Set.univ : Set (Set ℕ)).Countable :=
      (Set.countable_iUnion fun n ↦ (hpre_subsing n).countable).mono huniv_sub
    exact huniv_uncountable huniv_count
  have htot_power : hausdorffTotality (Set.univ : Set (Set ℕ)) = .omega ⊤ := by
    rw [hausdorffTotality_of_uncountable huniv_uncountable, hμ_univ, EReal.coe_ennreal_top]
  refine ⟨htot_base, htot_power, fun hp ↦ ?_⟩
  have heq := hp.univ_eq
  rw [htot_base, htot_power] at heq
  have hlt : (-1 : EReal) < ⊤ :=
    lt_of_lt_of_le (by norm_num : (-1 : EReal) < 0) le_top
  exact hlt.ne (TotalityVal.omega.inj heq)

/-- **Formalization note 5 counterexample**: in the Section 3 Example
(`TotalitiesOfInfiniteSetsArXiv.tex`, line 248), for `A = (-1, 1)` and `P = {T : Set ℝ | T ⊆ A}`,
both `A ∈ P` and `∅ ∈ P`. Although `edist 0 t < 1` for every `t ∈ A`,
`Metric.hausdorffEDist {0} A = 1` and `Metric.hausdorffEDist {0} ∅ = ⊤`, so neither `A` nor `∅`
belongs to `hausdorffBall {0} 1`; hence `hausdorffBall {0} 1 ⊂ P`. -/
theorem section3Example_ball_ne_powerset :
    let A : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let P : Set (Set ℝ) := {T : Set ℝ | T ⊆ A}
    A ∈ P ∧
      (∅ : Set ℝ) ∈ P ∧
      (∀ t ∈ A, edist (0 : ℝ) t < 1) ∧
      Metric.hausdorffEDist {(0 : ℝ)} A = 1 ∧
      A ∉ hausdorffBall {(0 : ℝ)} 1 ∧
      Metric.hausdorffEDist {(0 : ℝ)} (∅ : Set ℝ) = ⊤ ∧
      (∅ : Set ℝ) ∉ hausdorffBall {(0 : ℝ)} 1 ∧
      hausdorffBall {(0 : ℝ)} 1 ⊂ P := by
  intro A P
  have hA_mem : A ∈ P := Set.Subset.rfl
  have hempty_mem : (∅ : Set ℝ) ∈ P := Set.empty_subset A
  have hA_pt : ∀ t ∈ A, edist (0 : ℝ) t < 1 := by
    intro t ht
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact abs_lt.mpr ht
  have hdist_A : Metric.hausdorffEDist {(0 : ℝ)} A = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx,
          Metric.infEDist_zero_of_mem (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ A)]
        exact zero_le_one
      · intro t ht
        rw [Metric.infEDist_singleton, edist_comm]
        exact (hA_pt t ht).le
    · calc
        (1 : ℝ≥0∞) = edist (1 : ℝ) 0 := by
          rw [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one]
        _ = Metric.infEDist (1 : ℝ) {(0 : ℝ)} := (Metric.infEDist_singleton).symm
        _ ≤ Metric.hausdorffEDist (Set.Icc (-1 : ℝ) 1) {(0 : ℝ)} :=
          Metric.infEDist_le_hausdorffEDist_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
        _ = Metric.hausdorffEDist (closure A) (closure {(0 : ℝ)}) := by
          rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), isClosed_singleton.closure_eq]
        _ = Metric.hausdorffEDist A {(0 : ℝ)} := Metric.hausdorffEDist_closure
        _ = Metric.hausdorffEDist {(0 : ℝ)} A := Metric.hausdorffEDist_comm
  have hA_nmem : A ∉ hausdorffBall {(0 : ℝ)} 1 := by
    rw [mem_hausdorffBall_iff, hdist_A, ENNReal.ofReal_one]
    exact lt_irrefl 1
  have hdist_empty : Metric.hausdorffEDist {(0 : ℝ)} (∅ : Set ℝ) = ⊤ :=
    Metric.hausdorffEDist_empty (Set.singleton_nonempty (0 : ℝ))
  have hempty_nmem : (∅ : Set ℝ) ∉ hausdorffBall {(0 : ℝ)} 1 := by
    rw [mem_hausdorffBall_iff, hdist_empty, ENNReal.ofReal_one]
    exact not_top_lt
  have hball_sub : hausdorffBall {(0 : ℝ)} 1 ⊆ P := by
    intro T hT t ht
    rw [mem_hausdorffBall_iff, ENNReal.ofReal_one, Metric.hausdorffEDist_comm] at hT
    have hed : edist (0 : ℝ) t < 1 := by
      calc
        edist (0 : ℝ) t = edist t 0 := edist_comm 0 t
        _ = Metric.infEDist t {(0 : ℝ)} := (Metric.infEDist_singleton).symm
        _ ≤ Metric.hausdorffEDist T {(0 : ℝ)} := Metric.infEDist_le_hausdorffEDist_of_mem ht
        _ < 1 := hT
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, abs_lt] at hed
    exact hed
  have hssub : hausdorffBall {(0 : ℝ)} 1 ⊂ P :=
    ssubset_iff_subset_ne.mpr ⟨hball_sub, fun heq ↦ hA_nmem (heq.symm ▸ hA_mem)⟩
  exact ⟨hA_mem, hempty_mem, hA_pt, hdist_A, hA_nmem, hdist_empty, hempty_nmem, hssub⟩

end Papers.arxiv_2512_09940
