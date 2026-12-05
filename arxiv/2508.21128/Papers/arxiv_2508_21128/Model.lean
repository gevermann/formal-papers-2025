module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Tactic.Positivity

/-!
# STAD Time-Series Decomposition Model, Estimators, and Assumptions

This module formalizes the mathematical model, estimators, assumptions, and settings of the
Seasonal Trend Anomaly Detection (STAD) method on finite time series of length `n`:
additive decomposition $Y = A + T + S + \varepsilon$, polynomial trend and lag-differenced
design matrices (`trendDesignMatrix` and `diffDesignMatrix`), collective and point anomaly
partitions and penalized CAPA cost (`capaCost` and `capaCostWithPoints`), Tukey biweight loss,
structured subsampling (`subsegment` and `samplingUnion`), IQR-based scale estimation
(`iqrScaleEstimate`), seasonal median estimator (`centeredSeasonVector`), the full STAD pipeline
(`stadTheoreticalEstimate`), and Assumptions 1–7 and Settings 1–3.

## Main declarations

- `Papers.arxiv_2508_21128.AnomalyPartition`: ordered disjoint collective-anomaly intervals
  `(start k, stop k]` on `Fin m`, with `mem`, `memSet`, `totalLength`, `signal`, `gapStart`,
  `gapStop`, `cpBoundary`, `cpValue`, and `cpJump`.
- `Papers.arxiv_2508_21128.trendDesignMatrix`, `Papers.arxiv_2508_21128.diffDesignMatrix`,
  `Papers.arxiv_2508_21128.restrictedDesign`: polynomial trend and lag-differenced design
  matrices.
- `Papers.arxiv_2508_21128.seasonIndex`, `Papers.arxiv_2508_21128.seasonVector`,
  `Papers.arxiv_2508_21128.IsZeroMeanSeason`, `Papers.arxiv_2508_21128.IsPeriodicVec`:
  periodic seasonal vectors and identifiability constraint.
- `Papers.arxiv_2508_21128.iqrScaleEstimate`, `Papers.arxiv_2508_21128.stdNormalIQR`:
  first-difference IQR scale estimator.
- `Papers.arxiv_2508_21128.capaCost`, `Papers.arxiv_2508_21128.capaCostWithPoints`,
  `Papers.arxiv_2508_21128.capaMinimizer`: penalized CAPA costs and exact global minimizer.
- `Papers.arxiv_2508_21128.tukeyBiweight`, `Papers.arxiv_2508_21128.subsegment`,
  `Papers.arxiv_2508_21128.samplingUnion`, `Papers.arxiv_2508_21128.l2TrendEstimate`,
  `Papers.arxiv_2508_21128.selectTrendAndAnomalies`,
  `Papers.arxiv_2508_21128.medianSeasonParam`, `Papers.arxiv_2508_21128.centeredSeasonVector`,
  `Papers.arxiv_2508_21128.stadTheoreticalEstimate`: structured subsampling, trend selection,
  seasonal median estimation, and the STAD estimator.
- `Papers.arxiv_2508_21128.goodAnomalySet`, `Papers.arxiv_2508_21128.STADNoiseModel`,
  `Papers.arxiv_2508_21128.SegmentLengthAssump`,
  `Papers.arxiv_2508_21128.AnomalyLengthCombinedAssump`,
  `Papers.arxiv_2508_21128.GridBandQAssump`,
  `Papers.arxiv_2508_21128.TrendSeasonalBoundAssump`,
  `Papers.arxiv_2508_21128.SegmentLengthTrendAssump`,
  `Papers.arxiv_2508_21128.AnomalyLengthTrendAssump`,
  `Papers.arxiv_2508_21128.AnomalyLengthSeasonAssump`,
  `Papers.arxiv_2508_21128.TrendSetting`, `Papers.arxiv_2508_21128.SeasonalitySetting`,
  `Papers.arxiv_2508_21128.AnomalySetting`: formalized assumptions, settings, and target
  neighborhood.

## Source correspondence

From `main.tex` (`arXiv:2508.21128v1`):

- Section 2.1: `AnomalyPartition`, `trendDesignMatrix`, `seasonVector`,
  `IsZeroMeanSeason`, `iqrScaleEstimate`, `STADNoiseModel`.
- Section 2.2: `intervalCost`, `capaCost`,
  `capaCostWithPoints`, `capaMinimizer`, `estimatedAnomalyVector`.
- Section 2.3: `IsAnomalousSet`,
  `tukeyBiweight`, `subsegment`, `samplingUnion`, `l2TrendEstimate`, `selectTrendAndAnomalies`.
- Section 2.4: `diffVec`, `diffDesignMatrix`.
- Section 2.5: `seasonIndices`, `medianSeasonParam`,
  `centeredSeasonVector`.
- Section 2.6: `stadTheoreticalEstimate`.
- Section 3 & Section 8: `goodAnomalySet`, `SegmentLengthAssump`–`AnomalyLengthSeasonAssump`,
  `TrendSetting`, `SeasonalitySetting`, `AnomalySetting`.

## Formalization notes

Statements incorporate verified repairs documented under `## Formalization Notes` in `README.md`:
`capaCost` and `capaCostWithPoints` use `(Real.log n) ^ (1 + δ)` (`δ > 0`) and `sigmaHat ^ 2`;
`AnomalyLengthCombinedAssump`, `AnomalyLengthTrendAssump`, and `AnomalyLengthSeasonAssump`
restore the ambient-length factor (`n` or `m`) on the right-hand side; and
`SegmentLengthAssump` and `SegmentLengthTrendAssump` square `μ k` in the denominator.
-/

public section

namespace Papers.arxiv_2508_21128

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal

/-! ### Collective and Point Anomaly Partitions -/

section AnomalyPartitions

/-- Ordered collection of `K` disjoint collective-anomaly intervals `(start k, stop k]` in
`{1, ..., m}`, indexed in `Fin K` with `0 ≤ start 0 < stop 0 ≤ start 1 < ... ≤ m`. An index
`i : Fin m` (representing 1-based position `i.1 + 1`) belongs to segment `k` iff
`start k ≤ i.1 ∧ i.1 < stop k`. -/
@[ext]
structure AnomalyPartition (m : ℕ) where
  /-- Number of collective anomaly segments. -/
  K : ℕ
  /-- Zero-based left endpoints (`b_k` in 1-based half-open `(b_k, e_k]`). -/
  start : Fin K → ℕ
  /-- One-based right endpoints (`e_k` in `(b_k, e_k]`). -/
  stop : Fin K → ℕ
  /-- Each segment is nonempty (`b_k < e_k`). -/
  lt_of : ∀ k : Fin K, start k < stop k
  /-- Consecutive segments are non-overlapping (`e_k ≤ b_{k+1}`). -/
  ordered : ∀ (k : Fin K) (hk : k.1 + 1 < K), stop k ≤ start ⟨k.1 + 1, hk⟩
  /-- All endpoints lie within `{0, ..., m}`. -/
  stop_le : ∀ k : Fin K, stop k ≤ m

/-- The empty collective anomaly partition (`K = 0`) on `Fin m`. -/
def AnomalyPartition.empty (m : ℕ) : AnomalyPartition m where
  K := 0
  start := Fin.elim0
  stop := Fin.elim0
  lt_of k := k.elim0
  ordered k := k.elim0
  stop_le k := k.elim0

@[simp, grind =]
lemma AnomalyPartition.empty_K (m : ℕ) : (AnomalyPartition.empty m).K = 0 := by rfl

lemma AnomalyPartition.start_lt_stop_of_lt {m : ℕ} (A : AnomalyPartition m)
    {k₁ k₂ : Fin A.K} (h : k₁ < k₂) : A.stop k₁ ≤ A.start k₂ := by
  have haux : ∀ (d : ℕ) (a b : Fin A.K), b.1 - a.1 = d → a.1 < b.1 →
      A.stop a ≤ A.start b := by
    intro d
    induction d with
    | zero => intro a b hd hlt; omega
    | succ d ih =>
      intro a b hd hlt
      have ha1 : a.1 + 1 < A.K := by omega
      let c : Fin A.K := ⟨a.1 + 1, ha1⟩
      have hc : c.1 = a.1 + 1 := rfl
      rcases eq_or_ne d 0 with rfl | hd0
      · have hcb : c = b := Fin.ext (by omega)
        rw [← hcb]
        exact A.ordered a ha1
      · have h1 : A.stop a ≤ A.start c := A.ordered a ha1
        have h2 : A.start c < A.stop c := A.lt_of c
        have h3 : A.stop c ≤ A.start b := ih c b (by omega) (by omega)
        omega
  exact haux (k₂.1 - k₁.1) k₁ k₂ rfl h

lemma AnomalyPartition.disjoint_segments {m : ℕ} (A : AnomalyPartition m)
    {k₁ k₂ : Fin A.K} (hne : k₁ ≠ k₂) {i : ℕ}
    (h₁ : A.start k₁ ≤ i ∧ i < A.stop k₁) (h₂ : A.start k₂ ≤ i ∧ i < A.stop k₂) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := A.start_lt_stop_of_lt hlt
    omega
  · have := A.start_lt_stop_of_lt hlt
    omega

/-- Predicate testing whether index `i : Fin m` belongs to a collective anomaly of `A`. -/
def AnomalyPartition.mem {m : ℕ} (A : AnomalyPartition m) (i : Fin m) : Prop :=
  ∃ k : Fin A.K, A.start k ≤ i.1 ∧ i.1 < A.stop k

lemma AnomalyPartition.mem_def {m : ℕ} (A : AnomalyPartition m) (i : Fin m) :
    A.mem i ↔ ∃ k : Fin A.K, A.start k ≤ i.1 ∧ i.1 < A.stop k := by exact Iff.rfl

instance instDecidablePredAnomalyPartitionMem {m : ℕ} (A : AnomalyPartition m) :
    DecidablePred A.mem :=
  fun i ↦ decidable_of_iff (∃ k : Fin A.K, A.start k ≤ i.1 ∧ i.1 < A.stop k) (A.mem_def i).symm

/-- The finite set of indices `i : Fin m` belonging to collective anomalies of `A`. -/
def AnomalyPartition.memSet {m : ℕ} (A : AnomalyPartition m) : Finset (Fin m) :=
  Finset.univ.filter A.mem

lemma AnomalyPartition.memSet_def {m : ℕ} (A : AnomalyPartition m) :
    A.memSet = Finset.univ.filter A.mem := by rfl

@[simp, grind =]
lemma AnomalyPartition.mem_memSet {m : ℕ} (A : AnomalyPartition m) (i : Fin m) :
    i ∈ A.memSet ↔ A.mem i := by
  simp [AnomalyPartition.memSet]

@[simp]
lemma AnomalyPartition.mem_empty {m : ℕ} (i : Fin m) :
    ¬ (AnomalyPartition.empty m).mem i := by
  rintro ⟨k, _⟩
  exact k.elim0

@[simp, grind =]
lemma AnomalyPartition.memSet_empty (m : ℕ) :
    (AnomalyPartition.empty m).memSet = ∅ := by
  ext i
  simp

/-- Total length $\sum_{k=1}^K (e_k - b_k)$ of collective anomalies in `A`. -/
def AnomalyPartition.totalLength {m : ℕ} (A : AnomalyPartition m) : ℕ :=
  ∑ k : Fin A.K, (A.stop k - A.start k)

lemma AnomalyPartition.totalLength_def {m : ℕ} (A : AnomalyPartition m) :
    A.totalLength = ∑ k : Fin A.K, (A.stop k - A.start k) := by rfl

@[simp, grind =]
lemma AnomalyPartition.totalLength_empty (m : ℕ) :
    (AnomalyPartition.empty m).totalLength = 0 := by
  simp [totalLength_def, empty]

lemma AnomalyPartition.card_memSet_eq_totalLength {m : ℕ} (A : AnomalyPartition m) :
    A.memSet.card = A.totalLength := by
  classical
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin A.K)) : Set (Fin A.K)) fun k ↦
        Finset.univ.filter fun i : Fin m ↦ A.start k ≤ i.1 ∧ i.1 < A.stop k := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact A.disjoint_segments hne hi₁ hi₂
  have hunion :
      A.memSet =
        (Finset.univ : Finset (Fin A.K)).biUnion fun k ↦
          Finset.univ.filter fun i : Fin m ↦ A.start k ≤ i.1 ∧ i.1 < A.stop k := by
    ext i
    simp [AnomalyPartition.mem_def]
  rw [hunion, Finset.card_biUnion hdisj, totalLength_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinj :
      (Finset.univ.filter fun i : Fin m ↦ A.start k ≤ i.1 ∧ i.1 < A.stop k).card =
        (Finset.Ico (A.start k) (A.stop k)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · simp only [Finset.mem_Ico] at hx
      have hxm : x < m := lt_of_lt_of_le hx.2 (A.stop_le k)
      exact ⟨⟨x, hxm⟩, by simp [hx.1, hx.2], rfl⟩
  rw [hinj, Nat.card_Ico]

/-- Collective anomaly vector `a_i^{\mathrm{coll}}` associated to partition `A` and segment
magnitudes `μ : Fin A.K → ℝ`. -/
def AnomalyPartition.signal {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (i : Fin m) : ℝ :=
  ∑ k : Fin A.K, if A.start k ≤ i.1 ∧ i.1 < A.stop k then μ k else 0

lemma AnomalyPartition.signal_def {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (i : Fin m) :
    A.signal μ i =
      ∑ k : Fin A.K, if A.start k ≤ i.1 ∧ i.1 < A.stop k then μ k else 0 := by rfl

lemma AnomalyPartition.signal_of_mem {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    {k : Fin A.K} {i : Fin m} (hi : A.start k ≤ i.1 ∧ i.1 < A.stop k) :
    A.signal μ i = μ k := by
  rw [signal_def, Finset.sum_eq_single k]
  · simp [hi]
  · intro k' _ hne
    have hnot : ¬ (A.start k' ≤ i.1 ∧ i.1 < A.stop k') :=
      fun h' ↦ A.disjoint_segments hne h' hi
    simp [hnot]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma AnomalyPartition.signal_of_not_mem {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    {i : Fin m} (hi : ¬ A.mem i) :
    A.signal μ i = 0 := by
  rw [signal_def, Finset.sum_eq_zero]
  intro k _
  have hnot : ¬ (A.start k ≤ i.1 ∧ i.1 < A.stop k) := fun hk ↦ hi ⟨k, hk⟩
  simp [hnot]

@[simp, grind =]
lemma AnomalyPartition.signal_empty {m : ℕ} (μ : Fin (AnomalyPartition.empty m).K → ℝ) :
    (AnomalyPartition.empty m).signal μ = 0 := by
  funext i
  rw [AnomalyPartition.signal_def, Pi.zero_apply, Finset.sum_eq_zero]
  intro k _
  exact k.elim0

/-- Left endpoint `e_k` (`e_0 = 0`) of the `k`-th non-anomalous gap `(e_k, b_{k+1}]` for
`0 ≤ k ≤ A.K`. -/
def AnomalyPartition.gapStart {m : ℕ} (A : AnomalyPartition m) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k ≤ A.K then A.stop ⟨k - 1, by omega⟩ else 0

lemma AnomalyPartition.gapStart_def {m : ℕ} (A : AnomalyPartition m) (k : ℕ) :
    A.gapStart k = if h : 0 < k ∧ k ≤ A.K then A.stop ⟨k - 1, by omega⟩ else 0 := by rfl

@[simp, grind =]
lemma AnomalyPartition.gapStart_zero {m : ℕ} (A : AnomalyPartition m) :
    A.gapStart 0 = 0 := by
  simp [gapStart_def]

lemma AnomalyPartition.gapStart_succ {m : ℕ} (A : AnomalyPartition m) {k : ℕ}
    (hk : k < A.K) :
    A.gapStart (k + 1) = A.stop ⟨k, hk⟩ := by
  simp [gapStart_def, hk]

/-- Right endpoint `b_{k+1}` (`b_{K+1} = m`) of the `k`-th non-anomalous gap `(e_k, b_{k+1}]`
for `0 ≤ k ≤ A.K`. -/
def AnomalyPartition.gapStop {m : ℕ} (A : AnomalyPartition m) (k : ℕ) : ℕ :=
  if h : k < A.K then A.start ⟨k, h⟩ else m

lemma AnomalyPartition.gapStop_def {m : ℕ} (A : AnomalyPartition m) (k : ℕ) :
    A.gapStop k = if h : k < A.K then A.start ⟨k, h⟩ else m := by rfl

lemma AnomalyPartition.gapStop_lt {m : ℕ} (A : AnomalyPartition m) {k : ℕ} (hk : k < A.K) :
    A.gapStop k = A.start ⟨k, hk⟩ := by
  simp [gapStop_def, hk]

@[simp, grind =]
lemma AnomalyPartition.gapStart_empty (m k : ℕ) :
    (AnomalyPartition.empty m).gapStart k = 0 := by
  rw [gapStart_def]
  split_ifs with h
  · rw [empty_K] at h; omega
  · rfl

@[simp, grind =]
lemma AnomalyPartition.gapStop_K {m : ℕ} (A : AnomalyPartition m) :
    A.gapStop A.K = m := by
  rw [gapStop_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl A.K)

@[simp, grind =]
lemma AnomalyPartition.gapStop_empty (m k : ℕ) :
    (AnomalyPartition.empty m).gapStop k = m := by
  simp [gapStop_def]

lemma AnomalyPartition.gapStart_le_gapStop {m : ℕ} (A : AnomalyPartition m) {k : ℕ}
    (hk : k ≤ A.K) : A.gapStart k ≤ A.gapStop k := by
  simp only [gapStart, gapStop]
  split_ifs with h₁ h₂ h₂
  · convert A.ordered ⟨k - 1, by omega⟩ (by simpa [Nat.sub_add_cancel h₁.1] using h₂)
      using 2
    ext
    simp [Nat.sub_add_cancel h₁.1]
  · exact A.stop_le ⟨k - 1, by omega⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Changepoint index `τ_j` for `0 ≤ j ≤ 2 * A.K + 1`: `τ_0 = 0`, `τ_{2k-1} = b_k`,
`τ_{2k} = e_k`, and `τ_{2K+1} = m`. -/
def AnomalyPartition.cpBoundary {m : ℕ} (A : AnomalyPartition m) (j : ℕ) : ℕ :=
  if j % 2 = 0 then A.gapStart (j / 2) else A.gapStop (j / 2)

lemma AnomalyPartition.cpBoundary_def {m : ℕ} (A : AnomalyPartition m) (j : ℕ) :
    A.cpBoundary j = if j % 2 = 0 then A.gapStart (j / 2) else A.gapStop (j / 2) := by rfl

/-- Segment value `θ_j` on `(τ_j, τ_{j+1}]`: `0` on non-anomalous gaps (even `j`) and
`μ ((j - 1) / 2)` on anomalous intervals (odd `j`). -/
def AnomalyPartition.cpValue {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ) (j : ℕ) : ℝ :=
  if hj : j % 2 = 1 ∧ j / 2 < A.K then μ ⟨j / 2, hj.2⟩ else 0

lemma AnomalyPartition.cpValue_def {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (j : ℕ) :
    A.cpValue μ j = if hj : j % 2 = 1 ∧ j / 2 < A.K then μ ⟨j / 2, hj.2⟩ else 0 := by rfl

/-- Unsigned jump magnitude `Δ_j = |μ_k|` at changepoint `τ_j` for `1 ≤ j ≤ 2 * A.K`. -/
def AnomalyPartition.cpJump {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ) (j : ℕ) : ℝ :=
  if hj : 0 < j ∧ (j - 1) / 2 < A.K then |μ ⟨(j - 1) / 2, hj.2⟩| else 0

lemma AnomalyPartition.cpJump_def {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (j : ℕ) :
    A.cpJump μ j =
      if hj : 0 < j ∧ (j - 1) / 2 < A.K then |μ ⟨(j - 1) / 2, hj.2⟩| else 0 := by rfl

/-- An index subset `U ⊆ Fin m` is *anomalous* (`Definition 1`) iff it meets `A`. -/
def IsAnomalousSet {m : ℕ} (A : AnomalyPartition m) (U : Finset (Fin m)) : Prop :=
  (U ∩ A.memSet).Nonempty

lemma isAnomalousSet_def {m : ℕ} (A : AnomalyPartition m) (U : Finset (Fin m)) :
    IsAnomalousSet A U ↔ (U ∩ A.memSet).Nonempty := by exact Iff.rfl

lemma isAnomalousSet_iff {m : ℕ} (A : AnomalyPartition m) (U : Finset (Fin m)) :
    IsAnomalousSet A U ↔ ∃ i ∈ U, A.mem i := by
  simp [IsAnomalousSet, Finset.Nonempty]

/-- Finite set containing all valid `AnomalyPartition m` instances. -/
noncomputable def allPartitionsFin (m : ℕ) : Finset (AnomalyPartition m) := by
  classical
  let raw : Finset (Σ K : Fin (m + 1), (Fin K.1 → Fin (m + 1)) × (Fin K.1 → Fin (m + 1))) :=
    Finset.univ
  let lift :
      (Σ K : Fin (m + 1), (Fin K.1 → Fin (m + 1)) × (Fin K.1 → Fin (m + 1))) →
        AnomalyPartition m := fun p ↦
    if h : (∀ k, (p.2.1 k).1 < (p.2.2 k).1) ∧
        (∀ (k : Fin p.1.1) (hk : k.1 + 1 < p.1.1),
          (p.2.2 k).1 ≤ (p.2.1 ⟨k.1 + 1, hk⟩).1) then
      { K := p.1.1
        start := fun k ↦ (p.2.1 k).1
        stop := fun k ↦ (p.2.2 k).1
        lt_of := h.1
        ordered := h.2
        stop_le := fun k ↦ Nat.le_of_lt_succ (p.2.2 k).2 }
    else AnomalyPartition.empty m
  exact raw.image lift

lemma AnomalyPartition.K_le {m : ℕ} (A : AnomalyPartition m) : A.K ≤ m := by
  by_contra hlt
  have hk : A.K > m := Nat.lt_of_not_ge hlt
  have hsum : A.K ≤ A.totalLength := by
    rw [AnomalyPartition.totalLength_def]
    calc
      A.K = ∑ _k : Fin A.K, 1 := by simp
      _ ≤ ∑ k : Fin A.K, (A.stop k - A.start k) :=
        Finset.sum_le_sum fun k _ ↦ Nat.sub_pos_of_lt (A.lt_of k)
  have hle : A.memSet.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ A.memSet
  rw [AnomalyPartition.card_memSet_eq_totalLength] at hle
  omega

lemma mem_allPartitionsFin {m : ℕ} (A : AnomalyPartition m) :
    A ∈ allPartitionsFin m := by
  classical
  simp only [allPartitionsFin, Finset.mem_image, Finset.mem_univ, true_and]
  have hK : A.K < m + 1 := Nat.lt_succ_of_le A.K_le
  let p : Σ K : Fin (m + 1), (Fin K.1 → Fin (m + 1)) × (Fin K.1 → Fin (m + 1)) :=
    ⟨⟨A.K, hK⟩,
      (fun k ↦ ⟨A.start k, Nat.lt_succ_of_le ((A.lt_of k).le.trans (A.stop_le k))⟩,
       fun k ↦ ⟨A.stop k, Nat.lt_succ_of_le (A.stop_le k)⟩)⟩
  refine ⟨p, ?_⟩
  have h₁ : ∀ k : Fin p.1.1, (p.2.1 k).1 < (p.2.2 k).1 := A.lt_of
  have h₂ : ∀ (k : Fin p.1.1) (hk : k.1 + 1 < p.1.1),
      (p.2.2 k).1 ≤ (p.2.1 ⟨k.1 + 1, hk⟩).1 := A.ordered
  split_ifs with h
  · ext <;> rfl
  · exact absurd ⟨h₁, h₂⟩ h

end AnomalyPartitions

/-! ### Polynomial Trend, Differencing, and Seasonal Components -/

section DesignAndComponents

/-- Polynomial trend regression matrix `X` of dimensions `n × (Q + 1)` with entry
`((i.1 + 1 : ℝ) / n) ^ (j.1 : ℕ)`. -/
noncomputable def trendDesignMatrix (n Q : ℕ) : Matrix (Fin n) (Fin (Q + 1)) ℝ :=
  Matrix.of fun i j ↦ ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)

lemma trendDesignMatrix_def (n Q : ℕ) :
    trendDesignMatrix n Q =
      Matrix.of fun i j ↦ ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by rfl

@[simp, grind =]
lemma trendDesignMatrix_apply (n Q : ℕ) (i : Fin n) (j : Fin (Q + 1)) :
    trendDesignMatrix n Q i j = ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by rfl

/-- Lag-`D` differenced polynomial trend design matrix `X_D` of dimensions `(n - D) × Q` with
entry `((i.1 + 1 + D : ℝ) / n) ^ (q.1 + 1) - ((i.1 + 1 : ℝ) / n) ^ (q.1 + 1)`. -/
noncomputable def diffDesignMatrix (n D Q : ℕ) : Matrix (Fin (n - D)) (Fin Q) ℝ :=
  Matrix.of fun i q ↦
    ((i.1 + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) - ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1)

lemma diffDesignMatrix_def (n D Q : ℕ) :
    diffDesignMatrix n D Q =
      Matrix.of fun i q ↦
        ((i.1 + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) -
          ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1) := by rfl

@[simp, grind =]
lemma diffDesignMatrix_apply (n D Q : ℕ) (i : Fin (n - D)) (q : Fin Q) :
    diffDesignMatrix n D Q i q =
      ((i.1 + 1 + D : ℝ) / (n : ℝ)) ^ (q.1 + 1) -
        ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (q.1 + 1) := by rfl

/-- Submatrix `X_U` obtained by restricting rows of `X` to the index finset `U`. -/
def restrictedDesign {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (U : Finset (Fin m)) : Matrix U κ ℝ :=
  X.submatrix Subtype.val id

lemma restrictedDesign_def {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (U : Finset (Fin m)) :
    restrictedDesign X U = X.submatrix Subtype.val id := by rfl

@[simp, grind =]
lemma restrictedDesign_apply {m : ℕ} {κ : Type*} (X : Matrix (Fin m) κ ℝ)
    (U : Finset (Fin m)) (i : U) (j : κ) :
    restrictedDesign X U i j = X i.1 j := by rfl

/-- Lag-`D` forward difference operator `(y_{i+D} - y_i)_{i=1}^{n-D}`. -/
def diffVec (n D : ℕ) (y : Fin n → ℝ) : Fin (n - D) → ℝ :=
  fun i ↦ y ⟨i.1 + D, by omega⟩ - y ⟨i.1, by omega⟩

lemma diffVec_def (n D : ℕ) (y : Fin n → ℝ) :
    diffVec n D y = fun i ↦ y ⟨i.1 + D, by omega⟩ - y ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
lemma diffVec_apply (n D : ℕ) (y : Fin n → ℝ) (i : Fin (n - D)) :
    diffVec n D y i = y ⟨i.1 + D, by omega⟩ - y ⟨i.1, by omega⟩ := by rfl

/-- First-order difference `(y_{i+1} - y_i)_{i=1}^{n-1}` used in scale estimation. -/
def firstDiff {n : ℕ} (y : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩

lemma firstDiff_def {n : ℕ} (y : Fin n → ℝ) :
    firstDiff y = fun i ↦ y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
lemma firstDiff_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin (n - 1)) :
    firstDiff y i = y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ := by rfl

/-- Seasonal residue class index `i mod P` in `Fin P`. -/
def seasonIndex (P : ℕ) [NeZero P] (i : ℕ) : Fin P :=
  ⟨i % P, Nat.mod_lt i (NeZero.pos P)⟩

lemma seasonIndex_def (P : ℕ) [NeZero P] (i : ℕ) :
    seasonIndex P i = ⟨i % P, Nat.mod_lt i (NeZero.pos P)⟩ := by rfl

@[simp, grind =]
lemma seasonIndex_val (P : ℕ) [NeZero P] (i : ℕ) :
    (seasonIndex P i : ℕ) = i % P := by rfl

/-- Seasonal component vector `s_i = ϑ_{i mod P}` (with 1-based position `i.1 + 1`). -/
def seasonVector (n P : ℕ) [NeZero P] (θ : Fin P → ℝ) : Fin n → ℝ :=
  fun i ↦ θ (seasonIndex P (i.1 + 1))

lemma seasonVector_def (n P : ℕ) [NeZero P] (θ : Fin P → ℝ) :
    seasonVector n P θ = fun i ↦ θ (seasonIndex P (i.1 + 1)) := by rfl

@[simp, grind =]
lemma seasonVector_apply (n P : ℕ) [NeZero P] (θ : Fin P → ℝ) (i : Fin n) :
    seasonVector n P θ i = θ (seasonIndex P (i.1 + 1)) := by rfl

/-- Identifiability condition $\sum_{i=1}^n s_i = 0$ for the seasonal component. -/
def IsZeroMeanSeason {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, s i = 0

lemma isZeroMeanSeason_iff {n : ℕ} (s : Fin n → ℝ) :
    IsZeroMeanSeason s ↔ ∑ i : Fin n, s i = 0 := by exact Iff.rfl

/-- Periodicity condition `w_{i+P} = w_i` for a finite vector `w : Fin m → ℝ`. -/
def IsPeriodicVec (P : ℕ) {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, i.1 + P = j.1 → w j = w i

lemma isPeriodicVec_iff (P : ℕ) {m : ℕ} (w : Fin m → ℝ) :
    IsPeriodicVec P w ↔ ∀ i j : Fin m, i.1 + P = j.1 → w j = w i := by exact Iff.rfl

end DesignAndComponents

/-! ### IQR Scale Estimator -/

section ScaleEstimator

/-- Sample 25th-percentile order statistic on `Fin m` (`m > 0`). -/
noncomputable def sampleQuantileLower {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) : ℝ :=
  TauCeti.orderStatistic ⟨m / 4, Nat.div_lt_self hm (by decide)⟩ z

lemma sampleQuantileLower_def {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) :
    sampleQuantileLower z hm =
      TauCeti.orderStatistic ⟨m / 4, Nat.div_lt_self hm (by decide)⟩ z := by rfl

/-- Sample 75th-percentile order statistic on `Fin m` (`m > 0`). -/
noncomputable def sampleQuantileUpper {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) : ℝ :=
  TauCeti.orderStatistic ⟨3 * m / 4, by omega⟩ z

lemma sampleQuantileUpper_def {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) :
    sampleQuantileUpper z hm = TauCeti.orderStatistic ⟨3 * m / 4, by omega⟩ z := by rfl

/-- Sample interquartile range `q_{0.75}(z) - q_{0.25}(z)` on `Fin m` (`m > 0`). -/
noncomputable def sampleIQR {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) : ℝ :=
  sampleQuantileUpper z hm - sampleQuantileLower z hm

lemma sampleIQR_def {m : ℕ} (z : Fin m → ℝ) (hm : 0 < m) :
    sampleIQR z hm = sampleQuantileUpper z hm - sampleQuantileLower z hm := by rfl

/-- Interquartile range $\mathrm{IQR}_\Phi = \Phi^{-1}(3/4) - \Phi^{-1}(1/4)$ of the standard
normal distribution. -/
noncomputable def stdNormalIQR : ℝ :=
  (gaussianReal 0 1).quantile (3 / 4) - (gaussianReal 0 1).quantile (1 / 4)

lemma stdNormalIQR_def :
    stdNormalIQR = (gaussianReal 0 1).quantile (3 / 4) - (gaussianReal 0 1).quantile (1 / 4) := by
  rfl

/-- Difference-based robust scale estimator
$\hat{\sigma}_0 = \frac{1}{\sqrt{2}} \frac{\mathrm{IQR}(\Delta y)}{\mathrm{IQR}_\Phi}$. -/
noncomputable def iqrScaleEstimate {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  if hn : 1 < n then
    (1 / Real.sqrt 2) * (sampleIQR (firstDiff y) (Nat.sub_pos_of_lt hn) / stdNormalIQR)
  else 0

lemma iqrScaleEstimate_def {n : ℕ} (y : Fin n → ℝ) :
    iqrScaleEstimate y =
      if hn : 1 < n then
        (1 / Real.sqrt 2) * (sampleIQR (firstDiff y) (Nat.sub_pos_of_lt hn) / stdNormalIQR)
      else 0 := by rfl

lemma iqrScaleEstimate_of_one_lt {n : ℕ} (hn : 1 < n) (y : Fin n → ℝ) :
    iqrScaleEstimate y =
      (1 / Real.sqrt 2) * (sampleIQR (firstDiff y) (Nat.sub_pos_of_lt hn) / stdNormalIQR) := by
  simp [iqrScaleEstimate_def, hn]

end ScaleEstimator

/-! ### CAPA Penalized Costs, Exact Minimizer, and Point Anomalies -/

section CapaCost

/-- Segment squared cost `C_{a+1, b}(z) = ∑_{l = a + 1}^b z_l^2` over half-open `(a, b]`. -/
def intervalCost {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) : ℝ :=
  ∑ i : Fin m, if a ≤ i.1 ∧ i.1 < b then z i ^ 2 else 0

lemma intervalCost_def {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) :
    intervalCost z a b = ∑ i : Fin m, if a ≤ i.1 ∧ i.1 < b then z i ^ 2 else 0 := by rfl

lemma intervalCost_nonneg {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) :
    0 ≤ intervalCost z a b := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Penalized collective-anomaly CAPA objective `C(z, Ã, μ̃)` with penalty exponent `1 + δ`
and squared scale `sigmaHat ^ 2`. -/
noncomputable def capaCost {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin m, (z i - A.signal μ i) ^ 2 +
    (A.K : ℝ) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ)

lemma capaCost_def {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    capaCost z A μ lamColl δ sigmaHat n =
      ∑ i : Fin m, (z i - A.signal μ i) ^ 2 +
        (A.K : ℝ) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) := by rfl

/-- Penalized collective-and-point anomaly CAPA objective `C_O(z, Ã, μ̃, Õ)`. -/
noncomputable def capaCostWithPoints {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (O : Finset (Fin m)) (lamColl lamPoint δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin m, if ¬ A.mem i ∧ i ∉ O then z i ^ 2 else 0) +
    (∑ k : Fin A.K, intervalCost (fun i ↦ z i - μ k) (A.start k) (A.stop k)) +
    (A.K : ℝ) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) +
    (O.card : ℝ) * lamPoint * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ)

lemma capaCostWithPoints_def {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (O : Finset (Fin m)) (lamColl lamPoint δ sigmaHat : ℝ) (n : ℕ) :
    capaCostWithPoints z A μ O lamColl lamPoint δ sigmaHat n =
      (∑ i : Fin m, if ¬ A.mem i ∧ i ∉ O then z i ^ 2 else 0) +
        (∑ k : Fin A.K, intervalCost (fun i ↦ z i - μ k) (A.start k) (A.stop k)) +
        (A.K : ℝ) * lamColl * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) +
        (O.card : ℝ) * lamPoint * sigmaHat ^ 2 * (Real.log n) ^ (1 + δ) := by rfl

/-- Segmentwise optimal anomaly magnitudes for partition `A` given data `z`: segment mean on
each interval `(start k, stop k]`. -/
noncomputable def optSegmentMeans {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m) :
    Fin A.K → ℝ :=
  fun k ↦
    (∑ i : Fin m, if A.start k ≤ i.1 ∧ i.1 < A.stop k then z i else 0) /
      ((A.stop k - A.start k : ℕ) : ℝ)

lemma optSegmentMeans_def {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m) (k : Fin A.K) :
    optSegmentMeans z A k =
      (∑ i : Fin m, if A.start k ≤ i.1 ∧ i.1 < A.stop k then z i else 0) /
        ((A.stop k - A.start k : ℕ) : ℝ) := by rfl

lemma intervalCost_sub_const_ge_opt {m : ℕ} (z : Fin m → ℝ) {a b : ℕ} (hab : a < b)
    (hbm : b ≤ m) (c : ℝ) :
    intervalCost (fun i ↦ z i -
        (∑ j : Fin m, if a ≤ j.1 ∧ j.1 < b then z j else 0) / ((b - a : ℕ) : ℝ)) a b ≤
      intervalCost (fun i ↦ z i - c) a b := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ a ≤ i.1 ∧ i.1 < b
  have hcard : S.card = b - a := by
    rw [← Nat.card_Ico a b]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      exact hi
    · simp only [Finset.mem_Ico] at hx
      exact ⟨⟨x, lt_of_lt_of_le hx.2 hbm⟩, by simp [S, hx.1, hx.2], rfl⟩
  have hpos : (0 : ℝ) < (S.card : ℝ) := by
    rw [hcard]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  let μ₀ : ℝ := (∑ j ∈ S, z j) / (S.card : ℝ)
  have hμ₀ : μ₀ = (∑ j : Fin m, if a ≤ j.1 ∧ j.1 < b then z j else 0) / ((b - a : ℕ) : ℝ) := by
    simp [μ₀, S, hcard, Finset.sum_filter]
  rw [← hμ₀]
  have horth : ∑ i ∈ S, (z i - μ₀) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : (S.card : ℝ) * μ₀ = ∑ j ∈ S, z j := by
      dsimp [μ₀]
      field_simp [hpos.ne']
    linarith
  have hid :
      ∑ i ∈ S, (z i - c) ^ 2 =
        ∑ i ∈ S, (z i - μ₀) ^ 2 + (S.card : ℝ) * (μ₀ - c) ^ 2 := by
    have hcross : ∑ i ∈ S, 2 * (μ₀ - c) * (z i - μ₀) = 0 := by
      rw [← Finset.mul_sum, horth, mul_zero]
    calc
      ∑ i ∈ S, (z i - c) ^ 2
          = ∑ i ∈ S, ((z i - μ₀) ^ 2 + 2 * (μ₀ - c) * (z i - μ₀) + (μ₀ - c) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ S, (z i - μ₀) ^ 2) + (∑ i ∈ S, 2 * (μ₀ - c) * (z i - μ₀)) +
            ∑ _i ∈ S, (μ₀ - c) ^ 2 := by
        simp [Finset.sum_add_distrib]
      _ = ∑ i ∈ S, (z i - μ₀) ^ 2 + (S.card : ℝ) * (μ₀ - c) ^ 2 := by
        rw [hcross, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hS_l :
      intervalCost (fun i ↦ z i - μ₀) a b = ∑ i ∈ S, (z i - μ₀) ^ 2 := by
    simp [intervalCost_def, S, Finset.sum_filter]
  have hS_r :
      intervalCost (fun i ↦ z i - c) a b = ∑ i ∈ S, (z i - c) ^ 2 := by
    simp [intervalCost_def, S, Finset.sum_filter]
  rw [hS_l, hS_r, hid]
  exact le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _))

lemma capaCost_optSegmentMeans_le {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    capaCost z A (optSegmentMeans z A) lamColl δ sigmaHat n ≤
      capaCost z A μ lamColl δ sigmaHat n := by
  classical
  have hsum_split : ∀ (ν : Fin A.K → ℝ),
      ∑ i : Fin m, (z i - A.signal ν i) ^ 2 =
        (∑ i : Fin m, if ¬ A.mem i then z i ^ 2 else 0) +
          ∑ k : Fin A.K, intervalCost (fun i ↦ z i - ν k) (A.start k) (A.stop k) := by
    intro ν
    have hsplit : ∀ i : Fin m,
        (z i - A.signal ν i) ^ 2 =
          (if ¬ A.mem i then z i ^ 2 else 0) +
            ∑ k : Fin A.K, if A.start k ≤ i.1 ∧ i.1 < A.stop k then (z i - ν k) ^ 2 else 0 := by
      intro i
      by_cases hi : A.mem i
      · obtain ⟨k₀, hk₀⟩ := hi
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨k₀, hk₀⟩ h), zero_add, A.signal_of_mem ν hk₀,
          Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro k' _ hne
          have hnot : ¬ (A.start k' ≤ i.1 ∧ i.1 < A.stop k') :=
            fun h' ↦ A.disjoint_segments hne h' hk₀
          simp [hnot]
        · intro hk0
          exact absurd (Finset.mem_univ k₀) hk0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), A.signal_of_not_mem ν hi, sub_zero,
          Finset.sum_eq_zero]
        · simp
        · intro k _
          have hnot : ¬ (A.start k ≤ i.1 ∧ i.1 < A.stop k) := fun hk ↦ hi ⟨k, hk⟩
          simp [hnot]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    rfl
  rw [capaCost_def, capaCost_def, hsum_split, hsum_split]
  gcongr with k _
  exact intervalCost_sub_const_ge_opt z (A.lt_of k) (A.stop_le k) (μ k)

lemma exists_capaMinimizer {m : ℕ} (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    ∃ A₀ : AnomalyPartition m,
      ∀ (A : AnomalyPartition m) (μ : Fin A.K → ℝ),
        capaCost z A₀ (optSegmentMeans z A₀) lamColl δ sigmaHat n ≤
          capaCost z A μ lamColl δ sigmaHat n := by
  have hne : (allPartitionsFin m).Nonempty := ⟨AnomalyPartition.empty m, mem_allPartitionsFin _⟩
  obtain ⟨A₀, _, hmin⟩ :=
    (allPartitionsFin m).exists_min_image
      (fun A ↦ capaCost z A (optSegmentMeans z A) lamColl δ sigmaHat n) hne
  refine ⟨A₀, fun A μ ↦ ?_⟩
  exact (hmin A (mem_allPartitionsFin A)).trans
    (capaCost_optSegmentMeans_le z A μ lamColl δ sigmaHat n)

/-- Exact global minimizer `(Â, μ̂)` of the collective CAPA objective `capaCost`. -/
noncomputable def capaMinimizer {m : ℕ} (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    Σ A : AnomalyPartition m, (Fin A.K → ℝ) :=
  let A₀ := Classical.choose (exists_capaMinimizer z lamColl δ sigmaHat n)
  ⟨A₀, optSegmentMeans z A₀⟩

lemma capaMinimizer_snd_eq {m : ℕ} (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    (capaMinimizer z lamColl δ sigmaHat n).2 =
      optSegmentMeans z (capaMinimizer z lamColl δ sigmaHat n).1 := by rfl

lemma capaMinimizer_le {m : ℕ} (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ)
    (A : AnomalyPartition m) (μ : Fin A.K → ℝ) :
    capaCost z (capaMinimizer z lamColl δ sigmaHat n).1
        (capaMinimizer z lamColl δ sigmaHat n).2 lamColl δ sigmaHat n ≤
      capaCost z A μ lamColl δ sigmaHat n :=
  Classical.choose_spec (exists_capaMinimizer z lamColl δ sigmaHat n) A μ

/-- Reconstructed collective-and-point anomaly vector from estimated partitions `(Â, μ̂, Ô)`. -/
def estimatedAnomalyVector {m : ℕ} (y : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (O : Finset (Fin m)) : Fin m → ℝ :=
  fun i ↦ if A.mem i then A.signal μ i else if i ∈ O then y i else 0

lemma estimatedAnomalyVector_def {m : ℕ} (y : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (O : Finset (Fin m)) :
    estimatedAnomalyVector y A μ O =
      fun i ↦ if A.mem i then A.signal μ i else if i ∈ O then y i else 0 := by rfl

@[simp, grind =]
lemma estimatedAnomalyVector_empty_point {m : ℕ} (y : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) :
    estimatedAnomalyVector y A μ ∅ = A.signal μ := by
  ext i
  simp only [estimatedAnomalyVector, Finset.notMem_empty, ↓reduceIte]
  split_ifs with h
  · rfl
  · exact (A.signal_of_not_mem μ h).symm

end CapaCost

/-! ### Tukey Biweight, Structured Subsampling, Trend Selection, and STAD Pipeline -/

section SubsamplingAndEstimators

/-- Tukey's biweight loss function `ρ_c` with threshold `c`. -/
noncomputable def tukeyBiweight (c x : ℝ) : ℝ :=
  if |x| ≤ c then (c ^ 2 / 6) * (1 - (1 - (x / c) ^ 2) ^ 3) else c ^ 2 / 6

lemma tukeyBiweight_def (c x : ℝ) :
    tukeyBiweight c x =
      if |x| ≤ c then (c ^ 2 / 6) * (1 - (1 - (x / c) ^ 2) ^ 3) else c ^ 2 / 6 := by rfl

/-- Integer rounding helper `⌊x⌉` returning a natural number (`Int.toNat (round x)`). -/
noncomputable def roundNat (x : ℝ) : ℕ :=
  Int.toNat (round x)

lemma roundNat_def (x : ℝ) :
    roundNat x = Int.toNat (round x) := by rfl

/-- Structured sub-segment `ũ_k` (`1 ≤ k ≤ V`, here 0-indexed `k : Fin (B * 2 * (rQ + 1))`)
for a series of length `m` and polynomial degree `rQ`. -/
noncomputable def subsegment (m B rQ : ℕ) (k : Fin (B * 2 * (rQ + 1))) : Finset (Fin m) :=
  let V : ℕ := B * 2 * (rQ + 1)
  Finset.univ.filter fun i : Fin m ↦
    roundNat ((k.1 : ℝ) * (m : ℝ) / (V : ℝ)) < i.1 + 1 ∧
      i.1 + 1 ≤ roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ))

lemma subsegment_def (m B rQ : ℕ) (k : Fin (B * 2 * (rQ + 1))) :
    subsegment m B rQ k =
      Finset.univ.filter fun i : Fin m ↦
        roundNat ((k.1 : ℝ) * (m : ℝ) / ((B * 2 * (rQ + 1) : ℕ) : ℝ)) < i.1 + 1 ∧
          i.1 + 1 ≤ roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / ((B * 2 * (rQ + 1) : ℕ) : ℝ)) := by
  rfl

@[simp, grind =]
lemma mem_subsegment (m B rQ : ℕ) (k : Fin (B * 2 * (rQ + 1))) (i : Fin m) :
    i ∈ subsegment m B rQ k ↔
      roundNat ((k.1 : ℝ) * (m : ℝ) / ((B * 2 * (rQ + 1) : ℕ) : ℝ)) < i.1 + 1 ∧
        i.1 + 1 ≤ roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / ((B * 2 * (rQ + 1) : ℕ) : ℝ)) := by
  simp [subsegment_def]

/-- Structured subsample `U = ⋃_{k=0}^{rQ} ũ_{(2k + l) B + m_k}` determined by parity
`l : Bool` and block indices `mk : Fin (rQ + 1) → Fin B`. -/
noncomputable def samplingUnion (m B rQ : ℕ) (l : Bool)
    (mk : Fin (rQ + 1) → Fin B) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin (rQ + 1))).biUnion fun k ↦
    let idx : ℕ := (2 * k.1 + if l then 1 else 0) * B + (mk k).1
    if h : idx < B * 2 * (rQ + 1) then subsegment m B rQ ⟨idx, h⟩ else ∅

lemma samplingUnion_def (m B rQ : ℕ) (l : Bool) (mk : Fin (rQ + 1) → Fin B) :
    samplingUnion m B rQ l mk =
      (Finset.univ : Finset (Fin (rQ + 1))).biUnion fun k ↦
        let idx : ℕ := (2 * k.1 + if l then 1 else 0) * B + (mk k).1
        if h : idx < B * 2 * (rQ + 1) then subsegment m B rQ ⟨idx, h⟩ else ∅ := by rfl

lemma mem_samplingUnion (m B rQ : ℕ) (l : Bool) (mk : Fin (rQ + 1) → Fin B) (i : Fin m) :
    i ∈ samplingUnion m B rQ l mk ↔
      ∃ k : Fin (rQ + 1),
        ∃ h : (2 * k.1 + if l then 1 else 0) * B + (mk k).1 < B * 2 * (rQ + 1),
          i ∈ subsegment m B rQ ⟨(2 * k.1 + if l then 1 else 0) * B + (mk k).1, h⟩ := by
  rw [samplingUnion_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hk⟩
    dsimp only at hk
    by_cases h : (2 * k.1 + if l then 1 else 0) * B + (mk k).1 < B * 2 * (rQ + 1)
    · simp only [h, ↓reduceDIte] at hk
      exact ⟨k, h, hk⟩
    · simp only [h, ↓reduceDIte] at hk
      simp at hk
  · rintro ⟨k, h, hk⟩
    refine ⟨k, Finset.mem_univ k, ?_⟩
    dsimp only
    simp only [h, ↓reduceDIte]
    exact hk

/-- OLS trend parameter estimator `β̂(U)` on subsample `U`, built canonically from
`ProbabilityTheory.multipleOlsEstimate`. -/
noncomputable def l2TrendParam {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (z : Fin m → ℝ) : κ → ℝ :=
  multipleOlsEstimate (restrictedDesign X U) (fun i : U ↦ z i.1)

lemma l2TrendParam_def {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (z : Fin m → ℝ) :
    l2TrendParam X U z =
      multipleOlsEstimate (restrictedDesign X U) (fun i : U ↦ z i.1) := by rfl

/-- Fitted trend vector `T̂_U = X *ᵥ β̂(U)` on `Fin m`. -/
noncomputable def l2TrendEstimate {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (z : Fin m → ℝ) : Fin m → ℝ :=
  X *ᵥ l2TrendParam X U z

lemma l2TrendEstimate_def {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin m) κ ℝ) (U : Finset (Fin m)) (z : Fin m → ℝ) :
    l2TrendEstimate X U z = X *ᵥ l2TrendParam X U z := by rfl

/-- Candidate tuple `(B̃, Q̃, j)` indexing the trend estimator family `𝓤`. -/
structure TrendCandidateKey (J : ℕ) where
  /-- Sub-segment count per segment. -/
  B : ℕ
  /-- Candidate polynomial degree. -/
  deg : ℕ
  /-- Sampling trial index in `Fin J`. -/
  trial : Fin J
  deriving DecidableEq

/-- Penalized selection criterion for candidate trend `T` of degree `d` (`eq:trend_estimator`). -/
noncomputable def trendSelectObj {m : ℕ} (z T : Fin m → ℝ) (d : ℕ)
    (lamColl δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  let opt := capaMinimizer (z - T) lamColl δ sigmaHat n
  capaCost (z - T) opt.1 opt.2 lamColl δ sigmaHat n + (d : ℝ) * sigmaHat * Real.log n

lemma trendSelectObj_def {m : ℕ} (z T : Fin m → ℝ) (d : ℕ)
    (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    trendSelectObj z T d lamColl δ sigmaHat n =
      let opt := capaMinimizer (z - T) lamColl δ sigmaHat n
      capaCost (z - T) opt.1 opt.2 lamColl δ sigmaHat n +
        (d : ℝ) * sigmaHat * Real.log n := by rfl

/-- Finite grid of trend candidate keys `B_grid × Q_grid × Fin J`. -/
def trendCandidateKeys (J : ℕ) (B_grid Q_grid : Finset ℕ) : Finset (TrendCandidateKey J) :=
  (B_grid ×ˢ Q_grid).biUnion fun p ↦
    (Finset.univ : Finset (Fin J)).map
      ⟨fun j ↦ ⟨p.1, p.2, j⟩, fun _ _ h ↦ by cases h; rfl⟩

lemma mem_trendCandidateKeys {J : ℕ} {B_grid Q_grid : Finset ℕ} {k : TrendCandidateKey J} :
    k ∈ trendCandidateKeys J B_grid Q_grid ↔ k.B ∈ B_grid ∧ k.deg ∈ Q_grid := by
  rw [trendCandidateKeys, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hk⟩
    rw [Finset.mem_product] at hp
    rw [Finset.mem_map] at hk
    obtain ⟨j, _, rfl⟩ := hk
    exact hp
  · rintro ⟨hb, hq⟩
    refine ⟨(k.B, k.deg), Finset.mem_product.mpr ⟨hb, hq⟩, ?_⟩
    rw [Finset.mem_map]
    exact ⟨k.trial, Finset.mem_univ _, rfl⟩

lemma trendCandidateKeys_nonempty {J : ℕ} [NeZero J] {B_grid Q_grid : Finset ℕ}
    (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty) :
    (trendCandidateKeys J B_grid Q_grid).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨q, hq⟩ := hQ
  exact ⟨⟨b, q, 0⟩, mem_trendCandidateKeys.mpr ⟨hb, hq⟩⟩

/-- Optimal candidate key `(B̂, Q̂, ĵ)` selected over `B_grid × Q_grid × Fin J`. -/
noncomputable def selectTrendKey {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) : TrendCandidateKey J :=
  let keys := trendCandidateKeys J B_grid Q_grid
  let hkeys := trendCandidateKeys_nonempty (J := J) hB hQ
  let T_of (k : TrendCandidateKey J) : Fin m → ℝ :=
    l2TrendEstimate (X_deg k.deg) (U_choice k.B k.deg k.trial) z
  Classical.choose
    (keys.exists_min_image (fun k ↦ trendSelectObj z (T_of k) k.deg lamColl δ sigmaHat n) hkeys)

lemma selectTrendKey_mem {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    let k := selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    k.B ∈ B_grid ∧ k.deg ∈ Q_grid := by
  dsimp only [selectTrendKey]
  exact mem_trendCandidateKeys.mp (Classical.choose_spec
    ((trendCandidateKeys J B_grid Q_grid).exists_min_image
      (fun k ↦ trendSelectObj z
        (l2TrendEstimate (X_deg k.deg) (U_choice k.B k.deg k.trial) z)
        k.deg lamColl δ sigmaHat n)
      (trendCandidateKeys_nonempty (J := J) hB hQ))).1

lemma selectTrendKey_le {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ)
    {B d : ℕ} (hBm : B ∈ B_grid) (hdm : d ∈ Q_grid) (j : Fin J) :
    let k := selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    let T_best := l2TrendEstimate (X_deg k.deg) (U_choice k.B k.deg k.trial) z
    let T_cand := l2TrendEstimate (X_deg d) (U_choice B d j) z
    trendSelectObj z T_best k.deg lamColl δ sigmaHat n ≤
      trendSelectObj z T_cand d lamColl δ sigmaHat n := by
  dsimp only [selectTrendKey]
  exact (Classical.choose_spec
    ((trendCandidateKeys J B_grid Q_grid).exists_min_image
      (fun k ↦ trendSelectObj z
        (l2TrendEstimate (X_deg k.deg) (U_choice k.B k.deg k.trial) z)
        k.deg lamColl δ sigmaHat n)
      (trendCandidateKeys_nonempty (J := J) hB hQ))).2
    ⟨B, d, j⟩ (mem_trendCandidateKeys.mpr ⟨hBm, hdm⟩)

/-- Selection over a finite family of candidate subsamples indexed by `B_grid × Q_grid × Fin J`,
returning `(T̂, Â, μ̂)` achieving minimum penalized CAPA + degree cost. -/
noncomputable def selectTrendAndAnomalies {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    (Fin m → ℝ) × (Σ A : AnomalyPartition m, (Fin A.K → ℝ)) :=
  let k_best := selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
  let T_best := l2TrendEstimate (X_deg k_best.deg) (U_choice k_best.B k_best.deg k_best.trial) z
  (T_best, capaMinimizer (z - T_best) lamColl δ sigmaHat n)

lemma selectTrendAndAnomalies_fst_eq {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    let k := selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    (selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n).1 =
      l2TrendEstimate (X_deg k.deg) (U_choice k.B k.deg k.trial) z := by rfl

lemma selectTrendAndAnomalies_snd_eq {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    res.2 = capaMinimizer (z - res.1) lamColl δ sigmaHat n := by rfl

lemma selectTrendAndAnomalies_fst_mem {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    ∃ B ∈ B_grid, ∃ d ∈ Q_grid, ∃ j : Fin J,
      (selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n).1 =
        l2TrendEstimate (X_deg d) (U_choice B d j) z := by
  let k := selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
  have hk := selectTrendKey_mem B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
  exact ⟨k.B, hk.1, k.deg, hk.2, k.trial, rfl⟩

lemma selectTrendAndAnomalies_fst_le {m J : ℕ} [NeZero J]
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin m))
    (X_deg : (d : ℕ) → Matrix (Fin m) (Fin (d + 1)) ℝ)
    (z : Fin m → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ)
    (hσ : 0 ≤ sigmaHat) (hn : 1 ≤ n)
    {B d : ℕ} (hBm : B ∈ B_grid) (hdm : d ∈ Q_grid) (j : Fin J) :
    let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    let T_cand := l2TrendEstimate (X_deg d) (U_choice B d j) z
    capaCost (z - res.1) res.2.1 res.2.2 lamColl δ sigmaHat n ≤
      trendSelectObj z T_cand d lamColl δ sigmaHat n := by
  have hle := selectTrendKey_le B_grid Q_grid hB hQ U_choice X_deg z lamColl δ sigmaHat n
    hBm hdm j
  dsimp only [trendSelectObj] at hle ⊢
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpen : 0 ≤ ((selectTrendKey B_grid Q_grid hB hQ U_choice X_deg z
      lamColl δ sigmaHat n).deg : ℝ) * sigmaHat * Real.log n := by positivity
  rw [selectTrendAndAnomalies_snd_eq, selectTrendAndAnomalies_fst_eq]
  linarith

/-- Residue-class subset `V_p = { i ∈ {1, ..., n} \ Â : (i mod P) = p }`. -/
def seasonIndices (n P : ℕ) [NeZero P] (Ahat : AnomalyPartition n) (p : Fin P) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ¬ Ahat.mem i ∧ seasonIndex P (i.1 + 1) = p

lemma seasonIndices_def (n P : ℕ) [NeZero P] (Ahat : AnomalyPartition n) (p : Fin P) :
    seasonIndices n P Ahat p =
      Finset.univ.filter fun i : Fin n ↦ ¬ Ahat.mem i ∧ seasonIndex P (i.1 + 1) = p := by rfl

@[simp, grind =]
lemma mem_seasonIndices {n P : ℕ} [NeZero P] (Ahat : AnomalyPartition n) (p : Fin P)
    (i : Fin n) :
    i ∈ seasonIndices n P Ahat p ↔ ¬ Ahat.mem i ∧ seasonIndex P (i.1 + 1) = p := by
  simp [seasonIndices]

/-- Sample median estimator $\tilde{\vartheta}_p = \mathrm{median}(Z_{V_p})$ built canonically
from `ProbabilityTheory.centralSampleMedian` (totalized to `0` when `V_p = ∅`). -/
noncomputable def medianSeasonParam {n P : ℕ} [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) : ℝ :=
  let Vp := seasonIndices n P Ahat p
  if h : 0 < Vp.card then
    have : NeZero Vp.card := ⟨h.ne'⟩
    let e := Fintype.equivFin Vp
    centralSampleMedian (fun k : Fin Vp.card ↦ z (e.symm (k.cast (Fintype.card_coe Vp).symm)).1)
  else 0

lemma medianSeasonParam_def {n P : ℕ} [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) :
    medianSeasonParam z Ahat p =
      let Vp := seasonIndices n P Ahat p
      if h : 0 < Vp.card then
        have : NeZero Vp.card := ⟨h.ne'⟩
        let e := Fintype.equivFin Vp
        centralSampleMedian
          (fun k : Fin Vp.card ↦ z (e.symm (k.cast (Fintype.card_coe Vp).symm)).1)
      else 0 := by rfl

/-- Centered seasonal estimate `ŝ_i = s̃_i - n⁻¹ ∑_{j=1}^n s̃_j` ensuring `IsZeroMeanSeason ŝ`. -/
noncomputable def centeredSeasonVector {n : ℕ} (P : ℕ) [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) : Fin n → ℝ :=
  let s_tilde : Fin n → ℝ := fun i ↦ medianSeasonParam z Ahat (seasonIndex P (i.1 + 1))
  let mean_s : ℝ := (∑ j : Fin n, s_tilde j) / (n : ℝ)
  fun i ↦ s_tilde i - mean_s

lemma centeredSeasonVector_def {n : ℕ} (P : ℕ) [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) :
    centeredSeasonVector P z Ahat =
      fun i ↦ medianSeasonParam z Ahat (seasonIndex P (i.1 + 1)) -
        (∑ j : Fin n, medianSeasonParam z Ahat (seasonIndex P (j.1 + 1))) / (n : ℝ) := by rfl

@[simp, grind =]
lemma centeredSeasonVector_apply {n : ℕ} (P : ℕ) [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (i : Fin n) :
    centeredSeasonVector P z Ahat i =
      medianSeasonParam z Ahat (seasonIndex P (i.1 + 1)) -
        (∑ j : Fin n, medianSeasonParam z Ahat (seasonIndex P (j.1 + 1))) / (n : ℝ) := by rfl

lemma isZeroMeanSeason_centeredSeasonVector {n : ℕ} (P : ℕ) [NeZero P] (hn : 0 < n)
    (z : Fin n → ℝ) (Ahat : AnomalyPartition n) :
    IsZeroMeanSeason (centeredSeasonVector P z Ahat) := by
  simp only [IsZeroMeanSeason, centeredSeasonVector, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

/-- Step 1 candidate key `k_D` selected on the lag-`D` differenced series `diffVec n D y`. -/
noncomputable def stadStep1Key {n J : ℕ} [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) : TrendCandidateKey J :=
  selectTrendKey B_grid (Q_grid.image (fun q ↦ q - 1)) hB (hQ.image _)
    U_diff (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D y) lamColl δ
    (iqrScaleEstimate y) n

/-- Step 1 initial trend estimate `T̂_0` from the lag-`D` differenced OLS fit. -/
noncomputable def stadInitialTrend {n J : ℕ} [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) : Fin n → ℝ :=
  let k_D := stadStep1Key D B_grid Q_grid hB hQ U_diff y lamColl δ
  let β_D := l2TrendParam (diffDesignMatrix n D (k_D.deg + 1))
    (U_diff k_D.B k_D.deg k_D.trial) (diffVec n D y)
  trendDesignMatrix n (k_D.deg + 1) *ᵥ Fin.cons 0 β_D

/-- Step 1 initial seasonal estimate `Ŝ_0` on `y - T̂_0` with empty anomaly exclusion. -/
noncomputable def stadInitialSeason {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) : Fin n → ℝ :=
  centeredSeasonVector P (y - stadInitialTrend D B_grid Q_grid hB hQ U_diff y lamColl δ)
    (AnomalyPartition.empty n)

/-- Step 2 trend and intermediate anomaly selection `(T̂, Â_0, μ̂_0)` on `y - Ŝ_0`. -/
noncomputable def stadStep2 {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (U_full : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    (Fin n → ℝ) × (Σ A : AnomalyPartition n, (Fin A.K → ℝ)) :=
  selectTrendAndAnomalies B_grid Q_grid hB hQ U_full (fun d ↦ trendDesignMatrix n d)
    (y - stadInitialSeason P D B_grid Q_grid hB hQ U_diff y lamColl δ)
    lamColl δ (iqrScaleEstimate y) n

/-- Complete STAD output bundle `(T̂, Ŝ, (Â, μ̂), Â)` matching Steps 0–4 of Section 2.6
under the theoretical OLS/median specification of Section 3. -/
noncomputable def stadTheoreticalEstimate {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (U_full : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Σ A : AnomalyPartition n, (Fin A.K → ℝ)) × (Fin n → ℝ) :=
  let sigmaHat := iqrScaleEstimate y
  let step2 := stadStep2 P D B_grid Q_grid hB hQ U_diff U_full y lamColl δ
  let T_hat := step2.1
  let A_0 := step2.2.1
  let S_hat := centeredSeasonVector P (y - T_hat) A_0
  let anoms := capaMinimizer (y - T_hat - S_hat) lamColl δ sigmaHat n
  let A_hat := estimatedAnomalyVector (y - T_hat - S_hat) anoms.1 anoms.2 ∅
  (T_hat, S_hat, anoms, A_hat)

lemma stadStep1Key_def {n J : ℕ} [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    stadStep1Key D B_grid Q_grid hB hQ U_diff y lamColl δ =
      selectTrendKey B_grid (Q_grid.image (fun q ↦ q - 1)) hB (hQ.image _)
        U_diff (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D y) lamColl δ
        (iqrScaleEstimate y) n := by rfl

lemma stadInitialTrend_def {n J : ℕ} [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    stadInitialTrend D B_grid Q_grid hB hQ U_diff y lamColl δ =
      let k_D := stadStep1Key D B_grid Q_grid hB hQ U_diff y lamColl δ
      trendDesignMatrix n (k_D.deg + 1) *ᵥ
        Fin.cons 0 (l2TrendParam (diffDesignMatrix n D (k_D.deg + 1))
          (U_diff k_D.B k_D.deg k_D.trial) (diffVec n D y)) := by rfl

lemma stadInitialSeason_def {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    stadInitialSeason P D B_grid Q_grid hB hQ U_diff y lamColl δ =
      centeredSeasonVector P (y - stadInitialTrend D B_grid Q_grid hB hQ U_diff y lamColl δ)
        (AnomalyPartition.empty n) := by rfl

lemma stadStep2_def {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (U_full : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    stadStep2 P D B_grid Q_grid hB hQ U_diff U_full y lamColl δ =
      selectTrendAndAnomalies B_grid Q_grid hB hQ U_full (fun d ↦ trendDesignMatrix n d)
        (y - stadInitialSeason P D B_grid Q_grid hB hQ U_diff y lamColl δ)
        lamColl δ (iqrScaleEstimate y) n := by rfl

lemma stadTheoreticalEstimate_def {n J : ℕ} (P : ℕ) [NeZero P] [NeZero J]
    (D : ℕ) (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (U_full : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    stadTheoreticalEstimate P D B_grid Q_grid hB hQ U_diff U_full y lamColl δ =
      let sigmaHat := iqrScaleEstimate y
      let step2 := stadStep2 P D B_grid Q_grid hB hQ U_diff U_full y lamColl δ
      let T_hat := step2.1
      let A_0 := step2.2.1
      let S_hat := centeredSeasonVector P (y - T_hat) A_0
      let anoms := capaMinimizer (y - T_hat - S_hat) lamColl δ sigmaHat n
      (T_hat, S_hat, anoms, estimatedAnomalyVector (y - T_hat - S_hat) anoms.1 anoms.2 ∅) := by
  rfl

end SubsamplingAndEstimators

/-! ### Assumptions, Settings, and Target Neighborhood -/

section AssumptionsAndSettings

/-- Target neighborhood `𝓑` changepoint tolerance
`κ_k = max ⌈C₁ (σ₀² / μ_k²) (log n)^{1 + δ}⌉ (4^{Q + 1})`. -/
noncomputable def kappaBound (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) : ℝ :=
  max ((⌈C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ) ((4 ^ (Q + 1) : ℕ) : ℝ)

lemma kappaBound_def (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) :
    kappaBound C₁ σ₀ μ_k δ n Q =
      max ((⌈C₁ * (σ₀ ^ 2 / μ_k ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ)
        ((4 ^ (Q + 1) : ℕ) : ℝ) := by rfl

lemma kappaBound_pos (C₁ σ₀ μ_k δ : ℝ) (n Q : ℕ) :
    0 < kappaBound C₁ σ₀ μ_k δ n Q := by
  rw [kappaBound_def]
  have hpow : (0 : ℝ) < ((4 ^ (Q + 1) : ℕ) : ℝ) := by positivity
  exact lt_of_lt_of_le hpow (le_max_right _ _)

/-- Target neighborhood `𝓑` of anomaly partitions with `Â.K = A.K` and changepoint errors
strictly bounded by `κ k`. -/
def goodAnomalySet {m : ℕ} (A : AnomalyPartition m) (κ : Fin A.K → ℝ) :
    Set (AnomalyPartition m) :=
  { Ahat | ∃ hK : Ahat.K = A.K,
    ∀ k : Fin A.K,
      |(Ahat.start (k.cast hK.symm) : ℝ) - (A.start k : ℝ)| < κ k ∧
      |(Ahat.stop (k.cast hK.symm) : ℝ) - (A.stop k : ℝ)| < κ k }

lemma mem_goodAnomalySet_iff {m : ℕ} (A : AnomalyPartition m) (κ : Fin A.K → ℝ)
    (Ahat : AnomalyPartition m) :
    Ahat ∈ goodAnomalySet A κ ↔
      ∃ hK : Ahat.K = A.K,
        ∀ k : Fin A.K,
          |(Ahat.start (k.cast hK.symm) : ℝ) - (A.start k : ℝ)| < κ k ∧
          |(Ahat.stop (k.cast hK.symm) : ℝ) - (A.stop k : ℝ)| < κ k := by
  exact Iff.rfl

lemma mem_goodAnomalySet_self {m : ℕ} (A : AnomalyPartition m) {κ : Fin A.K → ℝ}
    (hκ : ∀ k, 0 < κ k) : A ∈ goodAnomalySet A κ := by
  rw [mem_goodAnomalySet_iff]
  exact ⟨rfl, fun k ↦ by simpa [sub_self] using hκ k⟩

/-- Base noise model (`eq:assumptionY`, `assump:varepsilon`): `ε_i` are i.i.d. centered Gaussian
`N(0, σ₀^2)` (`0 < σ₀`). -/
structure STADNoiseModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) where
  /-- Noise standard deviation `σ₀ > 0`. -/
  σ₀ : ℝ
  hσ₀ : 0 < σ₀
  /-- Noise random vector `ε_1, ..., ε_n`. -/
  ε : Ω → Fin n → ℝ
  /-- Coordinate measurability. -/
  hmeas : ∀ i : Fin n, Measurable (fun ω ↦ ε ω i)
  /-- Marginal law `ε_i ~ N(0, σ₀^2)`. -/
  hlaw : ∀ i : Fin n, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P
  /-- Mutual independence of `(ε_i)_{i ∈ Fin n}`. -/
  hindep : iIndepFun (fun i ω ↦ ε ω i) P

/-- Assumption 1, with repaired denominator `μ k ^ 2`:
detectable anomaly length `e_k - b_k ≥ (σ₀² / μ_k²) (log n)^{1 + δ + deltaTilde}`, separation
`b_{k+1} - e_k ≥ 3 max_j (e_j - b_j) + 1`, and differencing lag `D = C * P` (`0 < D`, `P ∣ D`)
satisfying `2 max (e_k - b_k) ≤ D ≤ min (b_{k+1} - e_k) - max (e_k - b_k) - 1`. -/
structure SegmentLengthAssump {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    (σ₀ δ deltaTilde : ℝ) (P D : ℕ) : Prop where
  hδ : 0 < δ
  hdeltaTilde : 0 < deltaTilde
  hμ_ne : ∀ k : Fin A.K, μ k ≠ 0
  hD_pos : 0 < D
  hP_dvd : P ∣ D
  hlen : ∀ k : Fin A.K,
    (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤ (A.stop k - A.start k : ℝ)
  hsep : ∀ k : ℕ, k ≤ A.K →
    3 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) + 1 ≤
      A.gapStop k - A.gapStart k
  hlag_lo : 2 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) ≤ D
  hlag_hi : ∀ k : ℕ, k ≤ A.K →
    D ≤ (A.gapStop k - A.gapStart k) -
      (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) - 1

/-- Assumption 2, with repaired ambient factor `n`:
`∑ (e_k - b_k) < γ * n / max(4(Q+1), 8)` with `0 < γ < 1`. -/
structure AnomalyLengthCombinedAssump {n : ℕ} (A : AnomalyPartition n) (Q : ℕ)
    (γ : ℝ) : Prop where
  hγ₀ : 0 < γ
  hγ₁ : γ < 1
  htotal : (A.totalLength : ℝ) < γ * (n : ℝ) / (max (4 * (Q + 1)) 8 : ℝ)

/-- Assumption 4: bounded step-1 increments for `T`
and `S`. -/
structure TrendSeasonalBoundAssump {n : ℕ} (T S : Fin n → ℝ) (σ₀ C₂ : ℝ) : Prop where
  hC₂ : 0 < C₂
  htrend : ∀ i : Fin (n - 1), |T ⟨i.1 + 1, by omega⟩ - T ⟨i.1, by omega⟩| ≤ C₂ * σ₀
  hseason : ∀ i : Fin (n - 1), |S ⟨i.1 + 1, by omega⟩ - S ⟨i.1, by omega⟩| ≤ C₂ * σ₀

/-- Assumption 5, with repaired denominator `μ k ^ 2`
and segment gap lengths covering both endpoints of each gap. -/
structure SegmentLengthTrendAssump {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (σ₀ δ deltaTilde : ℝ) (n : ℕ) : Prop where
  hδ : 0 < δ
  hdeltaTilde : 0 < deltaTilde
  hμ_ne : ∀ k : Fin A.K, μ k ≠ 0
  hlen : ∀ k : Fin A.K,
    (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤ (A.stop k - A.start k : ℝ)
  hgap_left : ∀ k : Fin A.K,
    (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤ A.gapStop k.1 - A.gapStart k.1
  hgap_right : ∀ k : Fin A.K,
    (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤
      A.gapStop (k.1 + 1) - A.gapStart (k.1 + 1)

/-- Assumption 6, with repaired ambient factor `m`:
`∑ (e_k - b_k) < γ * m / (2 * (rQ + 1))`. -/
structure AnomalyLengthTrendAssump {m : ℕ} (A : AnomalyPartition m) (rQ : ℕ)
    (γ : ℝ) : Prop where
  hγ₀ : 0 < γ
  hγ₁ : γ < 1
  htotal : (A.totalLength : ℝ) < γ * (m : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ)

/-- Assumption 7, with repaired ambient factor `n`:
`∑ (e_k - b_k) < n / 8`. -/
structure AnomalyLengthSeasonAssump {n : ℕ} (A : AnomalyPartition n) : Prop where
  htotal : (A.totalLength : ℝ) < (n : ℝ) / 8

/-- Assumption 3: `rQ ∈ Q_grid` and there exists `B ∈ B_grid`
large enough so that at most `B` sub-segments per segment are anomalous. -/
structure GridBandQAssump {m : ℕ} (A : AnomalyPartition m) (rQ : ℕ)
    (B_grid Q_grid : Finset ℕ) (γ : ℝ) : Prop where
  hrQ_mem : rQ ∈ Q_grid
  hB_exists : ∃ B ∈ B_grid,
    0 < B ∧
    0 < (1 : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) - (A.totalLength : ℝ) / (γ * (m : ℝ)) ∧
    ((2 * (A.K : ℝ)) /
      (1 / ((2 * (rQ + 1) : ℕ) : ℝ) - (A.totalLength : ℝ) / (γ * (m : ℝ))) ≤
        ((B * 2 * (rQ + 1) : ℕ) : ℝ))

/-- Deterministic remainder and model components for Setting 1. -/
structure TrendSetting {m : ℕ} (A : AnomalyPartition m) (μ : Fin A.K → ℝ)
    (rQ P : ℕ) (T W : Fin m → ℝ) (σ₀ sigmaHat C₄ C₅ C₆ : ℝ) (n : ℕ) : Prop where
  hσ₀_bounds : C₄ * σ₀ ≤ sigmaHat ∧ sigmaHat ≤ C₅ * σ₀
  hC₄ : 0 < C₄
  hC₅ : C₄ ≤ C₅
  hC₆ : 0 < C₆
  hW_per : IsPeriodicVec P W
  hW_sum : ∑ i : Fin m, W i ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n
  hT_poly : ∃ β : Fin (rQ + 1) → ℝ, ∀ i : Fin m,
    T i = ∑ j : Fin (rQ + 1), β j * ((i.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)

/-- Deterministic remainder and baseline components for Setting 2. -/
structure SeasonalitySetting {n P : ℕ} [NeZero P] (A Ahat : AnomalyPartition n)
    (S R : Fin n → ℝ) (b σ₀ C₁₉ : ℝ) (κ : Fin A.K → ℝ) : Prop where
  hC₁₉ : 0 < C₁₉
  hS_zero : IsZeroMeanSeason S
  hS_per : ∃ θ : Fin P → ℝ, S = seasonVector n P θ
  hR_sup : ∀ i : Fin n, |R i| ≤ C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀
  hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ

/-- Deterministic trend and seasonal remainders for Setting 3. -/
structure AnomalySetting {n P Q : ℕ} [NeZero P] (R W : Fin n → ℝ)
    (σ₀ sigmaHat C₄ C₅ C₁₉ C₆ : ℝ) : Prop where
  hσ₀_bounds : C₄ * σ₀ ≤ sigmaHat ∧ sigmaHat ≤ C₅ * σ₀
  hC₄ : 0 < C₄
  hC₅ : C₄ ≤ C₅
  hC₁₉ : 0 < C₁₉
  hC₆ : 0 < C₆
  hR_poly : ∃ β : Fin (Q + 1) → ℝ, R = trendDesignMatrix n Q *ᵥ β
  hR_sum : ∑ i : Fin n, R i ^ 2 ≤ C₁₉ * σ₀ ^ 2 * Real.log n
  hW_per : IsPeriodicVec P W
  hW_sum : ∑ i : Fin n, W i ^ 2 ≤ C₆ * σ₀ ^ 2 * Real.log n

end AssumptionsAndSettings

end Papers.arxiv_2508_21128
