module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Distribution Testing and Sum Estimation

Core definitions and semantic APIs for the formalization of Pinki Pradhan and Sampriti Roy,
*Distribution Testing Meets Sum Estimation* (`arXiv:2504.15153`), covering weighted universes,
conditional weight and uniform probability mass functions, interval partitions and flattened
distributions, unimodality, weight neighborhoods, weight covers (`def: weight_cover`,
`main.tex:388-390`), and support size.

## Main definitions

- `Papers.arxiv_2504_15153.totalWeight`, `subsetWeight`: total and subset weight sums.
- `Papers.arxiv_2504_15153.condWeightPMF`, `weightPMF`, `uniformSubsetPMF`: weighted and
  uniform conditional sampling distributions over `Fin n`.
- `Papers.arxiv_2504_15153.IntervalPartition`, `flattenedPMF`: contiguous interval partitions
  of `Fin n` and their flattened distributions `(D^f)^{\mathcal{I}}`.
- `Papers.arxiv_2504_15153.IsUnimodal`, `IsStrictUnimodal`: valley-shaped (decreasing then
  increasing) weight functions.
- `Papers.arxiv_2504_15153.neighborhood`, `weightCoverSet`, `IsWeightCover`,
  `IsWeightCoverWeight`: multiplicative neighborhoods `U_ε(i)` and `(ε₁, ε₂)`-weight covers.
- `Papers.arxiv_2504_15153.weightSupport`, `supportSize`: nonzero-weight support and cardinality.
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Weighted Universes and Conditional Sampling Distributions -/

/-- Total weight `W = ∑ i, w i` of a weighted universe on `Fin n`. -/
public abbrev totalWeight {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i

/-- Subset weight `W(S) = ∑ i ∈ S, w i` for `S ⊆ Fin n`. -/
public abbrev subsetWeight {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, w i

/-- Total weight equals the subset weight of `Finset.univ`. -/
public theorem subsetWeight_univ {n : ℕ} (w : Fin n → ℝ) :
    subsetWeight w Finset.univ = totalWeight w := rfl

/-- Subset weight of the empty set is zero. -/
public theorem subsetWeight_empty {n : ℕ} (w : Fin n → ℝ) :
    subsetWeight w ∅ = 0 := by
  simp [subsetWeight]

/-- Subset weight is nonnegative when weights are nonnegative on `S`. -/
public theorem subsetWeight_nonneg {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) : 0 ≤ subsetWeight w S :=
  Finset.sum_nonneg hw

/-- Total weight is nonnegative when all weights are nonnegative. -/
public theorem totalWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ totalWeight w :=
  Finset.sum_nonneg fun i _ => hw i

/-- Subset weight is monotone in the subset when weights are nonnegative. -/
public theorem subsetWeight_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S T : Finset (Fin n)} (hST : S ⊆ T) : subsetWeight w S ≤ subsetWeight w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hw i

/-- Subset weight is bounded above by total weight when weights are nonnegative. -/
public theorem subsetWeight_le_totalWeight {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : Finset (Fin n)) : subsetWeight w S ≤ totalWeight w :=
  subsetWeight_mono hw (Finset.subset_univ S)

/-- Subset weight splits additively over disjoint sets. -/
public theorem subsetWeight_union {n : ℕ} (w : Fin n → ℝ) {S T : Finset (Fin n)}
    (hST : Disjoint S T) :
    subsetWeight w (S ∪ T) = subsetWeight w S + subsetWeight w T :=
  Finset.sum_union hST

/-- Subset weight of `S` plus its complement equals total weight. -/
public theorem subsetWeight_add_sdiff {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    subsetWeight w S + subsetWeight w (Finset.univ \ S) = totalWeight w := by
  rw [← subsetWeight_union w disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
    (Finset.subset_univ S), subsetWeight_univ]

/-- Positive subset weight forces the subset to be nonempty. -/
public theorem nonempty_of_subsetWeight_pos {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hS : 0 < subsetWeight w S) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, subsetWeight_empty] at hS
  exact lt_irrefl 0 hS

/-- Conditional weighted distribution `D_S(i) = w(i) / W(S)` supported on `S ⊆ Fin n`. -/
public noncomputable def condWeightPMF {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n))
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) : PMF (Fin n) :=
  PMF.ofFintype
    (fun i => if i ∈ S then ENNReal.ofReal (w i / subsetWeight w S) else 0)
    (by
      have hsum :
          (∑ i : Fin n, if i ∈ S then ENNReal.ofReal (w i / subsetWeight w S) else 0) =
          ∑ i ∈ S, ENNReal.ofReal (w i / subsetWeight w S) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg
        (fun i hi => div_nonneg (hw i hi) hS.le)]
      have hdiv : ∑ i ∈ S, w i / subsetWeight w S = 1 := by
        rw [← Finset.sum_div]
        exact div_self hS.ne'
      rw [hdiv, ENNReal.ofReal_one])

/-- Mass of `condWeightPMF` at an element `i ∈ S`. -/
public theorem condWeightPMF_apply_of_mem {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {i : Fin n} (hi : i ∈ S) :
    condWeightPMF w S hw hS i = ENNReal.ofReal (w i / subsetWeight w S) := by
  simp [condWeightPMF, hi]

/-- Mass of `condWeightPMF` outside `S` is zero. -/
public theorem condWeightPMF_apply_of_notMem {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) {i : Fin n} (hi : i ∉ S) :
    condWeightPMF w S hw hS i = 0 := by
  simp [condWeightPMF, hi]

/-- Real-valued probability mass of `condWeightPMF`. -/
public theorem condWeightPMF_apply_toReal {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) (i : Fin n) :
    (condWeightPMF w S hw hS i).toReal =
      if i ∈ S then w i / subsetWeight w S else 0 := by
  by_cases hi : i ∈ S
  · simp [condWeightPMF_apply_of_mem hw hS hi, hi,
      ENNReal.toReal_ofReal (div_nonneg (hw i hi) hS.le)]
  · simp [condWeightPMF_apply_of_notMem hw hS hi, hi]

/-- Support characterization of `condWeightPMF`. -/
public theorem mem_support_condWeightPMF_iff {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) (i : Fin n) :
    i ∈ (condWeightPMF w S hw hS).support ↔ i ∈ S ∧ 0 < w i := by
  rw [PMF.mem_support_iff]
  by_cases hi : i ∈ S
  · rw [condWeightPMF_apply_of_mem hw hS hi]
    simp only [hi, true_and, ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hS]
  · rw [condWeightPMF_apply_of_notMem hw hS hi]
    simp [hi]

/-- Outer-measure probability of a finite set as a sum of point probabilities. -/
public theorem toOuterMeasure_finset_toReal {α : Type*} [Finite α] (p : PMF α) (A : Finset α) :
    (p.toOuterMeasure (A : Set α)).toReal = ∑ a ∈ A, (p a).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal]
  trans (∑ a : α, if a ∈ A then (p a).toReal else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ A <;> simp [ha]
  · rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Outer-measure probability of a finite set under `condWeightPMF`. -/
public theorem condWeightPMF_toOuterMeasure_finset_toReal {n : ℕ} {w : Fin n → ℝ}
    {S : Finset (Fin n)} (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S)
    (A : Finset (Fin n)) :
    ((condWeightPMF w S hw hS).toOuterMeasure (A : Set (Fin n))).toReal =
      subsetWeight w (A ∩ S) / subsetWeight w S := by
  rw [toOuterMeasure_finset_toReal]
  calc
    (∑ i ∈ A, (condWeightPMF w S hw hS i).toReal)
      = ∑ i ∈ A, if i ∈ S then w i / subsetWeight w S else 0 := by
          refine Finset.sum_congr rfl fun i _ => condWeightPMF_apply_toReal hw hS i
    _ = ∑ i ∈ A ∩ S, w i / subsetWeight w S := by
          rw [Finset.sum_ite_mem]
    _ = subsetWeight w (A ∩ S) / subsetWeight w S := by
          rw [← Finset.sum_div]

/-- Underlying probability distribution `D(i) = w(i) / W` of a weighted universe on `Fin n`. -/
public noncomputable def weightPMF {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) : PMF (Fin n) :=
  condWeightPMF w Finset.univ (fun i _ => hw i) (by simpa [subsetWeight_univ] using hW)

/-- Real-valued probability mass of `weightPMF`. -/
public theorem weightPMF_apply_toReal {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) (i : Fin n) :
    (weightPMF w hw hW i).toReal = w i / totalWeight w := by
  unfold weightPMF
  rw [condWeightPMF_apply_toReal]
  simp [subsetWeight_univ]

/-- Support characterization of `weightPMF`. -/
public theorem mem_support_weightPMF_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) (i : Fin n) :
    i ∈ (weightPMF w hw hW).support ↔ 0 < w i := by
  unfold weightPMF
  rw [mem_support_condWeightPMF_iff]
  simp

/-- Outer-measure probability of a finite set under `weightPMF`. -/
public theorem weightPMF_toOuterMeasure_finset_toReal {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (A : Finset (Fin n)) :
    ((weightPMF w hw hW).toOuterMeasure (A : Set (Fin n))).toReal =
      subsetWeight w A / totalWeight w := by
  unfold weightPMF
  rw [condWeightPMF_toOuterMeasure_finset_toReal]
  simp [subsetWeight_univ]

/-- Uniform conditional distribution `𝒰_S` on a nonempty subset `S ⊆ Fin n`. -/
public noncomputable abbrev uniformSubsetPMF {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    PMF (Fin n) :=
  uniformOfFinset S hS

/-- Real-valued probability mass of `uniformSubsetPMF`. -/
public theorem uniformSubsetPMF_apply_toReal {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (i : Fin n) :
    (uniformSubsetPMF S hS i).toReal = if i ∈ S then (1 : ℝ) / S.card else 0 := by
  by_cases hi : i ∈ S
  · simp [uniformSubsetPMF, uniformOfFinset_apply, hi]
  · simp [uniformSubsetPMF, uniformOfFinset_apply, hi]

/-- Outer-measure probability of a finite set under `uniformSubsetPMF`. -/
public theorem uniformSubsetPMF_toOuterMeasure_finset_toReal {n : ℕ} (S : Finset (Fin n))
    (hS : S.Nonempty) (A : Finset (Fin n)) :
    ((uniformSubsetPMF S hS).toOuterMeasure (A : Set (Fin n))).toReal =
      ((A ∩ S).card : ℝ) / S.card := by
  rw [toOuterMeasure_finset_toReal]
  calc
    (∑ i ∈ A, (uniformSubsetPMF S hS i).toReal)
      = ∑ i ∈ A, if i ∈ S then (1 : ℝ) / S.card else 0 := by
          refine Finset.sum_congr rfl fun i _ => uniformSubsetPMF_apply_toReal S hS i
    _ = ∑ _i ∈ A ∩ S, ((1 : ℝ) / S.card) := by
          rw [Finset.sum_ite_mem]
    _ = ((A ∩ S).card : ℝ) / S.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Total variation distance between two PMFs over `Fin n` equals half the `ℓ₁` distance
(matching `d_{TV}(D_1, D_2) = (1/2) ∑ |D_1(i) - D_2(i)|` in `main.tex:159`). -/
public theorem dist_pmf_eq_half_l1 {α : Type*} [Fintype α] (p q : PMF α) :
    dist p q = (∑ a, |(p a).toReal - (q a).toReal|) / 2 :=
  dist_eq p q

/-- Total variation distance between `condWeightPMF` and `uniformSubsetPMF` equals half the
sum over `S` of `|w(i)/W(S) - 1/|S||`. -/
public theorem dist_condWeightPMF_uniformSubsetPMF {n : ℕ} {w : Fin n → ℝ}
    {S : Finset (Fin n)} (hw : ∀ i ∈ S, 0 ≤ w i) (hS : 0 < subsetWeight w S) :
    dist (condWeightPMF w S hw hS) (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS)) =
      (∑ i ∈ S, |w i / subsetWeight w S - 1 / S.card|) / 2 := by
  rw [dist_eq]
  congr 1
  have hzero : ∀ i : Fin n, i ∉ S →
      |(condWeightPMF w S hw hS i).toReal -
        (uniformSubsetPMF S (nonempty_of_subsetWeight_pos hS) i).toReal| = 0 := by
    intro i hi
    simp [condWeightPMF_apply_toReal hw hS i, hi]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzero i hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [condWeightPMF_apply_toReal hw hS i, hi]

/-! ### Interval Partitions and Flattened Distributions -/

/-- A partition of `Fin n` into `numIntervals` consecutive nonempty intervals
`I_j = [bounds j, bounds (j + 1))`. -/
@[ext]
public structure IntervalPartition (n : ℕ) where
  /-- Number of intervals `ℓ` in the partition. -/
  numIntervals : ℕ
  /-- Boundary endpoints `0 = bounds 0 < bounds 1 < ... < bounds numIntervals = n`. -/
  bounds : ℕ → ℕ
  /-- The first interval starts at `0`. -/
  bounds_zero : bounds 0 = 0
  /-- Endpoints stabilize at `n` from `numIntervals` onward. -/
  bounds_ge : ∀ k, numIntervals ≤ k → bounds k = n
  /-- Endpoints strictly increase across the `numIntervals` intervals. -/
  bounds_step : ∀ k < numIntervals, bounds k < bounds (k + 1)

namespace IntervalPartition

/-- Boundary endpoints are monotone on `ℕ`. -/
public theorem bounds_mono {n : ℕ} (P : IntervalPartition n) : Monotone P.bounds := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : k < P.numIntervals
  · exact (P.bounds_step k hk).le
  · have hge : P.numIntervals ≤ k := Nat.le_of_not_lt hk
    rw [P.bounds_ge k hge, P.bounds_ge (k + 1) (Nat.le_succ_of_le hge)]

/-- Boundary endpoints are strictly monotone up to `numIntervals`. -/
public theorem bounds_strictMono_le {n : ℕ} (P : IntervalPartition n) {a b : ℕ}
    (hab : a < b) (hb : b ≤ P.numIntervals) : P.bounds a < P.bounds b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hb' : b < P.numIntervals := Nat.lt_of_succ_le hb
    by_cases h : a = b
    · subst h
      exact P.bounds_step a hb'
    · exact lt_trans (ih (by omega) (Nat.le_of_lt hb')) (P.bounds_step b hb')

/-- Every boundary endpoint is at most `n`. -/
public theorem bounds_le_n {n : ℕ} (P : IntervalPartition n) (k : ℕ) : P.bounds k ≤ n := by
  by_cases hk : k ≤ P.numIntervals
  · calc
      P.bounds k ≤ P.bounds P.numIntervals := P.bounds_mono hk
      _ = n := P.bounds_ge P.numIntervals le_rfl
  · rw [P.bounds_ge k (Nat.le_of_not_ge hk)]

/-- The `j`-th interval `I_j ⊆ Fin n` of the partition. -/
public def interval {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => P.bounds j.1 ≤ i.1 ∧ i.1 < P.bounds (j.1 + 1)

/-- Membership criterion for `P.interval j`. -/
public theorem mem_interval_iff {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals)
    (i : Fin n) :
    i ∈ P.interval j ↔ P.bounds j.1 ≤ i.1 ∧ i.1 < P.bounds (j.1 + 1) := by
  simp [interval]

/-- Every interval in the partition is nonempty. -/
public theorem interval_nonempty {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    (P.interval j).Nonempty := by
  have hlt : P.bounds j.1 < P.bounds (j.1 + 1) := P.bounds_step j.1 j.2
  have hle : P.bounds (j.1 + 1) ≤ n := P.bounds_le_n (j.1 + 1)
  refine ⟨⟨P.bounds j.1, lt_of_lt_of_le hlt hle⟩, ?_⟩
  rw [mem_interval_iff]
  exact ⟨le_rfl, hlt⟩

/-- Cardinality of the `j`-th interval equals `bounds (j + 1) - bounds j`. -/
public theorem interval_card {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    (P.interval j).card = P.bounds (j.1 + 1) - P.bounds j.1 := by
  have hle : P.bounds (j.1 + 1) ≤ n := P.bounds_le_n (j.1 + 1)
  have hbij :
      (P.interval j).card = (Finset.Ico (P.bounds j.1) (P.bounds (j.1 + 1))).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      rw [mem_interval_iff] at hi
      exact Finset.mem_Ico.mpr hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm.2 hle⟩, (mem_interval_iff P j _).mpr hm, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Positive cardinality of every interval. -/
public theorem interval_card_pos {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    0 < (P.interval j).card :=
  Finset.card_pos.mpr (P.interval_nonempty j)

/-- Leftmost (minimum index) element of the `j`-th interval. -/
public def leftElem {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) : Fin n :=
  ⟨P.bounds j.1, lt_of_lt_of_le (P.bounds_step j.1 j.2) (P.bounds_le_n (j.1 + 1))⟩

/-- Rightmost (maximum index) element of the `j`-th interval. -/
public def rightElem {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) : Fin n :=
  ⟨P.bounds (j.1 + 1) - 1, by
    have hlt := P.bounds_step j.1 j.2
    have hle := P.bounds_le_n (j.1 + 1)
    omega⟩

/-- Underlying index of `leftElem j`. -/
public theorem leftElem_val {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    (P.leftElem j).1 = P.bounds j.1 := by
  simp [leftElem]

/-- Underlying index of `rightElem j`. -/
public theorem rightElem_val {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    (P.rightElem j).1 = P.bounds (j.1 + 1) - 1 := by
  simp [rightElem]

/-- Left endpoints are monotone in the interval index. -/
public theorem leftElem_le_leftElem {n : ℕ} (P : IntervalPartition n)
    {j₁ j₂ : Fin P.numIntervals} (h : j₁ ≤ j₂) : P.leftElem j₁ ≤ P.leftElem j₂ := by
  change (P.leftElem j₁).1 ≤ (P.leftElem j₂).1
  rw [leftElem_val, leftElem_val]
  exact P.bounds_mono h

/-- The leftmost element belongs to its interval. -/
public theorem leftElem_mem_interval {n : ℕ} (P : IntervalPartition n)
    (j : Fin P.numIntervals) : P.leftElem j ∈ P.interval j := by
  rw [mem_interval_iff]
  exact ⟨le_rfl, P.bounds_step j.1 j.2⟩

/-- The rightmost element belongs to its interval. -/
public theorem rightElem_mem_interval {n : ℕ} (P : IntervalPartition n)
    (j : Fin P.numIntervals) : P.rightElem j ∈ P.interval j := by
  rw [mem_interval_iff]
  have hlt := P.bounds_step j.1 j.2
  simp only [rightElem]
  omega

/-- Every element of `P.interval j` lies between `leftElem j` and `rightElem j`. -/
public theorem leftElem_le_of_mem {n : ℕ} (P : IntervalPartition n) {j : Fin P.numIntervals}
    {i : Fin n} (hi : i ∈ P.interval j) : P.leftElem j ≤ i := by
  rw [mem_interval_iff] at hi
  exact hi.1

/-- Every element of `P.interval j` is at most `rightElem j`. -/
public theorem le_rightElem_of_mem {n : ℕ} (P : IntervalPartition n) {j : Fin P.numIntervals}
    {i : Fin n} (hi : i ∈ P.interval j) : i ≤ P.rightElem j := by
  rw [mem_interval_iff] at hi
  change i.1 ≤ P.bounds (j.1 + 1) - 1
  omega

/-- Adjacent intervals satisfy `rightElem j < leftElem (j + 1)`. -/
public theorem rightElem_lt_leftElem_succ {n : ℕ} (P : IntervalPartition n)
    {j : ℕ} (hj : j + 1 < P.numIntervals) :
    P.rightElem ⟨j, Nat.lt_of_succ_lt hj⟩ < P.leftElem ⟨j + 1, hj⟩ := by
  change P.bounds (j + 1) - 1 < P.bounds (j + 1)
  have hlt := P.bounds_step j (Nat.lt_of_succ_lt hj)
  omega

/-- Distinct intervals are disjoint. -/
public theorem interval_disjoint {n : ℕ} (P : IntervalPartition n)
    {j₁ j₂ : Fin P.numIntervals} (hne : j₁ ≠ j₂) :
    Disjoint (P.interval j₁) (P.interval j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_interval_iff] at hi₁ hi₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : P.bounds (j₁.1 + 1) ≤ P.bounds j₂.1 := P.bounds_mono (Nat.succ_le_of_lt hlt)
    omega
  · have hle : P.bounds (j₂.1 + 1) ≤ P.bounds j₁.1 := P.bounds_mono (Nat.succ_le_of_lt hgt)
    omega

/-- Every `i : Fin n` belongs to some interval of `P`. -/
public theorem exists_mem_interval {n : ℕ} (P : IntervalPartition n) (i : Fin n) :
    ∃ j : Fin P.numIntervals, i ∈ P.interval j := by
  have hex : ∃ k ≤ P.numIntervals, i.1 < P.bounds k :=
    ⟨P.numIntervals, le_rfl, by rw [P.bounds_ge P.numIntervals le_rfl]; exact i.2⟩
  classical
  let k := Nat.find hex
  have hk : k ≤ P.numIntervals ∧ i.1 < P.bounds k := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    have hi0 := hk.2
    rw [hk0, P.bounds_zero] at hi0
    exact Nat.not_lt_zero _ hi0
  have hprev : ¬ (i.1 < P.bounds (k - 1)) := by
    intro hlt
    exact Nat.find_min hex (Nat.sub_lt hkpos Nat.one_pos) ⟨by omega, hlt⟩
  refine ⟨⟨k - 1, by omega⟩, ?_⟩
  rw [mem_interval_iff]
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc]
  exact ⟨Nat.le_of_not_lt hprev, hk.2⟩

/-- The unique interval index containing `i : Fin n`. -/
public noncomputable def intervalOf {n : ℕ} (P : IntervalPartition n) (i : Fin n) :
    Fin P.numIntervals :=
  (P.exists_mem_interval i).choose

/-- Every element belongs to `P.interval (P.intervalOf i)`. -/
public theorem mem_interval_intervalOf {n : ℕ} (P : IntervalPartition n) (i : Fin n) :
    i ∈ P.interval (P.intervalOf i) :=
  (P.exists_mem_interval i).choose_spec

/-- Uniqueness of the interval containing `i`. -/
public theorem intervalOf_eq_of_mem {n : ℕ} (P : IntervalPartition n)
    {j : Fin P.numIntervals} {i : Fin n} (hi : i ∈ P.interval j) :
    P.intervalOf i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.interval_disjoint hne) (P.mem_interval_intervalOf i) hi

/-- The intervals cover `Finset.univ`. -/
public theorem biUnion_interval {n : ℕ} (P : IntervalPartition n) :
    Finset.univ.biUnion P.interval = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact P.exists_mem_interval i

/-- Summing any function over `Fin n` decomposes as a sum over intervals of `P`. -/
public theorem sum_eq_sum_intervals {n : ℕ} {M : Type*} [AddCommMonoid M]
    (P : IntervalPartition n) (f : Fin n → M) :
    ∑ i : Fin n, f i = ∑ j : Fin P.numIntervals, ∑ i ∈ P.interval j, f i := by
  rw [← P.biUnion_interval, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => P.interval_disjoint hne)]

/-- Sum of interval cardinalities equals `n`. -/
public theorem sum_interval_card {n : ℕ} (P : IntervalPartition n) :
    ∑ j : Fin P.numIntervals, (P.interval j).card = n := by
  have h := P.sum_eq_sum_intervals (fun _ : Fin n => (1 : ℕ))
  simpa using h.symm

/-- Reversed interval partition of `Fin n`, mapping intervals from right to left. -/
@[expose]
public def reverse {n : ℕ} (P : IntervalPartition n) : IntervalPartition n where
  numIntervals := P.numIntervals
  bounds k := if k ≤ P.numIntervals then n - P.bounds (P.numIntervals - k) else n
  bounds_zero := by
    simp [P.bounds_ge P.numIntervals le_rfl]
  bounds_ge k hk := by
    by_cases h : k ≤ P.numIntervals
    · have hkeq : k = P.numIntervals := le_antisymm h hk
      subst hkeq
      simp [P.bounds_zero]
    · simp [h]
  bounds_step k hk := by
    have hk1 : k ≤ P.numIntervals := hk.le
    have hk2 : k + 1 ≤ P.numIntervals := Nat.succ_le_of_lt hk
    simp only [hk1, hk2, ↓reduceIte]
    have hlt : P.bounds (P.numIntervals - (k + 1)) < P.bounds (P.numIntervals - k) := by
      have hsub : P.numIntervals - (k + 1) + 1 = P.numIntervals - k := by omega
      rw [← hsub]
      exact P.bounds_step _ (by omega)
    have hle : P.bounds (P.numIntervals - k) ≤ n := P.bounds_le_n _
    omega

/-- Interval `j` of `P.reverse` is the image of `P.interval j.rev` under `Fin.rev`. -/
public theorem reverse_interval {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    P.reverse.interval j = (P.interval j.rev).map Fin.revPerm.toEmbedding := by
  ext i
  rw [mem_interval_iff P.reverse j i]
  simp only [Finset.mem_map, mem_interval_iff, Fin.revPerm_apply, Equiv.coe_toEmbedding]
  have hj1 : j.1 ≤ P.numIntervals := j.2.le
  have hj2 : j.1 + 1 ≤ P.numIntervals := Nat.succ_le_of_lt j.2
  have hb1 : P.reverse.bounds j.1 = n - P.bounds (P.numIntervals - j.1) := by
    simp [reverse, hj1]
  have hb2 : P.reverse.bounds (j.1 + 1) = n - P.bounds (P.numIntervals - (j.1 + 1)) := by
    simp [reverse, hj2]
  have hrev1 : j.rev.1 = P.numIntervals - (j.1 + 1) := by simp [Fin.val_rev]
  have hrev2 : j.rev.1 + 1 = P.numIntervals - j.1 := by
    have := j.2
    omega
  have hle1 : P.bounds (P.numIntervals - j.1) ≤ n := P.bounds_le_n _
  have hle2 : P.bounds (P.numIntervals - (j.1 + 1)) ≤ n := P.bounds_le_n _
  rw [hb1, hb2]
  constructor
  · intro hi
    refine ⟨i.rev, ?_, Fin.rev_rev i⟩
    rw [hrev2, hrev1]
    have hi_lt := i.2
    have hval : i.rev.1 = n - (i.1 + 1) := by simp [Fin.val_rev]
    omega
  · rintro ⟨x, hx, rfl⟩
    rw [hrev2, hrev1] at hx
    have hx_lt := x.2
    have hval : x.rev.1 = n - (x.1 + 1) := by simp [Fin.val_rev]
    omega

/-- Interval `Fin.revPerm j` of `P.reverse` is the image of `P.interval j` under `Fin.rev`. -/
public theorem reverse_interval_rev {n : ℕ} (P : IntervalPartition n) (j : Fin P.numIntervals) :
    P.reverse.interval (Fin.revPerm j) = (P.interval j).map Fin.revPerm.toEmbedding := by
  have h := P.reverse_interval j.rev
  rw [Fin.rev_rev] at h
  exact h

end IntervalPartition

/-- Flattened distribution `(D^f)^{\mathcal{I}}` averaging `D` uniformly on each interval of `P`
(`main.tex:159`). -/
public noncomputable def flattenedPMF {n : ℕ} (P : IntervalPartition n) (D : PMF (Fin n)) :
    PMF (Fin n) :=
  PMF.ofFintype
    (fun i => (∑ t ∈ P.interval (P.intervalOf i), D t) / (P.interval (P.intervalOf i)).card)
    (by
      rw [P.sum_eq_sum_intervals]
      have hterm :
          ∀ j : Fin P.numIntervals,
            (∑ i ∈ P.interval j,
              (∑ t ∈ P.interval (P.intervalOf i), D t) / (P.interval (P.intervalOf i)).card) =
            ∑ t ∈ P.interval j, D t := by
        intro j
        have hcongr :
            (∑ i ∈ P.interval j,
              (∑ t ∈ P.interval (P.intervalOf i), D t) / (P.interval (P.intervalOf i)).card) =
            ∑ _i ∈ P.interval j, (∑ t ∈ P.interval j, D t) / (P.interval j).card := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [P.intervalOf_eq_of_mem hi]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hpos : ((P.interval j).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (P.interval_card_pos j).ne'
        exact ENNReal.mul_div_cancel hpos (ENNReal.natCast_ne_top _)
      simp_rw [hterm]
      rw [← P.sum_eq_sum_intervals]
      simpa [tsum_fintype] using D.tsum_coe)

/-- Real-valued probability mass of `flattenedPMF` on an element `i ∈ P.interval j`. -/
public theorem flattenedPMF_apply_toReal {n : ℕ} (P : IntervalPartition n) (D : PMF (Fin n))
    {j : Fin P.numIntervals} {i : Fin n} (hi : i ∈ P.interval j) :
    (flattenedPMF P D i).toReal =
      (∑ t ∈ P.interval j, (D t).toReal) / (P.interval j).card := by
  have hne : ∀ t ∈ P.interval j, D t ≠ ⊤ := fun t _ => D.apply_ne_top t
  simp only [flattenedPMF, PMF.ofFintype_apply, P.intervalOf_eq_of_mem hi]
  rw [ENNReal.toReal_div, ENNReal.toReal_sum hne, ENNReal.toReal_natCast]

/-- Total variation distance between `D` and its flattening `flattenedPMF P D` decomposes as a
sum over the intervals of `P`. -/
public theorem dist_flattenedPMF_eq {n : ℕ} (P : IntervalPartition n) (D : PMF (Fin n)) :
    dist D (flattenedPMF P D) =
      (∑ j : Fin P.numIntervals,
        ∑ i ∈ P.interval j,
          |(D i).toReal - (∑ t ∈ P.interval j, (D t).toReal) / (P.interval j).card|) / 2 := by
  rw [dist_eq, P.sum_eq_sum_intervals]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [flattenedPMF_apply_toReal P D hi]

/-! ### Unimodality, Weight Neighborhoods, Weight Covers, and Support Size -/

/-- A weight vector is unimodal (valley-shaped) if it is non-increasing up to some index `m`
and non-decreasing from `m` onward (`main.tex:294,306`). -/
public def IsUnimodal {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ m : Fin n,
    (∀ i j : Fin n, i ≤ j → j ≤ m → w j ≤ w i) ∧
    (∀ i j : Fin n, m ≤ i → i ≤ j → w i ≤ w j)

/-- A weight vector is strictly unimodal (valley-shaped) if it is strictly decreasing up to
some index `m` and strictly increasing from `m` onward. -/
public def IsStrictUnimodal {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ m : Fin n,
    (∀ i j : Fin n, i < j → j ≤ m → w j < w i) ∧
    (∀ i j : Fin n, m ≤ i → i < j → w i < w j)

/-- Characterization of `IsUnimodal`. -/
public theorem isUnimodal_iff {n : ℕ} (w : Fin n → ℝ) :
    IsUnimodal w ↔
      ∃ m : Fin n,
        (∀ i j : Fin n, i ≤ j → j ≤ m → w j ≤ w i) ∧
        (∀ i j : Fin n, m ≤ i → i ≤ j → w i ≤ w j) := Iff.rfl

/-- Characterization of `IsStrictUnimodal`. -/
public theorem isStrictUnimodal_iff {n : ℕ} (w : Fin n → ℝ) :
    IsStrictUnimodal w ↔
      ∃ m : Fin n,
        (∀ i j : Fin n, i < j → j ≤ m → w j < w i) ∧
        (∀ i j : Fin n, m ≤ i → i < j → w i < w j) := Iff.rfl

/-- Every strictly unimodal weight vector is unimodal. -/
public theorem IsStrictUnimodal.isUnimodal {n : ℕ} {w : Fin n → ℝ}
    (hw : IsStrictUnimodal w) : IsUnimodal w := by
  rcases hw with ⟨m, hdec, hinc⟩
  refine ⟨m, ?_, ?_⟩
  · intro i j hij hjm
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hdec i j hlt hjm).le
  · intro i j hmi hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hinc i j hmi hlt).le

/-- Multiplicative `ε`-neighborhood `U_ε(i) = {j | w(i)/(1+ε) ≤ w(j) ≤ (1+ε) w(i)}`
(`main.tex:337,373`). -/
public noncomputable def neighborhood {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => w i / (1 + ε) ≤ w j ∧ w j ≤ (1 + ε) * w i

/-- Membership characterization for `neighborhood`. -/
public theorem mem_neighborhood_iff {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    j ∈ neighborhood w ε i ↔ w i / (1 + ε) ≤ w j ∧ w j ≤ (1 + ε) * w i := by
  classical
  simp [neighborhood]

/-- Neighborhood is invariant under positive scaling of the weight vector. -/
public theorem neighborhood_scale {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (ε : ℝ)
    (i : Fin n) :
    neighborhood (fun j => w j / c) ε i = neighborhood w ε i := by
  ext j
  simp only [mem_neighborhood_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [div_right_comm] at h1
      exact (div_le_div_iff_of_pos_right hc).mp h1
    · rw [← mul_div_assoc] at h2
      exact (div_le_div_iff_of_pos_right hc).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [div_right_comm]
      exact (div_le_div_iff_of_pos_right hc).mpr h1
    · rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hc).mpr h2

/-- Set `U_{ε₁}(R) = ⋃_{r ∈ R} U_{ε₁}(r)` of elements `ε₁`-covered by `R`
(`def: weight_cover`, `main.tex:388-390`). -/
public noncomputable def weightCoverSet {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (R : Finset (Fin n)) : Finset (Fin n) :=
  R.biUnion (neighborhood w ε)

/-- Membership characterization for `weightCoverSet`. -/
public theorem mem_weightCoverSet_iff {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (R : Finset (Fin n)) (j : Fin n) :
    j ∈ weightCoverSet w ε R ↔ ∃ r ∈ R, j ∈ neighborhood w ε r := by
  simp [weightCoverSet]

/-- `weightCoverSet` is invariant under positive scaling of the weight vector. -/
public theorem weightCoverSet_scale {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (ε : ℝ) (R : Finset (Fin n)) :
    weightCoverSet (fun j => w j / c) ε R = weightCoverSet w ε R := by
  ext j
  simp [mem_weightCoverSet_iff, neighborhood_scale w hc]

/-- Weight cover for a distribution `D` over `Fin n`: `R` is an `(ε₁, ε₂)`-cover if
`D([n] \ U_{ε₁}(R)) ≤ ε₂` (`def: weight_cover`, `main.tex:388-390`). -/
public def IsWeightCover {n : ℕ} (D : PMF (Fin n)) (ε₁ ε₂ : ℝ) (R : Finset (Fin n)) : Prop :=
  (D.toOuterMeasure
    ((Finset.univ \ weightCoverSet (fun i => (D i).toReal) ε₁ R : Finset (Fin n)) :
      Set (Fin n))).toReal ≤ ε₂

/-- Characterization of `IsWeightCover` as a finite sum over uncovered elements. -/
public theorem isWeightCover_iff {n : ℕ} (D : PMF (Fin n)) (ε₁ ε₂ : ℝ) (R : Finset (Fin n)) :
    IsWeightCover D ε₁ ε₂ R ↔
      ∑ i ∈ Finset.univ \ weightCoverSet (fun i => (D i).toReal) ε₁ R, (D i).toReal ≤ ε₂ := by
  unfold IsWeightCover
  rw [toOuterMeasure_finset_toReal]

/-- Weight cover for a weighted universe: `W([n] \ U_{ε₁}(R)) ≤ ε₂ · W`
(`main.tex:391,397`). -/
public abbrev IsWeightCoverWeight {n : ℕ} (w : Fin n → ℝ) (ε₁ ε₂ : ℝ)
    (R : Finset (Fin n)) : Prop :=
  subsetWeight w (Finset.univ \ weightCoverSet w ε₁ R) ≤ ε₂ * totalWeight w

/-- `IsWeightCover` for `weightPMF w` is equivalent to `IsWeightCoverWeight` for `w`. -/
public theorem isWeightCover_weightPMF_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) (ε₁ ε₂ : ℝ) (R : Finset (Fin n)) :
    IsWeightCover (weightPMF w hw hW) ε₁ ε₂ R ↔ IsWeightCoverWeight w ε₁ ε₂ R := by
  unfold IsWeightCover IsWeightCoverWeight
  have hfun : (fun i => (weightPMF w hw hW i).toReal) = fun i => w i / totalWeight w := by
    funext i
    exact weightPMF_apply_toReal hw hW i
  rw [hfun, weightCoverSet_scale w hW, weightPMF_toOuterMeasure_finset_toReal hw hW,
    div_le_iff₀ hW]

/-- Support of a weighted universe: the set of indices with strictly positive weight
(`main.tex:322`). -/
public noncomputable def weightSupport {n : ℕ} (w : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => 0 < w i

/-- Membership characterization for `weightSupport`. -/
public theorem mem_weightSupport_iff {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    i ∈ weightSupport w ↔ 0 < w i := by
  classical
  simp [weightSupport]

/-- Support size `k = |{i ∈ Fin n | w(i) > 0}|` of a weighted universe (`main.tex:322`). -/
public noncomputable abbrev supportSize {n : ℕ} (w : Fin n → ℝ) : ℕ :=
  (weightSupport w).card

/-- Every element covered by positive-weight representatives lies in `weightSupport w`. -/
public theorem weightCoverSet_subset_weightSupport {n : ℕ} {w : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {R : Finset (Fin n)} (hR : ∀ r ∈ R, 0 < w r) :
    weightCoverSet w ε R ⊆ weightSupport w := by
  intro j hj
  rw [mem_weightCoverSet_iff] at hj
  rcases hj with ⟨r, hr, hjr⟩
  rw [mem_neighborhood_iff] at hjr
  rw [mem_weightSupport_iff]
  exact lt_of_lt_of_le (div_pos (hR r hr) (by linarith)) hjr.1

end Papers.arxiv_2504_15153
