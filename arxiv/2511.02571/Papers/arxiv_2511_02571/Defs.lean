module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana Manzhos, Tetiana Ianevych, Olga
   Melnyk, "Average Precision at Cutoff k under Random Rankings: Expectation and Variance",
   arXiv:2511.02571 (v1), https://arxiv.org/abs/2511.02571. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Definitions for Average Precision at Cutoff $k$ under Random Rankings

This module defines the Information Retrieval ranking evaluation metrics $P@i$, $AP@k$, and
$MAP@k$, second-order harmonic numbers $H_k^{(2)}$, the offline (sampling without replacement)
and online (sampling with replacement) probabilistic relevance models, and the closed-form
expectation and variance expressions in Manzhos, Ianevych, and Melnyk (`arXiv:2511.02571v1`).

## Main declarations
- `precisionAt`: precision at cutoff $i$, $P@i = \frac{1}{i}\sum_{j=1}^i \mathrm{rel}(j)$.
- `averagePrecisionAt`: average precision at cutoff $k$ normalized by $k$ (`eq1`).
- `averagePrecisionAtMin`: average precision at cutoff $k$ normalized by $\min(m, k)$ (`eq2`).
- `meanAveragePrecisionAt`: mean average precision across a finite user set $U$ (`eq3`).
- `harmonicSecond`: second-order harmonic number $H_k^{(2)} = \sum_{i=1}^k i^{-2}$.
- `worSubsets`, `worMeasure`, `worRel`, `permRelevantSet`, `permMeasure`, `permRel`: offline
  sampling-without-replacement models on uniform $m$-subsets and uniform permutations.
- `wrMeasure`, `wrRel`: online i.i.d. $\mathrm{Bernoulli}(p)$ relevance model.
- `expectedAPWor`, `worCoeffA`..`worCoeffG`, `varianceAPWor`: closed-form offline expectation and
  variance expressions (`th1wor`, `th2wor`).
- `expectedAPWr`, `varianceAPWr`: closed-form online expectation and variance expressions
  (`th1wr`, `th2wr`).

## Source correspondence
- `precisionAt`, `averagePrecisionAt`: `ManzhosIanevychMelnyk.tex` Section 3, Equation (3.1)
  (`eq1`).
- `averagePrecisionAtMin`: `ManzhosIanevychMelnyk.tex` Section 3, Equation (3.2) (`eq2`).
- `meanAveragePrecisionAt`: `ManzhosIanevychMelnyk.tex` Section 3, Equation (3.3) (`eq3`).
- `expectedAPWor`: `ManzhosIanevychMelnyk.tex` Section 4, Theorem 4.2 (`th1wor`).
- `worCoeffA`..`worCoeffG`, `varianceAPWor`: `ManzhosIanevychMelnyk.tex` Section 4, Theorem 4.4
  (`th2wor`).
- `expectedAPWr`: `ManzhosIanevychMelnyk.tex` Section 5, Theorem 5.1, Equation (5.1) (`th1wr`,
  `eq5`).
- `varianceAPWr`: `ManzhosIanevychMelnyk.tex` Section 5, Theorem 5.2 (`th2wr`).
-/

namespace Papers.arxiv_2511_02571

open MeasureTheory ProbabilityTheory Finset

@[expose] public section

/-- Precision at position `i` (`1`-indexed), $P@i = \frac{1}{i}\sum_{j=1}^i \mathrm{rel}(j)$. -/
noncomputable def precisionAt (rel : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 i, rel j) / (i : ℝ)

/-- Unfolding lemma for `precisionAt`. -/
lemma precisionAt_def (rel : ℕ → ℝ) (i : ℕ) :
    precisionAt rel i = (∑ j ∈ Finset.Icc 1 i, rel j) / (i : ℝ) :=
  rfl

@[simp]
lemma precisionAt_zero (rel : ℕ → ℝ) : precisionAt rel 0 = 0 := by
  simp [precisionAt_def]

/-- Average Precision at cutoff `k` normalized by `k`,
$AP@k = \frac{1}{k}\sum_{i=1}^k P@i \cdot \mathrm{rel}(i)$. -/
noncomputable def averagePrecisionAt (rel : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, precisionAt rel i * rel i

/-- Unfolding lemma for `averagePrecisionAt`. -/
lemma averagePrecisionAt_def (rel : ℕ → ℝ) (k : ℕ) :
    averagePrecisionAt rel k = (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, precisionAt rel i * rel i :=
  rfl

@[simp]
lemma averagePrecisionAt_zero (rel : ℕ → ℝ) : averagePrecisionAt rel 0 = 0 := by
  simp [averagePrecisionAt_def]

/-- Average Precision at cutoff `k` normalized by `min m k`,
$AP@k = \frac{1}{\min(m, k)}\sum_{i=1}^k P@i \cdot \mathrm{rel}(i)$. -/
noncomputable def averagePrecisionAtMin (rel : ℕ → ℝ) (m k : ℕ) : ℝ :=
  (1 / ((min m k : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 k, precisionAt rel i * rel i

/-- Unfolding lemma for `averagePrecisionAtMin`. -/
lemma averagePrecisionAtMin_def (rel : ℕ → ℝ) (m k : ℕ) :
    averagePrecisionAtMin rel m k =
      (1 / ((min m k : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 k, precisionAt rel i * rel i :=
  rfl

@[simp]
lemma averagePrecisionAtMin_zero_left (rel : ℕ → ℝ) (k : ℕ) :
    averagePrecisionAtMin rel 0 k = 0 := by
  simp [averagePrecisionAtMin_def]

@[simp]
lemma averagePrecisionAtMin_zero_right (rel : ℕ → ℝ) (m : ℕ) :
    averagePrecisionAtMin rel m 0 = 0 := by
  simp [averagePrecisionAtMin_def]

/-- When `k ≤ m`, `averagePrecisionAtMin` agrees with `averagePrecisionAt`. -/
lemma averagePrecisionAtMin_eq_averagePrecisionAt_of_le (rel : ℕ → ℝ) {m k : ℕ} (hkm : k ≤ m) :
    averagePrecisionAtMin rel m k = averagePrecisionAt rel k := by
  rw [averagePrecisionAtMin_def, averagePrecisionAt_def, Nat.min_eq_right hkm]

/-- Mean Average Precision at cutoff `k` across a finite user set `U`,
$MAP@k = \frac{1}{\lvert U\rvert}\sum_{u \in U} AP@k_u$. -/
noncomputable def meanAveragePrecisionAt {ι : Type*} (U : Finset ι) (ap : ι → ℝ) : ℝ :=
  (1 / (U.card : ℝ)) * ∑ u ∈ U, ap u

/-- Unfolding lemma for `meanAveragePrecisionAt`. -/
lemma meanAveragePrecisionAt_def {ι : Type*} (U : Finset ι) (ap : ι → ℝ) :
    meanAveragePrecisionAt U ap = (1 / (U.card : ℝ)) * ∑ u ∈ U, ap u :=
  rfl

@[simp]
lemma meanAveragePrecisionAt_empty {ι : Type*} (ap : ι → ℝ) :
    meanAveragePrecisionAt (∅ : Finset ι) ap = 0 := by
  simp [meanAveragePrecisionAt_def]

/-- Second-order harmonic number $H_k^{(2)} = \sum_{i=1}^k \frac{1}{i^2}$. -/
def harmonicSecond (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 k, ((i : ℚ) ^ 2)⁻¹

/-- Unfolding lemma for `harmonicSecond`. -/
lemma harmonicSecond_def (k : ℕ) :
    harmonicSecond k = ∑ i ∈ Finset.Icc 1 k, ((i : ℚ) ^ 2)⁻¹ :=
  rfl

@[simp]
lemma harmonicSecond_zero : harmonicSecond 0 = 0 := by
  simp [harmonicSecond_def]

/-- Real cast of `harmonic k` expanded over `Finset.Icc 1 k`. -/
lemma harmonic_cast_real (k : ℕ) :
    (harmonic k : ℝ) = ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div]

/-- Real cast of `harmonicSecond k` expanded over `Finset.Icc 1 k`. -/
lemma harmonicSecond_cast_real (k : ℕ) :
    (harmonicSecond k : ℝ) = ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ) ^ 2) := by
  rw [harmonicSecond_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div]

/-- Collection of all `m`-element subsets of `{1, ..., N}` for offline sampling without
replacement. -/
def worSubsets (N m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powersetCard m

/-- Unfolding lemma for `worSubsets`. -/
lemma worSubsets_def (N m : ℕ) :
    worSubsets N m = (Finset.Icc 1 N).powersetCard m :=
  rfl

/-- Uniform probability measure over `m`-element subsets of `{1, ..., N}`. -/
noncomputable def worMeasure (N m : ℕ) : Measure (Finset ℕ) :=
  Measure.uniformOfFinset (worSubsets N m)

/-- Unfolding lemma for `worMeasure`. -/
lemma worMeasure_def (N m : ℕ) :
    worMeasure N m = Measure.uniformOfFinset (worSubsets N m) :=
  rfl

/-- Binary relevance indicator $I_j(S) \in \{0, 1\}$ for subset `S` at `1`-based rank `j`. -/
noncomputable def worRel (S : Finset ℕ) (j : ℕ) : ℝ :=
  if j ∈ S then 1 else 0

/-- Unfolding lemma for `worRel`. -/
lemma worRel_def (S : Finset ℕ) (j : ℕ) :
    worRel S j = if j ∈ S then 1 else 0 :=
  rfl

@[simp]
lemma worRel_of_mem {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) : worRel S j = 1 := by
  simp [worRel_def, hj]

@[simp]
lemma worRel_of_notMem {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) : worRel S j = 0 := by
  simp [worRel_def, hj]

/-- Relevant rank positions (`1`-indexed in `{1, ..., N}`) induced by placing `m` relevant items
into ranks selected by a permutation `σ : Equiv.Perm (Fin N)`. -/
def permRelevantSet (N m : ℕ) (σ : Equiv.Perm (Fin N)) : Finset ℕ :=
  (Finset.univ.filter fun idx : Fin N ↦ (σ idx).1 < m).image fun idx ↦ idx.1 + 1

/-- Unfolding lemma for `permRelevantSet`. -/
lemma permRelevantSet_def (N m : ℕ) (σ : Equiv.Perm (Fin N)) :
    permRelevantSet N m σ =
      (Finset.univ.filter fun idx : Fin N ↦ (σ idx).1 < m).image fun idx ↦ idx.1 + 1 :=
  rfl

/-- Uniform probability measure on permutations of `Fin N` equipped with the discrete
measurable space. -/
noncomputable def permMeasure (N : ℕ) : @Measure (Equiv.Perm (Fin N)) ⊤ :=
  @Measure.uniformOfFinset _ ⊤ Finset.univ

/-- Unfolding lemma for `permMeasure`. -/
lemma permMeasure_def (N : ℕ) :
    permMeasure N =
      @Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Equiv.Perm (Fin N))) :=
  rfl

/-- Binary relevance indicator induced by a ranking permutation `σ : Equiv.Perm (Fin N)`. -/
noncomputable def permRel (N m : ℕ) (σ : Equiv.Perm (Fin N)) (j : ℕ) : ℝ :=
  worRel (permRelevantSet N m σ) j

/-- Unfolding lemma for `permRel`. -/
lemma permRel_def (N m : ℕ) (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    permRel N m σ j = worRel (permRelevantSet N m σ) j :=
  rfl

/-- Product Bernoulli measure on `Fin k → Bool` for online sampling with replacement with
relevance probability `p ∈ [0, 1]`. -/
noncomputable def wrMeasure (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (Fin k → Bool) :=
  Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- Unfolding lemma for `wrMeasure`. -/
lemma wrMeasure_def (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    wrMeasure k p hp0 hp1 =
      Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩ :=
  rfl

/-- Binary relevance indicator $I_j(\omega) \in \{0, 1\}$ at `1`-based rank `j` for
$\omega : \mathrm{Fin}\ k \to \mathrm{Bool}$. -/
noncomputable def wrRel {k : ℕ} (ω : Fin k → Bool) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ k then if ω ⟨j - 1, by omega⟩ then 1 else 0 else 0

/-- Unfolding lemma for `wrRel`. -/
lemma wrRel_def {k : ℕ} (ω : Fin k → Bool) (j : ℕ) :
    wrRel ω j = if h : 1 ≤ j ∧ j ≤ k then if ω ⟨j - 1, by omega⟩ then 1 else 0 else 0 :=
  rfl

/-- Closed-form expected value $MAP_{WOR}@k$ under sampling without replacement (`th1wor`). -/
noncomputable def expectedAPWor (N m k : ℕ) : ℝ :=
  ((m : ℝ) / ((N : ℝ) * ((min k m : ℕ) : ℝ))) *
    (((m : ℝ) - 1) / ((N : ℝ) - 1) * (k : ℝ) +
      ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) * (harmonic k : ℝ))

/-- Unfolding lemma for `expectedAPWor`. -/
lemma expectedAPWor_def (N m k : ℕ) :
    expectedAPWor N m k =
      ((m : ℝ) / ((N : ℝ) * ((min k m : ℕ) : ℝ))) *
        (((m : ℝ) - 1) / ((N : ℝ) - 1) * (k : ℝ) +
          ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) * (harmonic k : ℝ)) :=
  rfl

/-- Coefficient $A$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffA (N m : ℕ) : ℝ :=
  1 - (m : ℝ) / (N : ℝ) -
    ((m : ℝ) - 1) / ((N : ℝ) - 1) *
      (3 - 2 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) -
        ((m : ℝ) / (N : ℝ)) * (2 - ((m : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffA`. -/
lemma worCoeffA_def (N m : ℕ) :
    worCoeffA N m =
      1 - (m : ℝ) / (N : ℝ) -
        ((m : ℝ) - 1) / ((N : ℝ) - 1) *
          (3 - 2 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) -
            ((m : ℝ) / (N : ℝ)) * (2 - ((m : ℝ) - 1) / ((N : ℝ) - 1))) :=
  rfl

/-- Coefficient $B$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffB (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
    (3 * (1 - ((m : ℝ) - 2) / ((N : ℝ) - 2)) -
      2 * ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffB`. -/
lemma worCoeffB_def (N m : ℕ) :
    worCoeffB N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
        (3 * (1 - ((m : ℝ) - 2) / ((N : ℝ) - 2)) -
          2 * ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1))) :=
  rfl

/-- Coefficient $C$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffC (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
    (((m : ℝ) - 2) / ((N : ℝ) - 2) - ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffC`. -/
lemma worCoeffC_def (N m : ℕ) :
    worCoeffC N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
        (((m : ℝ) - 2) / ((N : ℝ) - 2) - ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) :=
  rfl

/-- Coefficient $D$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffD (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
      (2 - 5 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) +
        3 * ((((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((N : ℝ) - 2) * ((N : ℝ) - 3)))) -
    ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1)) ^ 2

/-- Unfolding lemma for `worCoeffD`. -/
lemma worCoeffD_def (N m : ℕ) :
    worCoeffD N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
          (2 - 5 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) +
            3 * ((((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((N : ℝ) - 2) * ((N : ℝ) - 3)))) -
        ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1)) ^ 2 :=
  rfl

/-- Coefficient $E$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffE (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
    (3 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) * (1 - ((m : ℝ) - 3) / ((N : ℝ) - 3)) -
      ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffE`. -/
lemma worCoeffE_def (N m : ℕ) :
    worCoeffE N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
        (3 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) * (1 - ((m : ℝ) - 3) / ((N : ℝ) - 3)) -
          ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1))) :=
  rfl

/-- Coefficient $F$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffF (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
    ((((m : ℝ) - 2) / ((N : ℝ) - 2)) * (1 - ((m : ℝ) - 3) / ((N : ℝ) - 3)) -
      ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffF`. -/
lemma worCoeffF_def (N m : ℕ) :
    worCoeffF N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
        ((((m : ℝ) - 2) / ((N : ℝ) - 2)) * (1 - ((m : ℝ) - 3) / ((N : ℝ) - 3)) -
          ((m : ℝ) / (N : ℝ)) * (1 - ((m : ℝ) - 1) / ((N : ℝ) - 1))) :=
  rfl

/-- Coefficient $G$ in the closed-form variance of $AP@k$ without replacement (`th2wor`). -/
noncomputable def worCoeffG (N m : ℕ) : ℝ :=
  ((m : ℝ) - 1) / ((N : ℝ) - 1) *
    ((((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((N : ℝ) - 2) * ((N : ℝ) - 3)) -
      ((m : ℝ) / (N : ℝ)) * (((m : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Unfolding lemma for `worCoeffG`. -/
lemma worCoeffG_def (N m : ℕ) :
    worCoeffG N m =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) *
        ((((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((N : ℝ) - 2) * ((N : ℝ) - 3)) -
          ((m : ℝ) / (N : ℝ)) * (((m : ℝ) - 1) / ((N : ℝ) - 1))) :=
  rfl

/-- Closed-form variance $\mathrm{Var}_{WOR}(AP@k)$ under sampling without replacement
(`th2wor`). -/
noncomputable def varianceAPWor (N m k : ℕ) : ℝ :=
  (1 / ((min m k : ℕ) : ℝ) ^ 2) * ((m : ℝ) / (N : ℝ)) *
    ((k : ℝ) *
        (worCoeffC N m + 2 * (worCoeffE N m - worCoeffF N m) + ((k : ℝ) - 1) * worCoeffG N m) +
      (harmonic k : ℝ) * (worCoeffB N m - 2 * (worCoeffE N m - (k : ℝ) * worCoeffF N m)) +
      (harmonic k : ℝ) ^ 2 * worCoeffD N m +
      (harmonicSecond k : ℝ) * (worCoeffA N m - worCoeffD N m))

/-- Unfolding lemma for `varianceAPWor`. -/
lemma varianceAPWor_def (N m k : ℕ) :
    varianceAPWor N m k =
      (1 / ((min m k : ℕ) : ℝ) ^ 2) * ((m : ℝ) / (N : ℝ)) *
        ((k : ℝ) *
            (worCoeffC N m + 2 * (worCoeffE N m - worCoeffF N m) + ((k : ℝ) - 1) * worCoeffG N m) +
          (harmonic k : ℝ) * (worCoeffB N m - 2 * (worCoeffE N m - (k : ℝ) * worCoeffF N m)) +
          (harmonic k : ℝ) ^ 2 * worCoeffD N m +
          (harmonicSecond k : ℝ) * (worCoeffA N m - worCoeffD N m)) :=
  rfl

/-- Closed-form expected value $MAP_{WR}@k$ under sampling with replacement (`th1wr`, `eq5`). -/
noncomputable def expectedAPWr (k : ℕ) (p : ℝ) : ℝ :=
  p * (p + (1 - p) * (1 / (k : ℝ)) * (harmonic k : ℝ))

/-- Unfolding lemma for `expectedAPWr`. -/
lemma expectedAPWr_def (k : ℕ) (p : ℝ) :
    expectedAPWr k p = p * (p + (1 - p) * (1 / (k : ℝ)) * (harmonic k : ℝ)) :=
  rfl

/-- Closed-form variance $\mathrm{Var}_{WR}(AP@k)$ under sampling with replacement
(`th2wr`). -/
noncomputable def varianceAPWr (k : ℕ) (p : ℝ) : ℝ :=
  (5 / (k : ℝ)) * p ^ 3 * (1 - p) +
    (1 / (k : ℝ) ^ 2) * p * (1 - p) *
      (p * (1 - 2 * p) * (3 * (harmonic k : ℝ) + (harmonic k : ℝ) ^ 2) +
        (1 - p) * (1 - 3 * p) * (harmonicSecond k : ℝ))

/-- Unfolding lemma for `varianceAPWr`. -/
lemma varianceAPWr_def (k : ℕ) (p : ℝ) :
    varianceAPWr k p =
      (5 / (k : ℝ)) * p ^ 3 * (1 - p) +
        (1 / (k : ℝ) ^ 2) * p * (1 - p) *
          (p * (1 - 2 * p) * (3 * (harmonic k : ℝ) + (harmonic k : ℝ) ^ 2) +
            (1 - p) * (1 - 3 * p) * (harmonicSecond k : ℝ)) :=
  rfl

end

end Papers.arxiv_2511_02571
