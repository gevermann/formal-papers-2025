module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import «Papers».arxiv_2507_08108.MarginalDecay

import Mathlib.Algebra.Field.GeomSum

/-!
# Bandwidth-Truncated Mallows Distribution and Total Variation Bounds (`arXiv:2507.08108v1`)

This module formalizes the bandwidth-$k$ truncated weight matrix $A_n^{(k)}$, its permanent and
induced probability distribution $\mathbb{P}_{\alpha, \beta}^{(k)}$, exact total variation and
relative permanent error identities, and the logarithmic bandwidth approximation guarantee under
standard Lean axioms:

1. **Truncated weight matrix $A_n^{(k)}$ and permanent identities**: `truncatedMallowsMatrix`
   zeroing entries with $|i - j| > k$, `outOfBandSet` and `outOfBandFinset` ($S_n^{(k)}$), strict
   permanent positivity `permanent_truncatedMallowsMatrix_pos` for $k \ge 0$, permanent monotonicity
   `permanent_truncatedMallowsMatrix_le`, and exact permanent deficit identity
   `permanent_mallowsMatrix_sub_truncated`.
2. **Truncated distribution $\mathbb{P}_{\alpha, \beta}^{(k)}$ and exact total variation identity**:
   `truncatedMallowsPMF` and `truncatedMallowsMeasure`, proving via
   `MeasureTheory.tvDist_eq_tsum_abs_singleton` that
   $$\mathrm{tvDist}(\mathbb{P}_{\alpha, \beta}, \mathbb{P}_{\alpha, \beta}^{(k)}) =
     2 \, \mathbb{P}_{\alpha, \beta}(S_n^{(k)})$$
   (`tvDist_mallowsMeasure_truncatedMallowsMeasure`) and that the relative permanent error equals
   $\mathbb{P}_{\alpha, \beta}(S_n^{(k)})$ (`abs_sub_permanent_div_permanent_mallowsMatrix`).
3. **Geometric tail summation and logarithmic bandwidth bounds**: per-item tail bound
   `sum_mallowsMarginal_outOfBand_le`, out-of-band union bound `mallowsMeasure_outOfBandSet_le`,
   explicit $\alpha = 1$ bandwidth guarantee `truncatedMallows_approx_of_alpha_eq_one`, and unified
   $(\alpha, \beta)$ logarithmic bandwidth guarantee `exists_truncatedMallows_log_bandwidth`.

## Main declarations

* `Papers.«arxiv-2507.08108».truncatedMallowsMatrix`,
  `Papers.«arxiv-2507.08108».outOfBandSet`,
  `Papers.«arxiv-2507.08108».outOfBandFinset`,
  `Papers.«arxiv-2507.08108».permanent_truncatedMallowsMatrix_pos`,
  `Papers.«arxiv-2507.08108».permanent_truncatedMallowsMatrix_le`,
  `Papers.«arxiv-2507.08108».permanent_mallowsMatrix_sub_truncated`.
* `Papers.«arxiv-2507.08108».truncatedMallowsPMF`,
  `Papers.«arxiv-2507.08108».truncatedMallowsMeasure`,
  `Papers.«arxiv-2507.08108».tvDist_mallowsMeasure_truncatedMallowsMeasure`,
  `Papers.«arxiv-2507.08108».abs_sub_permanent_div_permanent_mallowsMatrix`.
* `Papers.«arxiv-2507.08108».sum_mallowsMarginal_outOfBand_le`,
  `Papers.«arxiv-2507.08108».mallowsMeasure_outOfBandSet_le`,
  `Papers.«arxiv-2507.08108».truncatedMallows_approx_of_alpha_eq_one`,
  `Papers.«arxiv-2507.08108».exists_truncatedMallows_log_bandwidth`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{sec:truncate approx}`, `\label{lm:tv_distance}`, lines 49–111):
  truncated matrix $A_n^{(k)}$, truncated distribution $\mathbb{P}_{\alpha, \beta}^{(k)}$, and
  logarithmic bandwidth guarantees for total variation distance and matrix permanent.
* `text/appendix.tex` (`\label{sec: truncation proof}`, lines 1170–1229): geometric tail sum,
  exact total variation identity, and union bound over out-of-band displacements.

## Formalization notes

* In `text/sampling.tex` (`\label{lm:tv_distance}`, line 104), the unshifted formula
  $k = \log(n/\varepsilon) \bigl(\log\frac{1 + e^{-2\beta}}{2 e^{-2\beta}}\bigr)^{-1}$ omits the
  additive constant from the geometric tail factor $\frac{4}{1 - c}$ (as well as the
  $\alpha$-dependent rate/threshold and the repaired $\alpha = 1$ constant
  $c = \frac{2 e^{-2\beta}}{1 + e^{-4\beta}}$). A compiling counterexample at
  $n = 8, \alpha = 1, \beta = 2, \varepsilon = 13/1250$ is proved in
  `TruncatedSamplingCounterexample.lean` (`counterexample_lemma33_unshifted_bandwidth`), while
  `truncatedMallows_approx_of_alpha_eq_one`
  and `exists_truncatedMallows_log_bandwidth` establish the repaired $C_1 \log(n/\varepsilon) + C_2$
  bandwidth bound.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### 1. Truncated Weight Matrix $A_n^{(k)}$ and Permanent Identities -/

/-- Bandwidth-$k$ truncated Mallows weight matrix
$A_n^{(k)}[i, j] = \exp(-\beta |i - j|^\alpha) \, \mathbf{1}_{\{|i - j| \le k\}}$. -/
noncomputable def truncatedMallowsMatrix (n : ℕ) (k α β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if coordAbsDiff i j ≤ k then mallowsMatrix n α β i j else 0

@[simp]
theorem truncatedMallowsMatrix_apply (n : ℕ) (k α β : ℝ) (i j : Fin n) :
    truncatedMallowsMatrix n k α β i j =
      if coordAbsDiff i j ≤ k then mallowsMatrix n α β i j else 0 :=
  rfl

/-- Every entry of `truncatedMallowsMatrix` is nonnegative. -/
theorem truncatedMallowsMatrix_nonneg (n : ℕ) (k α β : ℝ) (i j : Fin n) :
    0 ≤ truncatedMallowsMatrix n k α β i j := by
  rw [truncatedMallowsMatrix_apply]
  split_ifs
  · exact (mallowsMatrix_pos n α β i j).le
  · exact le_rfl

/-- Every entry of `truncatedMallowsMatrix` is bounded above by `mallowsMatrix`. -/
theorem truncatedMallowsMatrix_le_mallowsMatrix (n : ℕ) (k α β : ℝ) (i j : Fin n) :
    truncatedMallowsMatrix n k α β i j ≤ mallowsMatrix n α β i j := by
  rw [truncatedMallowsMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact (mallowsMatrix_pos n α β i j).le

@[simp]
theorem truncatedMallowsMatrix_transpose (n : ℕ) (k α β : ℝ) :
    (truncatedMallowsMatrix n k α β)ᵀ = truncatedMallowsMatrix n k α β := by
  ext i j
  simp only [Matrix.transpose_apply, truncatedMallowsMatrix_apply, coordAbsDiff_comm j i]
  have hm : mallowsMatrix n α β j i = mallowsMatrix n α β i j := by
    simpa using congrFun (congrFun (mallowsMatrix_transpose n α β) i) j
  rw [hm]

/-- Out-of-band permutation set $S_n^{(k)} = \{\pi \in S_n \mid \exists i,\, |\pi(i) - i| > k\}$. -/
def outOfBandSet (n : ℕ) (k : ℝ) : Set (Equiv.Perm (Fin n)) :=
  {π | ∃ i : Fin n, k < coordAbsDiff (π i) i}

/-- Definitional unfolding of `outOfBandSet`. -/
theorem outOfBandSet_def (n : ℕ) (k : ℝ) :
    outOfBandSet n k = {π | ∃ i : Fin n, k < coordAbsDiff (π i) i} :=
  rfl

@[simp, grind =]
theorem mem_outOfBandSet {n : ℕ} {k : ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ outOfBandSet n k ↔ ∃ i : Fin n, k < coordAbsDiff (π i) i :=
  Iff.rfl

/-- Finite set $S_n^{(k)}$ of permutations displacing at least one item beyond $k$. -/
noncomputable def outOfBandFinset (n : ℕ) (k : ℝ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π ↦ ∃ i : Fin n, k < coordAbsDiff (π i) i

@[simp, grind =]
theorem mem_outOfBandFinset {n : ℕ} {k : ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ outOfBandFinset n k ↔ ∃ i : Fin n, k < coordAbsDiff (π i) i := by
  classical
  simp [outOfBandFinset]

@[simp]
theorem coe_outOfBandFinset (n : ℕ) (k : ℝ) :
    (outOfBandFinset n k : Set (Equiv.Perm (Fin n))) = outOfBandSet n k := by
  ext π
  simp

/-- Product of entries of `truncatedMallowsMatrix` along $\pi$ equals `mallowsWeight α β π 1` when
$\pi$ is $k$-banded and $0$ otherwise. -/
theorem prod_truncatedMallowsMatrix_eq (n : ℕ) (k α β : ℝ) (π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i) =
      if ∀ i : Fin n, coordAbsDiff (π i) i ≤ k then mallowsWeight α β π 1 else 0 := by
  classical
  split_ifs with hband
  · rw [← prod_mallowsMatrix_eq_mallowsWeight]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [truncatedMallowsMatrix_apply, hband i, ↓reduceIte]
  · push Not at hband
    obtain ⟨i₀, hi₀⟩ := hband
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [truncatedMallowsMatrix_apply, not_le.mpr hi₀, ↓reduceIte]

/-- For $k \ge 0$, the permanent of `truncatedMallowsMatrix n k α β` is strictly positive. -/
theorem permanent_truncatedMallowsMatrix_pos (n : ℕ) {k : ℝ} (hk : 0 ≤ k) (α β : ℝ) :
    0 < (truncatedMallowsMatrix n k α β).permanent := by
  rw [Matrix.permanent]
  refine Finset.sum_pos' (fun π _ ↦ Finset.prod_nonneg fun i _ ↦
    truncatedMallowsMatrix_nonneg n k α β (π i) i) ⟨1, Finset.mem_univ 1, ?_⟩
  rw [prod_truncatedMallowsMatrix_eq]
  have h1 : ∀ i : Fin n, coordAbsDiff ((1 : Equiv.Perm (Fin n)) i) i ≤ k := fun i ↦ by
    simpa using hk
  split_ifs
  exact mallowsWeight_pos α β 1 1

/-- Nonzero permanent of `truncatedMallowsMatrix` for $k \ge 0$. -/
theorem permanent_truncatedMallowsMatrix_ne_zero (n : ℕ) {k : ℝ} (hk : 0 ≤ k) (α β : ℝ) :
    (truncatedMallowsMatrix n k α β).permanent ≠ 0 :=
  (permanent_truncatedMallowsMatrix_pos n hk α β).ne'

/-- The permanent of `truncatedMallowsMatrix` never exceeds the permanent of `mallowsMatrix`. -/
theorem permanent_truncatedMallowsMatrix_le (n : ℕ) (k α β : ℝ) :
    (truncatedMallowsMatrix n k α β).permanent ≤ (mallowsMatrix n α β).permanent := by
  rw [Matrix.permanent, Matrix.permanent]
  gcongr with π _
  · exact fun i _ ↦ truncatedMallowsMatrix_nonneg n k α β (π i) i
  · exact truncatedMallowsMatrix_le_mallowsMatrix n k α β (π _) _

/-- Exact permanent deficit: $\mathrm{per}(A_n) - \mathrm{per}(A_n^{(k)}) =
\sum_{\pi \in S_n^{(k)}} w(\pi)$. -/
theorem permanent_mallowsMatrix_sub_truncated (n : ℕ) (k α β : ℝ) :
    (mallowsMatrix n α β).permanent - (truncatedMallowsMatrix n k α β).permanent =
      ∑ π ∈ outOfBandFinset n k, mallowsWeight α β π 1 := by
  classical
  rw [permanent_mallowsMatrix, mallowsPartition_def, Matrix.permanent, ← Finset.sum_sub_distrib]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      mallowsWeight α β π 1 - (∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i) =
        if ∃ i : Fin n, k < coordAbsDiff (π i) i then mallowsWeight α β π 1 else 0 := by
    intro π
    rw [prod_truncatedMallowsMatrix_eq]
    by_cases h : ∀ i : Fin n, coordAbsDiff (π i) i ≤ k
    · have hnot : ¬∃ i : Fin n, k < coordAbsDiff (π i) i := by push Not; exact h
      simp [h, hnot]
    · have hex : ∃ i : Fin n, k < coordAbsDiff (π i) i := by push Not at h; exact h
      simp [h, hex]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext π; simp) fun _ _ ↦ rfl

/-! ### 2. Truncated Distribution $\mathbb{P}_{\alpha, \beta}^{(k)}$ and Exact TV Identity -/

/-- Unnormalized truncated weight $\prod_i A_n^{(k)}[\pi(i), i]$ of a permutation $\pi$. -/
noncomputable def truncatedMallowsWeight (n : ℕ) (k α β : ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i

/-- Definitional unfolding of `truncatedMallowsWeight`. -/
theorem truncatedMallowsWeight_def (n : ℕ) (k α β : ℝ) (π : Equiv.Perm (Fin n)) :
    truncatedMallowsWeight n k α β π = ∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i :=
  rfl

/-- Nonnegativity of `truncatedMallowsWeight`. -/
theorem truncatedMallowsWeight_nonneg (n : ℕ) (k α β : ℝ) (π : Equiv.Perm (Fin n)) :
    0 ≤ truncatedMallowsWeight n k α β π :=
  Finset.prod_nonneg fun i _ ↦ truncatedMallowsMatrix_nonneg n k α β (π i) i

/-- Probability mass function of the bandwidth-$k$ truncated $L_\alpha$-Mallows distribution
$\mathbb{P}_{\alpha, \beta}^{(k)}$ for $k \ge 0$. -/
noncomputable def truncatedMallowsPMF (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k) :
    PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype
    (fun π ↦ ENNReal.ofReal
      (truncatedMallowsWeight n k α β π / (truncatedMallowsMatrix n k α β).permanent))
    (by
      have hpos := permanent_truncatedMallowsMatrix_pos n hk α β
      have hnn : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          0 ≤ truncatedMallowsWeight n k α β π / (truncatedMallowsMatrix n k α β).permanent :=
        fun π _ ↦ div_nonneg (truncatedMallowsWeight_nonneg n k α β π) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div]
      have hsum : ∑ π : Equiv.Perm (Fin n), truncatedMallowsWeight n k α β π =
          (truncatedMallowsMatrix n k α β).permanent := rfl
      rw [hsum, div_self hpos.ne', ENNReal.ofReal_one])

@[simp]
theorem truncatedMallowsPMF_apply (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k) (π : Equiv.Perm (Fin n)) :
    truncatedMallowsPMF n k α β hk π =
      ENNReal.ofReal
        (truncatedMallowsWeight n k α β π / (truncatedMallowsMatrix n k α β).permanent) :=
  rfl

/-- Real-valued probability mass `(truncatedMallowsPMF n k α β hk π).toReal`. -/
theorem truncatedMallowsPMF_apply_toReal (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k)
    (π : Equiv.Perm (Fin n)) :
    (truncatedMallowsPMF n k α β hk π).toReal =
      truncatedMallowsWeight n k α β π / (truncatedMallowsMatrix n k α β).permanent := by
  rw [truncatedMallowsPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (truncatedMallowsWeight_nonneg n k α β π)
    (permanent_truncatedMallowsMatrix_pos n hk α β).le

/-- Probability measure on `Equiv.Perm (Fin n)` induced by `truncatedMallowsPMF`. -/
noncomputable def truncatedMallowsMeasure (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k) :
    Measure (Equiv.Perm (Fin n)) :=
  (truncatedMallowsPMF n k α β hk).toMeasure

/-- Definitional unfolding of `truncatedMallowsMeasure`. -/
theorem truncatedMallowsMeasure_def (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k) :
    truncatedMallowsMeasure n k α β hk = (truncatedMallowsPMF n k α β hk).toMeasure :=
  rfl

/-- `truncatedMallowsMeasure` is a probability measure for $k \ge 0$. -/
scoped instance instIsProbabilityMeasureTruncatedMallowsMeasure
    (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k) :
    IsProbabilityMeasure (truncatedMallowsMeasure n k α β hk) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp]
theorem truncatedMallowsMeasure_singleton (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k)
    (π : Equiv.Perm (Fin n)) :
    truncatedMallowsMeasure n k α β hk {π} = truncatedMallowsPMF n k α β hk π :=
  PMF.toMeasure_apply_singleton _ π (MeasurableSet.singleton π)

@[simp]
theorem truncatedMallowsMeasure_real_singleton (n : ℕ) (k α β : ℝ) (hk : 0 ≤ k)
    (π : Equiv.Perm (Fin n)) :
    (truncatedMallowsMeasure n k α β hk).real {π} =
      truncatedMallowsWeight n k α β π / (truncatedMallowsMatrix n k α β).permanent := by
  rw [measureReal_def, truncatedMallowsMeasure_singleton, truncatedMallowsPMF_apply_toReal]

private lemma mallowsMeasure_real_coe_finset (n : ℕ) (α β : ℝ)
    (F : Finset (Equiv.Perm (Fin n))) :
    (mallowsMeasure n α β 1).real (F : Set (Equiv.Perm (Fin n))) =
      setMallowsWeight n α β F / mallowsPartition n α β 1 := by
  have hofReal : ENNReal.ofReal (setMallowsWeight n α β F / mallowsPartition n α β 1) =
      (mallowsPMF n α β 1).toOuterMeasure (F : Set (Equiv.Perm (Fin n))) := by
    rw [setMallowsWeight_def, Finset.sum_div, PMF.toOuterMeasure_apply_fintype]
    have hsum : (∑ π ∈ F, mallowsWeight α β π 1 / mallowsPartition n α β 1) =
        ∑ π : Equiv.Perm (Fin n),
          if π ∈ F then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    have hnn : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        0 ≤ if π ∈ F then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0 := fun π _ ↦ by
      split_ifs
      · exact div_nonneg (mallowsWeight_nonneg α β π 1) (mallowsPartition_pos n α β 1).le
      · exact le_rfl
    rw [hsum, ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun π _ ↦ by by_cases hπ : π ∈ F <;> simp [Set.indicator, hπ]
  have hval_nn : 0 ≤ setMallowsWeight n α β F / mallowsPartition n α β 1 :=
    div_nonneg (setMallowsWeight_nonneg n α β F) (mallowsPartition_pos n α β 1).le
  rw [measureReal_def, mallowsMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    ← hofReal, ENNReal.toReal_ofReal hval_nn]

/-- Out-of-band probability expressed as slice weight divided by `mallowsPartition`. -/
theorem mallowsMeasure_real_outOfBandSet (n : ℕ) (k α β : ℝ) :
    (mallowsMeasure n α β 1).real (outOfBandSet n k) =
      setMallowsWeight n α β (outOfBandFinset n k) / mallowsPartition n α β 1 := by
  rw [← coe_outOfBandFinset, mallowsMeasure_real_coe_finset]

/-- Relative permanent error equals the exact out-of-band probability $\mathbb{P}_{\alpha, \beta}
(S_n^{(k)})$. -/
theorem abs_sub_permanent_div_permanent_mallowsMatrix (n : ℕ) (k α β : ℝ) :
    |(mallowsMatrix n α β).permanent - (truncatedMallowsMatrix n k α β).permanent| /
        (mallowsMatrix n α β).permanent =
      (mallowsMeasure n α β 1).real (outOfBandSet n k) := by
  have hsub_nn : 0 ≤ (mallowsMatrix n α β).permanent -
      (truncatedMallowsMatrix n k α β).permanent :=
    sub_nonneg.mpr (permanent_truncatedMallowsMatrix_le n k α β)
  rw [abs_of_nonneg hsub_nn, permanent_mallowsMatrix_sub_truncated,
    permanent_mallowsMatrix, mallowsMeasure_real_outOfBandSet, setMallowsWeight_def]

/-- Exact total variation identity: for $k \ge 0$,
$\mathrm{tvDist}(\mathbb{P}_{\alpha, \beta}, \mathbb{P}_{\alpha, \beta}^{(k)}) =
2 \, \mathbb{P}_{\alpha, \beta}(S_n^{(k)})$. -/
theorem tvDist_mallowsMeasure_truncatedMallowsMeasure (n : ℕ) {k : ℝ} (α β : ℝ) (hk : 0 ≤ k) :
    MeasureTheory.tvDist (mallowsMeasure n α β 1) (truncatedMallowsMeasure n k α β hk) =
      2 * (mallowsMeasure n α β 1).real (outOfBandSet n k) := by
  classical
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, mallowsMeasure_real_outOfBandSet,
    setMallowsWeight_def]
  set Z := mallowsPartition n α β 1 with hZ_def
  set Zk := (truncatedMallowsMatrix n k α β).permanent with hZk_def
  have hZ_pos : 0 < Z := mallowsPartition_pos n α β 1
  have hZk_pos : 0 < Zk := permanent_truncatedMallowsMatrix_pos n hk α β
  have hZk_le : Zk ≤ Z := by
    rw [hZk_def, hZ_def, ← permanent_mallowsMatrix]
    exact permanent_truncatedMallowsMatrix_le n k α β
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ outOfBandFinset n k)]
  have hfilt1 : Finset.univ.filter (· ∈ outOfBandFinset n k) = outOfBandFinset n k :=
    Finset.filter_univ_mem _
  rw [hfilt1]
  have hout : ∑ π ∈ outOfBandFinset n k,
        |(mallowsMeasure n α β 1).real {π} -
          (truncatedMallowsMeasure n k α β hk).real {π}| =
      (∑ π ∈ outOfBandFinset n k, mallowsWeight α β π 1) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [mallowsMeasure_real_singleton, truncatedMallowsMeasure_real_singleton,
      truncatedMallowsWeight_def, prod_truncatedMallowsMatrix_eq, ← hZ_def, ← hZk_def]
    have hnot : ¬∀ i : Fin n, coordAbsDiff (π i) i ≤ k := by
      push Not; exact mem_outOfBandFinset.mp hπ
    simp only [hnot, ↓reduceIte, zero_div, sub_zero]
    exact abs_of_nonneg (div_nonneg (mallowsWeight_nonneg α β π 1) hZ_pos.le)
  have hin : ∑ π ∈ Finset.univ.filter (· ∉ outOfBandFinset n k),
        |(mallowsMeasure n α β 1).real {π} -
          (truncatedMallowsMeasure n k α β hk).real {π}| =
      (∑ π ∈ outOfBandFinset n k, mallowsWeight α β π 1) / Z := by
    have hpt : ∀ π ∈ Finset.univ.filter (· ∉ outOfBandFinset n k),
        |(mallowsMeasure n α β 1).real {π} -
            (truncatedMallowsMeasure n k α β hk).real {π}| =
          mallowsWeight α β π 1 / Zk - mallowsWeight α β π 1 / Z := by
      intro π hπ
      have hband : ∀ i : Fin n, coordAbsDiff (π i) i ≤ k := by
        have hnot := (Finset.mem_filter.mp hπ).2
        rw [mem_outOfBandFinset] at hnot
        push Not at hnot
        exact hnot
      rw [mallowsMeasure_real_singleton, truncatedMallowsMeasure_real_singleton,
        truncatedMallowsWeight_def, prod_truncatedMallowsMatrix_eq, ← hZ_def, ← hZk_def]
      split_ifs
      rw [abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (mallowsWeight_nonneg α β π 1) hZk_pos hZk_le)
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have hsum_in : ∑ π ∈ Finset.univ.filter (· ∉ outOfBandFinset n k), mallowsWeight α β π 1 =
        Zk := by
      rw [hZk_def, Matrix.permanent]
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (· ∉ outOfBandFinset n k)
        (fun π ↦ ∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i)).symm
      rw [hsplit]
      have hzero : ∑ π ∈ Finset.univ.filter (fun π ↦ ¬π ∉ outOfBandFinset n k),
          (∏ i : Fin n, truncatedMallowsMatrix n k α β (π i) i) = 0 := by
        refine Finset.sum_eq_zero fun π hπ ↦ ?_
        have hm : π ∈ outOfBandFinset n k := by
          have := (Finset.mem_filter.mp hπ).2; tauto
        have hnot : ¬∀ i : Fin n, coordAbsDiff (π i) i ≤ k := by
          push Not; exact mem_outOfBandFinset.mp hm
        simp only [prod_truncatedMallowsMatrix_eq, hnot, ↓reduceIte]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun π hπ ↦ ?_
      have hband : ∀ i : Fin n, coordAbsDiff (π i) i ≤ k := by
        have hnot := (Finset.mem_filter.mp hπ).2
        rw [mem_outOfBandFinset] at hnot; push Not at hnot; exact hnot
      rw [prod_truncatedMallowsMatrix_eq]
      split_ifs
      rfl
    have hdiff_eq : Z - Zk = ∑ π ∈ outOfBandFinset n k, mallowsWeight α β π 1 := by
      rw [hZ_def, hZk_def, ← permanent_mallowsMatrix, permanent_mallowsMatrix_sub_truncated]
    rw [hsum_in, div_self hZk_pos.ne', ← hdiff_eq]
    field_simp [hZ_pos.ne']
  rw [hout, hin]
  ring

/-! ### 3. Geometric Tail Summation and Logarithmic Bandwidth Bounds -/

/-- Per-item out-of-band marginal tail bound: for $\alpha \ge 1, \beta > 0$, and
$k \ge k_0(\alpha, \beta)$, $\sum_{j : |j - i| > k} P_n(i, j) \le \frac{2 \, c(\alpha, \beta)^k}{1 -
c(\alpha, \beta)}$. -/
theorem sum_mallowsMarginal_outOfBand_le (n : ℕ) {k α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β)
    (hk : (marginalDecayThreshold α β : ℝ) ≤ k) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < coordAbsDiff j i),
        mallowsMarginal n α β i j) ≤
      2 * (marginalDecayRate α β) ^ k / (1 - marginalDecayRate α β) := by
  classical
  have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg _) hk
  set c := marginalDecayRate α β
  have hc_pos : 0 < c := marginalDecayRate_pos α β
  have hc_lt : c < 1 := marginalDecayRate_lt_one (by linarith) hβ
  set K := Nat.floor k
  have hK_ge : marginalDecayThreshold α β ≤ K := (Nat.le_floor_iff hk0).mpr hk
  let J := Finset.univ.filter fun j : Fin n ↦ k < coordAbsDiff j i
  let dOf : Fin n → ℕ := fun j ↦ Int.natAbs ((j : ℤ) - (i : ℤ))
  have hd_gt : ∀ j ∈ J, K + 1 ≤ dOf j ∧ dOf j < n + 1 := by
    intro j hj
    have hkj : k < coordAbsDiff j i := (Finset.mem_filter.mp hj).2
    have hcast : coordAbsDiff j i = (dOf j : ℝ) := by
      rw [coordAbsDiff_def]
      rcases le_total i.val j.val with hij | hji
      · have hd : dOf j = j.val - i.val := by dsimp [dOf]; omega
        rw [hd, Nat.cast_sub hij, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
      · have hd : dOf j = i.val - j.val := by dsimp [dOf]; omega
        rw [abs_sub_comm, hd, Nat.cast_sub hji,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
    rw [hcast] at hkj
    have hnot_le : ¬dOf j ≤ K := fun hle ↦ not_le.mpr hkj ((Nat.le_floor_iff hk0).mp hle)
    refine ⟨by omega, ?_⟩
    dsimp [dOf]
    omega
  have hpt : ∀ j ∈ J, mallowsMarginal n α β i j ≤ c ^ dOf j := fun j hj ↦
    mallowsMarginal_le_marginalDecayRate_pow hα hβ
      (by have h := (hd_gt j hj).1; dsimp [dOf] at h; omega)
  have hpart : J = (Finset.Ico (K + 1) (n + 1)).biUnion (fun d ↦ J.filter fun j ↦ dOf j = d) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨dOf j, hd_gt j hj, hj, rfl⟩, fun ⟨_, _, hj, _⟩ ↦ hj⟩
  have hdisj : ((Finset.Ico (K + 1) (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun d ↦ J.filter fun j ↦ dOf j = d) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hfib : ∀ d ∈ Finset.Ico (K + 1) (n + 1),
      (J.filter fun j ↦ dOf j = d).card ≤ 2 := by
    intro d _
    let j₁ : Fin n := if h : i.val + d < n then ⟨i.val + d, h⟩ else i
    let j₂ : Fin n := if h : d ≤ i.val then ⟨i.val - d, by omega⟩ else i
    have hsub : (J.filter fun j ↦ dOf j = d) ⊆ {j₁, j₂} := by
      intro j hj
      have hd_eq : Int.natAbs ((j : ℤ) - (i : ℤ)) = d := (Finset.mem_filter.mp hj).2
      rcases le_total i.val j.val with hij | hji
      · have hjv : j.val = i.val + d := by omega
        have hlt : i.val + d < n := hjv ▸ j.isLt
        exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simp [j₁, hlt, hjv])))
      · have hjv : j.val = i.val - d := by omega
        have hle : d ≤ i.val := by omega
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Fin.ext (by simp [j₂, hle, hjv]))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc
    ∑ j ∈ J, mallowsMarginal n α β i j
      ≤ ∑ j ∈ J, c ^ dOf j := Finset.sum_le_sum hpt
    _ = ∑ d ∈ Finset.Ico (K + 1) (n + 1), ∑ j ∈ J.filter (fun j ↦ dOf j = d), c ^ dOf j := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]
    _ ≤ ∑ d ∈ Finset.Ico (K + 1) (n + 1), 2 * c ^ d := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hc_eq : ∑ j ∈ J.filter (fun j ↦ dOf j = d), c ^ dOf j =
            ((J.filter fun j ↦ dOf j = d).card : ℝ) * c ^ d := by
          have h1 : ∀ j ∈ J.filter (fun j ↦ dOf j = d), c ^ dOf j = c ^ d := fun j hj ↦ by
            rw [(Finset.mem_filter.mp hj).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hc_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib d hd) (by positivity)
    _ ≤ 2 * c ^ (K + 1) / (1 - c) := by
        rcases le_or_gt (K + 1) (n + 1) with hKn | hKn
        · have hIco : ∑ d ∈ Finset.Ico (K + 1) (n + 1), 2 * c ^ d =
              2 * c ^ (K + 1) * ∑ m ∈ Finset.range (n + 1 - (K + 1)), c ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun d _ ↦ d - (K + 1)) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
              (fun m hm ↦ ?_) (fun d hd ↦ ?_)
            · have := Finset.mem_Ico.mp hd; exact Finset.mem_range.mpr (by omega)
            · have := Finset.mem_Ico.mp hd₁; have := Finset.mem_Ico.mp hd₂; omega
            · have := Finset.mem_range.mp hm
              exact ⟨K + 1 + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · have := (Finset.mem_Ico.mp hd).1
              have hexp : d = K + 1 + (d - (K + 1)) := by omega
              conv_lhs => rw [hexp, pow_add]
              ring
          rw [hIco, geom_sum_eq hc_lt.ne]
          have hgeom_le : (c ^ (n + 1 - (K + 1)) - 1) / (c - 1) ≤ 1 / (1 - c) := by
            have heq : (c ^ (n + 1 - (K + 1)) - 1) / (c - 1) =
                (1 - c ^ (n + 1 - (K + 1))) / (1 - c) := by
              rw [← neg_div_neg_eq]; ring_nf
            rw [heq]
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            have : 0 ≤ c ^ (n + 1 - (K + 1)) := by positivity
            linarith
          calc
            2 * c ^ (K + 1) * ((c ^ (n + 1 - (K + 1)) - 1) / (c - 1))
              ≤ 2 * c ^ (K + 1) * (1 / (1 - c)) :=
                mul_le_mul_of_nonneg_left hgeom_le (by positivity)
            _ = 2 * c ^ (K + 1) / (1 - c) := by ring
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
          positivity
    _ ≤ 2 * c ^ k / (1 - c) := by
        have hk_lt : k ≤ ((K + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one k).le
        have hpow : c ^ (K + 1) ≤ c ^ k := by
          rw [← Real.rpow_natCast c (K + 1)]
          exact Real.rpow_le_rpow_of_exponent_ge hc_pos hc_lt.le hk_lt
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) (by linarith)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s'.biUnion t, f x ≤
        ∑ x ∈ t a, f x + ∑ x ∈ s'.biUnion t, f x := by
      have hinter := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

/-- Union bound over `i : Fin n` on the out-of-band probability $\mathbb{P}_{\alpha, \beta}
(S_n^{(k)})$. -/
theorem mallowsMeasure_outOfBandSet_le (n : ℕ) {k α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β)
    (hk : (marginalDecayThreshold α β : ℝ) ≤ k) :
    (mallowsMeasure n α β 1).real (outOfBandSet n k) ≤
      2 * (n : ℝ) * (marginalDecayRate α β) ^ k / (1 - marginalDecayRate α β) := by
  classical
  rw [mallowsMeasure_real_outOfBandSet]
  have hbi : outOfBandFinset n k =
      Finset.univ.biUnion fun i : Fin n ↦
        (Finset.univ.filter fun j : Fin n ↦ k < coordAbsDiff j i).biUnion
          fun j ↦ permSlice n i j := by
    ext π
    simp only [mem_outOfBandFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, mem_permSlice]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, π i, hi, rfl⟩, fun ⟨i, j, hj, hπ⟩ ↦ ⟨i, hπ ▸ hj⟩⟩
  have hsum_le : setMallowsWeight n α β (outOfBandFinset n k) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < coordAbsDiff j i),
        setMallowsWeight n α β (permSlice n i j) := by
    rw [hbi, setMallowsWeight_def]
    refine (sum_biUnion_le_of_nonneg _ _ fun π ↦ mallowsWeight_nonneg α β π 1).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa [setMallowsWeight_def] using sum_biUnion_le_of_nonneg
      (Finset.univ.filter fun j : Fin n ↦ k < coordAbsDiff j i)
      (fun j ↦ permSlice n i j) (fun π ↦ mallowsWeight_nonneg α β π 1)
  have hdiv_le : setMallowsWeight n α β (outOfBandFinset n k) / mallowsPartition n α β 1 ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < coordAbsDiff j i),
        mallowsMarginal n α β i j := by
    refine (div_le_div_of_nonneg_right hsum_le (mallowsPartition_pos n α β 1).le).trans ?_
    rw [Finset.sum_div]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (mallowsMarginal_eq_setMallowsWeight_div n α β i j).symm
  refine hdiv_le.trans ?_
  calc
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < coordAbsDiff j i),
        mallowsMarginal n α β i j)
      ≤ ∑ _i : Fin n, 2 * (marginalDecayRate α β) ^ k / (1 - marginalDecayRate α β) :=
        Finset.sum_le_sum fun i _ ↦ sum_mallowsMarginal_outOfBand_le n hα hβ hk i
    _ = 2 * (n : ℝ) * (marginalDecayRate α β) ^ k / (1 - marginalDecayRate α β) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Explicit $\alpha = 1$ logarithmic bandwidth guarantee: for $\beta > 0, \varepsilon > 0$,
$n \ge 1$, and $c = \frac{2 e^{-2\beta}}{1 + e^{-4\beta}}$, any $k \ge 0$ satisfying
$k \ge \frac{\log(4 n / (\varepsilon (1 - c)))}{\log(1 / c)}$ achieves both
$\mathrm{tvDist}(\mathbb{P}_{1, \beta}, \mathbb{P}_{1, \beta}^{(k)}) \le \varepsilon$ and relative
permanent error at most $\varepsilon$. -/
theorem truncatedMallows_approx_of_alpha_eq_one {n : ℕ} (hn : 1 ≤ n) {β ε k : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hk : 0 ≤ k)
    (hk_bd : Real.log (4 * (n : ℝ) / (ε * (1 - marginalDecayRate 1 β))) /
        Real.log (1 / marginalDecayRate 1 β) ≤ k) :
    MeasureTheory.tvDist (mallowsMeasure n 1 β 1) (truncatedMallowsMeasure n k 1 β hk) ≤ ε ∧
      |(mallowsMatrix n 1 β).permanent - (truncatedMallowsMatrix n k 1 β).permanent| /
          (mallowsMatrix n 1 β).permanent ≤ ε := by
  set c := marginalDecayRate 1 β
  have hc_pos : 0 < c := marginalDecayRate_pos 1 β
  have hc_lt : c < 1 := marginalDecayRate_lt_one zero_lt_one hβ
  have hlog_pos : 0 < Real.log (1 / c) := Real.log_pos (one_lt_div hc_pos |>.mpr hc_lt)
  have hk_mul : Real.log (4 * (n : ℝ) / (ε * (1 - c))) ≤ k * Real.log (1 / c) :=
    (div_le_iff₀ hlog_pos).mp hk_bd
  have hlog_inv : Real.log (1 / c) = -Real.log c := by rw [one_div, Real.log_inv]
  have hck_le : c ^ k ≤ ε * (1 - c) / (4 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpos_arg : 0 < 4 * (n : ℝ) / (ε * (1 - c)) := by positivity
    rw [Real.rpow_def_of_pos hc_pos]
    have hexp : Real.exp (Real.log c * k) ≤ Real.exp (-Real.log (4 * (n : ℝ) / (ε * (1 - c)))) :=
      Real.exp_le_exp.mpr (by rw [hlog_inv] at hk_mul; linarith)
    rwa [Real.exp_neg, Real.exp_log hpos_arg, inv_div] at hexp
  have hout_le := mallowsMeasure_outOfBandSet_le n le_rfl hβ
    (by simp [hk] : (marginalDecayThreshold 1 β : ℝ) ≤ k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1mc : 0 < 1 - c := by linarith
  have htail_le : 2 * (n : ℝ) * c ^ k / (1 - c) ≤ ε / 2 := by
    calc
      2 * (n : ℝ) * c ^ k / (1 - c)
        ≤ 2 * (n : ℝ) * (ε * (1 - c) / (4 * (n : ℝ))) / (1 - c) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hck_le (by positivity)) h1mc.le
      _ = ε / 2 := by field_simp [hn_pos.ne', h1mc.ne']; ring
  have hp_le : (mallowsMeasure n 1 β 1).real (outOfBandSet n k) ≤ ε / 2 := hout_le.trans htail_le
  rw [tvDist_mallowsMeasure_truncatedMallowsMeasure,
    abs_sub_permanent_div_permanent_mallowsMatrix]
  exact ⟨by linarith, by linarith⟩

/-- Unified logarithmic bandwidth theorem: for every $\alpha \ge 1$ and $\beta > 0$, there exist
constants $C_1, C_2 > 0$ depending only on $(\alpha, \beta)$ such that for all $n \ge 1$,
$\varepsilon > 0$, and $k \ge 0$ with $k \ge C_1 \log(n / \varepsilon) + C_2$ (and automatically
$C_1 \log(n / \varepsilon) + C_2 > 0$ whenever $\varepsilon \le 2$), both the total variation
distance and the relative permanent error are at most $\varepsilon$. -/
theorem exists_truncatedMallows_log_bandwidth {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) :
    ∃ (C₁ C₂ : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ (n : ℕ) {ε : ℝ}, 1 ≤ n → 0 < ε → ε ≤ 2 → 0 < C₁ * Real.log ((n : ℝ) / ε) + C₂) ∧
      ∀ (n : ℕ) {ε k : ℝ},
        1 ≤ n → 0 < ε → (hk : 0 ≤ k) →
        C₁ * Real.log ((n : ℝ) / ε) + C₂ ≤ k →
          MeasureTheory.tvDist (mallowsMeasure n α β 1)
              (truncatedMallowsMeasure n k α β hk) ≤ ε ∧
            |(mallowsMatrix n α β).permanent - (truncatedMallowsMatrix n k α β).permanent| /
                (mallowsMatrix n α β).permanent ≤ ε := by
  set c := marginalDecayRate α β
  have hc_pos : 0 < c := marginalDecayRate_pos α β
  have hc_lt : c < 1 := marginalDecayRate_lt_one (by linarith) hβ
  have h1mc : 0 < 1 - c := by linarith
  have hlog_pos : 0 < Real.log (1 / c) := Real.log_pos (one_lt_div hc_pos |>.mpr hc_lt)
  let C₁ := 1 / Real.log (1 / c)
  let C₂ := (marginalDecayThreshold α β : ℝ) + Real.log (8 / (1 - c)) / Real.log (1 / c)
  have h8_gt : 1 < 8 / (1 - c) := (one_lt_div h1mc).mpr (by linarith)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (div_pos (Real.log_pos h8_gt) hlog_pos)
  have hbd_ge_thresh : ∀ (n : ℕ) {ε : ℝ}, 1 ≤ n → 0 < ε → ε ≤ 2 →
      (marginalDecayThreshold α β : ℝ) < C₁ * Real.log ((n : ℝ) / ε) + C₂ := by
    intro n ε hn hε hε2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hquot : (1 : ℝ) / 2 ≤ (n : ℝ) / ε := by
      rw [div_le_div_iff₀ zero_lt_two hε]
      linarith
    have hlog_ge : Real.log (1 / 2) ≤ Real.log ((n : ℝ) / ε) :=
      Real.log_le_log (by norm_num) hquot
    have hsum_pos : 0 < Real.log (1 / 2) + Real.log (8 / (1 - c)) := by
      rw [← Real.log_mul (by norm_num) (by positivity),
        show (1 / 2 : ℝ) * (8 / (1 - c)) = 4 / (1 - c) by ring]
      exact Real.log_pos ((one_lt_div h1mc).mpr (by linarith))
    dsimp [C₁, C₂]
    have hcalc : (Real.log (1 / 2) + Real.log (8 / (1 - c))) / Real.log (1 / c) ≤
        1 / Real.log (1 / c) * Real.log ((n : ℝ) / ε) +
          Real.log (8 / (1 - c)) / Real.log (1 / c) := by
      rw [add_div, one_div_mul_eq_div]
      exact add_le_add_left (div_le_div_of_nonneg_right hlog_ge hlog_pos.le) _
    have hpos_lhs : 0 < (Real.log (1 / 2) + Real.log (8 / (1 - c))) / Real.log (1 / c) :=
      div_pos hsum_pos hlog_pos
    linarith
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun n ε hn hε hε2 ↦
    lt_of_le_of_lt (Nat.cast_nonneg _) (hbd_ge_thresh n hn hε hε2), ?_⟩
  intro n ε k hn hε hk hk_bd
  rw [tvDist_mallowsMeasure_truncatedMallowsMeasure,
    abs_sub_permanent_div_permanent_mallowsMatrix]
  rcases lt_or_ge 2 ε with hε_big | hε2
  · have hp_le_one : (mallowsMeasure n α β 1).real (outOfBandSet n k) ≤ 1 := by
      rw [mallowsMeasure_real_outOfBandSet, div_le_one (mallowsPartition_pos n α β 1),
        setMallowsWeight_def, mallowsPartition_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun π ↦ mallowsWeight_nonneg α β π 1
    exact ⟨by linarith, by linarith⟩
  · have hthresh_le : (marginalDecayThreshold α β : ℝ) ≤ k :=
      (hbd_ge_thresh n hn hε hε2).le.trans hk_bd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog4 : Real.log (4 * (n : ℝ) / (ε * (1 - c))) / Real.log (1 / c) ≤ k := by
      refine le_trans ?_ hk_bd
      dsimp [C₁, C₂]
      have h4_le_8 : Real.log (4 * (n : ℝ) / (ε * (1 - c))) ≤
          Real.log ((n : ℝ) / ε) + Real.log (8 / (1 - c)) := by
        rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm,
          show (n : ℝ) * 8 = 8 * (n : ℝ) by ring]
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hdiv := div_le_div_of_nonneg_right h4_le_8 hlog_pos.le
      rw [add_div] at hdiv
      rw [one_div_mul_eq_div]
      linarith [Nat.cast_nonneg (α := ℝ) (marginalDecayThreshold α β)]
    have hk_mul : Real.log (4 * (n : ℝ) / (ε * (1 - c))) ≤ k * Real.log (1 / c) :=
      (div_le_iff₀ hlog_pos).mp hlog4
    have hlog_inv : Real.log (1 / c) = -Real.log c := by rw [one_div, Real.log_inv]
    have hck_le : c ^ k ≤ ε * (1 - c) / (4 * (n : ℝ)) := by
      have hpos_arg : 0 < 4 * (n : ℝ) / (ε * (1 - c)) := by positivity
      rw [Real.rpow_def_of_pos hc_pos]
      have hexp : Real.exp (Real.log c * k) ≤
          Real.exp (-Real.log (4 * (n : ℝ) / (ε * (1 - c)))) :=
        Real.exp_le_exp.mpr (by rw [hlog_inv] at hk_mul; linarith)
      rwa [Real.exp_neg, Real.exp_log hpos_arg, inv_div] at hexp
    have hout_le := mallowsMeasure_outOfBandSet_le n hα hβ hthresh_le
    have htail_le : 2 * (n : ℝ) * c ^ k / (1 - c) ≤ ε / 2 := by
      calc
        2 * (n : ℝ) * c ^ k / (1 - c)
          ≤ 2 * (n : ℝ) * (ε * (1 - c) / (4 * (n : ℝ))) / (1 - c) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hck_le (by positivity)) h1mc.le
        _ = ε / 2 := by field_simp [hn_pos.ne', h1mc.ne']; ring
    have hp_le : (mallowsMeasure n α β 1).real (outOfBandSet n k) ≤ ε / 2 :=
      hout_le.trans htail_le
    exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2507_08108

end
