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

public import Papers.arxiv_2511_02571.Defs
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2511_02571.HarmonicSums
import Papers.arxiv_2511_02571.WithoutReplacementMoments
import Papers.arxiv_2511_02571.WithoutReplacementBridges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline Evaluation: Expectation and Variance of $AP@k$ Without Replacement

This module formalizes Theorems 3.2 (`th1wor`) and 3.3 (`th2wor`) of Manzhos, Ianevych, and
Melnyk (`arXiv:2511.02571v1`), proving the closed-form expectation and variance of Average
Precision at cutoff $k$ ($AP@k$) under sampling without replacement (both on uniform $m$-subsets
and on uniform permutations).

## Main declarations
- `integral_worTerm`, `integral_averagePrecisionAtMin_wor`, `integral_averagePrecisionAtMin_perm`,
  `mean_integral_averagePrecisionAtMin_wor`: Theorem 3.2 (`th1wor`), proving
  $\mathbb{E}_{WOR}[AP@k] = MAP_{WOR}@k$.
- `worTermCov_diag`, `worTermCov_offDiag`, `variance_averagePrecisionAtMin_wor`,
  `variance_averagePrecisionAtMin_perm`: Theorem 3.3 (`th2wor`), proving the diagonal and
  off-diagonal term covariances and $\mathrm{Var}_{WOR}(AP@k)$.

## Source correspondence
- `integral_worTerm`, `integral_averagePrecisionAtMin_wor`, `integral_averagePrecisionAtMin_perm`,
  `mean_integral_averagePrecisionAtMin_wor`: `ManzhosIanevychMelnyk.tex` Section 3, Theorem 3.2
  (`th1wor`).
- `worTermCov_diag`, `worTermCov_offDiag`, `variance_averagePrecisionAtMin_wor`,
  `variance_averagePrecisionAtMin_perm`: `ManzhosIanevychMelnyk.tex` Section 3, Theorem 3.3
  (`th2wor`).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2511_02571

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

public section

private lemma worRel_sq (S : Finset ℕ) (j : ℕ) : worRel S j ^ 2 = worRel S j := by
  by_cases hj : j ∈ S
  · simp [worRel_of_mem hj]
  · simp [worRel_of_notMem hj]

private lemma worRel_mul_self (S : Finset ℕ) (j : ℕ) : worRel S j * worRel S j = worRel S j := by
  rw [← sq, worRel_sq]

private lemma sum_Icc_split_last {i : ℕ} (hi : 1 ≤ i) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 i, f j) = f i + ∑ j ∈ Finset.Icc 1 (i - 1), f j := by
  have hins : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnm : i ∉ Finset.Icc 1 (i - 1) := by simp; omega
  rw [hins, Finset.sum_insert hnm]


private lemma integral_add_wor {N m : ℕ} (hmN : m ≤ N) (f g : Finset ℕ → ℝ) :
    (∫ S, (f S + g S) ∂worMeasure N m) =
      (∫ S, f S ∂worMeasure N m) + ∫ S, g S ∂worMeasure N m :=
  integral_add (integrable_worMeasure hmN f) (integrable_worMeasure hmN g)

private lemma integral_sum_wor {ι : Type*} {N m : ℕ} (hmN : m ≤ N) (s : Finset ι)
    (f : ι → Finset ℕ → ℝ) :
    (∫ S, (∑ j ∈ s, f j S) ∂worMeasure N m) = ∑ j ∈ s, ∫ S, f j S ∂worMeasure N m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_wor hmN, ih]

/-- Expected $i$-th summand $\mathbb{E}_{WOR}[P@i \cdot I_i]$ in Theorem 3.2 (`th1wor`). -/
theorem integral_worTerm {N m i : ℕ}
    (hN : 2 ≤ N) (hmN : m ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∫ S, precisionAt (worRel S) i * worRel S i ∂worMeasure N m =
      ((m : ℝ) / (N : ℝ)) *
        (((i : ℝ) - 1) / (i : ℝ) * (((m : ℝ) - 1) / ((N : ℝ) - 1)) + 1 / (i : ℝ)) := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  have hpoint : ∀ S : Finset ℕ,
      precisionAt (worRel S) i * worRel S i =
        (1 / (i : ℝ)) * (worRel S i + ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * worRel S i) := by
    intro S
    rw [precisionAt_def, sum_Icc_split_last hi1, div_eq_inv_mul, one_div]
    simp only [mul_add, add_mul, mul_assoc, worRel_mul_self, Finset.sum_mul]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_add_wor hmN, integral_sum_wor hmN,
    integral_worRel hN hmN hi1 hiN]
  have hterms :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i ∂worMeasure N m) =
        ((i : ℝ) - 1) * (((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := by
    have hcongr :
        (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i ∂worMeasure N m) =
          ∑ _j ∈ Finset.Icc 1 (i - 1),
            (((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      exact integral_worRel_mul hN hmN hjI.1 (by omega) hi1 hiN (by omega)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  rw [hterms]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  field_simp
  ring

/-- Theorem 3.2 (`th1wor`): expected value of $AP@k$ under sampling without replacement
(`worMeasure N m`). -/
theorem integral_averagePrecisionAtMin_wor {N m k : ℕ}
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ S, averagePrecisionAtMin (worRel S) m k ∂worMeasure N m = expectedAPWor N m k := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  simp_rw [averagePrecisionAtMin_def]
  rw [integral_const_mul, integral_sum_wor hmN]
  have hsum :
      (∑ i ∈ Finset.Icc 1 k, ∫ S, precisionAt (worRel S) i * worRel S i ∂worMeasure N m) =
        ((m : ℝ) / (N : ℝ)) *
          (((m : ℝ) - 1) / ((N : ℝ) - 1) * (k : ℝ) +
            ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) * (harmonic k : ℝ)) := by
    have hcongr :
        (∑ i ∈ Finset.Icc 1 k, ∫ S, precisionAt (worRel S) i * worRel S i ∂worMeasure N m) =
          ∑ i ∈ Finset.Icc 1 k,
            ((m : ℝ) / (N : ℝ)) *
              (((m : ℝ) - 1) / ((N : ℝ) - 1) +
                ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) * (1 / (i : ℝ))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiI := Finset.mem_Icc.mp hi
      rw [integral_worTerm hN hmN hiI.1 (by omega)]
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
      field_simp
      ring
    rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum, ← harmonic_cast_real]
    ring
  rw [hsum, expectedAPWor_def, Nat.min_comm m k]
  have hmin0 : ((min k m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Theorem 3.2 (`th1wor`) on uniform permutations: expected value of $AP@k$ under
`permMeasure N` equals `expectedAPWor N m k`. -/
theorem integral_averagePrecisionAtMin_perm {N m k : ℕ}
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ σ, averagePrecisionAtMin (permRel N m σ) m k ∂permMeasure N = expectedAPWor N m k := by
  have hrel : ∀ σ : Equiv.Perm (Fin N), permRel N m σ = worRel (permRelevantSet N m σ) := by
    intro σ
    ext j
    exact permRel_def N m σ j
  simp_rw [hrel]
  have hmap :=
    integral_map (m := ⊤) (μ := permMeasure N) (φ := permRelevantSet N m)
      (f := fun S ↦ averagePrecisionAtMin (worRel S) m k)
      (@Measurable.of_discrete _ _ ⊤ _ _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
  rw [← hmap, map_permRelevantSet_permMeasure_eq_worMeasure hmN]
  exact integral_averagePrecisionAtMin_wor hN hm1 hmN hk1 hkN

/-- Theorem 3.2 (`th1wor`) for $MAP_{WOR}@k$: averaging $\mathbb{E}_{WOR}[AP@k]$ across any
nonempty finite user set $U$ yields `expectedAPWor N m k`. -/
theorem mean_integral_averagePrecisionAtMin_wor {ι : Type*} {U : Finset ι} (hU : U.Nonempty)
    {N m k : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    meanAveragePrecisionAt U
      (fun _ ↦ ∫ S, averagePrecisionAtMin (worRel S) m k ∂worMeasure N m) =
      expectedAPWor N m k := by
  rw [meanAveragePrecisionAt_def]
  simp_rw [integral_averagePrecisionAtMin_wor hN hm1 hmN hk1 hkN]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hU0 : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  field_simp

private lemma two_mul_upper_tri_ones (i : ℕ) (hi : 1 ≤ i) :
    2 * (∑ j ∈ Finset.Icc 1 (i - 2), ∑ _r ∈ Finset.Icc (j + 1) (i - 1), (1 : ℝ)) =
      ((i : ℝ) - 1) * ((i : ℝ) - 2) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    rw [hsub1, hsub2]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hsplit : Finset.Icc 1 (m - 1) = insert (m - 1) (Finset.Icc 1 (m - 2)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm : m - 1 ∉ Finset.Icc 1 (m - 2) := by simp; omega
      have hterm : ∀ j ∈ Finset.Icc 1 (m - 2),
          (∑ _r ∈ Finset.Icc (j + 1) m, (1 : ℝ)) =
            (∑ _r ∈ Finset.Icc (j + 1) (m - 1), (1 : ℝ)) + 1 := by
        intro j hj
        have hjI := Finset.mem_Icc.mp hj
        have hins : Finset.Icc (j + 1) m = insert m (Finset.Icc (j + 1) (m - 1)) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnm' : m ∉ Finset.Icc (j + 1) (m - 1) := by simp; omega
        rw [hins, Finset.sum_insert hnm', add_comm]
      have hlast : (∑ _r ∈ Finset.Icc (m - 1 + 1) m, (1 : ℝ)) = 1 := by
        have hsing : Finset.Icc (m - 1 + 1) m = {m} := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [hsing, Finset.sum_singleton]
      rw [hsplit, Finset.sum_insert hnm, hlast, Finset.sum_congr rfl hterm,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcard : m - 2 + 1 - 1 = m - 2 := by omega
      rw [hcard, Nat.cast_sub (by omega : 2 ≤ m)]
      push_cast
      linarith

/-- Diagonal term variance $\mathrm{Var}_{WOR}(P@i \cdot I_i) = c_{ii}$ in Theorem 3.3
(`th2wor`). -/
theorem worTermCov_diag {N m i : ℕ}
    (hN : 4 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
        fun S ↦ precisionAt (worRel S) i * worRel S i; worMeasure N m] =
      ((m : ℝ) / (N : ℝ)) *
        (worCoeffA N m / (i : ℝ) ^ 2 + worCoeffB N m / (i : ℝ) + worCoeffC N m) := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  have hmem : MemLp (fun S ↦ precisionAt (worRel S) i * worRel S i) 2 (worMeasure N m) :=
    memLp_worMeasure hmN _
  rw [covariance_eq_sub hmem hmem]
  have hsq_point : ∀ S : Finset ℕ,
      ((fun S ↦ precisionAt (worRel S) i * worRel S i) *
        (fun S ↦ precisionAt (worRel S) i * worRel S i)) S =
        (1 / (i : ℝ) ^ 2) *
          (worRel S i + 3 * ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * worRel S i +
            2 * ∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
              worRel S j * worRel S r * worRel S i) := by
    intro S
    dsimp only [Pi.mul_apply]
    rw [precisionAt_def, sum_Icc_split_last hi1, div_eq_inv_mul, one_div]
    set x := worRel S i with hx_def
    set A₁ := ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j
    have hx2 : x ^ 2 = x := by rw [hx_def]; exact worRel_sq S i
    have hx3 : x ^ 3 = x := by rw [pow_succ, hx2, ← sq, hx2]
    have hx4 : x ^ 4 = x := by rw [pow_succ, hx3, ← sq, hx2]
    have hsq1 :
        ((i : ℝ)⁻¹ * (x + A₁) * x) * ((i : ℝ)⁻¹ * (x + A₁) * x) =
          ((i : ℝ) ^ 2)⁻¹ * (x + 2 * (A₁ * x) * x + (A₁ * x) ^ 2) := by
      calc
        ((i : ℝ)⁻¹ * (x + A₁) * x) * ((i : ℝ)⁻¹ * (x + A₁) * x)
          = ((i : ℝ) ^ 2)⁻¹ * (x ^ 4 + 2 * A₁ * x ^ 3 + A₁ ^ 2 * x ^ 2) := by ring
        _ = ((i : ℝ) ^ 2)⁻¹ * (x + 2 * A₁ * x + A₁ ^ 2 * x) := by rw [hx4, hx3, hx2]
        _ = ((i : ℝ) ^ 2)⁻¹ * (x + 2 * A₁ * x ^ 2 + A₁ ^ 2 * x ^ 2) := by simp only [hx2]
        _ = ((i : ℝ) ^ 2)⁻¹ * (x + 2 * (A₁ * x) * x + (A₁ * x) ^ 2) := by ring
    have hAx : A₁ * x = ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x := by
      simp only [A₁, Finset.sum_mul]
    rw [hsq1, hAx, sum_sq_Icc_eq_diag_add_two_sum_lt (i - 1) (fun j ↦ worRel S j * x)]
    have hdiag :
        (∑ j ∈ Finset.Icc 1 (i - 1), (worRel S j * x) ^ 2) =
          ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, worRel_sq, hx2]
    have hcross :
        (∑ j ∈ Finset.Icc 1 (i - 1 - 1), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
            (worRel S j * x) * (worRel S r * x)) =
          ∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
            worRel S j * worRel S r * x := by
      have hsub2 : i - 1 - 1 = i - 2 := by omega
      rw [hsub2]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      calc
        (worRel S j * x) * (worRel S r * x)
          = worRel S j * worRel S r * x ^ 2 := by ring
        _ = worRel S j * worRel S r * x := by rw [hx2]
    have hlin :
        (2 * ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x) * x =
          2 * ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, worRel_mul_self]
    rw [hlin, hdiag, hcross]
    ring
  simp_rw [hsq_point]
  rw [integral_const_mul, integral_add_wor hmN, integral_add_wor hmN,
    integral_const_mul, integral_const_mul, integral_sum_wor hmN, integral_sum_wor hmN]
  simp_rw [integral_sum_wor hmN]
  rw [integral_worRel (by omega) hmN hi1 hiN]
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i ∂worMeasure N m) =
        ((i : ℝ) - 1) * (((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := by
    have hc :
        (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i ∂worMeasure N m) =
          ∑ _j ∈ Finset.Icc 1 (i - 1),
            (((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      exact integral_worRel_mul (by omega) hmN hjI.1 (by omega) hi1 hiN (by omega)
    rw [hc, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  have hsum3 :
      2 * (∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
        ∫ S, worRel S j * worRel S r * worRel S i ∂worMeasure N m) =
        ((i : ℝ) - 1) * ((i : ℝ) - 2) *
          (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
    have hc :
        (∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
          ∫ S, worRel S j * worRel S r * worRel S i ∂worMeasure N m) =
          (∑ j ∈ Finset.Icc 1 (i - 2), ∑ _r ∈ Finset.Icc (j + 1) (i - 1), (1 : ℝ)) *
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
              ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      have hrI := Finset.mem_Icc.mp hr
      rw [one_mul]
      exact integral_worRel_mul₃ (by omega) hmN hjI.1 (by omega) (by omega) (by omega) hi1 hiN
        (by omega) (by omega) (by omega)
    rw [hc, ← mul_assoc, two_mul_upper_tri_ones i hi1]
  rw [hsum2, hsum3, integral_worTerm (by omega) hmN hi1 hiN,
    worCoeffA_def, worCoeffB_def, worCoeffC_def]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hN2 : (N : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 2))
  field_simp
  ring

/-- Off-diagonal term covariance $\mathrm{cov}_{WOR}(P@i \cdot I_i, P@l \cdot I_l) = c_{il}$ for
$1 \le i < l \le N$ in Theorem 3.3 (`th2wor`). -/
theorem worTermCov_offDiag {N m i l : ℕ}
    (hN : 4 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hi1 : 1 ≤ i) (hil : i < l) (hlN : l ≤ N) :
    cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
        fun S ↦ precisionAt (worRel S) l * worRel S l; worMeasure N m] =
      ((m : ℝ) / (N : ℝ)) * (1 / ((i : ℝ) * (l : ℝ))) *
        (worCoeffD N m + (i : ℝ) * worCoeffE N m + (l : ℝ) * worCoeffF N m +
          (i : ℝ) * (l : ℝ) * worCoeffG N m) := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  have hmem_i : MemLp (fun S ↦ precisionAt (worRel S) i * worRel S i) 2 (worMeasure N m) :=
    memLp_worMeasure hmN _
  have hmem_l : MemLp (fun S ↦ precisionAt (worRel S) l * worRel S l) 2 (worMeasure N m) :=
    memLp_worMeasure hmN _
  rw [covariance_eq_sub hmem_i hmem_l]
  have hprod_point : ∀ S : Finset ℕ,
      ((fun S ↦ precisionAt (worRel S) i * worRel S i) *
        (fun S ↦ precisionAt (worRel S) l * worRel S l)) S =
        (1 / ((i : ℝ) * (l : ℝ))) *
          (2 * (worRel S i * worRel S l) +
            4 * ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * worRel S i * worRel S l +
            (∑ r ∈ Finset.Icc (i + 1) (l - 1), worRel S r * worRel S i * worRel S l) +
            2 * ∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
              worRel S j * worRel S r * worRel S i * worRel S l +
            ∑ j ∈ Finset.Icc 1 (i - 1), ∑ r ∈ Finset.Icc (i + 1) (l - 1),
              worRel S j * worRel S r * worRel S i * worRel S l) := by
    intro S
    dsimp only [Pi.mul_apply]
    have hsplit_l :
        (∑ r ∈ Finset.Icc 1 l, worRel S r) =
          worRel S i + (∑ r ∈ Finset.Icc 1 (i - 1), worRel S r) + worRel S l +
            ∑ r ∈ Finset.Icc (i + 1) (l - 1), worRel S r := by
      have hl1 : Finset.Icc 1 l = Finset.Icc 1 i ∪ Finset.Icc (i + 1) l := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) l) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_Icc] at hr1 hr2
        omega
      have hl2 : Finset.Icc (i + 1) l = insert l (Finset.Icc (i + 1) (l - 1)) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm : l ∉ Finset.Icc (i + 1) (l - 1) := by simp; omega
      rw [hl1, Finset.sum_union hdisj, sum_Icc_split_last hi1, hl2, Finset.sum_insert hnm]
      ring
    rw [precisionAt_def, precisionAt_def, sum_Icc_split_last hi1, hsplit_l,
      div_eq_inv_mul, div_eq_inv_mul, one_div]
    set x := worRel S i with hx_def
    set z := worRel S l with hz_def
    set A₁ := ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j
    set A₂ := ∑ r ∈ Finset.Icc (i + 1) (l - 1), worRel S r
    have hx2 : x ^ 2 = x := by rw [hx_def]; exact worRel_sq S i
    have hx3 : x ^ 3 = x := by rw [pow_succ, hx2, ← sq, hx2]
    have hz2 : z ^ 2 = z := by rw [hz_def]; exact worRel_sq S l
    have hfactor :
        ((i : ℝ)⁻¹ * (x + A₁) * x) * ((l : ℝ)⁻¹ * (x + A₁ + z + A₂) * z) =
          ((i : ℝ) * (l : ℝ))⁻¹ *
            (2 * (x * z) + 3 * (A₁ * x * z) + (A₂ * x * z) +
              (A₁ ^ 2) * (x * z) + (A₁ * A₂) * (x * z)) := by
      calc
        ((i : ℝ)⁻¹ * (x + A₁) * x) * ((l : ℝ)⁻¹ * (x + A₁ + z + A₂) * z)
          = ((i : ℝ) * (l : ℝ))⁻¹ *
              (x ^ 3 * z + x ^ 2 * A₁ * z + x ^ 2 * z ^ 2 + x ^ 2 * A₂ * z +
                A₁ * x ^ 2 * z + A₁ ^ 2 * x * z + A₁ * x * z ^ 2 + A₁ * A₂ * x * z) := by ring
        _ = ((i : ℝ) * (l : ℝ))⁻¹ *
              (x * z + x * A₁ * z + x * z + x * A₂ * z +
                A₁ * x * z + A₁ ^ 2 * x * z + A₁ * x * z + A₁ * A₂ * x * z) := by
            rw [hx3, hx2, hz2]
        _ = ((i : ℝ) * (l : ℝ))⁻¹ *
              (2 * (x * z) + 3 * (A₁ * x * z) + (A₂ * x * z) +
                (A₁ ^ 2) * (x * z) + (A₁ * A₂) * (x * z)) := by ring
    rw [hfactor]
    congr 1
    have hA1 : A₁ * x * z = ∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x * z := by
      simp only [A₁, Finset.sum_mul]
    have hA2 : A₂ * x * z = ∑ r ∈ Finset.Icc (i + 1) (l - 1), worRel S r * x * z := by
      simp only [A₂, Finset.sum_mul]
    have hA1_sq :
        (A₁ ^ 2) * (x * z) =
          (∑ j ∈ Finset.Icc 1 (i - 1), worRel S j * x * z) +
            2 * ∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
              worRel S j * worRel S r * x * z := by
      rw [sum_sq_Icc_eq_diag_add_two_sum_lt (i - 1) (fun j ↦ worRel S j), add_mul]
      have hsub2 : i - 1 - 1 = i - 2 := by omega
      rw [hsub2]
      simp only [Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq, worRel_mul_self, mul_assoc]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
    have hA1A2 :
        (A₁ * A₂) * (x * z) =
          ∑ j ∈ Finset.Icc 1 (i - 1), ∑ r ∈ Finset.Icc (i + 1) (l - 1),
            worRel S j * worRel S r * x * z := by
      simp only [A₁, A₂, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hA1, hA2, hA1_sq, hA1A2]
    ring
  simp_rw [hprod_point]
  rw [integral_const_mul, integral_add_wor hmN, integral_add_wor hmN, integral_add_wor hmN,
    integral_add_wor hmN, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sum_wor hmN, integral_sum_wor hmN, integral_sum_wor hmN, integral_sum_wor hmN]
  simp_rw [integral_sum_wor hmN]
  rw [integral_worRel_mul (by omega) hmN hi1 (by omega) (by omega) hlN (by omega)]
  have hs1 :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i * worRel S l ∂worMeasure N m) =
        ((i : ℝ) - 1) * (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
    have hc :
        (∑ j ∈ Finset.Icc 1 (i - 1), ∫ S, worRel S j * worRel S i * worRel S l ∂worMeasure N m) =
          ∑ _j ∈ Finset.Icc 1 (i - 1),
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
              ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      exact integral_worRel_mul₃ (by omega) hmN hjI.1 (by omega) hi1 (by omega) (by omega) hlN
        (by omega) (by omega) (by omega)
    rw [hc, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  have hs2 :
      (∑ r ∈ Finset.Icc (i + 1) (l - 1),
          ∫ S, worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
        ((l : ℝ) - (i : ℝ) - 1) * (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
    have hc :
        (∑ r ∈ Finset.Icc (i + 1) (l - 1),
          ∫ S, worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
          ∑ _r ∈ Finset.Icc (i + 1) (l - 1),
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
              ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrI := Finset.mem_Icc.mp hr
      exact integral_worRel_mul₃ (by omega) hmN (by omega) (by omega) hi1 (by omega) (by omega) hlN
        (by omega) (by omega) (by omega)
    rw [hc, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : l - 1 + 1 - (i + 1) = l - (i + 1) := by omega
    rw [hcard, Nat.cast_sub (by omega : i + 1 ≤ l), Nat.cast_add, Nat.cast_one]
    ring
  have hs3 :
      2 * (∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
        ∫ S, worRel S j * worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
        ((i : ℝ) - 1) * ((i : ℝ) - 2) *
          (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) := by
    have hc :
        (∑ j ∈ Finset.Icc 1 (i - 2), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
          ∫ S, worRel S j * worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
          (∑ j ∈ Finset.Icc 1 (i - 2), ∑ _r ∈ Finset.Icc (j + 1) (i - 1), (1 : ℝ)) *
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
              ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      have hrI := Finset.mem_Icc.mp hr
      rw [one_mul]
      exact integral_worRel_mul₄ hN hmN hjI.1 (by omega) (by omega) (by omega) hi1 (by omega)
        (by omega) hlN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hc, ← mul_assoc, two_mul_upper_tri_ones i hi1]
  have hs4 :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∑ r ∈ Finset.Icc (i + 1) (l - 1),
        ∫ S, worRel S j * worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
        ((i : ℝ) - 1) * ((l : ℝ) - (i : ℝ) - 1) *
          (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) := by
    have hc :
        (∑ j ∈ Finset.Icc 1 (i - 1), ∑ r ∈ Finset.Icc (i + 1) (l - 1),
          ∫ S, worRel S j * worRel S r * worRel S i * worRel S l ∂worMeasure N m) =
          ∑ _j ∈ Finset.Icc 1 (i - 1), ∑ _r ∈ Finset.Icc (i + 1) (l - 1),
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
              ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) := by
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      have hrI := Finset.mem_Icc.mp hr
      exact integral_worRel_mul₄ hN hmN hjI.1 (by omega) (by omega) (by omega) hi1 (by omega)
        (by omega) hlN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hc, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    have hcard1 : i - 1 + 1 - 1 = i - 1 := by omega
    have hcard2 : l - 1 + 1 - (i + 1) = l - (i + 1) := by omega
    rw [hcard1, hcard2, Nat.cast_sub hi1, Nat.cast_sub (by omega : i + 1 ≤ l),
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hs1, hs2, hs3, hs4,
    integral_worTerm (by omega) hmN hi1 (by omega),
    integral_worTerm (by omega) hmN (by omega) hlN,
    worCoeffD_def, worCoeffE_def, worCoeffF_def, worCoeffG_def]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hN2 : (N : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 2))
  have hN3 : (N : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 3))
  field_simp
  ring

/-- Theorem 3.3 (`th2wor`): variance of $AP@k$ under sampling without replacement
(`worMeasure N m`). -/
theorem variance_averagePrecisionAtMin_wor {N m k : ℕ}
    (hN : 4 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    variance (fun S ↦ averagePrecisionAtMin (worRel S) m k) (worMeasure N m) =
      varianceAPWor N m k := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  simp_rw [averagePrecisionAtMin_def]
  rw [variance_const_mul,
    variance_fun_sum' fun i _ ↦ memLp_worMeasure hmN _,
    sum_sum_Icc_of_symm k _ fun i l ↦ covariance_comm _ _]
  have hdiag_sum :
      (∑ i ∈ Finset.Icc 1 k,
        cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
            fun S ↦ precisionAt (worRel S) i * worRel S i; worMeasure N m]) =
        ((m : ℝ) / (N : ℝ)) *
          (worCoeffA N m * (harmonicSecond k : ℝ) +
            worCoeffB N m * (harmonic k : ℝ) +
            (k : ℝ) * worCoeffC N m) := by
    have hc :
        (∑ i ∈ Finset.Icc 1 k,
          cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
              fun S ↦ precisionAt (worRel S) i * worRel S i; worMeasure N m]) =
          ∑ i ∈ Finset.Icc 1 k,
            ((m : ℝ) / (N : ℝ)) *
              (worCoeffA N m * (1 / (i : ℝ) ^ 2) + worCoeffB N m * (1 / (i : ℝ)) +
                worCoeffC N m) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiI := Finset.mem_Icc.mp hi
      rw [worTermCov_diag hN hm1 hmN hiI.1 (by omega)]
      ring
    rw [hc, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← harmonicSecond_cast_real, ← harmonic_cast_real,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hoff_sum :
      2 * (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
        cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
            fun S ↦ precisionAt (worRel S) l * worRel S l; worMeasure N m]) =
        ((m : ℝ) / (N : ℝ)) *
          (worCoeffD N m * ((harmonic k : ℝ) ^ 2 - (harmonicSecond k : ℝ)) +
            2 * worCoeffE N m * ((k : ℝ) - (harmonic k : ℝ)) +
            2 * worCoeffF N m * (k : ℝ) * ((harmonic k : ℝ) - 1) +
            worCoeffG N m * (k : ℝ) * ((k : ℝ) - 1)) := by
    have hc :
        (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
          cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
              fun S ↦ precisionAt (worRel S) l * worRel S l; worMeasure N m]) =
          ((m : ℝ) / (N : ℝ)) *
            (worCoeffD N m *
                (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
                  (1 / ((i : ℝ) * (l : ℝ)))) +
              worCoeffE N m *
                (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, (1 / (l : ℝ))) +
              worCoeffF N m *
                (∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 / (i : ℝ))) +
              worCoeffG N m *
                (∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ))) := by
      have hterm :
          (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
            cov[fun S ↦ precisionAt (worRel S) i * worRel S i,
                fun S ↦ precisionAt (worRel S) l * worRel S l; worMeasure N m]) =
            ∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
              ((m : ℝ) / (N : ℝ)) *
                (worCoeffD N m * (1 / ((i : ℝ) * (l : ℝ))) +
                  worCoeffE N m * (1 / (l : ℝ)) +
                  worCoeffF N m * (1 / (i : ℝ)) +
                  worCoeffG N m * (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hiI := Finset.mem_Icc.mp hi
        have hlI := Finset.mem_Icc.mp hl
        rw [worTermCov_offDiag hN hm1 hmN hiI.1 (by omega) (by omega)]
        have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [hterm]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hG :
        2 * (worCoeffG N m *
            (∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ))) =
          worCoeffG N m * (k : ℝ) * ((k : ℝ) - 1) := by
      have htri := two_mul_upper_tri_ones (k + 1) (by omega)
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 - 2 = k - 1 := by omega
      rw [hsub1, hsub2] at htri
      push_cast at htri
      calc
        2 * (worCoeffG N m *
            (∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ)))
          = worCoeffG N m *
              (2 * ∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ)) := by ring
        _ = worCoeffG N m * (((k : ℝ) + 1 - 1) * ((k : ℝ) + 1 - 2)) := by rw [htri]
        _ = worCoeffG N m * (k : ℝ) * ((k : ℝ) - 1) := by ring
    rw [hc, sum_Icc_Icc_inv_mul k, sum_Icc_Icc_inv_right hk1, sum_Icc_Icc_inv_left hk1]
    calc
      2 * ((m : ℝ) / (N : ℝ) *
          (worCoeffD N m * (1 / 2 * ((harmonic k : ℝ) ^ 2 - (harmonicSecond k : ℝ))) +
            worCoeffE N m * ((k : ℝ) - (harmonic k : ℝ)) +
            worCoeffF N m * ((k : ℝ) * ((harmonic k : ℝ) - 1)) +
            worCoeffG N m * ∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ)))
        = (m : ℝ) / (N : ℝ) *
            (worCoeffD N m * ((harmonic k : ℝ) ^ 2 - (harmonicSecond k : ℝ)) +
              2 * worCoeffE N m * ((k : ℝ) - (harmonic k : ℝ)) +
              2 * worCoeffF N m * (k : ℝ) * ((harmonic k : ℝ) - 1) +
              2 * (worCoeffG N m *
                ∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 : ℝ))) := by ring
      _ = _ := by rw [hG]
  rw [hdiag_sum, hoff_sum, varianceAPWor_def]
  ring

/-- Theorem 3.3 (`th2wor`) on uniform permutations: variance of $AP@k$ under `permMeasure N`
equals `varianceAPWor N m k`. -/
theorem variance_averagePrecisionAtMin_perm {N m k : ℕ}
    (hN : 4 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    @variance _ ⊤ (fun σ ↦ averagePrecisionAtMin (permRel N m σ) m k) (permMeasure N) =
      varianceAPWor N m k := by
  have hrel : ∀ σ : Equiv.Perm (Fin N), permRel N m σ = worRel (permRelevantSet N m σ) := by
    intro σ
    ext j
    exact permRel_def N m σ j
  simp_rw [hrel]
  rw [← variance_averagePrecisionAtMin_wor hN hm1 hmN hk1 hkN,
    ← map_permRelevantSet_permMeasure_eq_worMeasure hmN,
    variance_map (mΩ' := ⊤)
      Measurable.of_discrete.aemeasurable (@Measurable.of_discrete _ _ ⊤ _ _).aemeasurable]
  rfl

end

end Papers.arxiv_2511_02571
