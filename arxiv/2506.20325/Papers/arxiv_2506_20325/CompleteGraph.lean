module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2506_20325.Defs

import Papers.arxiv_2506_20325.MainResults

/-!
# Complete-Graph Random Walk Benchmark and Intended-Domain Ensemble

Formalization under standard Lean axioms of the symmetric random walk benchmark on the
complete graph (with and without self-loops), a concrete heterogeneous, nonstationary two-chain
ensemble on `Fin 3`, and simultaneous intended-domain instantiations of all main nonasymptotic
error bounds, corruption-robust bounds, and large-scale consistency corollaries.

In the sparse high-dimensional regime ($n \to \infty$), the complete-graph benchmark demonstrates
strict separation between the worst-case perturbation $\Delta_\infty = 2 / n \to 0$ and the
rare-state normalized mean perturbation $\Delta_1 / \bar{\pi}_{\min} = 2$, showing why taking
$\min\{\Delta_1 / \bar{\pi}_{\min}, \Delta_\infty\}$ in the transition-matrix error bound is
essential for consistency.

The `Fin 3` two-chain mixture combines the self-loop walk and the no-self-loop walk from a
nonstationary initial distribution, providing concrete witnesses with simultaneously positive
heterogeneity ($0 < \Delta_1 < \Delta_\infty$), strictly positive minimum stationary mass
($\bar{\pi}_{\min} = 1 / 3$), strictly positive minimum pseudo-spectral gap
($\gamma_{\min} = 3 / 4$), and strictly positive Rényi-2 nonstationarity
($\eta = \frac{1}{2}\log 3$), and instantiates all nonasymptotic and corrupted-row bounds jointly.

## Main declarations

* **Complete-graph transition matrices and ensemble**: `completeGraphLoopMatrix`,
  `completeGraphNoLoopMatrix`, `completeGraphEnsemble`,
  `isStochasticMatrix_completeGraphLoopMatrix`, `isStochasticMatrix_completeGraphNoLoopMatrix`,
  `isPrimitive_completeGraphLoopMatrix`, `isPrimitive_completeGraphNoLoopMatrix`,
  `isIrreducible_completeGraphLoopMatrix`, `isAperiodic_completeGraphLoopMatrix`,
  `isIrreducible_completeGraphNoLoopMatrix`, `isAperiodic_completeGraphNoLoopMatrix`,
  `not_isAperiodic_completeGraphNoLoopMatrix_two`.
* **Stationary laws, operator distance, and spectral gaps on `Fin n`**:
  `stationaryDist_completeGraphLoopMatrix`, `stationaryDist_completeGraphNoLoopMatrix`,
  `norm_completeGraphNoLoop_sub_loop`, `pseudoSpectralGap_completeGraphLoopMatrix`,
  `pseudoSpectralGap_completeGraphNoLoopMatrix`, `avgStationaryDist_completeGraphEnsemble`,
  `avgMinStationaryDist_completeGraphEnsemble`, `meanDeviation_completeGraphEnsemble`,
  `maxDeviation_completeGraphEnsemble`,
  `meanDeviation_div_avgMinStationaryDist_completeGraphEnsemble`,
  `minPseudoSpectralGap_completeGraphEnsemble`, `tendsto_maxDeviation_completeGraphEnsemble`,
  `completeGraph_asymptotic_separation`.
* **Heterogeneous nonstationary `Fin 3` ensemble**: `finThreeTarget`, `finThreeHetEnsemble`,
  `finThreeNonstatInit`, `isProbDist_finThreeNonstatInit`, `isStochasticMatrix_finThreeTarget`,
  `isIrreducible_finThreeTarget`, `isAperiodic_finThreeTarget`, `stationaryDist_finThreeTarget`,
  `isStochasticMatrix_finThreeHetEnsemble`, `isIrreducible_finThreeHetEnsemble`,
  `isAperiodic_finThreeHetEnsemble`, `stationaryDist_finThreeHetEnsemble`,
  `avgStationaryDist_finThreeHetEnsemble`, `avgMinStationaryDist_finThreeHetEnsemble`,
  `meanDeviation_finThreeHetEnsemble`, `maxDeviation_finThreeHetEnsemble`,
  `meanDeviation_finThreeHetEnsemble_pos`, `meanDeviation_lt_maxDeviation_finThreeHetEnsemble`,
  `minPseudoSpectralGap_finThreeHetEnsemble`, `minPseudoSpectralGap_finThreeHetEnsemble_pos`,
  `effectiveTime_finThreeHetEnsemble_pos`, `exists_pos_nat_le_effectiveTime_finThreeHetEnsemble`,
  `finThreeNonstatInit_zero_ne_stationaryDist`, `renyiNonstationarity_finThreeNonstatInit`,
  `renyiNonstationarity_finThreeNonstatInit_pos`, `isProbabilityMeasure_finThreeEnsemblePathLaw`,
  `iIndepFun_finThreeEnsemblePathLaw`, `isMarkovChainRow_finThreeEnsemblePathLaw`,
  `isMarkovChain_finThreeEnsemblePathLaw`.
* **Joint intended-domain instantiations of main results**: `finThreeCleanEmbed`,
  `finThreeCorruptedArray`, `finThree_joint_nonasymptotic_error_bounds`,
  `completeGraphPointInit`, `isProbDist_completeGraphPointInit`,
  `renyiNonstationarity_completeGraphPointInit`, `completeGraph_joint_consistency`.

## Source correspondence

In `Paper-2025-12-04-Revision1-Submitted.tex` (`arXiv:2506.20325v2`):
* `\label{exa:CompleteGraph}`: `completeGraphLoopMatrix`, `completeGraphNoLoopMatrix`,
  `completeGraphEnsemble`, `isStochasticMatrix_completeGraphLoopMatrix`,
  `isStochasticMatrix_completeGraphNoLoopMatrix`, `isIrreducible_completeGraphLoopMatrix`,
  `isAperiodic_completeGraphLoopMatrix`, `isIrreducible_completeGraphNoLoopMatrix`,
  `isAperiodic_completeGraphNoLoopMatrix`, `stationaryDist_completeGraphLoopMatrix`,
  `stationaryDist_completeGraphNoLoopMatrix`, `norm_completeGraphNoLoop_sub_loop`,
  `avgStationaryDist_completeGraphEnsemble`, `avgMinStationaryDist_completeGraphEnsemble`,
  `meanDeviation_completeGraphEnsemble`, `maxDeviation_completeGraphEnsemble`,
  `meanDeviation_div_avgMinStationaryDist_completeGraphEnsemble`,
  `tendsto_maxDeviation_completeGraphEnsemble`, `completeGraph_asymptotic_separation`.
* `\label{sec:NonasymptoticErrorBoundsNew}`, and
  `\label{sec:Consistency}`:
  joint intended-domain instantiations `finThree_joint_nonasymptotic_error_bounds` and
  `completeGraph_joint_consistency`.

## Formalization Notes

None.
-/

public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2506_20325

/-! ### 1. Random Walk on the Complete Graph -/

section CompleteGraphBenchmark

/-- Transition matrix $P(i, j) = 1 / n$ of the symmetric random walk with self-loops on the
$n$-vertex complete graph. -/
noncomputable def completeGraphLoopMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1 / (n : ℝ)
lemma completeGraphLoopMatrix_def (n : ℕ) :
    completeGraphLoopMatrix n = Matrix.of fun _ _ ↦ 1 / (n : ℝ) := by rfl
@[simp, grind =] lemma completeGraphLoopMatrix_apply (n : ℕ) (i j : Fin n) :
    completeGraphLoopMatrix n i j = 1 / (n : ℝ) := by rfl

/-- Transition matrix $P_m(i, j) = \mathbf{1}(j \ne i) / (n - 1)$ of the symmetric random walk
without self-loops on the $n$-vertex complete graph. -/
noncomputable def completeGraphNoLoopMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ≠ i then 1 / ((n : ℝ) - 1) else 0
lemma completeGraphNoLoopMatrix_def (n : ℕ) :
    completeGraphNoLoopMatrix n =
      Matrix.of fun i j ↦ if j ≠ i then 1 / ((n : ℝ) - 1) else 0 := by rfl
@[simp, grind =] lemma completeGraphNoLoopMatrix_apply (n : ℕ) (i j : Fin n) :
    completeGraphNoLoopMatrix n i j = if j ≠ i then 1 / ((n : ℝ) - 1) else 0 := by rfl

/-- Homogeneous $M$-chain ensemble in which every trajectory follows `completeGraphNoLoopMatrix n`.
-/
noncomputable def completeGraphEnsemble (n M : ℕ) : Fin M → Matrix (Fin n) (Fin n) ℝ :=
  fun _ ↦ completeGraphNoLoopMatrix n
lemma completeGraphEnsemble_def (n M : ℕ) :
    completeGraphEnsemble n M = fun _ ↦ completeGraphNoLoopMatrix n := by rfl
@[simp, grind =] lemma completeGraphEnsemble_apply (n M : ℕ) (m : Fin M) :
    completeGraphEnsemble n M m = completeGraphNoLoopMatrix n := by rfl

private lemma completeGraphLoopMatrix_transpose (n : ℕ) :
    (completeGraphLoopMatrix n)ᵀ = completeGraphLoopMatrix n := by
  ext i j; simp

private lemma completeGraphNoLoopMatrix_transpose (n : ℕ) :
    (completeGraphNoLoopMatrix n)ᵀ = completeGraphNoLoopMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, completeGraphNoLoopMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- For $n \ge 3$, `completeGraphLoopMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    IsStochasticMatrix (completeGraphLoopMatrix n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨fun _ _ ↦ by rw [completeGraphLoopMatrix_apply]; positivity, fun _ ↦ ?_⟩
  simp only [completeGraphLoopMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_one_div_cancel hn_pos.ne'

/-- For $n \ge 3$, `completeGraphNoLoopMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    IsStochasticMatrix (completeGraphNoLoopMatrix n) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [completeGraphNoLoopMatrix_apply]
    split_ifs <;> positivity
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : completeGraphNoLoopMatrix n i i = 0 := by simp
    have hoff : ∑ j ∈ Finset.univ.erase i, completeGraphNoLoopMatrix n i j =
        ∑ _ ∈ Finset.univ.erase i, (1 / ((n : ℝ) - 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Finset.ne_of_mem_erase hj]
    rw [hdiag, zero_add, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    exact mul_one_div_cancel hn1_pos.ne'

/-- For $n \ge 3$, `completeGraphLoopMatrix n` is primitive (all entries are $1 / n > 0$ at step
$k = 1$). -/
theorem isPrimitive_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphLoopMatrix n).IsPrimitive := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hentry : ∀ i j : Fin n, 0 < completeGraphLoopMatrix n i j := fun _ _ ↦ by
    rw [completeGraphLoopMatrix_apply]; positivity
  exact ⟨fun i j ↦ (hentry i j).le, 1, zero_lt_one, fun i j ↦ by simpa using hentry i j⟩

/-- For $n \ge 3$, `completeGraphLoopMatrix n` is irreducible. -/
theorem isIrreducible_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphLoopMatrix n).IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_completeGraphLoopMatrix hn)).1

/-- For $n \ge 3$, `completeGraphLoopMatrix n` is aperiodic. -/
theorem isAperiodic_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphLoopMatrix n).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_completeGraphLoopMatrix hn)).2

/-- On $n \ge 3$ vertices, every pair of vertices $(i, j)$ admits a third vertex $z \ne i, j$. -/
private lemma exists_ne_pair_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ z : Fin n, z ≠ i ∧ z ≠ j := by
  have hcard_lt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not_mem
  exact ⟨z, hz_not_mem.1, hz_not_mem.2⟩

/-- For $n \ge 3$, `completeGraphNoLoopMatrix n` is primitive, since its square has strictly
positive entries everywhere via two-step paths through a third vertex. -/
theorem isPrimitive_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphNoLoopMatrix n).IsPrimitive := by
  have hstoch := isStochasticMatrix_completeGraphNoLoopMatrix hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine ⟨hstoch.nonneg, 2, zero_lt_two, fun i j ↦ ?_⟩
  rw [sq, Matrix.mul_apply]
  obtain ⟨z, hzi, hzj⟩ := exists_ne_pair_of_three_le hn i j
  have hiz : 0 < completeGraphNoLoopMatrix n i z := by
    rw [completeGraphNoLoopMatrix_apply, ite_eq_left hzi]; positivity
  have hzj_pos : 0 < completeGraphNoLoopMatrix n z j := by
    rw [completeGraphNoLoopMatrix_apply, ite_eq_left hzj.symm]; positivity
  exact (mul_pos hiz hzj_pos).trans_le
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hstoch.nonneg i w) (hstoch.nonneg w j))
      (Finset.mem_univ z))

/-- For $n \ge 3$, `completeGraphNoLoopMatrix n` is irreducible. -/
theorem isIrreducible_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphNoLoopMatrix n).IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_completeGraphNoLoopMatrix hn)).1

/-- For $n \ge 3$, `completeGraphNoLoopMatrix n` is aperiodic. -/
theorem isAperiodic_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphNoLoopMatrix n).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_completeGraphNoLoopMatrix hn)).2

/-- Sharpness of the $n \ge 3$ assumption: on $n = 2$ vertices, `completeGraphNoLoopMatrix 2` is
periodic of period $2$ and therefore not aperiodic. -/
theorem not_isAperiodic_completeGraphNoLoopMatrix_two :
    ¬ (completeGraphNoLoopMatrix 2).IsAperiodic := by
  have heq : completeGraphNoLoopMatrix 2 = ProbabilityTheory.swapMatrixFinTwo := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [completeGraphNoLoopMatrix_apply,
      ProbabilityTheory.swapMatrixFinTwo_apply]
  rw [heq, Matrix.isAperiodic_iff]
  push Not
  refine ⟨0, fun N ↦ ⟨2 * N + 1, by omega, ?_⟩⟩
  have hpow : ∀ m : ℕ, (ProbabilityTheory.swapMatrixFinTwo ^ (2 * m + 1)) 0 0 = 0 ∧
      (ProbabilityTheory.swapMatrixFinTwo ^ (2 * m + 1)) 0 1 = 1 := by
    intro m
    induction m with
    | zero =>
      simp [ProbabilityTheory.swapMatrixFinTwo_apply]
    | succ m ih =>
      have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have hsq : ProbabilityTheory.swapMatrixFinTwo ^ 2 = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two,
            ProbabilityTheory.swapMatrixFinTwo_apply]
      rw [hexp, pow_add, hsq, mul_one]
      exact ih
  exact (hpow N).1.le

private lemma isProbDist_uniform_fin {n : ℕ} (hn : 3 ≤ n) :
    IsProbDist (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn_pos.ne'

private lemma isStationaryMeasure_uniform_of_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsStochasticMatrix P) (hsymm : Pᵀ = P) :
    IsStationaryMeasure P (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, ← Finset.mul_sum]
  have hcol : ∑ i : Fin n, P i j = 1 := by
    calc ∑ i : Fin n, P i j
        = ∑ i : Fin n, Pᵀ j i := rfl
      _ = ∑ i : Fin n, P j i := by rw [hsymm]
      _ = 1 := hP.row_sum j
  rw [hcol, mul_one]

/-- For $n \ge 3$, the unique stationary distribution of `completeGraphLoopMatrix n` is uniform
($\pi_i = 1 / n$). -/
theorem stationaryDist_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    stationaryDist (completeGraphLoopMatrix n) = fun _ : Fin n ↦ 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (eq_stationaryDist_of_isStationaryMeasure
    (isStochasticMatrix_completeGraphLoopMatrix hn)
    (isIrreducible_completeGraphLoopMatrix hn)
    (isProbDist_uniform_fin hn)
    (isStationaryMeasure_uniform_of_symm (isStochasticMatrix_completeGraphLoopMatrix hn)
      (completeGraphLoopMatrix_transpose n))).symm

/-- For $n \ge 3$, the unique stationary distribution of `completeGraphNoLoopMatrix n` is uniform
($\pi_{m,i} = 1 / n$). -/
theorem stationaryDist_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    stationaryDist (completeGraphNoLoopMatrix n) = fun _ : Fin n ↦ 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (eq_stationaryDist_of_isStationaryMeasure
    (isStochasticMatrix_completeGraphNoLoopMatrix hn)
    (isIrreducible_completeGraphNoLoopMatrix hn)
    (isProbDist_uniform_fin hn)
    (isStationaryMeasure_uniform_of_symm (isStochasticMatrix_completeGraphNoLoopMatrix hn)
      (completeGraphNoLoopMatrix_transpose n))).symm

/-- For $n \ge 3$, the $\ell_\infty$ operator-norm distance between the no-self-loop and self-loop
random-walk transition matrices on `Fin n` is $\|P_m - P\|_\infty = 2 / n$. -/
theorem norm_completeGraphNoLoop_sub_loop {n : ℕ} (hn : 3 ≤ n) :
    ‖completeGraphNoLoopMatrix n - completeGraphLoopMatrix n‖ = 2 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [linfty_opNorm_eq_sup_sum]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, |(completeGraphNoLoopMatrix n - completeGraphLoopMatrix n) i j| =
        2 / (n : ℝ) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : |(completeGraphNoLoopMatrix n - completeGraphLoopMatrix n) i i| =
        1 / (n : ℝ) := by
      simp only [Matrix.sub_apply, completeGraphNoLoopMatrix_apply, ne_eq, not_true_eq_false,
        ↓reduceIte, completeGraphLoopMatrix_apply, zero_sub, abs_neg,
        abs_of_pos (div_pos zero_lt_one hn_pos)]
    have hdiff_nonneg : 0 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hn1_pos (by linarith))
    have hoff : ∑ j ∈ Finset.univ.erase i,
        |(completeGraphNoLoopMatrix n - completeGraphLoopMatrix n) i j| =
          ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      calc ∑ j ∈ Finset.univ.erase i,
              |(completeGraphNoLoopMatrix n - completeGraphLoopMatrix n) i j|
          = ∑ _ ∈ Finset.univ.erase i, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Matrix.sub_apply, completeGraphNoLoopMatrix_apply,
                ite_eq_left (Finset.ne_of_mem_erase hj), completeGraphLoopMatrix_apply,
                abs_of_nonneg hdiff_nonneg]
        _ = ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hdiag, hoff]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    field_simp [hn_ne, hn1_ne]
    ring
  simp_rw [hrow]
  exact Finset.sup'_const Finset.univ_nonempty _

/-! #### Spectral gap and pseudo-spectral gap closed forms on `Fin n` -/

private lemma symmetrizedMarkov_uniform_eq {n : ℕ} (hn : 3 ≤ n) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.symmetrizedMarkov R (fun _ : Fin n ↦ 1 / (n : ℝ)) = R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : √(1 / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (div_pos zero_lt_one hn_pos)).ne'
  ext x y
  simp only [Matrix.symmetrizedMarkov_apply]
  field_simp [hsqrt_ne]

private lemma secondEigenvalue_of_affine_completeGraphLoop {n : ℕ} (hn : 3 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsStochasticMatrix R)
    (hrev : IsReversibleMeasure R (fun _ : Fin n ↦ 1 / (n : ℝ))) {c d : ℝ}
    (hform : R = c • (1 : Matrix (Fin n) (Fin n) ℝ) + d • completeGraphLoopMatrix n) :
    R.secondEigenvalue = c := by
  set π : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hπ_prob : IsProbDist π := isProbDist_uniform_fin hn
  have hπ : ∀ x : Fin n, 0 < π x := fun _ ↦ div_pos zero_lt_one hn_pos
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hR hrev hπ_prob hπ]
  have heig : ∀ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
      Matrix.meanZeroEigenvalues hR hrev hπ j = c := fun j ↦ by
    set u : EuclideanSpace ℝ (Fin n) :=
      (Matrix.meanZeroEigenvectorBasis hR hrev hπ j : EuclideanSpace ℝ (Fin n))
    have hu_mem : u ∈ Matrix.meanZeroSubmodule π :=
      (Matrix.meanZeroEigenvectorBasis hR hrev hπ j).2
    have hu_sum : ∑ y : Fin n, u y = 0 := by
      rw [Matrix.mem_meanZeroSubmodule_iff_sum] at hu_mem
      have hsqrt_ne : √(1 / (n : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos zero_lt_one hn_pos)).ne'
      simp only [π, ← Finset.mul_sum, mul_eq_zero] at hu_mem
      exact hu_mem.resolve_left hsqrt_ne
    have hloop_u : completeGraphLoopMatrix n *ᵥ ⇑u = 0 := by
      ext x
      simp only [Matrix.mulVec, dotProduct, completeGraphLoopMatrix_apply, ← Finset.mul_sum,
        hu_sum, mul_zero, Pi.zero_apply]
    have hRu : Matrix.symmetrizedMarkov R π *ᵥ ⇑u = c • ⇑u := by
      rw [symmetrizedMarkov_uniform_eq hn R, hform, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hloop_u, smul_zero, add_zero]
    have hu_eig := Matrix.mulVec_meanZeroEigenvectorBasis hR hrev hπ j
    have heq_vec : Matrix.meanZeroEigenvalues hR hrev hπ j • ⇑u = c • ⇑u :=
      hu_eig.symm.trans hRu
    have hu_norm : ‖u‖ = 1 :=
      (Matrix.meanZeroEigenvectorBasis hR hrev hπ).orthonormal.norm_eq_one j
    have hu_dot : dotProduct (⇑u) (⇑u) = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rwa [PiLp.norm_sq_eq_of_L2, show (∑ x : Fin n, ‖u x‖ ^ 2) = dotProduct (⇑u) (⇑u) from
        Finset.sum_congr rfl fun x _ ↦ by simp [Real.norm_eq_abs, sq]] at hsq
    have hdot := congrArg (fun w : Fin n → ℝ ↦ dotProduct w (⇑u)) heq_vec
    simpa [dotProduct_smul, smul_eq_mul, hu_dot] using hdot
  simp [heig]

private lemma completeGraphLoopMatrix_mul_self {n : ℕ} (hn : 3 ≤ n) :
    completeGraphLoopMatrix n * completeGraphLoopMatrix n = completeGraphLoopMatrix n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  ext i j
  simp only [Matrix.mul_apply, completeGraphLoopMatrix_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]

private lemma timeReversal_eq_self_of_uniform_symm {n : ℕ} (hn : 3 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hstat : stationaryDist P = fun _ : Fin n ↦ 1 / (n : ℝ))
    (hsymm : Pᵀ = P) : timeReversal P = P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n_ne : (1 / (n : ℝ)) ≠ 0 := (div_pos zero_lt_one hn_pos).ne'
  ext i j
  have hji : P j i = P i j := congrFun (congrFun hsymm i) j
  rw [timeReversal_apply, hstat, div_self h1n_ne, one_mul, hji]

/-- For $n \ge 3$, the self-loop complete-graph random walk achieves the maximal pseudo-spectral
gap $\gamma(P) = 1$. -/
theorem pseudoSpectralGap_completeGraphLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    pseudoSpectralGap (completeGraphLoopMatrix n) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP := isStochasticMatrix_completeGraphLoopMatrix hn
  have hIrr := isIrreducible_completeGraphLoopMatrix hn
  refine le_antisymm (pseudoSpectralGap_le_one hP hIrr) ?_
  have hle := div_le_pseudoSpectralGap hP hIrr zero_lt_one
  have htr : timeReversal (completeGraphLoopMatrix n) = completeGraphLoopMatrix n :=
    timeReversal_eq_self_of_uniform_symm hn (stationaryDist_completeGraphLoopMatrix hn)
      (completeGraphLoopMatrix_transpose n)
  have hR : (timeReversal (completeGraphLoopMatrix n)) ^ 1 * (completeGraphLoopMatrix n) ^ 1 =
      completeGraphLoopMatrix n := by
    rw [pow_one, pow_one, htr, completeGraphLoopMatrix_mul_self hn]
  have hrev : IsReversibleMeasure (completeGraphLoopMatrix n) (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
    have h := isReversibleMeasure_timeReversal_pow_mul_pow hP hIrr 1
    rwa [stationaryDist_completeGraphLoopMatrix hn, hR] at h
  have heig : (completeGraphLoopMatrix n).secondEigenvalue = 0 :=
    secondEigenvalue_of_affine_completeGraphLoop hn hP hrev (c := 0) (d := 1) (by simp)
  rw [hR, Nat.cast_one, div_one, revSpectralGap_def, heig, sub_zero] at hle
  exact hle

private lemma completeGraphNoLoopMatrix_eq_affine {n : ℕ} (hn : 3 ≤ n) :
    completeGraphNoLoopMatrix n =
      (-1 / ((n : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((n : ℝ) / ((n : ℝ) - 1)) • completeGraphLoopMatrix n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, completeGraphNoLoopMatrix_apply,
    completeGraphLoopMatrix_apply, Matrix.one_apply]
  by_cases hij : j = i
  · subst hij
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    field_simp [hn_ne, hn1_ne]
    ring
  · have hij' : i ≠ j := Ne.symm hij
    simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, hij', mul_zero, zero_add]
    field_simp [hn_ne, hn1_ne]

private lemma completeGraphNoLoopMatrix_pow_eq_affine {n : ℕ} (hn : 3 ≤ n) :
    ∀ m : ℕ, 1 ≤ m → completeGraphNoLoopMatrix n ^ m =
      ((-1 / ((n : ℝ) - 1)) ^ m) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 - (-1 / ((n : ℝ) - 1)) ^ m) • completeGraphLoopMatrix n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  let r : ℝ := -1 / ((n : ℝ) - 1)
  have hQ : completeGraphNoLoopMatrix n =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - r) • completeGraphLoopMatrix n := by
    have h1r : 1 - r = (n : ℝ) / ((n : ℝ) - 1) := by
      simp only [r]; field_simp [hn1_ne]; ring
    rw [h1r]
    exact completeGraphNoLoopMatrix_eq_affine hn
  intro m hm
  change completeGraphNoLoopMatrix n ^ m =
    (r ^ m) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - r ^ m) • completeGraphLoopMatrix n
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hQ
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [pow_succ, ih hm1, hQ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, completeGraphLoopMatrix_mul_self hn]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
      ring

private lemma one_sub_pow_le_mul_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - x ^ k ≤ (k : ℝ) * (1 - x) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 1 - x ^ (k + 1) = (1 - x) + x * (1 - x ^ k) := by rw [pow_succ]; ring
    have h1x_nonneg : 0 ≤ 1 - x ^ k := sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
    have hmul : x * (1 - x ^ k) ≤ 1 * ((k : ℝ) * (1 - x)) :=
      mul_le_mul hx1 ih h1x_nonneg zero_le_one
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

/-- For $n \ge 3$, the pseudo-spectral gap of `completeGraphNoLoopMatrix n` equals
$1 - 1 / (n - 1)^2$. -/
theorem pseudoSpectralGap_completeGraphNoLoopMatrix {n : ℕ} (hn : 3 ≤ n) :
    pseudoSpectralGap (completeGraphNoLoopMatrix n) = 1 - 1 / ((n : ℝ) - 1) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := isStochasticMatrix_completeGraphNoLoopMatrix hn
  have hIrr := isIrreducible_completeGraphNoLoopMatrix hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let q : ℝ := 1 / ((n : ℝ) - 1) ^ 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    nlinarith
  have htr : timeReversal (completeGraphNoLoopMatrix n) = completeGraphNoLoopMatrix n :=
    timeReversal_eq_self_of_uniform_symm hn (stationaryDist_completeGraphNoLoopMatrix hn)
      (completeGraphNoLoopMatrix_transpose n)
  have hgap_k : ∀ k : ℕ, 0 < k →
      revSpectralGap
        ((timeReversal (completeGraphNoLoopMatrix n)) ^ k * (completeGraphNoLoopMatrix n) ^ k) =
          1 - q ^ k := by
    intro k hk
    have hprod :
        (timeReversal (completeGraphNoLoopMatrix n)) ^ k * (completeGraphNoLoopMatrix n) ^ k =
          (completeGraphNoLoopMatrix n) ^ (2 * k) := by
      rw [htr, ← pow_add, two_mul]
    have hpow_q : (-1 / ((n : ℝ) - 1)) ^ (2 * k) = q ^ k := by
      rw [pow_mul]
      congr 1
      simp only [q]
      field_simp [hn1_pos.ne']
    have hform :
        (timeReversal (completeGraphNoLoopMatrix n)) ^ k * (completeGraphNoLoopMatrix n) ^ k =
          (q ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (1 - q ^ k) • completeGraphLoopMatrix n := by
      rw [hprod, completeGraphNoLoopMatrix_pow_eq_affine hn (2 * k) (by omega), hpow_q]
    have hstoch_R := isStochasticMatrix_timeReversal_pow_mul_pow hQ hIrr k
    have hrev_R : IsReversibleMeasure
        ((timeReversal (completeGraphNoLoopMatrix n)) ^ k * (completeGraphNoLoopMatrix n) ^ k)
        (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
      have h := isReversibleMeasure_timeReversal_pow_mul_pow hQ hIrr k
      rwa [stationaryDist_completeGraphNoLoopMatrix hn] at h
    have heig := secondEigenvalue_of_affine_completeGraphLoop hn hstoch_R hrev_R hform
    rw [revSpectralGap_def, heig]
  change pseudoSpectralGap (completeGraphNoLoopMatrix n) = 1 - q
  refine le_antisymm ?_ ?_
  · rw [pseudoSpectralGap_def]
    have hs : {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = revSpectralGap
        ((timeReversal (completeGraphNoLoopMatrix n)) ^ k * (completeGraphNoLoopMatrix n) ^ k) /
          (k : ℝ)}.Nonempty :=
      ⟨_, 1, zero_lt_one, rfl⟩
    refine csSup_le hs ?_
    rintro r ⟨k, hk, rfl⟩
    rw [hgap_k k hk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (div_le_iff₀ hk_pos).mpr
      ((one_sub_pow_le_mul_one_sub hq0 hq1 k).trans_eq (mul_comm _ _))
  · have hle1 := div_le_pseudoSpectralGap hQ hIrr zero_lt_one
    rw [hgap_k 1 zero_lt_one, pow_one, Nat.cast_one, div_one] at hle1
    exact hle1

/-! #### Ensemble parameters and sparse-regime separation as $n \to \infty$ -/

/-- For $n \ge 3$ and $M > 0$, the ensemble-averaged stationary distribution of
`completeGraphEnsemble n M` is uniform ($1 / n$). -/
theorem avgStationaryDist_completeGraphEnsemble {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M) :
    avgStationaryDist (completeGraphEnsemble n M) = fun _ : Fin n ↦ 1 / (n : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  rw [avgStationaryDist_apply]
  simp only [completeGraphEnsemble_apply, stationaryDist_completeGraphNoLoopMatrix hn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hM_ne]

/-- For $n \ge 3$ and $M > 0$, the minimum ensemble-averaged stationary mass of
`completeGraphEnsemble n M` equals $\bar{\pi}_{\min} = 1 / n$. -/
theorem avgMinStationaryDist_completeGraphEnsemble {n M : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n)
    (hM : 0 < M) :
    avgMinStationaryDist (completeGraphEnsemble n M) = 1 / (n : ℝ) := by
  rw [avgMinStationaryDist_def, avgStationaryDist_completeGraphEnsemble hn hM, Finset.inf'_const]

/-- For $n \ge 3$ and $M > 0$, the mean transition-matrix deviation of `completeGraphEnsemble n M`
from `completeGraphLoopMatrix n` equals $\Delta_1 = 2 / n$. -/
theorem meanDeviation_completeGraphEnsemble {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M) :
    meanDeviation (completeGraphEnsemble n M) (completeGraphLoopMatrix n) = 2 / (n : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [meanDeviation_def]
  simp only [completeGraphEnsemble_apply, norm_completeGraphNoLoop_sub_loop hn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM_ne]

/-- For $n \ge 3$ and $M > 0$, the maximum transition-matrix deviation of
`completeGraphEnsemble n M` from `completeGraphLoopMatrix n` equals $\Delta_\infty = 2 / n$. -/
theorem maxDeviation_completeGraphEnsemble {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M) :
    maxDeviation (completeGraphEnsemble n M) (completeGraphLoopMatrix n) = 2 / (n : ℝ) := by
  rw [maxDeviation_eq_sup' hM]
  simp [completeGraphEnsemble_apply, norm_completeGraphNoLoop_sub_loop hn]

/-- For $n \ge 3$ and $M > 0$, the rare-state normalized mean deviation
$\Delta_1 / \bar{\pi}_{\min}$ of `completeGraphEnsemble n M` relative to
`completeGraphLoopMatrix n` equals $2$ for every graph size $n$. -/
theorem meanDeviation_div_avgMinStationaryDist_completeGraphEnsemble {n M : ℕ} [Nonempty (Fin n)]
    (hn : 3 ≤ n) (hM : 0 < M) :
    meanDeviation (completeGraphEnsemble n M) (completeGraphLoopMatrix n) /
      avgMinStationaryDist (completeGraphEnsemble n M) = 2 := by
  rw [meanDeviation_completeGraphEnsemble hn hM, avgMinStationaryDist_completeGraphEnsemble hn hM]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn_ne]

/-- For $n \ge 3$ and $M > 0$, the minimum pseudo-spectral gap across `completeGraphEnsemble n M`
equals $1 - 1 / (n - 1)^2$. -/
theorem minPseudoSpectralGap_completeGraphEnsemble {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M) :
    minPseudoSpectralGap (completeGraphEnsemble n M) = 1 - 1 / ((n : ℝ) - 1) ^ 2 := by
  rw [minPseudoSpectralGap_eq_inf' hM]
  simp [completeGraphEnsemble_apply, pseudoSpectralGap_completeGraphNoLoopMatrix hn]

/-- Along $n = k + 3 \to \infty$, the maximum perturbation
$\Delta_\infty = 2 / (k + 3)$ between `completeGraphNoLoopMatrix (k + 3)` and
`completeGraphLoopMatrix (k + 3)` converges to $0$. -/
theorem tendsto_maxDeviation_completeGraphEnsemble :
    Filter.Tendsto
      (fun k : ℕ ↦ maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
        (completeGraphLoopMatrix (k + 3)))
      Filter.atTop (nhds 0) := by
  have heq : (fun k : ℕ ↦ maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
      (completeGraphLoopMatrix (k + 3))) = fun k : ℕ ↦ 2 * (((k + 3 : ℕ) : ℝ))⁻¹ := by
    ext k
    change maxDeviation (completeGraphEnsemble (k + 3) 1) (completeGraphLoopMatrix (k + 3)) = _
    rw [maxDeviation_completeGraphEnsemble (by omega : 3 ≤ k + 3) zero_lt_one, div_eq_mul_inv]
  rw [heq]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (((k + 3 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv

/-- Asymptotic sparse-regime separation on the complete graph ($n = k + 3 \to \infty$):
$\Delta_\infty \to 0$ whereas $\Delta_1 / \bar{\pi}_{\min} = 2$ for every $k \in \mathbb{N}$, so
$\min\{\Delta_1 / \bar{\pi}_{\min}, \Delta_\infty\} \to 0$ strictly via the $\Delta_\infty$ branch.
-/
theorem completeGraph_asymptotic_separation :
    Filter.Tendsto
      (fun k : ℕ ↦ maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
        (completeGraphLoopMatrix (k + 3)))
      Filter.atTop (nhds 0) ∧
    (∀ k : ℕ,
      meanDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
          (completeGraphLoopMatrix (k + 3)) /
        avgMinStationaryDist (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3)) = 2) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ min
        (meanDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
            (completeGraphLoopMatrix (k + 3)) /
          avgMinStationaryDist (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3)))
        (maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
          (completeGraphLoopMatrix (k + 3))))
      Filter.atTop (nhds 0) := by
  have hratio : ∀ k : ℕ,
      meanDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
          (completeGraphLoopMatrix (k + 3)) /
        avgMinStationaryDist (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3)) = 2 := fun k ↦
    meanDeviation_div_avgMinStationaryDist_completeGraphEnsemble (n := k + 3) (M := 1)
      (by omega) zero_lt_one
  refine ⟨tendsto_maxDeviation_completeGraphEnsemble, hratio, ?_⟩
  have hmin_eq : (fun k : ℕ ↦ min
      (meanDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
          (completeGraphLoopMatrix (k + 3)) /
        avgMinStationaryDist (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3)))
      (maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
        (completeGraphLoopMatrix (k + 3)))) =
      fun k : ℕ ↦ maxDeviation (fun _ : Fin 1 ↦ completeGraphNoLoopMatrix (k + 3))
        (completeGraphLoopMatrix (k + 3)) := by
    ext k
    rw [hratio k]
    have hmax : maxDeviation (completeGraphEnsemble (k + 3) 1)
        (completeGraphLoopMatrix (k + 3)) = 2 / ((k + 3 : ℕ) : ℝ) :=
      maxDeviation_completeGraphEnsemble (by omega : 3 ≤ k + 3) zero_lt_one
    change min (2 : ℝ) (maxDeviation (completeGraphEnsemble (k + 3) 1)
      (completeGraphLoopMatrix (k + 3))) =
        maxDeviation (completeGraphEnsemble (k + 3) 1) (completeGraphLoopMatrix (k + 3))
    rw [hmax]
    have hk1 : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
    exact min_eq_right (div_le_self zero_le_two hk1)
  rw [hmin_eq]
  exact tendsto_maxDeviation_completeGraphEnsemble

end CompleteGraphBenchmark

/-! ### 2. Concrete Heterogeneous Nonstationary `Fin 3` Ensemble -/

section FinThreeHeterogeneousEnsemble

/-- Target transition matrix on `Fin 3` given by the uniform self-loop walk
`completeGraphLoopMatrix 3`. -/
noncomputable def finThreeTarget : Matrix (Fin 3) (Fin 3) ℝ :=
  completeGraphLoopMatrix 3
lemma finThreeTarget_def : finThreeTarget = completeGraphLoopMatrix 3 := by rfl
@[simp, grind =] lemma finThreeTarget_apply (i j : Fin 3) : finThreeTarget i j = 1 / 3 := by
  simp [finThreeTarget_def]

/-- Two-chain heterogeneous ensemble on `Fin 3` pairing the self-loop walk
`completeGraphLoopMatrix 3` with the no-self-loop walk `completeGraphNoLoopMatrix 3`. -/
noncomputable def finThreeHetEnsemble : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![completeGraphLoopMatrix 3, completeGraphNoLoopMatrix 3]
lemma finThreeHetEnsemble_def :
    finThreeHetEnsemble = ![completeGraphLoopMatrix 3, completeGraphNoLoopMatrix 3] := by rfl
@[simp, grind =] lemma finThreeHetEnsemble_zero :
    finThreeHetEnsemble 0 = completeGraphLoopMatrix 3 := by rfl
@[simp, grind =] lemma finThreeHetEnsemble_one :
    finThreeHetEnsemble 1 = completeGraphNoLoopMatrix 3 := by rfl

/-- Nonstationary initial-distribution family on `Fin 3` starting chain $0$ deterministically at
state $0$ and chain $1$ from the uniform distribution. -/
noncomputable def finThreeNonstatInit : Fin 2 → Fin 3 → ℝ :=
  ![fun x ↦ if x = 0 then 1 else 0, fun _ ↦ 1 / 3]
lemma finThreeNonstatInit_def :
    finThreeNonstatInit = ![fun x ↦ if x = 0 then 1 else 0, fun _ ↦ 1 / 3] := by rfl
@[simp, grind =] lemma finThreeNonstatInit_zero (x : Fin 3) :
    finThreeNonstatInit 0 x = if x = 0 then 1 else 0 := by rfl
@[simp, grind =] lemma finThreeNonstatInit_one (x : Fin 3) :
    finThreeNonstatInit 1 x = 1 / 3 := by rfl

/-- Both initial laws in `finThreeNonstatInit` are valid probability distributions on `Fin 3`. -/
theorem isProbDist_finThreeNonstatInit (m : Fin 2) : IsProbDist (finThreeNonstatInit m) := by
  fin_cases m
  · refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [Fin.zero_eta, finThreeNonstatInit_zero]
      split_ifs <;> norm_num
    · simp
  · refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp

/-- `finThreeTarget` is row-stochastic. -/
theorem isStochasticMatrix_finThreeTarget : IsStochasticMatrix finThreeTarget :=
  isStochasticMatrix_completeGraphLoopMatrix (le_refl 3)

/-- `finThreeTarget` is irreducible. -/
theorem isIrreducible_finThreeTarget : finThreeTarget.IsIrreducible :=
  isIrreducible_completeGraphLoopMatrix (le_refl 3)

/-- `finThreeTarget` is aperiodic. -/
theorem isAperiodic_finThreeTarget : finThreeTarget.IsAperiodic :=
  isAperiodic_completeGraphLoopMatrix (le_refl 3)

/-- The stationary distribution of `finThreeTarget` is uniform ($1 / 3$). -/
theorem stationaryDist_finThreeTarget :
    stationaryDist finThreeTarget = fun _ : Fin 3 ↦ 1 / 3 := by
  simpa [finThreeTarget_def] using stationaryDist_completeGraphLoopMatrix (le_refl 3)

/-- Every chain in `finThreeHetEnsemble` is row-stochastic. -/
theorem isStochasticMatrix_finThreeHetEnsemble (m : Fin 2) :
    IsStochasticMatrix (finThreeHetEnsemble m) := by
  fin_cases m
  · exact isStochasticMatrix_completeGraphLoopMatrix (le_refl 3)
  · exact isStochasticMatrix_completeGraphNoLoopMatrix (le_refl 3)

/-- Every chain in `finThreeHetEnsemble` is irreducible. -/
theorem isIrreducible_finThreeHetEnsemble (m : Fin 2) :
    (finThreeHetEnsemble m).IsIrreducible := by
  fin_cases m
  · exact isIrreducible_completeGraphLoopMatrix (le_refl 3)
  · exact isIrreducible_completeGraphNoLoopMatrix (le_refl 3)

/-- Every chain in `finThreeHetEnsemble` is aperiodic. -/
theorem isAperiodic_finThreeHetEnsemble (m : Fin 2) :
    (finThreeHetEnsemble m).IsAperiodic := by
  fin_cases m
  · exact isAperiodic_completeGraphLoopMatrix (le_refl 3)
  · exact isAperiodic_completeGraphNoLoopMatrix (le_refl 3)

/-- Both chains in `finThreeHetEnsemble` have the uniform stationary distribution $1 / 3$. -/
theorem stationaryDist_finThreeHetEnsemble (m : Fin 2) :
    stationaryDist (finThreeHetEnsemble m) = fun _ : Fin 3 ↦ 1 / 3 := by
  fin_cases m
  · simpa using stationaryDist_completeGraphLoopMatrix (le_refl 3)
  · simpa using stationaryDist_completeGraphNoLoopMatrix (le_refl 3)

/-- The ensemble-averaged stationary distribution of `finThreeHetEnsemble` is uniform ($1 / 3$). -/
theorem avgStationaryDist_finThreeHetEnsemble :
    avgStationaryDist finThreeHetEnsemble = fun _ : Fin 3 ↦ 1 / 3 := by
  ext i
  rw [avgStationaryDist_apply, Fin.sum_univ_two, stationaryDist_finThreeHetEnsemble 0,
    stationaryDist_finThreeHetEnsemble 1]
  norm_num

/-- The minimum ensemble-averaged stationary mass of `finThreeHetEnsemble` equals $1 / 3$. -/
theorem avgMinStationaryDist_finThreeHetEnsemble :
    avgMinStationaryDist finThreeHetEnsemble = 1 / 3 := by
  rw [avgMinStationaryDist_def, avgStationaryDist_finThreeHetEnsemble, Finset.inf'_const]

/-- The mean perturbation of `finThreeHetEnsemble` from `finThreeTarget` is $\Delta_1 = 1 / 3$. -/
theorem meanDeviation_finThreeHetEnsemble :
    meanDeviation finThreeHetEnsemble finThreeTarget = 1 / 3 := by
  rw [meanDeviation_def, Fin.sum_univ_two, finThreeHetEnsemble_zero, finThreeHetEnsemble_one,
    finThreeTarget_def, sub_self, norm_zero, zero_add]
  have hnorm := norm_completeGraphNoLoop_sub_loop (n := 3) (le_refl 3)
  norm_num at hnorm ⊢
  linarith

/-- The maximum perturbation of `finThreeHetEnsemble` from `finThreeTarget` is
$\Delta_\infty = 2 / 3$. -/
theorem maxDeviation_finThreeHetEnsemble :
    maxDeviation finThreeHetEnsemble finThreeTarget = 2 / 3 := by
  rw [maxDeviation_eq_sup' zero_lt_two]
  have hnorm : ‖completeGraphNoLoopMatrix 3 - completeGraphLoopMatrix 3‖ = 2 / 3 := by
    simpa using norm_completeGraphNoLoop_sub_loop (n := 3) (le_refl 3)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun m _ ↦ ?_
    fin_cases m
    · simp [finThreeTarget_def]; norm_num
    · simp [finThreeTarget_def, hnorm]
  · rw [← hnorm, ← finThreeTarget_def, ← finThreeHetEnsemble_one]
    exact Finset.le_sup' (f := fun m : Fin 2 ↦ ‖finThreeHetEnsemble m - finThreeTarget‖)
      (Finset.mem_univ (1 : Fin 2))

/-- Strict positivity of the mean deviation: $0 < \Delta_1$ for `finThreeHetEnsemble`. -/
theorem meanDeviation_finThreeHetEnsemble_pos :
    0 < meanDeviation finThreeHetEnsemble finThreeTarget := by
  rw [meanDeviation_finThreeHetEnsemble]; norm_num

/-- Genuine ensemble heterogeneity: $\Delta_1 = 1 / 3 < 2 / 3 = \Delta_\infty$ on
`finThreeHetEnsemble`. -/
theorem meanDeviation_lt_maxDeviation_finThreeHetEnsemble :
    meanDeviation finThreeHetEnsemble finThreeTarget <
      maxDeviation finThreeHetEnsemble finThreeTarget := by
  rw [meanDeviation_finThreeHetEnsemble, maxDeviation_finThreeHetEnsemble]; norm_num

/-- Exact minimum pseudo-spectral gap $\gamma_{\min} = 3 / 4$ of `finThreeHetEnsemble`. -/
theorem minPseudoSpectralGap_finThreeHetEnsemble :
    minPseudoSpectralGap finThreeHetEnsemble = 3 / 4 := by
  rw [minPseudoSpectralGap_eq_inf' zero_lt_two]
  have hg0 : pseudoSpectralGap (completeGraphLoopMatrix 3) = 1 :=
    pseudoSpectralGap_completeGraphLoopMatrix (le_refl 3)
  have hg1 : pseudoSpectralGap (completeGraphNoLoopMatrix 3) = 3 / 4 := by
    have h := pseudoSpectralGap_completeGraphNoLoopMatrix (n := 3) (le_refl 3)
    norm_num at h
    exact h
  refine le_antisymm ?_ ?_
  · rw [← hg1, ← finThreeHetEnsemble_one]
    exact Finset.inf'_le (f := fun m : Fin 2 ↦ pseudoSpectralGap (finThreeHetEnsemble m))
      (Finset.mem_univ (1 : Fin 2))
  · refine Finset.le_inf' _ _ fun m _ ↦ ?_
    fin_cases m
    · simp [hg0]; norm_num
    · simp [hg1]

/-- Strict positivity of the minimum pseudo-spectral gap: $0 < \gamma_{\min}$ for
`finThreeHetEnsemble`. -/
theorem minPseudoSpectralGap_finThreeHetEnsemble_pos :
    0 < minPseudoSpectralGap finThreeHetEnsemble := by
  rw [minPseudoSpectralGap_finThreeHetEnsemble]; norm_num

/-- For every positive horizon $T > 0$, `effectiveTime finThreeHetEnsemble T` is strictly positive.
-/
theorem effectiveTime_finThreeHetEnsemble_pos {T : ℕ} (hT : 0 < T) :
    0 < effectiveTime finThreeHetEnsemble T :=
  effectiveTime_pos minPseudoSpectralGap_finThreeHetEnsemble_pos hT

/-- Arbitrarily large effective sample horizon: for every threshold $B \in \mathbb{R}$, there
exists $T > 0$ such that $B \le \mathrm{effectiveTime}\ \mathrm{finThreeHetEnsemble}\ T$. -/
theorem exists_pos_nat_le_effectiveTime_finThreeHetEnsemble (B : ℝ) :
    ∃ T : ℕ, 0 < T ∧ B ≤ effectiveTime finThreeHetEnsemble T := by
  let T : ℕ := max 2 (Nat.ceil (8 * max B 0 / 3) + 2)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_left 2 _
  refine ⟨T, hT_pos, ?_⟩
  rw [effectiveTime_def, minPseudoSpectralGap_finThreeHetEnsemble]
  set u : ℝ := 3 / 4 * (T : ℝ)
  have hu_ge : 3 / 2 ≤ u := by simp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hdenom : 1 + 1 / u ≤ 2 := by
    have hinv : 1 / u ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have hhalf : u / 2 ≤ u / (1 + 1 / u) :=
    div_le_div_of_nonneg_left hu_pos.le (by positivity) hdenom
  have hB_le : B ≤ u / 2 := by
    have hceil : 8 * max B 0 / 3 ≤ (T : ℝ) := by
      have h1 : (Nat.ceil (8 * max B 0 / 3) : ℝ) ≤ (T : ℝ) := by
        have hle : Nat.ceil (8 * max B 0 / 3) ≤ T :=
          (Nat.le_add_right _ 2).trans (le_max_right _ _)
        exact_mod_cast hle
      exact (Nat.le_ceil _).trans h1
    have hmax : max B 0 ≤ u / 2 := by simp only [u]; linarith
    exact (le_max_left B 0).trans hmax
  exact hB_le.trans hhalf

/-- Chain $0$ in `finThreeNonstatInit` does not start from its stationary distribution. -/
theorem finThreeNonstatInit_zero_ne_stationaryDist :
    finThreeNonstatInit 0 ≠ stationaryDist (finThreeHetEnsemble 0) := by
  intro h
  have h0 := congrFun h 0
  rw [finThreeNonstatInit_zero, stationaryDist_finThreeHetEnsemble 0] at h0
  norm_num at h0

/-- Exact Rényi-2 nonstationarity $\eta = (\log 3) / 2$ of the pair
`(finThreeNonstatInit, finThreeHetEnsemble)`. -/
theorem renyiNonstationarity_finThreeNonstatInit :
    renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble = Real.log 3 / 2 := by
  rw [renyiNonstationarity_def, Fin.sum_univ_two]
  have hstat0 : stationaryDist (finThreeHetEnsemble 0) = fun _ : Fin 3 ↦ 1 / 3 :=
    stationaryDist_finThreeHetEnsemble 0
  have hstat1 : stationaryDist (finThreeHetEnsemble 1) = finThreeNonstatInit 1 := by
    ext x; rw [stationaryDist_finThreeHetEnsemble 1, finThreeNonstatInit_one]
  have hprob_π1 : IsProbabilityMeasure (vecMeasure (finThreeNonstatInit 1)) :=
    isProbabilityMeasure_vecMeasure (isProbDist_finThreeNonstatInit 1)
  have hd1 : InformationTheory.renyiDiv 2 (vecMeasure (finThreeNonstatInit 1))
      (vecMeasure (stationaryDist (finThreeHetEnsemble 1))) = 0 := by
    rw [hstat1, InformationTheory.renyiDiv_self]
  set μ₀ := vecMeasure (finThreeNonstatInit 0)
  set π₀ := vecMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
  have hprob_π₀ : IsProbabilityMeasure π₀ :=
    isProbabilityMeasure_vecMeasure (isProbDist_uniform_fin (le_refl 3))
  have hac : μ₀ ≪ π₀ :=
    vecMeasure_absolutelyContinuous (fun _ ↦ by norm_num) (fun _ hx ↦ by norm_num at hx)
  have hH : InformationTheory.hellingerIntegral 2 μ₀ π₀ = ENNReal.ofReal 3 := by
    rw [InformationTheory.hellingerIntegral_fintype_of_ac (by norm_num : (0 : ℝ) < 2) hac]
    have hfilt : Finset.univ.filter (fun x : Fin 3 ↦ 0 < π₀ {x}) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, vecMeasure_singleton,
        ENNReal.ofReal_pos]
      norm_num
    rw [hfilt, Fin.sum_univ_three]
    have ht0 : μ₀ {0} ^ (2 : ℝ) * π₀ {0} ^ (1 - (2 : ℝ)) = ENNReal.ofReal 3 := by
      rw [vecMeasure_singleton, vecMeasure_singleton, finThreeNonstatInit_zero, ite_eq_left rfl,
        ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, one_div,
        ENNReal.ofReal_inv_of_pos zero_lt_three, ENNReal.inv_rpow,
        show (1 - (2 : ℝ)) = (-1 : ℝ) by ring, ENNReal.rpow_neg, ENNReal.rpow_one, inv_inv]
    have ht1 : μ₀ {1} ^ (2 : ℝ) * π₀ {1} ^ (1 - (2 : ℝ)) = 0 := by
      rw [vecMeasure_singleton, finThreeNonstatInit_zero, ite_eq_right (by decide),
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos zero_lt_two, zero_mul]
    have ht2 : μ₀ {2} ^ (2 : ℝ) * π₀ {2} ^ (1 - (2 : ℝ)) = 0 := by
      rw [vecMeasure_singleton, finThreeNonstatInit_zero, ite_eq_right (by decide),
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos zero_lt_two, zero_mul]
    rw [ht0, ht1, ht2, add_zero, add_zero]
  have hd0 : InformationTheory.renyiDiv 2 μ₀
      (vecMeasure (stationaryDist (finThreeHetEnsemble 0))) = ENNReal.ofReal (Real.log 3) := by
    rw [hstat0, show vecMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = π₀ from rfl,
      InformationTheory.renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top]
    have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hinv : ((2 - 1)⁻¹ : ℝ) = 1 := by norm_num
    rw [htr, hinv, EReal.coe_one, one_mul, hH,
      ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 3), EReal.real_coe_toENNReal]
  have hlog_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [hd0, hd1, ENNReal.toReal_ofReal hlog_nonneg, ENNReal.toReal_zero, add_zero]
  ring

/-- Strict positivity of Rényi-2 nonstationarity: $0 < \eta$ for
`(finThreeNonstatInit, finThreeHetEnsemble)`. -/
theorem renyiNonstationarity_finThreeNonstatInit_pos :
    0 < renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble := by
  rw [renyiNonstationarity_finThreeNonstatInit]
  exact div_pos (Real.log_pos (by norm_num)) zero_lt_two

/-- Canonical ensemble path law on `Fin 3` induced by `(finThreeNonstatInit, finThreeHetEnsemble)`
is a probability measure for every horizon $T$. -/
theorem isProbabilityMeasure_finThreeEnsemblePathLaw (T : ℕ) :
    IsProbabilityMeasure (ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T) :=
  isProbabilityMeasure_ensemblePathLaw isProbDist_finThreeNonstatInit
    isStochasticMatrix_finThreeHetEnsemble T

/-- Under `ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T`, the two trajectory rows are
mutually independent. -/
theorem iIndepFun_finThreeEnsemblePathLaw (T : ℕ) :
    iIndepFun (fun m (x : Fin 2 → Fin (T + 1) → Fin 3) ↦ x m)
      (ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T) :=
  iIndepFun_ensemblePathLaw isProbDist_finThreeNonstatInit isStochasticMatrix_finThreeHetEnsemble T

/-- Each row coordinate under `ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T` satisfies
`IsMarkovChainRow` with initial law `finThreeNonstatInit m` and transition matrix
`finThreeHetEnsemble m`. -/
theorem isMarkovChainRow_finThreeEnsemblePathLaw (T : ℕ) (m : Fin 2) :
    IsMarkovChainRow (ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T)
      (fun x : Fin 2 → Fin (T + 1) → Fin 3 ↦ x m)
      (finThreeNonstatInit m) (finThreeHetEnsemble m) :=
  isMarkovChainRow_ensemblePathLaw isProbDist_finThreeNonstatInit
    isStochasticMatrix_finThreeHetEnsemble T m

/-- Each row coordinate under `ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T` satisfies
`IsMarkovChain` with transition matrix `finThreeHetEnsemble m`. -/
theorem isMarkovChain_finThreeEnsemblePathLaw (T : ℕ) (m : Fin 2) :
    IsMarkovChain (ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T)
      (fun x : Fin 2 → Fin (T + 1) → Fin 3 ↦ x m) (finThreeHetEnsemble m) :=
  (isMarkovChainRow_finThreeEnsemblePathLaw T m).isMarkovChain
    (isProbDist_finThreeNonstatInit m) (isStochasticMatrix_finThreeHetEnsemble m)

end FinThreeHeterogeneousEnsemble

/-! ### 3. Joint Intended-Domain Instantiations of Main Results -/

section JointNonVacuity

/-- Canonical embedding of the two uncorrupted row indices `Fin 2` into a three-row array `Fin 3`.
-/
def finThreeCleanEmbed : Fin 2 ↪ Fin 3 :=
  ⟨fun m ↦ ⟨m.1, by omega⟩, fun m₁ m₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma finThreeCleanEmbed_def :
    finThreeCleanEmbed =
      ⟨fun m ↦ ⟨m.1, by omega⟩,
        fun m₁ m₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by rfl

@[simp, grind =]
lemma finThreeCleanEmbed_val (m : Fin 2) : (finThreeCleanEmbed m).1 = m.1 := by rfl

/-- Three-row trajectory array on `Fin 3` placing the two uncorrupted Markov trajectories `e 0` and
`e 1` in rows `0` and `1` and an arbitrary (possibly adversarial) trajectory `corrupt e` in row `2`.
-/
def finThreeCorruptedArray {T : ℕ}
    (corrupt : (Fin 2 → Fin (T + 1) → Fin 3) → Fin (T + 1) → Fin 3)
    (e : Fin 2 → Fin (T + 1) → Fin 3) (m : Fin 3) : Fin (T + 1) → Fin 3 :=
  if h : m.1 < 2 then e ⟨m.1, h⟩ else corrupt e

lemma finThreeCorruptedArray_def {T : ℕ}
    (corrupt : (Fin 2 → Fin (T + 1) → Fin 3) → Fin (T + 1) → Fin 3)
    (e : Fin 2 → Fin (T + 1) → Fin 3) (m : Fin 3) :
    finThreeCorruptedArray corrupt e m = if h : m.1 < 2 then e ⟨m.1, h⟩ else corrupt e := by rfl

@[simp, grind =]
lemma finThreeCorruptedArray_embed {T : ℕ}
    (corrupt : (Fin 2 → Fin (T + 1) → Fin 3) → Fin (T + 1) → Fin 3)
    (e : Fin 2 → Fin (T + 1) → Fin 3) (m : Fin 2) :
    finThreeCorruptedArray corrupt e (finThreeCleanEmbed m) = e m := by
  simp [finThreeCorruptedArray_def, m.isLt]

@[simp, grind =]
lemma finThreeCorruptedArray_two {T : ℕ}
    (corrupt : (Fin 2 → Fin (T + 1) → Fin 3) → Fin (T + 1) → Fin 3)
    (e : Fin 2 → Fin (T + 1) → Fin 3) :
    finThreeCorruptedArray corrupt e 2 = corrupt e := by
  simp [finThreeCorruptedArray_def]

/-- Simultaneous intended-domain instantiation of the nonasymptotic transition-matrix,
stationary-distribution, target-distribution, and corrupted-row error bounds on the genuinely
heterogeneous ($0 < \Delta_1 = 1 / 3 < 2 / 3 = \Delta_\infty$) and nonstationary
($\eta = \frac{1}{2} \log 3 > 0$) ensemble `(finThreeNonstatInit, finThreeHetEnsemble)` on `Fin 3`,
allowing an arbitrary adversarial third row `corrupt`. -/
theorem finThree_joint_nonasymptotic_error_bounds {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ T : ℕ, 0 < T ∧
      let P₀ := ensemblePathLaw finThreeNonstatInit finThreeHetEnsemble T
      1 - ε ≤ P₀.real {e |
        ‖empiricalTransitionMatrix e - finThreeTarget‖ ≤
          7 * Real.sqrt (3 * Real.log (12 / ε) / ((2 / 3 : ℝ) * (T : ℝ))) + 4 / 3} ∧
      1 - ε ≤ P₀.real {e |
        ‖empiricalDist e - avgStationaryDist finThreeHetEnsemble‖ ≤
          Real.sqrt 56 * Real.sqrt ((Real.log (6 / ε) + Real.log 3) /
            (2 * effectiveTime finThreeHetEnsemble T))} ∧
      1 - ε ≤ P₀.real {e |
        ‖empiricalDist e - stationaryDist finThreeTarget‖ ≤
          Real.sqrt 56 * Real.sqrt ((Real.log (6 / ε) + Real.log 3) /
            (2 * effectiveTime finThreeHetEnsemble T))} ∧
      ∀ corrupt : (Fin 2 → Fin (T + 1) → Fin 3) → Fin (T + 1) → Fin 3,
        1 - ε ≤ P₀.real {e |
          ‖empiricalTransitionMatrix (finThreeCorruptedArray corrupt e) - finThreeTarget‖ ≤
            7 * Real.sqrt (3 * Real.log (24 / ε) / ((2 / 3 : ℝ) * (T : ℝ))) + 16 / 3} := by
  set B : ℝ := 144 * ((Real.log (24 / ε) +
      2 * renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble) /
    (avgMinStationaryDist finThreeHetEnsemble) ^ 2)
  obtain ⟨T, hT_pos, hT_eff⟩ := exists_pos_nat_le_effectiveTime_finThreeHetEnsemble (B / 2)
  refine ⟨T, hT_pos, ?_⟩
  intro P₀
  have hP₀_inst : IsProbabilityMeasure P₀ := isProbabilityMeasure_finThreeEnsemblePathLaw T
  have hB_le : B ≤ (2 : ℝ) * effectiveTime finThreeHetEnsemble T := by linarith
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hπ_min : avgMinStationaryDist finThreeHetEnsemble = 1 / 3 :=
    avgMinStationaryDist_finThreeHetEnsemble
  have hΔ₁ : meanDeviation finThreeHetEnsemble finThreeTarget = 1 / 3 :=
    meanDeviation_finThreeHetEnsemble
  have hΔ_inf : maxDeviation finThreeHetEnsemble finThreeTarget = 2 / 3 :=
    maxDeviation_finThreeHetEnsemble
  have hη : renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble = Real.log 3 / 2 :=
    renyiNonstationarity_finThreeNonstatInit
  have hSample₀ : 144 * ((Real.log (8 * (Fintype.card (Fin 3) : ℝ) / ε) +
        (2 : ℝ) * renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble) /
      (avgMinStationaryDist finThreeHetEnsemble) ^ 2) ≤
      (2 : ℝ) * effectiveTime finThreeHetEnsemble T := by
    rw [hcard, show (8 : ℝ) * 3 = 24 by norm_num]
    exact hB_le
  have hSample : 144 * ((Real.log (4 * (Fintype.card (Fin 3) : ℝ) / ε) +
        (2 : ℝ) * renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble) /
      avgMinStationaryDist finThreeHetEnsemble) ≤
      (2 : ℝ) * effectiveTime finThreeHetEnsemble T := by
    refine le_trans ?_ hSample₀
    rw [hcard, hπ_min, hη, show (4 : ℝ) * 3 = 12 by norm_num, show (8 : ℝ) * 3 = 24 by norm_num]
    have hlog12_pos : 0 < Real.log (12 / ε) :=
      Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
    have hlog_le : Real.log (12 / ε) ≤ Real.log (24 / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε_pos.le)
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlhs : 144 * ((Real.log (12 / ε) + 2 * (Real.log 3 / 2)) / (1 / 3)) =
        432 * (Real.log (12 / ε) + Real.log 3) := by ring
    have hrhs : 144 * ((Real.log (24 / ε) + 2 * (Real.log 3 / 2)) / (1 / 3) ^ 2) =
        1296 * (Real.log (24 / ε) + Real.log 3) := by ring
    linarith
  have hIndep := iIndepFun_finThreeEnsemblePathLaw T
  have hMC := isMarkovChainRow_finThreeEnsemblePathLaw T
  refine ⟨?_, ?_, ?_, fun corrupt ↦ ?_⟩
  · have h1 := transition_matrix_error_explicit (P₀ := P₀) (X := id) zero_lt_two hT_pos
      finThreeTarget isProbDist_finThreeNonstatInit isStochasticMatrix_finThreeHetEnsemble
      isIrreducible_finThreeHetEnsemble isAperiodic_finThreeHetEnsemble hIndep hMC hε_pos hε_le
      hSample
    have hrhs_eq :
        7 * Real.sqrt ((Fintype.card (Fin 3) : ℝ) *
            Real.log (4 * (Fintype.card (Fin 3) : ℝ) / ε) /
            (avgMinStationaryDist finThreeHetEnsemble * ((2 : ℕ) : ℝ) * (T : ℝ))) +
          2 * min (meanDeviation finThreeHetEnsemble finThreeTarget /
            avgMinStationaryDist finThreeHetEnsemble)
            (maxDeviation finThreeHetEnsemble finThreeTarget) =
        7 * Real.sqrt (3 * Real.log (12 / ε) / ((2 / 3 : ℝ) * (T : ℝ))) + 4 / 3 := by
      rw [hcard, hπ_min, hΔ₁, hΔ_inf, Nat.cast_ofNat, show (4 : ℝ) * 3 = 12 by norm_num,
        show (1 / 3 : ℝ) * 2 * (T : ℝ) = (2 / 3 : ℝ) * (T : ℝ) by ring]
      norm_num
    simpa only [id_eq, hrhs_eq] using h1
  · have h2 := stationary_distribution_error_explicit (P₀ := P₀) (X := id) zero_lt_two hT_pos
      isProbDist_finThreeNonstatInit isStochasticMatrix_finThreeHetEnsemble
      isIrreducible_finThreeHetEnsemble isAperiodic_finThreeHetEnsemble hIndep hMC hε_pos hε_le
    have hrhs_eq :
        Real.sqrt 56 * Real.sqrt ((Real.log (2 * (Fintype.card (Fin 3) : ℝ) / ε) +
            ((2 : ℕ) : ℝ) * renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble) /
            (((2 : ℕ) : ℝ) * effectiveTime finThreeHetEnsemble T)) =
        Real.sqrt 56 * Real.sqrt ((Real.log (6 / ε) + Real.log 3) /
            (2 * effectiveTime finThreeHetEnsemble T)) := by
      rw [hcard, hη, Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num,
        show (2 : ℝ) * (Real.log 3 / 2) = Real.log 3 by ring]
    simpa only [id_eq, hrhs_eq] using h2
  · have h3 := stationary_distribution_target_error_explicit (P₀ := P₀) (X := id) zero_lt_two
      hT_pos finThreeTarget isProbDist_finThreeNonstatInit isStochasticMatrix_finThreeHetEnsemble
      isIrreducible_finThreeHetEnsemble isAperiodic_finThreeHetEnsemble hIndep hMC hε_pos hε_le
    have hrhs_eq :
        Real.sqrt 56 * Real.sqrt ((Real.log (2 * (Fintype.card (Fin 3) : ℝ) / ε) +
            ((2 : ℕ) : ℝ) * renyiNonstationarity finThreeNonstatInit finThreeHetEnsemble) /
            (((2 : ℕ) : ℝ) * effectiveTime finThreeHetEnsemble T)) +
          ‖avgStationaryDist finThreeHetEnsemble - stationaryDist finThreeTarget‖ =
        Real.sqrt 56 * Real.sqrt ((Real.log (6 / ε) + Real.log 3) /
            (2 * effectiveTime finThreeHetEnsemble T)) := by
      rw [hcard, hη, Nat.cast_ofNat, avgStationaryDist_finThreeHetEnsemble,
        stationaryDist_finThreeTarget, sub_self, norm_zero, add_zero,
        show (2 : ℝ) * 3 = 6 by norm_num, show (2 : ℝ) * (Real.log 3 / 2) = Real.log 3 by ring]
    simpa only [id_eq, hrhs_eq] using h3
  · have hIndep₀ : ProbabilityTheory.iIndepFun
        (fun m (e : Fin 2 → Fin (T + 1) → Fin 3) ↦
          finThreeCorruptedArray corrupt e (finThreeCleanEmbed m)) P₀ := by
      simpa only [finThreeCorruptedArray_embed] using hIndep
    have hMC₀ : ∀ m : Fin 2, IsMarkovChainRow P₀
        (fun e : Fin 2 → Fin (T + 1) → Fin 3 ↦
          finThreeCorruptedArray corrupt e (finThreeCleanEmbed m))
        (finThreeNonstatInit m) (finThreeHetEnsemble m) := fun m ↦ by
      simpa only [finThreeCorruptedArray_embed] using hMC m
    have h4 := transition_matrix_error_corrupted_explicit (P₀ := P₀) (M₀ := 2) (M := 3)
      (X := finThreeCorruptedArray corrupt) zero_lt_two hT_pos finThreeCleanEmbed
      isStochasticMatrix_finThreeTarget isProbDist_finThreeNonstatInit
      isStochasticMatrix_finThreeHetEnsemble isIrreducible_finThreeHetEnsemble
      isAperiodic_finThreeHetEnsemble hIndep₀ hMC₀ hε_pos hε_le hSample₀
    have hrhs_eq :
        7 * Real.sqrt ((Fintype.card (Fin 3) : ℝ) *
            Real.log (8 * (Fintype.card (Fin 3) : ℝ) / ε) /
            (avgMinStationaryDist finThreeHetEnsemble * ((2 : ℕ) : ℝ) * (T : ℝ))) +
          2 * min (meanDeviation finThreeHetEnsemble finThreeTarget /
            avgMinStationaryDist finThreeHetEnsemble)
            (maxDeviation finThreeHetEnsemble finThreeTarget) +
          4 * ((((3 - 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) / avgMinStationaryDist finThreeHetEnsemble) =
        7 * Real.sqrt (3 * Real.log (24 / ε) / ((2 / 3 : ℝ) * (T : ℝ))) + 16 / 3 := by
      rw [hcard, hπ_min, hΔ₁, hΔ_inf, show (8 : ℝ) * 3 = 24 by norm_num,
        show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) * (T : ℝ) = (2 / 3 : ℝ) * (T : ℝ) by push_cast; ring,
        add_assoc]
      congr 1
      norm_num
    simpa only [hrhs_eq] using h4

/-- Deterministic initial distribution on `Fin n` starting at state `0` (`x.1 = 0`). -/
def completeGraphPointInit (n : ℕ) : Fin 1 → Fin n → ℝ :=
  fun _ x ↦ if x.1 = 0 then 1 else 0

lemma completeGraphPointInit_def (n : ℕ) :
    completeGraphPointInit n = fun _ x ↦ if x.1 = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma completeGraphPointInit_apply (n : ℕ) (m : Fin 1) (x : Fin n) :
    completeGraphPointInit n m x = if x.1 = 0 then 1 else 0 := by rfl

/-- For $n \ge 1$, `completeGraphPointInit n m` is a probability distribution on `Fin n`. -/
theorem isProbDist_completeGraphPointInit {n : ℕ} (hn : 1 ≤ n) (m : Fin 1) :
    IsProbDist (completeGraphPointInit n m) := by
  let x₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [completeGraphPointInit_apply]; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single x₀]
    · simp [x₀]
    · intro x _ hx
      have hne : x.1 ≠ 0 := fun h0 ↦ hx (Fin.ext h0)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ x₀) hmem

/-- For $n \ge 3$, the Rényi-2 nonstationarity of `completeGraphPointInit n` with respect to
`completeGraphEnsemble n 1` equals $\log n$. -/
theorem renyiNonstationarity_completeGraphPointInit {n : ℕ} (hn : 3 ≤ n) :
    renyiNonstationarity (completeGraphPointInit n) (completeGraphEnsemble n 1) =
      Real.log (n : ℝ) := by
  let x₀ : Fin n := ⟨0, by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [renyiNonstationarity_def, Fintype.sum_unique]
  simp only [Nat.cast_one, inv_one, one_mul, completeGraphEnsemble_apply,
    stationaryDist_completeGraphNoLoopMatrix hn]
  set μ := vecMeasure (completeGraphPointInit n default)
  set π := vecMeasure (fun _ : Fin n ↦ 1 / (n : ℝ))
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_vecMeasure (isProbDist_uniform_fin hn)
  have hac : μ ≪ π := vecMeasure_absolutelyContinuous (fun _ ↦ by positivity)
    (fun _ hx ↦ absurd hx (one_div_pos.mpr hn_pos).ne')
  have hH : InformationTheory.hellingerIntegral 2 μ π = ENNReal.ofReal (n : ℝ) := by
    rw [InformationTheory.hellingerIntegral_fintype_of_ac zero_lt_two hac]
    have hfilt : Finset.univ.filter (fun x : Fin n ↦ 0 < π {x}) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, vecMeasure_singleton,
        ENNReal.ofReal_pos, iff_true]
      exact one_div_pos.mpr hn_pos
    rw [hfilt, Finset.sum_eq_single x₀]
    · rw [vecMeasure_singleton, vecMeasure_singleton, completeGraphPointInit_apply,
        ite_eq_left rfl, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, one_div,
        ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.inv_rpow,
        show (1 - (2 : ℝ)) = (-1 : ℝ) by ring, ENNReal.rpow_neg, ENNReal.rpow_one, inv_inv]
    · intro x _ hx
      have hne : x.1 ≠ 0 := fun h0 ↦ hx (Fin.ext h0)
      rw [vecMeasure_singleton, completeGraphPointInit_apply, ite_eq_right hne,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos zero_lt_two, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ x₀) hmem
  have hd : InformationTheory.renyiDiv 2 μ π = ENNReal.ofReal (Real.log (n : ℝ)) := by
    rw [InformationTheory.renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top]
    have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hinv : ((2 - 1)⁻¹ : ℝ) = 1 := by norm_num
    rw [htr, hinv, EReal.coe_one, one_mul, hH, ENNReal.log_ofReal_of_pos hn_pos,
      EReal.real_coe_toENNReal]
  rw [hd, ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]

private lemma effectiveTime_completeGraphEnsemble_ge {n : ℕ} (hn : 3 ≤ n) :
    (3 / 8 : ℝ) * (n : ℝ) ^ 4 ≤ effectiveTime (completeGraphEnsemble n 1) (n ^ 4) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hγ_eq := minPseudoSpectralGap_completeGraphEnsemble (n := n) (M := 1) hn zero_lt_one
  set γ : ℝ := minPseudoSpectralGap (completeGraphEnsemble n 1)
  have hγ_ge : 3 / 4 ≤ γ := by
    rw [hγ_eq]
    have hsq : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq
    linarith
  have hT_cast : ((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 4 := Nat.cast_pow n 4
  have hn4_ge : (81 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hγT_ge1 : 1 ≤ γ * ((n ^ 4 : ℕ) : ℝ) := by rw [hT_cast]; nlinarith
  have hγT_pos : 0 < γ * ((n ^ 4 : ℕ) : ℝ) := zero_lt_one.trans_le hγT_ge1
  have hden_le : 1 + 1 / (γ * ((n ^ 4 : ℕ) : ℝ)) ≤ 2 := by
    have hinv : 1 / (γ * ((n ^ 4 : ℕ) : ℝ)) ≤ 1 := (div_le_one hγT_pos).mpr hγT_ge1
    linarith
  rw [effectiveTime_def]
  have h1 : γ * ((n ^ 4 : ℕ) : ℝ) / 2 ≤
      γ * ((n ^ 4 : ℕ) : ℝ) / (1 + 1 / (γ * ((n ^ 4 : ℕ) : ℝ))) :=
    div_le_div_of_nonneg_left hγT_pos.le (by positivity) hden_le
  have h2 : (3 / 8 : ℝ) * (n : ℝ) ^ 4 ≤ γ * ((n ^ 4 : ℕ) : ℝ) / 2 := by
    rw [hT_cast]; nlinarith
  exact h2.trans h1

/-- Simultaneous intended-domain instantiation of large-scale transition-matrix consistency and
stationary-distribution consistency on the growing-dimension sparse nonstationary complete-graph
benchmark ($\Omega_\nu = \mathrm{Fin}(\nu + 3)$, $|\Omega_\nu| \to \infty$,
$\bar{\pi}_{\min,\nu} = 1 / (\nu + 3) \to 0$, $\eta_\nu = \log(\nu + 3) \to \infty$,
$\Delta_{1,\nu} / \bar{\pi}_{\min,\nu} = 2$, $\Delta_{\infty,\nu} = 2 / (\nu + 3) \to 0$, and
$T_\nu = (\nu + 3)^4$). -/
theorem completeGraph_joint_consistency :
    ∀ δ > 0,
      Filter.Tendsto (fun ν : ℕ ↦
        (ensemblePathLaw (completeGraphPointInit (ν + 3))
          (completeGraphEnsemble (ν + 3) 1) ((ν + 3) ^ 4)).real
          {e | δ ≤ ‖empiricalTransitionMatrix e - completeGraphLoopMatrix (ν + 3)‖})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun ν : ℕ ↦
        (ensemblePathLaw (completeGraphPointInit (ν + 3))
          (completeGraphEnsemble (ν + 3) 1) ((ν + 3) ^ 4)).real
          {e | δ ≤ ‖empiricalDist e - stationaryDist (completeGraphLoopMatrix (ν + 3))‖})
        Filter.atTop (nhds 0) := by
  let Ω_seq : ℕ → Type := fun ν ↦ Fin (ν + 3)
  let T_seq : ℕ → ℕ := fun ν ↦ (ν + 3) ^ 4
  let P_seq : ∀ ν, Matrix (Ω_seq ν) (Ω_seq ν) ℝ := fun ν ↦ completeGraphLoopMatrix (ν + 3)
  let μ_seq : ∀ ν, Fin 1 → Ω_seq ν → ℝ := fun ν ↦ completeGraphPointInit (ν + 3)
  let P_ens_seq : ∀ ν, Fin 1 → Matrix (Ω_seq ν) (Ω_seq ν) ℝ :=
    fun ν ↦ completeGraphEnsemble (ν + 3) 1
  let P₀_seq : ∀ ν, Measure (Fin 1 → Fin (T_seq ν + 1) → Ω_seq ν) :=
    fun ν ↦ ensemblePathLaw (μ_seq ν) (P_ens_seq ν) (T_seq ν)
  have hM : ∀ _ : ℕ, 0 < 1 := fun _ ↦ zero_lt_one
  have hT : ∀ ν : ℕ, 0 < T_seq ν := fun ν ↦ Nat.pow_pos (by omega)
  have hμ : ∀ ν m, IsProbDist (μ_seq ν m) := fun ν ↦
    isProbDist_completeGraphPointInit (by omega)
  have hP_target : ∀ ν, IsStochasticMatrix (P_seq ν) := fun ν ↦
    isStochasticMatrix_completeGraphLoopMatrix (by omega)
  have hP_ens : ∀ ν m, IsStochasticMatrix (P_ens_seq ν m) := fun ν _ ↦
    isStochasticMatrix_completeGraphNoLoopMatrix (by omega)
  have hIrr_ens : ∀ ν m, (P_ens_seq ν m).IsIrreducible := fun ν _ ↦
    isIrreducible_completeGraphNoLoopMatrix (by omega)
  have hAper_ens : ∀ ν m, (P_ens_seq ν m).IsAperiodic := fun ν _ ↦
    isAperiodic_completeGraphNoLoopMatrix (by omega)
  have hP₀_prob : ∀ ν, IsProbabilityMeasure (P₀_seq ν) := fun ν ↦
    isProbabilityMeasure_ensemblePathLaw (hμ ν) (hP_ens ν) (T_seq ν)
  have hIndep : ∀ ν, ProbabilityTheory.iIndepFun (fun m e ↦ e m) (P₀_seq ν) := fun ν ↦
    iIndepFun_ensemblePathLaw (hμ ν) (hP_ens ν) (T_seq ν)
  have hMC : ∀ ν m, IsMarkovChainRow (P₀_seq ν) (fun e ↦ e m) (μ_seq ν m) (P_ens_seq ν m) :=
    fun ν ↦ isMarkovChainRow_ensemblePathLaw (hμ ν) (hP_ens ν) (T_seq ν)
  have hmaj_tendsto : Filter.Tendsto
      (fun ν : ℕ ↦ (8 / 3 : ℝ) * (((ν + 3 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun ν : ℕ ↦ (((ν + 3 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))
    simpa using (tendsto_const_nhds (x := (8 / 3 : ℝ))).mul hinv
  have hMT₁ : Filter.Tendsto (fun ν : ℕ ↦
      (Fintype.card (Ω_seq ν) : ℝ) * Real.log (Fintype.card (Ω_seq ν)) /
        (avgMinStationaryDist (P_ens_seq ν) * (1 : ℕ) * effectiveTime (P_ens_seq ν) (T_seq ν)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun ν ↦ ?_) (fun ν ↦ ?_) hmaj_tendsto
    · have hn1 : (1 : ℝ) ≤ (Fintype.card (Ω_seq ν) : ℝ) := by
        simp only [Ω_seq, Fintype.card_fin]; exact_mod_cast (by omega : 1 ≤ ν + 3)
      have hlog_nn : 0 ≤ Real.log (Fintype.card (Ω_seq ν)) := Real.log_nonneg hn1
      have hπ_pos := avgMinStationaryDist_pos zero_lt_one (hP_ens ν) (hIrr_ens ν)
      have hT'_pos := effectiveTime_pos
        (minPseudoSpectralGap_pos zero_lt_one (hP_ens ν) (hIrr_ens ν) (hAper_ens ν)) (hT ν)
      positivity
    · set n : ℝ := ((ν + 3 : ℕ) : ℝ)
      have hn_ge3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 3 ≤ ν + 3)
      have hn_pos : 0 < n := by linarith
      have hcard_eq : (Fintype.card (Ω_seq ν) : ℝ) = n := by simp [Ω_seq, n]
      have hlog_le : n * Real.log n ≤ n * n :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hn_pos]) hn_pos.le
      have hπ_eq : avgMinStationaryDist (P_ens_seq ν) = 1 / n :=
        avgMinStationaryDist_completeGraphEnsemble (n := ν + 3) (M := 1) (by omega) zero_lt_one
      have hT'_ge : (3 / 8 : ℝ) * n ^ 4 ≤ effectiveTime (P_ens_seq ν) (T_seq ν) :=
        effectiveTime_completeGraphEnsemble_ge (n := ν + 3) (by omega)
      rw [hcard_eq, hπ_eq, Nat.cast_one]
      have hden_le : 1 / n * 1 * ((3 / 8 : ℝ) * n ^ 4) ≤
          1 / n * 1 * effectiveTime (P_ens_seq ν) (T_seq ν) :=
        mul_le_mul_of_nonneg_left hT'_ge (by positivity)
      have hrew : n * n / (1 / n * 1 * ((3 / 8 : ℝ) * n ^ 4)) = (8 / 3 : ℝ) * n⁻¹ := by
        field_simp [hn_pos.ne']
      exact (div_le_div₀ (by positivity) hlog_le (by positivity) hden_le).trans_eq hrew
  have hT_eta₁ : Filter.Tendsto (fun ν : ℕ ↦
      renyiNonstationarity (μ_seq ν) (P_ens_seq ν) /
        (avgMinStationaryDist (P_ens_seq ν) * effectiveTime (P_ens_seq ν) (T_seq ν)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun ν ↦ ?_) (fun ν ↦ ?_) hmaj_tendsto
    · have hη_nn := renyiNonstationarity_nonneg (μ_seq ν) (P_ens_seq ν)
      have hπ_pos := avgMinStationaryDist_pos zero_lt_one (hP_ens ν) (hIrr_ens ν)
      have hT'_pos := effectiveTime_pos
        (minPseudoSpectralGap_pos zero_lt_one (hP_ens ν) (hIrr_ens ν) (hAper_ens ν)) (hT ν)
      positivity
    · set n : ℝ := ((ν + 3 : ℕ) : ℝ)
      have hn_ge3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 3 ≤ ν + 3)
      have hn_pos : 0 < n := by linarith
      have hη_eq : renyiNonstationarity (μ_seq ν) (P_ens_seq ν) = Real.log n :=
        renyiNonstationarity_completeGraphPointInit (n := ν + 3) (by omega)
      have hlog_le : Real.log n ≤ n * n := by
        have h1 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        nlinarith
      have hπ_eq : avgMinStationaryDist (P_ens_seq ν) = 1 / n :=
        avgMinStationaryDist_completeGraphEnsemble (n := ν + 3) (M := 1) (by omega) zero_lt_one
      have hT'_ge : (3 / 8 : ℝ) * n ^ 4 ≤ effectiveTime (P_ens_seq ν) (T_seq ν) :=
        effectiveTime_completeGraphEnsemble_ge (n := ν + 3) (by omega)
      rw [hη_eq, hπ_eq]
      have hden_le : 1 / n * ((3 / 8 : ℝ) * n ^ 4) ≤
          1 / n * effectiveTime (P_ens_seq ν) (T_seq ν) :=
        mul_le_mul_of_nonneg_left hT'_ge (by positivity)
      have hrew : n * n / (1 / n * ((3 / 8 : ℝ) * n ^ 4)) = (8 / 3 : ℝ) * n⁻¹ := by
        field_simp [hn_pos.ne']
      exact (div_le_div₀ (by positivity) hlog_le (by positivity) hden_le).trans_eq hrew
  have hBias₁ : Filter.Tendsto (fun ν : ℕ ↦
      min (meanDeviation (P_ens_seq ν) (P_seq ν) / avgMinStationaryDist (P_ens_seq ν))
        (maxDeviation (P_ens_seq ν) (P_seq ν)))
      Filter.atTop (nhds 0) := completeGraph_asymptotic_separation.2.2
  have hMT₂ : Filter.Tendsto (fun ν : ℕ ↦
      Real.log (Fintype.card (Ω_seq ν)) / ((1 : ℕ) * effectiveTime (P_ens_seq ν) (T_seq ν)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun ν ↦ ?_) (fun ν ↦ ?_) hmaj_tendsto
    · have hn1 : (1 : ℝ) ≤ (Fintype.card (Ω_seq ν) : ℝ) := by
        simp only [Ω_seq, Fintype.card_fin]; exact_mod_cast (by omega : 1 ≤ ν + 3)
      have hlog_nn : 0 ≤ Real.log (Fintype.card (Ω_seq ν)) := Real.log_nonneg hn1
      have hT'_pos := effectiveTime_pos
        (minPseudoSpectralGap_pos zero_lt_one (hP_ens ν) (hIrr_ens ν) (hAper_ens ν)) (hT ν)
      positivity
    · set n : ℝ := ((ν + 3 : ℕ) : ℝ)
      have hn_ge3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 3 ≤ ν + 3)
      have hn_pos : 0 < n := by linarith
      have hcard_eq : (Fintype.card (Ω_seq ν) : ℝ) = n := by simp [Ω_seq, n]
      have hlog_le : Real.log n ≤ n ^ 3 := by
        have h1 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        nlinarith [sq_nonneg n]
      have hT'_ge : (3 / 8 : ℝ) * n ^ 4 ≤ effectiveTime (P_ens_seq ν) (T_seq ν) :=
        effectiveTime_completeGraphEnsemble_ge (n := ν + 3) (by omega)
      rw [hcard_eq, Nat.cast_one, one_mul]
      have hrew : n ^ 3 / ((3 / 8 : ℝ) * n ^ 4) = (8 / 3 : ℝ) * n⁻¹ := by
        field_simp [hn_pos.ne']
      exact (div_le_div₀ (by positivity) hlog_le (by positivity) hT'_ge).trans_eq hrew
  have hT_eta₂ : Filter.Tendsto (fun ν : ℕ ↦
      renyiNonstationarity (μ_seq ν) (P_ens_seq ν) / effectiveTime (P_ens_seq ν) (T_seq ν))
      Filter.atTop (nhds 0) := by
    have heq : (fun ν : ℕ ↦
        renyiNonstationarity (μ_seq ν) (P_ens_seq ν) / effectiveTime (P_ens_seq ν) (T_seq ν)) =
        fun ν : ℕ ↦ Real.log (Fintype.card (Ω_seq ν)) /
          ((1 : ℕ) * effectiveTime (P_ens_seq ν) (T_seq ν)) := by
      ext ν
      rw [renyiNonstationarity_completeGraphPointInit (n := ν + 3) (by omega), Nat.cast_one,
        one_mul]
      simp [Ω_seq]
    rw [heq]
    exact hMT₂
  have hBias₂ : Filter.Tendsto
      (fun ν : ℕ ↦ ‖avgStationaryDist (P_ens_seq ν) - stationaryDist (P_seq ν)‖)
      Filter.atTop (nhds 0) := by
    have hzero : (fun ν : ℕ ↦ ‖avgStationaryDist (P_ens_seq ν) - stationaryDist (P_seq ν)‖) =
        fun _ ↦ 0 := by
      ext ν
      rw [avgStationaryDist_completeGraphEnsemble (n := ν + 3) (M := 1) (by omega) zero_lt_one,
        stationaryDist_completeGraphLoopMatrix (n := ν + 3) (by omega), sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds
  intro δ hδ
  exact ⟨transition_matrix_consistency (P₀ := P₀_seq) (X := fun _ e ↦ e) hM hT hP_target hμ hP_ens
      hIrr_ens hAper_ens hIndep hMC hMT₁ hT_eta₁ hBias₁ δ hδ,
    stationary_distribution_consistency (P₀ := P₀_seq) (X := fun _ e ↦ e) hM hT P_seq hμ hP_ens
      hIrr_ens hAper_ens hIndep hMC hMT₂ hT_eta₂ hBias₂ δ hδ⟩

end JointNonVacuity

end Papers.arxiv_2506_20325
