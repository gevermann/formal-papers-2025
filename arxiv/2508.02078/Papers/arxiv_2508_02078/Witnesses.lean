module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, Fabian Michel, Markus
   Siegle, "The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains",
   arXiv:2508.02078 (v1), https://arxiv.org/abs/2508.02078v1 (DOI: 10.1007/978-3-032-23901-3_7).
   Original paper copyright (c) 2025 Patrick Sonnentag, Fabian Michel, Markus Siegle, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2508_02078.ArnoldiAggregation

/-!
# Concrete Benchmarks, Counterexamples, and Intended-Domain Witnesses (`arXiv:2508.02078v1`)

Concrete `Fin 3` and `Fin 2` Markov chain benchmarks, exact and inexact aggregations,
non-Markovian reduced-system witnesses, error-bound tightness and counterexample witnesses,
stopping-functional counterexamples, and a joint intended-domain witness for Sonnentag, Michel, and
Siegle, *The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
(`arXiv:2508.02078v1`), formalized under standard Lean axioms.
-/

public section
noncomputable section
open scoped BigOperators Matrix
open Topology ProbabilityTheory
namespace Papers.arxiv_2508_02078
/-! ### 1. Benchmark `Fin 3` Markov Chain and Exact/Inexact Aggregations -/
section BenchmarksFin3

/-- Benchmark primitive $3 \times 3$ Markov transition matrix. -/
@[expose] def benchmarkChainFin3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if (i : ℕ) = 0 then if (j : ℕ) = 0 then 0 else 1 / 2
  else if (j : ℕ) = 0 then 1 / 2 else 1 / 4
/-- Unfolding identity for `benchmarkChainFin3`. -/
theorem benchmarkChainFin3_def : benchmarkChainFin3 = Matrix.of fun (i j : Fin 3) ↦
  if (i : ℕ) = 0 then if (j : ℕ) = 0 then 0 else 1 / 2
  else if (j : ℕ) = 0 then 1 / 2 else 1 / 4 := rfl
@[simp, grind =] theorem benchmarkChainFin3_apply (i j : Fin 3) : benchmarkChainFin3 i j =
  if (i : ℕ) = 0 then if (j : ℕ) = 0 then 0 else 1 / 2
  else if (j : ℕ) = 0 then 1 / 2 else 1 / 4 := rfl
/-- Benchmark initial probability distribution $(1, 0, 0)^\top$ on `Fin 3`. -/
@[expose] def benchmarkInitDistFin3 : Fin 3 → ℝ := initCoordVec 3 1
/-- Unfolding identity for `benchmarkInitDistFin3`. -/
theorem benchmarkInitDistFin3_def : benchmarkInitDistFin3 = initCoordVec 3 1 := rfl
@[simp, grind =] theorem benchmarkInitDistFin3_apply (i : Fin 3) :
    benchmarkInitDistFin3 i = if (i : ℕ) = 0 then 1 else 0 := rfl
/-- `benchmarkChainFin3` is row-stochastic on `Fin 3`. -/
theorem benchmarkChainFin3_mem_rowStochastic : benchmarkChainFin3 ∈ Matrix.rowStochastic ℝ (Fin 3)
    :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    fun i ↦ by rw [Fin.sum_univ_three]; fin_cases i <;> norm_num⟩
/-- `benchmarkInitDistFin3` is a probability distribution on `Fin 3`. -/
theorem isProbWeight_benchmarkInitDistFin3 : IsProbWeight benchmarkInitDistFin3 :=
  (isProbWeight_iff _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.sum_univ_three]; norm_num⟩
/-- Exact $2$-state aggregation of `(benchmarkChainFin3, benchmarkInitDistFin3)` lumping $1, 2$. -/
@[expose] def benchmarkExactAggrFin3 : MarkovAggregation 3 2 where
  stepMatrix := Matrix.of fun i j ↦ if (i : ℕ) = 0 then if (j : ℕ) = 0 then 0 else 1 else 1 / 2
  disaggMatrix := Matrix.of fun i j ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0 else if (j : ℕ) = 0 then 0 else 1 / 2
  initVec := initCoordVec 2 1
/-- `benchmarkExactAggrFin3` is dynamic-exact for `benchmarkChainFin3`. -/
theorem isDynamicExact_benchmarkExactAggrFin3 :
    benchmarkExactAggrFin3.IsDynamicExact benchmarkChainFin3 := by
  rw [MarkovAggregation.isDynamicExact_iff]; ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [benchmarkExactAggrFin3]
/-- `benchmarkExactAggrFin3` is exact for `(benchmarkChainFin3, benchmarkInitDistFin3)`. -/
theorem isExact_benchmarkExactAggrFin3 :
    benchmarkExactAggrFin3.IsExact benchmarkChainFin3 benchmarkInitDistFin3 := by
  refine ⟨isDynamicExact_benchmarkExactAggrFin3, ?_⟩; ext j
  rw [MarkovAggregation.approxTransientDist_zero, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> norm_num [benchmarkExactAggrFin3]
/-- Non-dynamic-exact $2$-state aggregation with uniform step matrix $\Pi_{ij} = 1/2$. -/
@[expose] def benchmarkInexactAggrFin3 : MarkovAggregation 3 2 where
  stepMatrix := Matrix.of fun _ _ ↦ 1 / 2
  disaggMatrix := benchmarkExactAggrFin3.disaggMatrix
  initVec := initCoordVec 2 1
/-- `benchmarkInexactAggrFin3` is $0$-initially exact. -/
theorem isInitiallyExact_zero_benchmarkInexactAggrFin3 :
    benchmarkInexactAggrFin3.IsInitiallyExact benchmarkChainFin3 benchmarkInitDistFin3 0 := by
  rw [MarkovAggregation.isInitiallyExact_iff_forall_approxTransientDist_eq]
  intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; ext j
  rw [MarkovAggregation.approxTransientDist_zero, transientDist_zero, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]; fin_cases j <;> norm_num [benchmarkInexactAggrFin3, benchmarkExactAggrFin3]
/-- `benchmarkInexactAggrFin3` is not dynamic-exact for `benchmarkChainFin3`. -/
theorem not_isDynamicExact_benchmarkInexactAggrFin3 :
    ¬ benchmarkInexactAggrFin3.IsDynamicExact benchmarkChainFin3 := by
  rw [MarkovAggregation.isDynamicExact_iff]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] at h00
  norm_num [benchmarkInexactAggrFin3, benchmarkExactAggrFin3] at h00
/-- `benchmarkInexactAggrFin3` is not $1$-initially exact. -/
theorem not_isInitiallyExact_one_benchmarkInexactAggrFin3 :
    ¬ benchmarkInexactAggrFin3.IsInitiallyExact benchmarkChainFin3 benchmarkInitDistFin3 1 := by
  rw [MarkovAggregation.isInitiallyExact_iff_forall_approxTransientDist_eq]; intro h
  have h1 := congr_fun (h 1 le_rfl) 0
  rw [MarkovAggregation.approxTransientDist_def, MarkovAggregation.aggTransientVec_one,
    transientDist_one] at h1; simp_rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_three] at h1; norm_num [benchmarkInexactAggrFin3, benchmarkExactAggrFin3] at h1
end BenchmarksFin3
/-! ### 2. Arnoldi Krylov Subspace, Exactness, and Minimality on `benchmarkChainFin3` -/
section BenchmarkArnoldi
private abbrev P3 := benchmarkChainFin3
private abbrev p3 := benchmarkInitDistFin3
private abbrev aggr3 (j : ℕ) := arnoldiAggregation P3 p3 j
private lemma rowKrylovSubspace_one_lt_two {n : ℕ} {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h0 : v i ≠ 0) (h1 : (v ᵥ* M) i = 0) (h2 : (v ᵥ* M) j ≠ 0) :
    rowKrylovSubspace v M 1 < rowKrylovSubspace v M 2 := by
  refine lt_of_le_of_ne (rowKrylovSubspace_mono _ _ (by decide)) fun heq ↦ ?_
  have hmem : v ᵥ* M ∈ rowKrylovSubspace v M 1 := by
    rw [heq]; simpa using vecMul_pow_mem_rowKrylovSubspace v M (show 1 < 2 by decide)
  rw [rowKrylovSubspace_one, Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨c, hc⟩
  have hi := congr_fun hc i; have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul, h1] at hi hj
  rcases mul_eq_zero.mp hi with rfl | h0'
  · rw [zero_mul] at hj; exact h2 hj.symm
  · exact h0 h0'
private lemma rowKrylovSubspace_one_lt_two_benchmarkChainFin3 :
    rowKrylovSubspace p3 P3 1 < rowKrylovSubspace p3 P3 2 :=
  rowKrylovSubspace_one_lt_two (i := 0) (j := 1) (by norm_num)
    (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three])
/-- On `(benchmarkChainFin3, benchmarkInitDistFin3)`, $\dim_{\mathbb{R}} \mathcal{K}^2 = 2$. -/
theorem finrank_rowKrylovSubspace_two_benchmarkChainFin3 :
    Module.finrank ℝ (rowKrylovSubspace benchmarkInitDistFin3 benchmarkChainFin3 2) = 2 :=
  (finrank_rowKrylovSubspace_of_lt rowKrylovSubspace_one_lt_two_benchmarkChainFin3).2
/-- On `(benchmarkChainFin3, benchmarkInitDistFin3)`, $\mathcal{K}^2(p_0, P)$ is row-invariant. -/
theorem isRowInvariant_rowKrylovSubspace_two_benchmarkChainFin3 :
    IsRowInvariant benchmarkChainFin3
      (rowKrylovSubspace benchmarkInitDistFin3 benchmarkChainFin3 2) := by
  rw [isRowInvariant_rowKrylovSubspace_iff_succ_eq (by decide)]
  refine le_antisymm ?_ (rowKrylovSubspace_mono _ _ (by decide))
  rw [rowKrylovSubspace_def, Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
  rw [Set.mem_Iio] at hr; dsimp only; interval_cases r
  · exact vecMul_pow_mem_rowKrylovSubspace _ _ (by decide)
  · exact vecMul_pow_mem_rowKrylovSubspace _ _ (by decide)
  · have hlin : p3 ᵥ* (P3 ^ 2) =
        (1 / 2 : ℝ) • (p3 ᵥ* (P3 ^ 0)) + (1 / 2 : ℝ) • (p3 ᵥ* (P3 ^ 1)) := by
      rw [sq, pow_zero, pow_one, ← Matrix.vecMul_vecMul]; ext idx
      fin_cases idx <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    rw [hlin]; exact add_mem (Submodule.smul_mem _ _ (vecMul_pow_mem_rowKrylovSubspace _ _
      (by decide))) (Submodule.smul_mem _ _ (vecMul_pow_mem_rowKrylovSubspace _ _ (by decide)))
/-- The size-$2$ Arnoldi aggregation of `(benchmarkChainFin3, benchmarkInitDistFin3)` is exact. -/
theorem isExact_arnoldiAggregation_benchmarkChainFin3 :
    (arnoldiAggregation benchmarkChainFin3 benchmarkInitDistFin3 2).IsExact
      benchmarkChainFin3 benchmarkInitDistFin3 :=
  isExact_arnoldiAggregation_of_isRowInvariant (by decide)
    isRowInvariant_rowKrylovSubspace_two_benchmarkChainFin3
/-- Dimension $2$ is the least size admitting an exact or $1$-initially exact aggregation. -/
theorem isLeast_exact_benchmarkChainFin3 :
    IsLeast {m : ℕ | ∃ aggr : MarkovAggregation 3 m,
      aggr.IsExact benchmarkChainFin3 benchmarkInitDistFin3} 2 ∧
    IsLeast {m : ℕ | ∃ aggr : MarkovAggregation 3 m,
      aggr.IsInitiallyExact benchmarkChainFin3 benchmarkInitDistFin3 1} 2 :=
  ⟨isLeast_exact_arnoldiAggregation (by decide) finrank_rowKrylovSubspace_two_benchmarkChainFin3
      isRowInvariant_rowKrylovSubspace_two_benchmarkChainFin3,
    isLeast_initiallyExact_arnoldiAggregation (by decide)
      finrank_rowKrylovSubspace_two_benchmarkChainFin3⟩
/-! ### 3. Non-Markovian Reduced System, Error-Bound Tightness, and Counterexamples -/
private lemma l2Norm_benchmarkInitDistFin3 : ‖WithLp.toLp 2 p3‖ = 1 := by
  rw [norm_toLp_two_eq_sqrt_dotProduct, show p3 ⬝ᵥ p3 = 1 by simp [dotProduct], Real.sqrt_one]
private lemma rowArnoldiVec_zero_benchmarkChainFin3 : rowArnoldiVec p3 P3 0 = p3 := by
  rw [rowArnoldiVec_zero, l2Norm_benchmarkInitDistFin3, inv_one, one_smul]
private lemma rowArnoldiH_one_benchmarkChainFin3 : rowArnoldiH p3 P3 1 = 0 := by
  ext r c; obtain rfl : r = 0 := Subsingleton.elim r 0; obtain rfl : c = 0 := Subsingleton.elim c 0
  rw [Matrix.zero_apply, rowArnoldiH_one_zero_zero, rowArnoldiCoeff_eq_dotProduct,
    Fin.castSucc_zero, Fin.val_zero, rowArnoldiInnerRes_zero, rowArnoldiVec_zero_benchmarkChainFin3]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
private lemma aggTransientVec_one_succ_benchmarkChainFin3 (m : ℕ) :
    (aggr3 1).aggTransientVec (m + 1) = 0 := by
  rw [MarkovAggregation.aggTransientVec_succ, arnoldiAggregation_stepMatrix,
    rowArnoldiH_one_benchmarkChainFin3, Matrix.vecMul_zero]
private lemma transientError_one_eq_one_benchmarkChainFin3 {k : ℕ} (hk : 1 ≤ k) :
    (aggr3 1).transientError P3 p3 k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [MarkovAggregation.transientError_def, MarkovAggregation.transientErrorVec_def,
    MarkovAggregation.approxTransientDist_def, aggTransientVec_one_succ_benchmarkChainFin3 m,
    Matrix.zero_vecMul, zero_sub, show WithLp.toLp 1 (-transientDist P3 p3 (m + 1)) =
      -WithLp.toLp 1 (transientDist P3 p3 (m + 1)) from rfl, norm_neg]
  exact l1Norm_eq_one_of_isProbWeight (isProbWeight_transientDist
    benchmarkChainFin3_mem_rowStochastic isProbWeight_benchmarkInitDistFin3 (m + 1))
/-- Every entry of `benchmarkChainFin3 ^ 2` is strictly positive (primitivity). -/
theorem benchmarkChainFin3_pow_two_pos : ∀ i j : Fin 3, 0 < (benchmarkChainFin3 ^ 2) i j := by
  intro i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> norm_num
/-- Although size-$2$ Arnoldi aggregation is exact, its step matrix `H_2` is not row-stochastic. -/
theorem arnoldiStepMatrix_two_not_rowStochastic_benchmarkChainFin3 :
    (arnoldiAggregation benchmarkChainFin3 benchmarkInitDistFin3 2).stepMatrix ∉
      Matrix.rowStochastic ℝ (Fin 2) := by
  rw [arnoldiAggregation_stepMatrix]; intro hmem
  have hdyn : rowArnoldiH p3 P3 2 * rowArnoldiQ p3 P3 2 = rowArnoldiQ p3 P3 2 * P3 := by
    have hd := isExact_arnoldiAggregation_benchmarkChainFin3.isDynamicExact
    rwa [MarkovAggregation.isDynamicExact_iff, arnoldiAggregation_stepMatrix,
      arnoldiAggregation_disaggMatrix] at hd
  have hQQ := rowArnoldiQ_mul_transpose_self finrank_rowKrylovSubspace_two_benchmarkChainFin3
  have hQ0 : rowArnoldiQ p3 P3 2 0 = p3 := by
    rw [rowArnoldiQ_row, Fin.val_zero, rowArnoldiVec_zero_benchmarkChainFin3]
  have hQ01 : rowArnoldiQ p3 P3 2 0 ⬝ᵥ rowArnoldiQ p3 P3 2 1 = 0 := by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congr_fun (congr_fun hQQ 0) 1
  have hH00 : rowArnoldiH p3 P3 2 0 0 = 0 := by
    have h00 := congr_fun (congr_fun hdyn 0) 0
    have hQ10 : rowArnoldiQ p3 P3 2 1 0 = 0 := by
      rw [hQ0, dotProduct, Fin.sum_univ_three] at hQ01; simpa using hQ01
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hQ0, hQ10,
      mul_zero, add_zero] at h00; norm_num at h00; exact h00
  have hH01 : rowArnoldiH p3 P3 2 0 1 = 1 := by
    have hsum := Matrix.sum_row_of_mem_rowStochastic hmem 0
    rw [Fin.sum_univ_two, hH00, zero_add] at hsum; exact hsum
  have hQ1_eq : rowArnoldiQ p3 P3 2 1 = p3 ᵥ* P3 := by
    ext j; have h0j := congr_fun (congr_fun hdyn 0) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH01, zero_mul, one_mul, zero_add] at h0j
    rw [h0j, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [congr_fun hQ0 i]
  have hnorm1 : rowArnoldiQ p3 P3 2 1 ⬝ᵥ rowArnoldiQ p3 P3 2 1 = 1 := by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congr_fun (congr_fun hQQ 1) 1
  rw [hQ1_eq, dotProduct, Fin.sum_univ_three] at hnorm1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hnorm1; norm_num at hnorm1
/-- The step-$1$ approximated distribution at $j = 1$ is not a probability distribution. -/
theorem not_isProbWeight_approxTransientDist_one_benchmarkChainFin3 :
    ¬ IsProbWeight
      ((arnoldiAggregation benchmarkChainFin3 benchmarkInitDistFin3 1).approxTransientDist 1) := by
  have happ : (aggr3 1).approxTransientDist 1 = 0 := by
    rw [MarkovAggregation.approxTransientDist_def, aggTransientVec_one_succ_benchmarkChainFin3 0,
      Matrix.zero_vecMul]
  rw [happ]; exact fun h ↦ ne_zero_of_isProbWeight h rfl
/-- Counterexample on `(benchmarkChainFin3, benchmarkInitDistFin3)` at $j = 1$: the literal
printed formula with $\pi_k$ in the summand gives RHS $0$ while $\|\mathrm{err}_k\|_1 = 1$ for
all $k \ge 1$. -/
theorem not_literal_arnoldi_bound_benchmarkChainFin3 :
    let P := benchmarkChainFin3; let p₀ := benchmarkInitDistFin3
    P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ (∀ s t : Fin 3, 0 < (P ^ 2) s t) ∧
    IsProbWeight p₀ ∧ Module.finrank ℝ (rowKrylovSubspace p₀ P 1) = 1 ∧
    rowKrylovSubspace p₀ P 1 < rowKrylovSubspace p₀ P 2 ∧
    ∀ k : ℕ, 1 ≤ k →
      (arnoldiAggregation P p₀ 1).transientError P p₀ k = 1 ∧
      (∑ _ ∈ Finset.range k, (|(arnoldiAggregation P p₀ 1).aggTransientVec k| ⬝ᵥ
        ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
          rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) = 0 ∧
      ¬ ((arnoldiAggregation P p₀ 1).transientError P p₀ k ≤
        ∑ _ ∈ Finset.range k, (|(arnoldiAggregation P p₀ 1).aggTransientVec k| ⬝ᵥ
          ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
            rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) := by
  intro P p₀; refine ⟨benchmarkChainFin3_mem_rowStochastic, benchmarkChainFin3_pow_two_pos,
    isProbWeight_benchmarkInitDistFin3,
    finrank_rowKrylovSubspace_one_of_isProbWeight isProbWeight_benchmarkInitDistFin3 P,
    rowKrylovSubspace_one_lt_two_benchmarkChainFin3, fun k hk ↦ ?_⟩
  have herr := transientError_one_eq_one_benchmarkChainFin3 hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hrhs : (∑ _ ∈ Finset.range (m + 1), (|(aggr3 1).aggTransientVec (m + 1)| ⬝ᵥ
      ((rowArnoldiH p3 P3 1 * rowArnoldiQ p3 P3 1 - rowArnoldiQ p3 P3 1 * P3).map abs *ᵥ 1))) = 0 :=
    by have hzero := aggTransientVec_one_succ_benchmarkChainFin3 m; simp [hzero]
  refine ⟨herr, hrhs, ?_⟩; rw [herr, hrhs]; norm_num
/-- Sharpness witness on `(benchmarkChainFin3, benchmarkInitDistFin3)` at $j = 1$: equality holds
for all $k \in \mathbb{N}$ and both sides equal $1$ for all $k \ge 1$. -/
theorem arnoldiAggregation_transientError_eq_sum_benchmarkChainFin3 :
    let P := benchmarkChainFin3; let p₀ := benchmarkInitDistFin3
    (∀ k : ℕ, (arnoldiAggregation P p₀ 1).transientError P p₀ k =
      ∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ 1).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
          rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) ∧
    (∀ k : ℕ, 1 ≤ k →
      (arnoldiAggregation P p₀ 1).transientError P p₀ k = 1 ∧
      (∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ 1).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
          rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) = 1) := by
  intro P p₀
  have hterm0 : arnoldiStopFunctional P3 p3 1 ((aggr3 1).aggTransientVec 0) = 1 := by
    rw [arnoldiStopFunctional_def, dotProduct_map_abs_arnoldiResidual_eq P3 p3 le_rfl, mul_assoc,
      rowArnoldiSubdiag_mul_l1Norm_vec_eq_l1Norm_res P3 p3 le_rfl]
    have hres0 : rowArnoldiRes p3 P3 0 = p3 ᵥ* P3 := by
      rw [rowArnoldiRes_eq_innerRes_last, show Fin.last 1 = (0 : Fin 1).succ from rfl,
        rowArnoldiInnerRes_succ_eq_sub, Fin.castSucc_zero, Fin.val_zero, rowArnoldiInnerRes_zero,
        rowArnoldiVec_zero_benchmarkChainFin3, show rowArnoldiCoeff p3 P3 0 0 = 0 by
          rw [← rowArnoldiH_one_zero_zero p3 P3, rowArnoldiH_one_benchmarkChainFin3,
            Matrix.zero_apply], zero_smul, sub_zero]
    have hres_norm : ‖WithLp.toLp 1 (rowArnoldiRes p3 P3 (1 - 1))‖ = 1 := by
      change ‖WithLp.toLp 1 (rowArnoldiRes p3 P3 0)‖ = 1; rw [hres0]
      exact l1Norm_eq_one_of_isProbWeight (isProbWeight_vecMul_of_mem_rowStochastic
        benchmarkChainFin3_mem_rowStochastic isProbWeight_benchmarkInitDistFin3)
    rw [show |(aggr3 1).aggTransientVec 0 ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩| = 1 by
      simp [l2Norm_benchmarkInitDistFin3], hres_norm, mul_one]
  have hsum_succ (m : ℕ) :
      ∑ i ∈ Finset.range (m + 1), arnoldiStopFunctional P3 p3 1 ((aggr3 1).aggTransientVec i) =
        1 := by
    rw [Finset.sum_range_succ', hterm0, Finset.sum_eq_zero fun i _ ↦ by
      simp [arnoldiStopFunctional_def, aggTransientVec_one_succ_benchmarkChainFin3 i], zero_add]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · cases k with
    | zero => rw [Finset.range_zero, Finset.sum_empty, MarkovAggregation.transientError_eq_zero_iff,
        transientDist_zero]; exact arnoldiAggregation_approxTransientDist_zero P p₀ le_rfl
    | succ m =>
      rw [transientError_one_eq_one_benchmarkChainFin3 (Nat.succ_pos m)]
      exact (hsum_succ m).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    exact ⟨transientError_one_eq_one_benchmarkChainFin3 hk, hsum_succ m⟩
/-- Exactness without convergence of $(\pi_k)$: the $2$-state periodic flip chain on `Fin 2`. -/
theorem exists_isExact_arnoldiAggregation_not_tendsto :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (p₀ : Fin 2 → ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ IsProbWeight p₀ ∧
      Module.finrank ℝ (rowKrylovSubspace p₀ P 2) = 2 ∧
      (arnoldiAggregation P p₀ 2).IsExact P p₀ ∧
      ¬ ∃ π : Fin 2 → ℝ,
        Filter.Tendsto (arnoldiAggregation P p₀ 2).aggTransientVec Filter.atTop (nhds π) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let p₀ : Fin 2 → ℝ := initCoordVec 2 1
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
     fun i ↦ by rw [Fin.sum_univ_two]; fin_cases i <;> norm_num [P]⟩
  have hp₀ : IsProbWeight p₀ := (isProbWeight_iff _).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by rw [Fin.sum_univ_two]; norm_num [p₀]⟩
  have hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P 2) = 2 :=
    (finrank_rowKrylovSubspace_of_lt (rowKrylovSubspace_one_lt_two (i := 0) (j := 1)
      (by norm_num [p₀]) (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, p₀])
      (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, p₀]))).2
  have htop : rowKrylovSubspace p₀ P 2 = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hdim)
  have hex : (arnoldiAggregation P p₀ 2).IsExact P p₀ :=
    isExact_arnoldiAggregation_of_isRowInvariant (by decide) fun _ _ ↦ by rw [htop]; trivial
  have hP2 : P ^ 2 = 1 := by
    ext i j; rw [sq, Matrix.mul_apply,
      Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num [P]
  refine ⟨P, p₀, hP, hp₀, hdim, hex, ?_⟩; rintro ⟨π, hπ⟩
  let eval0 : (Fin 2 → ℝ) → ℝ := fun u ↦ (u ᵥ* (arnoldiAggregation P p₀ 2).disaggMatrix) 0
  have hcont : Continuous eval0 := by simp_rw [eval0, Matrix.vecMul, dotProduct]; fun_prop
  have heval : Filter.Tendsto (fun k ↦ (arnoldiAggregation P p₀ 2).approxTransientDist k 0)
      Filter.atTop (nhds (eval0 π)) := hcont.continuousAt.tendsto.comp hπ
  have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h2m1 : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have heven : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds (eval0 π)) := by
    refine (heval.comp h2m).congr fun m ↦ ?_; dsimp [Function.comp]
    rw [hex.approxTransientDist_eq_transientDist (2 * m), transientDist_def, pow_mul, hP2,
      one_pow, Matrix.vecMul_one]; simp [p₀]
  have hodd : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds (eval0 π)) := by
    refine (heval.comp h2m1).congr fun m ↦ ?_; dsimp [Function.comp]
    rw [hex.approxTransientDist_eq_transientDist (2 * m + 1), transientDist_def, pow_succ,
      pow_mul, hP2, one_pow, one_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; simp [P, p₀]
  exact absurd ((tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hodd tendsto_const_nhds)) one_ne_zero
/-- Non-exactness despite $\pi_k \to 0$ and vanishing stopping functional at $0$. -/
theorem not_isExact_of_tendsto_zero_benchmarkChainFin3 :
    Filter.Tendsto (arnoldiAggregation benchmarkChainFin3 benchmarkInitDistFin3 1).aggTransientVec
      Filter.atTop (nhds 0) ∧
    arnoldiStopFunctional benchmarkChainFin3 benchmarkInitDistFin3 1 0 = 0 ∧
    ¬ (arnoldiAggregation benchmarkChainFin3 benchmarkInitDistFin3 1).IsExact
      benchmarkChainFin3 benchmarkInitDistFin3 := by
  refine ⟨tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_,
    by simp [arnoldiStopFunctional_def], fun hex ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    exact aggTransientVec_one_succ_benchmarkChainFin3 m
  · apply not_isProbWeight_approxTransientDist_one_benchmarkChainFin3
    rw [hex.approxTransientDist_eq_transientDist 1]
    exact isProbWeight_transientDist benchmarkChainFin3_mem_rowStochastic
      isProbWeight_benchmarkInitDistFin3 1
/-- Non-exactness despite vanishing of `arnoldiStopFunctional` at a nonzero vector $\pi \ne 0$. -/
theorem exists_nonzero_arnoldiStopFunctional_eq_zero_not_isExact :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (p₀ : Fin 3 → ℝ) (π : Fin 2 → ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ (∀ s t : Fin 3, 0 < (P ^ 5) s t) ∧
      IsProbWeight p₀ ∧ Module.finrank ℝ (rowKrylovSubspace p₀ P 2) = 2 ∧
      π ≠ 0 ∧ arnoldiStopFunctional P p₀ 2 π = 0 ∧
      ¬ (arnoldiAggregation P p₀ 2).IsExact P p₀ := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 1 then 1 else 0
    else if (i : ℕ) = 1 then if (j : ℕ) = 2 then 1 else 0
    else if (j : ℕ) = 2 then 0 else 1 / 2
  let p₀ : Fin 3 → ℝ := p3; let π : Fin 2 → ℝ := initCoordVec 2 1
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
     fun i ↦ by rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [P]⟩
  have hP5 : ∀ s t : Fin 3, 0 < (P ^ 5) s t := by
    intro s t; rw [show P ^ 5 = ((P ^ 2) * (P ^ 2)) * P by rw [← pow_add, ← pow_succ],
      Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_apply, sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases s <;> fin_cases t <;> norm_num [P]
  have hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P 2) = 2 :=
    (finrank_rowKrylovSubspace_of_lt (rowKrylovSubspace_one_lt_two (i := 0) (j := 1)
      (by norm_num [p₀]) (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, p₀])
      (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, p₀]))).2
  have hstop : arnoldiStopFunctional P p₀ 2 π = 0 := by
    rw [arnoldiStopFunctional_def, dotProduct_map_abs_arnoldiResidual_eq P p₀ (by decide) π,
      show π ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩ = 0 by norm_num [π], abs_zero, zero_mul,
      zero_mul]
  have hnot_ex : ¬ (arnoldiAggregation P p₀ 2).IsExact P p₀ := by
    intro hex
    have hmem : transientDist P p₀ 2 ∈ rowKrylovSubspace p₀ P 2 :=
      (arnoldiAggregation_disaggRowSpan_eq_rowKrylovSubspace hdim) ▸
        hex.transientDist_mem_disaggRowSpan 2
    have hsub : rowKrylovSubspace p₀ P 2 ≤ LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by
      rw [rowKrylovSubspace_def, Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
      rw [Set.mem_Iio] at hr; rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
      interval_cases r
      · norm_num [p₀]
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, p₀]
    have h20 : transientDist P p₀ 2 2 = 0 := hsub hmem
    rw [transientDist_def, sq, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three] at h20
    simp_rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h20; norm_num [P, p₀] at h20
  exact ⟨P, p₀, π, hP, hP5, isProbWeight_benchmarkInitDistFin3, hdim,
    fun h0 ↦ by have h := congr_fun h0 0; norm_num [π] at h, hstop, hnot_ex⟩
/-- Joint intended-domain witness on `(benchmarkChainFin3, benchmarkInitDistFin3)`. -/
theorem benchmarkChainFin3_joint_intended_domain_witness :
    let P := benchmarkChainFin3; let p₀ := benchmarkInitDistFin3
    P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ (∀ i j : Fin 3, 0 < (P ^ 2) i j) ∧
    IsProbWeight p₀ ∧ Module.finrank ℝ (rowKrylovSubspace p₀ P 1) = 1 ∧
    rowKrylovSubspace p₀ P 1 < rowKrylovSubspace p₀ P 2 ∧
    (arnoldiAggregation P p₀ 1).IsInitiallyExact P p₀ 0 ∧
    0 < (arnoldiAggregation P p₀ 1).transientError P p₀ 1 ∧
    (∀ k : ℕ, (arnoldiAggregation P p₀ 1).transientError P p₀ k =
      ∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ 1).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
          rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) ∧
    ¬ ((arnoldiAggregation P p₀ 1).transientError P p₀ 1 ≤
        ∑ _ ∈ Finset.range 1, (|(arnoldiAggregation P p₀ 1).aggTransientVec 1| ⬝ᵥ
          ((rowArnoldiH p₀ P 1 * rowArnoldiQ p₀ P 1 -
            rowArnoldiQ p₀ P 1 * P).map abs *ᵥ 1))) ∧
    ¬ (arnoldiAggregation P p₀ 1).IsExact P p₀ ∧
    ¬ IsProbWeight ((arnoldiAggregation P p₀ 1).approxTransientDist 1) ∧
    (1 < 2 ∧ 2 < 3) ∧ Module.finrank ℝ (rowKrylovSubspace p₀ P 2) = 2 ∧
    IsRowInvariant P (rowKrylovSubspace p₀ P 2) ∧
    (arnoldiAggregation P p₀ 2).IsExact P p₀ ∧
    IsLeast {m : ℕ | ∃ aggr : MarkovAggregation 3 m, aggr.IsExact P p₀} 2 ∧
    (arnoldiAggregation P p₀ 2).stepMatrix ∉ Matrix.rowStochastic ℝ (Fin 2) := by
  intro P p₀; have hnot := not_literal_arnoldi_bound_benchmarkChainFin3
  have heq := arnoldiAggregation_transientError_eq_sum_benchmarkChainFin3
  exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
    isInitiallyExact_arnoldiAggregation P p₀ le_rfl, by rw [(heq.2 1 le_rfl).1]; norm_num,
    heq.1, (hnot.2.2.2.2.2 1 le_rfl).2.2, not_isExact_of_tendsto_zero_benchmarkChainFin3.2.2,
    not_isProbWeight_approxTransientDist_one_benchmarkChainFin3, ⟨by decide, by decide⟩,
    finrank_rowKrylovSubspace_two_benchmarkChainFin3,
    isRowInvariant_rowKrylovSubspace_two_benchmarkChainFin3,
    isExact_arnoldiAggregation_benchmarkChainFin3, isLeast_exact_benchmarkChainFin3.1,
    arnoldiStepMatrix_two_not_rowStochastic_benchmarkChainFin3⟩

end BenchmarkArnoldi

attribute [nolint defsWithUnderscore]
  benchmarkChainFin3 benchmarkInitDistFin3 benchmarkExactAggrFin3 benchmarkInexactAggrFin3

end Papers.arxiv_2508_02078
end
end
