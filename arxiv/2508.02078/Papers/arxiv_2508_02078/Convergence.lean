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
# Convergence Criteria, Error Bounds, and Stopping Functional for Arnoldi Aggregations

Exact-arithmetic equivalences of naive exactness criteria, the repaired transient error bound and
horizon-$j$ tightness identity, properties and left-eigenvector characterization of the stopping
functional, and asymptotic operation-count bounds for Sonnentag, Michel, and Siegle, *The Arnoldi
Aggregation for Approximate Transient Distributions of Markov Chains* (`arXiv:2508.02078v1`),
formalized under standard Lean axioms in `namespace Papers.arxiv_2508_02078` (Section 3.2,
`03-build-aggregations.tex`, lines 88–244).

## Erratum note

Equation (3) (`03-build-aggregations.tex:135`) prints
$\sum_{j=0}^{k-1} \langle |\pi_k|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle$, reusing $j$ as
the summation index and evaluating $\pi$ at $k$ rather than $i$.
`arnoldiAggregation_transientError_le_sum`, `arnoldiAggregation_transientError_le_sum_Ico`, and
`arnoldiAggregation_transientError_eq_sum_of_le` formalize the step-indexed bound ($0 \le i < k$,
equivalently $j - 1 \le i < k$) and prove equality for every horizon $k \le j$.
-/

public section
noncomputable section
open scoped BigOperators Matrix
open Topology ProbabilityTheory

namespace Papers.arxiv_2508_02078

/-! ### 1. Exact-Arithmetic Equivalence of Naive Exactness Criteria -/

section ExactnessCriteria

open scoped Matrix.Norms.Operator

private lemma rowKrylovSubspace_succ_eq_self_iff {n j : ℕ} {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    rowKrylovSubspace v M (j + 1) = rowKrylovSubspace v M j ↔
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) (j + 1) =
        Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congr_arg
      (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap) h
    rwa [map_toLp_rowKrylovSubspace, map_toLp_rowKrylovSubspace] at hm
  · have hm := congr_arg (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap) h
    rwa [map_ofLp_krylovSubspace_transpose, map_ofLp_krylovSubspace_transpose] at hm

private lemma isRowInvariant_rowKrylovSubspace_of_finrank_ne {n j : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) ≠ j) :
    IsRowInvariant P (rowKrylovSubspace p₀ P j) := by
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · rw [rowKrylovSubspace_zero_left]
    intro w hw; simp only [Submodule.mem_bot] at hw; subst hw; simp
  · have hlt_dim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) < j :=
      lt_of_le_of_ne (finrank_rowKrylovSubspace_le p₀ P j) hdim
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r < j ∧
        rowKrylovSubspace p₀ P r = rowKrylovSubspace p₀ P (r + 1) := by
      by_contra hnot; push Not at hnot
      have hge : ∀ r : ℕ, r ≤ j → r ≤ Module.finrank ℝ (rowKrylovSubspace p₀ P r) := fun r ↦ by
        induction r with
        | zero => intro _; exact Nat.zero_le _
        | succ r ih =>
          intro hrj; rcases eq_or_ne r 0 with rfl | hr0
          · simp [finrank_rowKrylovSubspace_one_of_ne_zero hp₀ P]
          · have hlt_r : rowKrylovSubspace p₀ P r < rowKrylovSubspace p₀ P (r + 1) :=
              lt_of_le_of_ne (rowKrylovSubspace_mono p₀ P (Nat.le_succ r))
                (hnot r (Nat.pos_of_ne_zero hr0) (by omega))
            exact Nat.succ_le_of_lt
              ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt_r))
      exact Nat.not_le.mpr hlt_dim (hge j le_rfl)
    rcases hex with ⟨r, hr1, hrj, heq⟩
    have hinv_r : IsRowInvariant P (rowKrylovSubspace p₀ P r) :=
      (isRowInvariant_rowKrylovSubspace_iff_succ_eq hr1).mpr heq.symm
    have hcollapse : ∀ m : ℕ, r ≤ m → rowKrylovSubspace p₀ P m = rowKrylovSubspace p₀ P r := by
      intro m hm; refine le_antisymm ?_ (rowKrylovSubspace_mono p₀ P hm)
      rw [rowKrylovSubspace_def, Submodule.span_le]
      rintro _ ⟨s, -, rfl⟩; exact hinv_r.vecMul_pow_mem_rowKrylovSubspace hr1 s
    refine (isRowInvariant_rowKrylovSubspace_iff_succ_eq hj).mpr ?_
    rw [hcollapse (j + 1) (by omega), hcollapse j (by omega)]

/-- For any $1 \le j$, exactness, dynamic-exactness, $\|H_j Q_j - Q_j P\|_\infty = 0$,
$|h_{j, j+1}| = 0$, $\|r_{j+1}\|_1 = 0$, and row-invariance of $\mathcal{K}^j(p_0, P)$ under $P$
are all equivalent. -/
theorem arnoldi_exactness_criteria_tfae {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hj : 1 ≤ j) :
    List.TFAE
      [(arnoldiAggregation P p₀ j).IsExact P p₀,
       (arnoldiAggregation P p₀ j).IsDynamicExact P,
       ‖rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P‖ = 0,
       |rowArnoldiSubdiag p₀ P (j - 1)| = 0,
       ‖WithLp.toLp 1 (rowArnoldiRes p₀ P (j - 1))‖ = 0,
       IsRowInvariant P (rowKrylovSubspace p₀ P j)] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h.isDynamicExact,
    fun h ↦ ⟨h, (arnoldiAggregation_approxTransientDist_zero P p₀ hj).symm⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [MarkovAggregation.isDynamicExact_iff, arnoldiAggregation_stepMatrix,
      arnoldiAggregation_disaggMatrix, ← sub_eq_zero, ← norm_eq_zero]
  tfae_have 4 ↔ 5 := by
    rw [abs_eq_zero, rowArnoldiSubdiag_eq_zero_iff, ← WithLp.toLp_eq_zero (p := 1), norm_eq_zero]
  tfae_have 6 → 4 := fun hinv ↦ by
    rw [abs_eq_zero]; exact (reduced_rowArnoldi_relation_of_isRowInvariant hj hinv).1
  tfae_have 4 → 2 := fun hsub ↦ by
    rw [abs_eq_zero] at hsub
    have hrel := rowArnoldiH_mul_rowArnoldiQ_add_eq p₀ P j
    rw [hsub, zero_smul, add_zero] at hrel
    rwa [MarkovAggregation.isDynamicExact_iff, arnoldiAggregation_stepMatrix,
      arnoldiAggregation_disaggMatrix]
  tfae_have 2 → 6 := fun hdyn ↦ by
    by_cases hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j
    · have hdim' :
          Module.finrank ℝ (Module.End.krylovSubspace Pᵀ.toEuclideanLin (WithLp.toLp 2 p₀) j) =
            j := by rwa [← finrank_rowKrylovSubspace_eq]
      rw [MarkovAggregation.isDynamicExact_iff, arnoldiAggregation_stepMatrix,
        arnoldiAggregation_disaggMatrix] at hdyn
      have hsub : Matrix.arnoldiSubdiag Pᵀ (WithLp.toLp 2 p₀) (j - 1) = 0 := by
        refine (Matrix.arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq hj hdim').mpr ?_
        have ht := congr_arg Matrix.transpose hdyn
        rwa [Matrix.transpose_mul, Matrix.transpose_mul, rowArnoldiQ_def, rowArnoldiH_def,
          Matrix.transpose_transpose, Matrix.transpose_transpose, eq_comm] at ht
      rw [isRowInvariant_rowKrylovSubspace_iff_succ_eq hj, rowKrylovSubspace_succ_eq_self_iff]
      exact (Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero hj hdim').mpr hsub
    · exact isRowInvariant_rowKrylovSubspace_of_finrank_ne P p₀ hj hdim
  tfae_finish

/-- For $1 \le j$, `IsExact` holds iff $\|H_j Q_j - Q_j P\|_\infty = 0$. -/
theorem isExact_arnoldiAggregation_iff_linfty_opNorm_eq_zero {n j : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ ↔
      ‖rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P‖ = 0 :=
  (arnoldi_exactness_criteria_tfae hj).out 1 3

/-- For $1 \le j$, `IsExact` holds iff $|h_{j, j+1}| = 0$. -/
theorem isExact_arnoldiAggregation_iff_abs_subdiag_eq_zero {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ ↔ |rowArnoldiSubdiag p₀ P (j - 1)| = 0 :=
  (arnoldi_exactness_criteria_tfae hj).out 1 4

/-- For $1 \le j$, `IsExact` holds iff $\|r_{j+1}\|_1 = 0$. -/
theorem isExact_arnoldiAggregation_iff_l1Norm_res_eq_zero {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ ↔ ‖WithLp.toLp 1 (rowArnoldiRes p₀ P (j - 1))‖ = 0 :=
  (arnoldi_exactness_criteria_tfae hj).out 1 5

/-- For $1 \le j$, `IsExact` holds iff $\mathcal{K}^j(p_0, P)$ is row-invariant under $P$. -/
theorem isExact_arnoldiAggregation_iff_isRowInvariant {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ ↔ IsRowInvariant P (rowKrylovSubspace p₀ P j) :=
  (arnoldi_exactness_criteria_tfae hj).out 1 6

end ExactnessCriteria

/-! ### 2. Repaired Transient Error Bound & Horizon-$j$ Tightness -/

section TransientErrorBound

/-- Repaired transient error bound for a row-stochastic chain $P$ and any Arnoldi aggregation of
size $j \ge 1$: $\|\mathrm{err}_k\|_1 \le \sum_{i=0}^{k-1} \langle |\pi_i|,
|H_j Q_j - Q_j P|\mathbf{1}_n \rangle$. -/
theorem arnoldiAggregation_transientError_le_sum {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (k : ℕ) :
    (arnoldiAggregation P p₀ j).transientError P p₀ k ≤
      ∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)) := by
  simpa only [arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix] using
    (arnoldiAggregation P p₀ j).transientError_le_sum_of_approxTransientDist_zero_eq hP
      (arnoldiAggregation_approxTransientDist_zero P p₀ hj).symm k

/-- For $1 \le j$, all terms with $i < j - 1$ in the repaired transient error bound vanish. -/
theorem arnoldiAggregation_errorBound_sum_eq_sum_Ico {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (k : ℕ) :
    ∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)) =
      ∑ i ∈ Finset.Ico (j - 1) k, (|(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)) := by
  have hvanish : ∀ i : ℕ, i < j - 1 → |(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
      ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1) = 0 := by
    intro i hi
    rw [dotProduct_map_abs_arnoldiResidual_eq P p₀ hj,
      arnoldiAggregation_aggTransientVec_eq_zero_of_lt P p₀ j i hi, abs_zero, zero_mul, zero_mul]
  rcases le_or_gt k (j - 1) with hle | hgt
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact Finset.sum_eq_zero fun i hi ↦ hvanish i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hle)
  · rw [← Finset.sum_range_add_sum_Ico _ hgt.le,
      Finset.sum_eq_zero fun i hi ↦ hvanish i (Finset.mem_range.mp hi), zero_add]

/-- Truncated repaired transient error bound for a row-stochastic chain $P$ and $j \ge 1$:
$\|\mathrm{err}_k\|_1 \le \sum_{i=j-1}^{k-1} \langle |\pi_i|, |H_j Q_j - Q_j P|\mathbf{1}_n
\rangle$. -/
theorem arnoldiAggregation_transientError_le_sum_Ico {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (k : ℕ) :
    (arnoldiAggregation P p₀ j).transientError P p₀ k ≤
      ∑ i ∈ Finset.Ico (j - 1) k, (|(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)) :=
  (arnoldiAggregation_transientError_le_sum hP p₀ hj k).trans_eq
    (arnoldiAggregation_errorBound_sum_eq_sum_Ico P p₀ hj k)

/-- Horizon-$j$ sharpness of the repaired transient error bound: for every $1 \le j$ and $k \le j$,
$\|\mathrm{err}_k\|_1 = \sum_{i=0}^{k-1} \langle |\pi_i|, |H_j Q_j - Q_j P|\mathbf{1}_n
\rangle$. -/
theorem arnoldiAggregation_transientError_eq_sum_of_le {n j k : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (hk : k ≤ j) :
    (arnoldiAggregation P p₀ j).transientError P p₀ k =
      ∑ i ∈ Finset.range k, (|(arnoldiAggregation P p₀ j).aggTransientVec i| ⬝ᵥ
        ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)) := by
  rcases lt_or_eq_of_le hk with hlt | hkj
  · rw [(isInitiallyExact_arnoldiAggregation P p₀ hj) k (by omega),
      arnoldiAggregation_errorBound_sum_eq_sum_Ico P p₀ hj k,
      Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · subst k
    have hIco : Finset.Ico (j - 1) j = {j - 1} := by
      conv_lhs => rw [← Nat.sub_add_cancel hj]
      exact Nat.Ico_succ_singleton (j - 1)
    have hvmv : ∀ (u a : Fin j → ℝ) (b : Fin n → ℝ),
        u ᵥ* Matrix.vecMulVec a b = (u ⬝ᵥ a) • b := fun u a b ↦ by
      ext s; simp [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc]
    have hlp : ∀ (c : ℝ) (v : Fin n → ℝ), WithLp.toLp 1 (c • v) = c • WithLp.toLp 1 v :=
      fun _ _ ↦ rfl
    rw [arnoldiAggregation_transientError_eq_norm_sum_Ico P p₀ hj j,
      arnoldiAggregation_errorBound_sum_eq_sum_Ico P p₀ hj j, hIco, Finset.sum_singleton,
      Finset.sum_singleton, dotProduct_map_abs_arnoldiResidual_eq P p₀ hj, Nat.sub_self, pow_zero,
      Matrix.vecMul_one, ← arnoldiAggregation_stepMatrix, ← MarkovAggregation.aggTransientVec_def,
      Matrix.vecMul_smul, hvmv, dotProduct_lastBasisVec hj, smul_smul, mul_comm, hlp, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (rowArnoldiSubdiag_nonneg p₀ P (j - 1))]

end TransientErrorBound

/-! ### 3. Eigenvector Stopping Functional & Convergence Characterization -/

section StoppingFunctional

/-- `arnoldiStopFunctional` is always nonnegative. -/
theorem arnoldiStopFunctional_nonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) (π : Fin j → ℝ) : 0 ≤ arnoldiStopFunctional P p₀ j π := by
  rw [arnoldiStopFunctional_def, dotProduct]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (abs_nonneg _) zero_le_one

@[simp, grind =]
theorem arnoldiStopFunctional_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) : arnoldiStopFunctional P p₀ j 0 = 0 := by
      simp [arnoldiStopFunctional_def]

/-- `arnoldiStopFunctional P p₀ j` is continuous in $\pi \in \mathbb{R}^j$. -/
theorem continuous_arnoldiStopFunctional {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) : Continuous (arnoldiStopFunctional P p₀ j) := by
  have heq : arnoldiStopFunctional P p₀ j = fun π ↦ ∑ r : Fin j, |π r| *
      ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1) r := by
    ext π; simp [arnoldiStopFunctional_def, dotProduct]
  rw [heq]; fun_prop

/-- Closed-form factorization for $1 \le j$:
$\langle |\pi|, |H_j Q_j - Q_j P|\mathbf{1}_n \rangle = |\pi_{j-1}|\, h_{j, j+1} \|q_{j+1}\|_1$. -/
theorem arnoldiStopFunctional_eq_last_mul {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (π : Fin j → ℝ) :
    arnoldiStopFunctional P p₀ j π = |π ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩| *
      rowArnoldiSubdiag p₀ P (j - 1) * ‖WithLp.toLp 1 (rowArnoldiVec p₀ P j)‖ :=
  dotProduct_map_abs_arnoldiResidual_eq P p₀ hj π

/-- Residual-norm factorization for $1 \le j$:
$\langle |\pi|, |H_j Q_j - Q_j P|\mathbf{1}_n \rangle = |\pi_{j-1}|\, \|r_{j+1}\|_1$. -/
theorem arnoldiStopFunctional_eq_last_mul_res {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (π : Fin j → ℝ) :
    arnoldiStopFunctional P p₀ j π =
      |π ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩| * ‖WithLp.toLp 1 (rowArnoldiRes p₀ P (j - 1))‖ := by
  rw [arnoldiStopFunctional_eq_last_mul P p₀ hj π, mul_assoc,
    rowArnoldiSubdiag_mul_l1Norm_vec_eq_l1Norm_res P p₀ hj]

/-- If $\pi_{j-1} = 0$ ($1 \le j$), then `arnoldiStopFunctional P p₀ j π = 0`. -/
theorem arnoldiStopFunctional_eq_zero_of_last_eq_zero {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hj : 1 ≤ j) {π : Fin j → ℝ}
    (hlast : π ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = 0) :
    arnoldiStopFunctional P p₀ j π = 0 := by
  rw [arnoldiStopFunctional_eq_last_mul P p₀ hj π, hlast, abs_zero, zero_mul, zero_mul]

/-- Under dynamic-exactness, `arnoldiStopFunctional` vanishes identically on $\mathbb{R}^j$. -/
theorem arnoldiStopFunctional_eq_zero_of_isDynamicExact {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hdyn : (arnoldiAggregation P p₀ j).IsDynamicExact P) (π : Fin j → ℝ) :
    arnoldiStopFunctional P p₀ j π = 0 := by
  rw [MarkovAggregation.isDynamicExact_iff, arnoldiAggregation_stepMatrix,
    arnoldiAggregation_disaggMatrix] at hdyn
  simp [arnoldiStopFunctional_def, hdyn]

/-- Under exactness, `arnoldiStopFunctional` vanishes identically on $\mathbb{R}^j$. -/
theorem arnoldiStopFunctional_eq_zero_of_isExact {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hex : (arnoldiAggregation P p₀ j).IsExact P p₀) (π : Fin j → ℝ) :
    arnoldiStopFunctional P p₀ j π = 0 :=
  arnoldiStopFunctional_eq_zero_of_isDynamicExact hex.isDynamicExact π

/-- Under exactness, `arnoldiStopFunctional` vanishes at every aggregated vector $\pi_k$. -/
theorem arnoldiStopFunctional_aggTransientVec_eq_zero_of_isExact {n j : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    (hex : (arnoldiAggregation P p₀ j).IsExact P p₀) (k : ℕ) :
    arnoldiStopFunctional P p₀ j ((arnoldiAggregation P p₀ j).aggTransientVec k) = 0 :=
  arnoldiStopFunctional_eq_zero_of_isExact hex _

/-- If `arnoldiStopFunctional` vanishes on every $\pi_k$ and $\pi_k \to \pi$, then it vanishes at
$\pi$. -/
theorem arnoldiStopFunctional_limit_eq_zero {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {π : Fin j → ℝ}
    (h0 : ∀ k, arnoldiStopFunctional P p₀ j ((arnoldiAggregation P p₀ j).aggTransientVec k) = 0)
    (htend : Filter.Tendsto (arnoldiAggregation P p₀ j).aggTransientVec Filter.atTop (nhds π)) :
    arnoldiStopFunctional P p₀ j π = 0 :=
  tendsto_nhds_unique ((continuous_arnoldiStopFunctional P p₀ j).continuousAt.tendsto.comp htend)
    ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0)).congr
      fun k ↦ (h0 k).symm)

/-- Under exactness, if $\pi_k \to \pi$, then `arnoldiStopFunctional P p₀ j π = 0`. -/
theorem arnoldiStopFunctional_limit_eq_zero_of_isExact {n j : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {π : Fin j → ℝ} (hex : (arnoldiAggregation P p₀ j).IsExact P p₀)
    (htend : Filter.Tendsto (arnoldiAggregation P p₀ j).aggTransientVec Filter.atTop (nhds π)) :
    arnoldiStopFunctional P p₀ j π = 0 :=
  arnoldiStopFunctional_limit_eq_zero
    (arnoldiStopFunctional_aggTransientVec_eq_zero_of_isExact hex) htend

/-- For $1 \le j$ and any nonzero left eigenvector $\pi \ne 0$ of $H_j$, vanishing of
`arnoldiStopFunctional P p₀ j π` is equivalent to exactness of `arnoldiAggregation P p₀ j`. -/
theorem arnoldiStopFunctional_eq_zero_iff_isExact_of_leftEigenvector {n j : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (hj : 1 ≤ j)
    {π : Fin j → ℝ} (hπ : π ≠ 0) {μ : ℝ} (heig : π ᵥ* rowArnoldiH p₀ P j = μ • π) :
    arnoldiStopFunctional P p₀ j π = 0 ↔ (arnoldiAggregation P p₀ j).IsExact P p₀ := by
  refine ⟨fun hstop ↦ ?_, fun hex ↦ arnoldiStopFunctional_eq_zero_of_isExact hex π⟩
  by_cases hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j
  · have hdim' : Module.finrank ℝ
        (Module.End.krylovSubspace Pᵀ.toEuclideanLin (WithLp.toLp 2 p₀) j) = j := by
      rwa [← finrank_rowKrylovSubspace_eq]
    rw [rowArnoldiH_def, ← Matrix.mulVec_transpose, Matrix.transpose_transpose] at heig
    have hlast : π ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ 0 :=
      Matrix.arnoldiH_eigenvector_last_ne_zero hj hdim' heig hπ
    rw [arnoldiStopFunctional_eq_last_mul_res P p₀ hj π, mul_eq_zero, abs_eq_zero] at hstop
    exact (isExact_arnoldiAggregation_iff_l1Norm_res_eq_zero hj).mpr (hstop.resolve_left hlast)
  · exact (isExact_arnoldiAggregation_iff_isRowInvariant hj).mpr
      (isRowInvariant_rowKrylovSubspace_of_finrank_ne P p₀ hj hdim)

/-- Under $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, $\pi^\top Q_j$ has strictly positive
$\ell_1$ norm for every nonzero $\pi \in \mathbb{R}^j$. -/
theorem l1Norm_vecMul_rowArnoldiQ_pos {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j)
    {π : Fin j → ℝ} (hπ : π ≠ 0) : 0 < ‖WithLp.toLp 1 (π ᵥ* rowArnoldiQ p₀ P j)‖ := by
  rw [norm_pos_iff, Ne, WithLp.toLp_eq_zero]
  intro hzero; apply hπ
  calc
    π = π ᵥ* (1 : Matrix (Fin j) (Fin j) ℝ) := (Matrix.vecMul_one π).symm
    _ = π ᵥ* (rowArnoldiQ p₀ P j * (rowArnoldiQ p₀ P j)ᵀ) := by
        rw [rowArnoldiQ_mul_transpose_self hdim]
    _ = (π ᵥ* rowArnoldiQ p₀ P j) ᵥ* (rowArnoldiQ p₀ P j)ᵀ := (Matrix.vecMul_vecMul π _ _).symm
    _ = 0 := by rw [hzero, Matrix.zero_vecMul]

/-- Under $1 \le j$ and $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, evaluating
`arnoldiStopFunctional` at $\|\pi^\top Q_j\|_1^{-1} \pi$ characterizes exactness. -/
theorem arnoldiStopFunctional_normalized_eq_zero_iff_isExact {n j : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j)
    {π : Fin j → ℝ} (hπ : π ≠ 0) {μ : ℝ} (heig : π ᵥ* rowArnoldiH p₀ P j = μ • π) :
    arnoldiStopFunctional P p₀ j (‖WithLp.toLp 1 (π ᵥ* rowArnoldiQ p₀ P j)‖⁻¹ • π) = 0 ↔
      (arnoldiAggregation P p₀ j).IsExact P p₀ := by
  set c := ‖WithLp.toLp 1 (π ᵥ* rowArnoldiQ p₀ P j)‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (ne_of_gt (l1Norm_vecMul_rowArnoldiQ_pos P p₀ hdim hπ))
  have hceig : (c • π) ᵥ* rowArnoldiH p₀ P j = μ • (c • π) := by
    rw [Matrix.smul_vecMul, heig, smul_comm]
  exact arnoldiStopFunctional_eq_zero_iff_isExact_of_leftEigenvector hj (smul_ne_zero hc hπ) hceig

end StoppingFunctional

/-! ### 4. Asymptotic Operation-Count Bounds -/

section AsymptoticComplexity

open scoped Asymptotics

private lemma fullArnoldiInnerProdCount_le_sq (j : ℕ) :
    (Matrix.fullArnoldiInnerProdCount j : ℝ) ≤ (j : ℝ) ^ 2 := by
  have h2' := two_mul_fullArnoldiInnerProdCount j
  exact_mod_cast (show Matrix.fullArnoldiInnerProdCount j ≤ j ^ 2 by
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; nlinarith])

private lemma nat_le_sq_real (j : ℕ) : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
  exact_mod_cast (show j ≤ j ^ 2 by
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; nlinarith])

private lemma dense_prefix_bound (n : ℕ) (C₁ C₂ : ℝ) (j : ℕ) :
    ‖C₁ * (n : ℝ) ^ 2 * (j : ℝ) + C₂ * (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ)‖ ≤
      max |C₁| |C₂| * ((n : ℝ) ^ 2 * (j : ℝ) + (n : ℝ) * (j : ℝ) ^ 2) := by
  have h1 : 0 ≤ (n : ℝ) ^ 2 * (j : ℝ) := by positivity
  have h2 : 0 ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
  have hcnt : (Matrix.fullArnoldiInnerProdCount j : ℝ) ≤ (j : ℝ) ^ 2 :=
    fullArnoldiInnerProdCount_le_sq j
  have hinner : (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hcnt (Nat.cast_nonneg n)
  have hinner0 : 0 ≤ (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ) := by positivity
  have hM1 : |C₁| ≤ max |C₁| |C₂| := le_max_left _ _
  have hM2 : |C₂| ≤ max |C₁| |C₂| := le_max_right _ _
  have htri := norm_add_le
    (C₁ * (n : ℝ) ^ 2 * (j : ℝ)) (C₂ * (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ))
  simp only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc] at htri
  rw [Real.norm_eq_abs]; simp only [mul_assoc]; nlinarith [abs_nonneg C₂]

private lemma sparse_prefix_bound (n : ℕ) (C₁ C₂ : ℝ) (j : ℕ) :
    ‖C₁ * (n : ℝ) * (j : ℝ) + C₂ * (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ)‖ ≤
      (|C₁| + |C₂|) * ((n : ℝ) * (j : ℝ) ^ 2) := by
  have h1 : (n : ℝ) * (j : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (nat_le_sq_real j) (Nat.cast_nonneg n)
  have h2 : (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (fullArnoldiInnerProdCount_le_sq j) (Nat.cast_nonneg n)
  have htri := norm_add_le
    (C₁ * (n : ℝ) * (j : ℝ)) (C₂ * (n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ))
  simp only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc] at htri
  have hm1 : |C₁| * ((n : ℝ) * (j : ℝ)) ≤ |C₁| * ((n : ℝ) * (j : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg C₁)
  have hm2 : |C₂| * ((n : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ)) ≤
      |C₂| * ((n : ℝ) * (j : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg C₂)
  rw [Real.norm_eq_abs]; simp only [mul_assoc]; linarith

/-- Joint dense Arnoldi operation-count bound $\mathcal{O}(n^2 j + n j^2)$ in $(n, j)$. -/
theorem arnoldi_dense_opCount_isBigO (C₁ C₂ : ℝ) :
    (fun p : ℕ × ℕ ↦
        C₁ * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) +
          C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ))
      =O[Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (max |C₁| |C₂|) (Filter.Eventually.of_forall fun p ↦ ?_)
  have hnonneg : 0 ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg]; exact dense_prefix_bound p.1 C₁ C₂ p.2

/-- Joint dense Arnoldi with periodic stopping-criterion evaluation operation-count bound
$\mathcal{O}(n^2 j + n j^2 + j^3)$ in $(n, j)$. -/
theorem arnoldiCrit_dense_opCount_isBigO (C₁ C₂ C₃ : ℝ) :
    (fun p : ℕ × ℕ ↦
        C₁ * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) +
          C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ) +
          C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2)
      =O[Filter.atTop]
      fun p : ℕ × ℕ ↦
        (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3 := by
  set M := max (max |C₁| |C₂|) |C₃|
  refine Asymptotics.IsBigO.of_bound M (Filter.Eventually.of_forall fun p ↦ ?_)
  have h12 : 0 ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by positivity
  have h3 : 0 ≤ (p.2 : ℝ) ^ 3 := by positivity
  have hdiv : ((p.2 / 10 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast Nat.div_le_self p.2 10
  have hcrit : ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans_eq (by ring)
  have hM12 : max |C₁| |C₂| ≤ M := le_max_left _ _
  have hM3 : |C₃| ≤ M := le_max_right _ _
  have htri := norm_add_le
    (C₁ * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ))
    (C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2)
  have hpre := dense_prefix_bound p.1 C₁ C₂ p.2
  have h3norm : ‖C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2‖ =
      |C₃| * (((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc]
  rw [Real.norm_of_nonneg (add_nonneg h12 h3)]
  nlinarith [abs_nonneg C₃]

/-- Joint sparse Arnoldi operation-count bound $\mathcal{O}(n j^2)$ in $(n, j)$, when each outer
sparse vector-matrix multiplication $q_j^\top P$ takes $\mathcal{O}(n)$ operations. -/
theorem arnoldi_sparse_opCount_isBigO (C₁ C₂ : ℝ) :
    (fun p : ℕ × ℕ ↦
        C₁ * (p.1 : ℝ) * (p.2 : ℝ) +
          C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ))
      =O[Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (|C₁| + |C₂|) (Filter.Eventually.of_forall fun p ↦ ?_)
  have hnonneg : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg]; exact sparse_prefix_bound p.1 C₁ C₂ p.2

/-- Joint sparse Arnoldi with periodic stopping-criterion evaluation operation-count bound
$\mathcal{O}(n j^2 + j^3)$ in $(n, j)$. -/
theorem arnoldiCrit_sparse_opCount_isBigO (C₁ C₂ C₃ : ℝ) :
    (fun p : ℕ × ℕ ↦
        C₁ * (p.1 : ℝ) * (p.2 : ℝ) +
          C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ) +
          C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2)
      =O[Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3 := by
  set M := max (|C₁| + |C₂|) |C₃|
  refine Asymptotics.IsBigO.of_bound M (Filter.Eventually.of_forall fun p ↦ ?_)
  have h12 : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by positivity
  have h3 : 0 ≤ (p.2 : ℝ) ^ 3 := by positivity
  have hdiv : ((p.2 / 10 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast Nat.div_le_self p.2 10
  have hcrit : ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans_eq (by ring)
  have hM12 : |C₁| + |C₂| ≤ M := le_max_left _ _
  have hM3 : |C₃| ≤ M := le_max_right _ _
  have htri := norm_add_le
    (C₁ * (p.1 : ℝ) * (p.2 : ℝ) + C₂ * (p.1 : ℝ) * (Matrix.fullArnoldiInnerProdCount p.2 : ℝ))
    (C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2)
  have hpre := sparse_prefix_bound p.1 C₁ C₂ p.2
  have h3norm : ‖C₃ * ((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2‖ =
      |C₃| * (((p.2 / 10 : ℕ) : ℝ) * (p.2 : ℝ) ^ 2) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc]
  rw [Real.norm_of_nonneg (add_nonneg h12 h3)]
  nlinarith [abs_nonneg C₃]

/-- Concrete sparse-matrix count bound: if `P` has at most `d * n` nonzero entries, then `j`
outer sparse matrix-vector products plus inner-loop MGS projections cost at most
`(d + c₂) * n * j^2`. -/
theorem arnoldi_sparse_nnz_opCount_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (d c₂ j : ℕ) (hnnz : (Finset.univ.filter fun e : Fin n × Fin n ↦ P e.1 e.2 ≠ 0).card ≤ d * n) :
    j * (Finset.univ.filter fun e : Fin n × Fin n ↦ P e.1 e.2 ≠ 0).card +
        c₂ * n * Matrix.fullArnoldiInnerProdCount j ≤
      (d + c₂) * n * j ^ 2 := by
  have hj_sq : j ≤ j ^ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; nlinarith]
  have hcnt : Matrix.fullArnoldiInnerProdCount j ≤ j ^ 2 := by
    have h2 := two_mul_fullArnoldiInnerProdCount j
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; nlinarith]
  have h1 : j * (Finset.univ.filter fun e : Fin n × Fin n ↦ P e.1 e.2 ≠ 0).card ≤
      d * n * j ^ 2 := by
    calc j * (Finset.univ.filter fun e : Fin n × Fin n ↦ P e.1 e.2 ≠ 0).card
        ≤ j * (d * n) := Nat.mul_le_mul_left j hnnz
      _ = d * n * j := by ring
      _ ≤ d * n * j ^ 2 := Nat.mul_le_mul_left (d * n) hj_sq
  have h2 : c₂ * n * Matrix.fullArnoldiInnerProdCount j ≤ c₂ * n * j ^ 2 :=
    Nat.mul_le_mul_left (c₂ * n) hcnt
  linarith

end AsymptoticComplexity

end Papers.arxiv_2508_02078
end
end
