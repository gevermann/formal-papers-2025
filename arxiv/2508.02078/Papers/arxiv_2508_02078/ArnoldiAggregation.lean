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

public import Papers.arxiv_2508_02078.Preliminaries
public import Papers.arxiv_2508_02078.RowKrylov

/-!
# Arnoldi Aggregations: Initial Exactness, Exactness, Closed-Form Error, and Size-Minimality

Exactness, initial exactness, closed-form transient error identities, residual norm identities, and
size-minimality theorems for Arnoldi aggregations of discrete-time Markov chains, formalizing
Section 3 (`03-build-aggregations.tex`, Lemmas 1–2, Propositions 1–2,
Theorems 1–2, and the closed-form error remark) of Sonnentag, Michel, and Siegle,
*The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
(`arXiv:2508.02078v1`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_02078

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### 1. Initial Distribution Recovery, Row Span, and Aggregated Support -/

section BasicProperties

variable {n : ℕ}

/-- For every $1 \le j$ and $p_0 \in \mathbb{R}^n$, $\pi_0^\top Q_j = p_0^\top$. -/
theorem arnoldiAggregation_initVec_vecMul_disaggMatrix (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).initVec ᵥ* (arnoldiAggregation P p₀ j).disaggMatrix = p₀ := by
  rw [arnoldiAggregation_initVec, arnoldiAggregation_disaggMatrix, initCoordVec_vecMul hj,
    rowArnoldiQ_row, rowArnoldiVec_zero]
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · simp
  · exact smul_inv_smul₀ (by rwa [norm_ne_zero_iff, Ne, WithLp.toLp_eq_zero]) p₀

/-- For every $1 \le j$, the step-$0$ approximated distribution $\tilde{p}_0$ equals $p_0$. -/
theorem arnoldiAggregation_approxTransientDist_zero (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (arnoldiAggregation P p₀ j).approxTransientDist 0 = p₀ := by
  rw [MarkovAggregation.approxTransientDist_zero,
    arnoldiAggregation_initVec_vecMul_disaggMatrix P p₀ hj]

/-- Under $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, the disaggregation row space of the
size-$j$ Arnoldi aggregation equals `rowKrylovSubspace p₀ P j`. -/
theorem arnoldiAggregation_disaggRowSpan_eq_rowKrylovSubspace {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {j : ℕ} (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) :
    (arnoldiAggregation P p₀ j).disaggRowSpan = rowKrylovSubspace p₀ P j := by
  rw [MarkovAggregation.disaggRowSpan_def, arnoldiAggregation_disaggMatrix]
  exact rowSpan_rowArnoldiQ_eq_rowKrylovSubspace hdim

/-- Support bound for $\pi_k$ in an Arnoldi aggregation: $\pi_k(c) = 0$ whenever $k < c$. -/
theorem arnoldiAggregation_aggTransientVec_eq_zero_of_lt (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j k : ℕ) {c : Fin j} (hkc : k < (c : ℕ)) :
    (arnoldiAggregation P p₀ j).aggTransientVec k c = 0 := by
  induction k generalizing c with
  | zero => simp [Nat.ne_of_gt hkc]
  | succ k ih =>
    rw [MarkovAggregation.aggTransientVec_succ, arnoldiAggregation_stepMatrix, Matrix.vecMul,
      dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrk : k < (r : ℕ)
    · rw [ih hrk, zero_mul]
    · rw [rowArnoldiH_apply_of_lt_succ p₀ P (by omega : (r : ℕ) + 1 < (c : ℕ)), mul_zero]

/-- Prefix-support form of $\pi_k$ ($1 \le k \le j - 1$):
$\pi_k = (\lambda_1, \dots, \lambda_{k+1}, 0, \dots, 0)^\top$. -/
theorem arnoldiAggregation_aggTransientVec_form (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j - 1) :
    ∃ lam : Fin (k + 1) → ℝ, ∀ c : Fin j,
      (arnoldiAggregation P p₀ j).aggTransientVec k c =
        if hc : (c : ℕ) < k + 1 then lam ⟨c, hc⟩ else 0 := by
  have hkj' : k + 1 ≤ j := by omega
  refine ⟨fun i ↦ (arnoldiAggregation P p₀ j).aggTransientVec k ⟨i.1, i.2.trans_le hkj'⟩,
    fun c ↦ ?_⟩
  split_ifs with hc
  · rfl
  · exact arnoldiAggregation_aggTransientVec_eq_zero_of_lt P p₀ j k (by omega)

end BasicProperties

/-! ### 2. Closed-Form Evolution Decomposition, Initial Exactness, and Error Formula -/

section TransientErrorFormula

variable {n : ℕ}

/-- Closed-form decomposition of $k$-step evolution in an Arnoldi aggregation of size $j$:
$\pi_0^\top H_j^k Q_j + \sum_{i=0}^{k-1} \pi_0^\top H_j^i (h_{j, j+1} e_j q_{j+1}^\top) P^{k-1-i}
= \pi_0^\top Q_j P^k$. -/
theorem arnoldiAggregation_closed_form_decomp (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    (j k : ℕ) :
    (((arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ k)) ᵥ* rowArnoldiQ p₀ P j) +
        ∑ i ∈ Finset.range k,
          ((((arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ i)) ᵥ*
            (rowArnoldiSubdiag p₀ P (j - 1) •
              Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j))) ᵥ*
            (P ^ (k - 1 - i))) =
      ((arnoldiAggregation P p₀ j).initVec ᵥ* rowArnoldiQ p₀ P j) ᵥ* (P ^ k) := by
  set π₀ := (arnoldiAggregation P p₀ j).initVec
  set H := rowArnoldiH p₀ P j
  set Q := rowArnoldiQ p₀ P j
  set R : Matrix (Fin j) (Fin n) ℝ :=
    rowArnoldiSubdiag p₀ P (j - 1) • Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ((π₀ ᵥ* (H ^ (k + 1))) ᵥ* Q) +
          ∑ i ∈ Finset.range (k + 1), (((π₀ ᵥ* (H ^ i)) ᵥ* R) ᵥ* (P ^ (k - i)))
          = ((π₀ ᵥ* (H ^ k)) ᵥ* (H * Q + R)) +
              ∑ i ∈ Finset.range k, ((((π₀ ᵥ* (H ^ i)) ᵥ* R) ᵥ* (P ^ (k - 1 - i))) ᵥ* P) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.vecMul_one, pow_succ,
              ← Matrix.vecMul_vecMul _ (H ^ k), Matrix.vecMul_vecMul, Matrix.vecMul_add,
              add_right_comm, add_assoc]
            congr 2
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i < k := Finset.mem_range.mp hi
            rw [show k - i = k - 1 - i + 1 by omega, pow_succ, ← Matrix.vecMul_vecMul]
      _ = (((π₀ ᵥ* (H ^ k)) ᵥ* Q) +
            ∑ i ∈ Finset.range k, (((π₀ ᵥ* (H ^ i)) ᵥ* R) ᵥ* (P ^ (k - 1 - i)))) ᵥ* P := by
            rw [rowArnoldiH_mul_rowArnoldiQ_add_eq p₀ P j, Matrix.add_vecMul, Matrix.sum_vecMul,
              ← Matrix.vecMul_vecMul]
      _ = (π₀ ᵥ* Q) ᵥ* (P ^ (k + 1)) := by rw [ih, Matrix.vecMul_vecMul, ← pow_succ]

private abbrev arnoldiStepSummand (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    (j k i : ℕ) : Fin n → ℝ :=
  (((arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ i)) ᵥ*
    (rowArnoldiSubdiag p₀ P (j - 1) •
      Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j))) ᵥ* (P ^ (k - 1 - i))

private lemma arnoldiAggregation_approx_add_sum_eq (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (arnoldiAggregation P p₀ j).approxTransientDist k +
      ∑ i ∈ Finset.range k, arnoldiStepSummand P p₀ j k i = transientDist P p₀ k := by
  have hclosed := arnoldiAggregation_closed_form_decomp P p₀ j k
  rw [← arnoldiAggregation_disaggMatrix P p₀ j,
    arnoldiAggregation_initVec_vecMul_disaggMatrix P p₀ hj, ← transientDist_def P p₀ k] at hclosed
  simpa only [MarkovAggregation.approxTransientDist_def, MarkovAggregation.aggTransientVec_def,
    arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix] using hclosed

private lemma arnoldiStepSummand_eq_zero_of_lt (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {i : ℕ} (hi : i < j - 1) :
    arnoldiStepSummand P p₀ j k i = 0 := by
  have hagg : (arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ i) =
      (arnoldiAggregation P p₀ j).aggTransientVec i := by
    rw [MarkovAggregation.aggTransientVec_def, arnoldiAggregation_stepMatrix]
  have hvmv : ∀ (u a : Fin j → ℝ) (b : Fin n → ℝ),
      u ᵥ* Matrix.vecMulVec a b = (u ⬝ᵥ a) • b := fun u a b ↦ by
    ext s
    simp [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc]
  dsimp only [arnoldiStepSummand]
  rw [hagg, Matrix.vecMul_smul, hvmv, dotProduct_lastBasisVec hj,
    arnoldiAggregation_aggTransientVec_eq_zero_of_lt P p₀ j i hi, zero_smul, smul_zero,
    Matrix.zero_vecMul]

/-- Initial exactness of an Arnoldi aggregation of size $j \ge 1$: for all $0 \le k \le j - 1$,
$p_k = \tilde{p}_k$. -/
theorem arnoldiAggregation_transientDist_eq (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ j - 1) :
    transientDist P p₀ k = (arnoldiAggregation P p₀ j).approxTransientDist k := by
  rw [← arnoldiAggregation_approx_add_sum_eq P p₀ hj k]
  suffices ∑ i ∈ Finset.range k, arnoldiStepSummand P p₀ j k i = 0 by rw [this, add_zero]
  exact Finset.sum_eq_zero fun i hi ↦ arnoldiStepSummand_eq_zero_of_lt P p₀ hj k
    (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk)

/-- Every Arnoldi aggregation of size $j \ge 1$ is $(j - 1)$-initially exact for $(P, p_0)$. -/
theorem isInitiallyExact_arnoldiAggregation (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    {j : ℕ} (hj : 1 ≤ j) : (arnoldiAggregation P p₀ j).IsInitiallyExact P p₀ (j - 1) := by
  rw [MarkovAggregation.isInitiallyExact_iff_forall_approxTransientDist_eq]
  exact fun k hk ↦ (arnoldiAggregation_transientDist_eq P p₀ hj hk).symm

/-- Closed-form expression for $\mathrm{err}_k = \tilde{p}_k - p_k$ in an Arnoldi aggregation of
size $j \ge 1$ as a negated sum over $j - 1 \le i < k$. -/
theorem arnoldiAggregation_transientErrorVec_eq_neg_sum_Ico (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (arnoldiAggregation P p₀ j).transientErrorVec P p₀ k =
      - ∑ i ∈ Finset.Ico (j - 1) k,
          ((((arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ i)) ᵥ*
            (rowArnoldiSubdiag p₀ P (j - 1) •
              Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j))) ᵥ*
            (P ^ (k - 1 - i))) := by
  have hsum : ∑ i ∈ Finset.range k, arnoldiStepSummand P p₀ j k i =
      ∑ i ∈ Finset.Ico (j - 1) k, arnoldiStepSummand P p₀ j k i := by
    rcases le_or_gt k (j - 1) with hle | hgt
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact Finset.sum_eq_zero fun i hi ↦ arnoldiStepSummand_eq_zero_of_lt P p₀ hj k
        (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hle)
    · rw [← Finset.sum_range_add_sum_Ico (arnoldiStepSummand P p₀ j k) hgt.le,
        Finset.sum_eq_zero fun i hi ↦ arnoldiStepSummand_eq_zero_of_lt P p₀ hj k
          (Finset.mem_range.mp hi), zero_add]
  rw [MarkovAggregation.transientErrorVec_def, ← arnoldiAggregation_approx_add_sum_eq P p₀ hj k,
    hsum, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- Closed-form $\ell_1$ transient error formula for an Arnoldi aggregation of size $j \ge 1$:
$\|\mathrm{err}_k\|_1 =
\left\|\sum_{i=j-1}^{k-1} \pi_0^\top H_j^i (h_{j, j+1} e_j q_{j+1}^\top) P^{k-1-i}\right\|_1$. -/
theorem arnoldiAggregation_transientError_eq_norm_sum_Ico (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (arnoldiAggregation P p₀ j).transientError P p₀ k =
      ‖WithLp.toLp 1 (∑ i ∈ Finset.Ico (j - 1) k,
        ((((arnoldiAggregation P p₀ j).initVec ᵥ* (rowArnoldiH p₀ P j ^ i)) ᵥ*
          (rowArnoldiSubdiag p₀ P (j - 1) •
            Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j))) ᵥ*
          (P ^ (k - 1 - i))))‖ := by
  rw [MarkovAggregation.transientError_def,
    arnoldiAggregation_transientErrorVec_eq_neg_sum_Ico P p₀ hj k]
  have hneg : ∀ w : Fin n → ℝ, WithLp.toLp 1 (-w) = -WithLp.toLp 1 w := fun _ ↦ rfl
  rw [hneg, norm_neg]

/-- Expansion of $\langle |\pi|, |H_j Q_j - Q_j P|\mathbf{1}_n \rangle$ for $1 \le j$ as
$|\pi_{j-1}| \cdot h_{j, j+1} \cdot \|q_{j+1}\|_1$. -/
theorem dotProduct_map_abs_arnoldiResidual_eq {n j : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (hj : 1 ≤ j) (π : Fin j → ℝ) :
    |π| ⬝ᵥ ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1) =
      |π ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩| *
        rowArnoldiSubdiag p₀ P (j - 1) * ‖WithLp.toLp 1 (rowArnoldiVec p₀ P j)‖ := by
  have hdiff : rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P =
      -(rowArnoldiSubdiag p₀ P (j - 1) •
        Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec p₀ P j)) := by
    rw [← rowArnoldiH_mul_rowArnoldiQ_add_eq p₀ P j, sub_add_cancel_left]
  have hrow (r : Fin j) :
      ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1) r =
        rowArnoldiSubdiag p₀ P (j - 1) * |lastBasisVec j r| *
          ‖WithLp.toLp 1 (rowArnoldiVec p₀ P j)‖ := by
    rw [hdiff, Matrix.mulVec, dotProduct, norm_toLp_one_eq_sum_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, mul_one, smul_eq_mul, abs_neg, abs_mul,
      abs_of_nonneg (rowArnoldiSubdiag_nonneg p₀ P (j - 1)), mul_assoc]
  rw [dotProduct]
  let lastIdx : Fin j := ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
  rw [Finset.sum_eq_single lastIdx]
  · rw [Pi.abs_apply, hrow lastIdx, lastBasisVec_eq_single hj, Pi.single_eq_same, abs_one,
      mul_one, mul_assoc]
  · intro r _ hr
    rw [hrow r, lastBasisVec_eq_single hj, Pi.single_eq_of_ne hr, abs_zero, mul_zero, zero_mul,
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ lastIdx) hmem

/-- Product of $h_{j, j+1} \ge 0$ and $\|q_{j+1}\|_1$ equals the $\ell_1$ norm of the unnormalized
post-sweep Arnoldi residual $\|r_{j+1}\|_1$ for $1 \le j$. -/
theorem rowArnoldiSubdiag_mul_l1Norm_vec_eq_l1Norm_res {n j : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (hj : 1 ≤ j) :
    rowArnoldiSubdiag p₀ P (j - 1) * ‖WithLp.toLp 1 (rowArnoldiVec p₀ P j)‖ =
      ‖WithLp.toLp 1 (rowArnoldiRes p₀ P (j - 1))‖ := by
  have hsmul : rowArnoldiSubdiag p₀ P (j - 1) • rowArnoldiVec p₀ P j =
      rowArnoldiRes p₀ P (j - 1) := by
    have hs := rowArnoldiSubdiag_smul_rowArnoldiVec_succ p₀ P (j - 1)
    rwa [Nat.sub_add_cancel hj] at hs
  have hlp : WithLp.toLp 1 (rowArnoldiRes p₀ P (j - 1)) =
      rowArnoldiSubdiag p₀ P (j - 1) • WithLp.toLp 1 (rowArnoldiVec p₀ P j) := by
    rw [← hsmul]
    rfl
  rw [hlp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rowArnoldiSubdiag_nonneg p₀ P (j - 1))]

end TransientErrorFormula

/-! ### 3. Exactness Under Row-Invariance and Size-Minimality -/

section ExactnessAndMinimality

variable {n : ℕ}

/-- When $1 \le j$ and $\mathcal{K}^j(p_0, P)$ is row-invariant under $P$, the size-$j$ Arnoldi
aggregation is exact for $(P, p_0)$. -/
theorem isExact_arnoldiAggregation_of_isRowInvariant {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hinv : IsRowInvariant P (rowKrylovSubspace p₀ P j)) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ := by
  rw [MarkovAggregation.isExact_iff, MarkovAggregation.isDynamicExact_iff,
    arnoldiAggregation_stepMatrix, arnoldiAggregation_disaggMatrix]
  exact ⟨(reduced_rowArnoldi_relation_of_isRowInvariant hj hinv).2.2,
    (arnoldiAggregation_approxTransientDist_zero P p₀ hj).symm⟩

/-- Lower bound on the size of any $(j - 1)$-initially exact aggregation when $1 \le j$ and
$\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$. -/
theorem le_of_isInitiallyExact_arnoldi_dim {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) {m : ℕ}
    (aggr : MarkovAggregation n m) (hexact : aggr.IsInitiallyExact P p₀ (j - 1)) : j ≤ m := by
  have hsub : rowKrylovSubspace p₀ P j ≤ aggr.disaggRowSpan := by
    rw [rowKrylovSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [Set.mem_Iio] at hr
    dsimp only
    rw [← transientDist_def]
    exact hexact.transientDist_mem_disaggRowSpan r (by omega)
  exact (hdim.symm.trans_le (Submodule.finrank_mono hsub)).trans aggr.finrank_disaggRowSpan_le

/-- For $1 \le j$ with $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, `arnoldiAggregation P p₀ j`
is a smallest $(j - 1)$-initially exact aggregation of $(P, p_0)$. -/
theorem smallest_initiallyExact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) :
    (arnoldiAggregation P p₀ j).IsInitiallyExact P p₀ (j - 1) ∧
      ∀ {m : ℕ} (aggr : MarkovAggregation n m), aggr.IsInitiallyExact P p₀ (j - 1) → j ≤ m :=
  ⟨isInitiallyExact_arnoldiAggregation P p₀ hj,
    fun aggr hexact ↦ le_of_isInitiallyExact_arnoldi_dim hj hdim aggr hexact⟩

/-- `IsLeast` formulation: for $1 \le j$ with $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, $j$ is
the least dimension admitting a $(j - 1)$-initially exact aggregation of $(P, p_0)$. -/
theorem isLeast_initiallyExact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) :
    IsLeast {m : ℕ | ∃ aggr : MarkovAggregation n m, aggr.IsInitiallyExact P p₀ (j - 1)} j :=
  ⟨⟨arnoldiAggregation P p₀ j, isInitiallyExact_arnoldiAggregation P p₀ hj⟩,
    fun _ ⟨aggr, hexact⟩ ↦ le_of_isInitiallyExact_arnoldi_dim hj hdim aggr hexact⟩

/-- Bounded-size `IsLeast` formulation: for $1 \le j$ with
$\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$, $j$ is the least size $m \le n$ admitting a
$(j - 1)$-initially exact aggregation of $(P, p_0)$. -/
theorem isLeast_le_initiallyExact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) :
    IsLeast
      {m : ℕ | m ≤ n ∧ ∃ aggr : MarkovAggregation n m, aggr.IsInitiallyExact P p₀ (j - 1)} j :=
  ⟨⟨le_of_finrank_rowKrylovSubspace_eq hdim, arnoldiAggregation P p₀ j,
      isInitiallyExact_arnoldiAggregation P p₀ hj⟩,
    fun _ ⟨_, aggr, hexact⟩ ↦ le_of_isInitiallyExact_arnoldi_dim hj hdim aggr hexact⟩

/-- Lower bound on the size of any exact aggregation when
$\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$. -/
theorem le_of_isExact_arnoldi_dim {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} {j : ℕ}
    (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j) {m : ℕ}
    (aggr : MarkovAggregation n m) (hexact : aggr.IsExact P p₀) : j ≤ m := by
  have hsub : rowKrylovSubspace p₀ P j ≤ aggr.disaggRowSpan := by
    rw [rowKrylovSubspace_def, Submodule.span_le]
    rintro _ ⟨r, -, rfl⟩
    dsimp only
    rw [← transientDist_def]
    exact hexact.transientDist_mem_disaggRowSpan r
  exact (hdim.symm.trans_le (Submodule.finrank_mono hsub)).trans aggr.finrank_disaggRowSpan_le

/-- For $1 \le j$ with $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$ and $\mathcal{K}^j(p_0, P)$
row-invariant under $P$, `arnoldiAggregation P p₀ j` is a smallest exact aggregation of
$(P, p_0)$. -/
theorem smallest_exact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j)
    (hinv : IsRowInvariant P (rowKrylovSubspace p₀ P j)) :
    (arnoldiAggregation P p₀ j).IsExact P p₀ ∧
      ∀ {m : ℕ} (aggr : MarkovAggregation n m), aggr.IsExact P p₀ → j ≤ m :=
  ⟨isExact_arnoldiAggregation_of_isRowInvariant hj hinv,
    fun aggr hexact ↦ le_of_isExact_arnoldi_dim hdim aggr hexact⟩

/-- `IsLeast` formulation: for $1 \le j$ with $\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$ and
$\mathcal{K}^j(p_0, P)$ row-invariant under $P$, $j$ is the least dimension admitting an exact
aggregation of $(P, p_0)$. -/
theorem isLeast_exact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j)
    (hinv : IsRowInvariant P (rowKrylovSubspace p₀ P j)) :
    IsLeast {m : ℕ | ∃ aggr : MarkovAggregation n m, aggr.IsExact P p₀} j :=
  ⟨⟨arnoldiAggregation P p₀ j, isExact_arnoldiAggregation_of_isRowInvariant hj hinv⟩,
    fun _ ⟨aggr, hexact⟩ ↦ le_of_isExact_arnoldi_dim hdim aggr hexact⟩

/-- Bounded-size `IsLeast` formulation: for $1 \le j$ with
$\dim_{\mathbb{R}} \mathcal{K}^j(p_0, P) = j$ and $\mathcal{K}^j(p_0, P)$ row-invariant under $P$,
$j$ is the least size $m \le n$ admitting an exact aggregation of $(P, p_0)$. -/
theorem isLeast_le_exact_arnoldiAggregation {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace p₀ P j) = j)
    (hinv : IsRowInvariant P (rowKrylovSubspace p₀ P j)) :
    IsLeast {m : ℕ | m ≤ n ∧ ∃ aggr : MarkovAggregation n m, aggr.IsExact P p₀} j :=
  ⟨⟨le_of_finrank_rowKrylovSubspace_eq hdim, arnoldiAggregation P p₀ j,
      isExact_arnoldiAggregation_of_isRowInvariant hj hinv⟩,
    fun _ ⟨_, aggr, hexact⟩ ↦ le_of_isExact_arnoldi_dim hdim aggr hexact⟩

end ExactnessAndMinimality

end Papers.arxiv_2508_02078
end
end
