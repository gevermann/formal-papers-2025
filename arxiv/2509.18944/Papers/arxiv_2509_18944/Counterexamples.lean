module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18944.Theorem2

/-!
# Counterexample to the Unguarded Example (6) Remark (`arXiv:2509.18944v5`)

This module formalizes the `2 × 2` signed-matrix counterexample specifically refuting the
unguarded introductory prose remark in Example (6)
(`Lyapunov_exp.tex:369`, `arXiv:2509.18944v5`), which characterizes
applicability of the method to matrices with negative entries via positivity (and Proposition 1
conditions) of `M = p A + (1 - p) B` rather than `M̄ = p |A| + (1 - p) |B|`:

1. **Concrete invertible signed pair**:
   `ex6RemarkA = [[7, 1], [1, 2]]` (`det = 13`) and `ex6RemarkB = [[-5, 1], [1, 2]]` (`det = -11`)
   with `p = 1 / 2` have expectation matrix `ex6RemarkM = binaryExpectation (1 / 2) ex6RemarkA
   ex6RemarkB = [[1, 1], [1, 2]]`. All entries of `ex6RemarkM` are strictly positive, and its
   eigenvalues `(3 ± √5) / 2` are distinct and strictly positive, with Perron root
   `μ = (3 + √5) / 2 < 3`.
2. **Failure of the `M`-based `O(μ^n)` and `λ ≤ log μ` bounds**:
   By preserving the row-`0` cone `|W_n 0 1| ≤ |W_n 0 0|` under right multiplication by both
   `ex6RemarkA` and `ex6RemarkB`, every length-`n` product along every path `ω : ℕ → Bool`
   satisfies `4 ^ n ≤ |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 0| ≤ matrixMaxNorm (...)`.
   Hence `4 ^ n ≤ ∫ ω, matrixMaxNorm (...)` and `(Real.log 4 : EReal) ≤ λ`, refuting both
   `E[‖W_n‖_max] ∈ O(μ^n)` and `λ ≤ Real.log μ` (`exists_example6_prose_remark_counterexample`).
3. **Consistency with v5 Proposition 1(b) and Theorem 1**:
   On this same pair `(ex6RemarkA, ex6RemarkB)`, the absolute expectation matrix
   `ex6RemarkAbsM = binaryAbsExpectation (1 / 2) ex6RemarkA ex6RemarkB = [[6, 1], [1, 2]]` has
   distinct real eigenvalues `4 ± √5` and largest positive eigenvalue `μ̄ = 4 + √5 > 4`. Thus
   Proposition 1(b) and Theorem 1 of `arXiv:2509.18944v5` apply cleanly to `(ex6RemarkA,
   ex6RemarkB)`, giving `E[‖W_n‖_max] ∈ O((4 + √5) ^ n)` (`ex6Remark_expected_matrixMaxNorm_O_abs`)
   and `λ ≤ Real.log (4 + √5)` (`ex6Remark_binaryLyapunovExponent_le_abs`).

## Main declarations

* `Papers.arxiv_2509_18944.ex6RemarkA`, `Papers.arxiv_2509_18944.ex6RemarkA_def`,
  `Papers.arxiv_2509_18944.ex6RemarkA_apply`, `Papers.arxiv_2509_18944.ex6RemarkA_det_eq`
* `Papers.arxiv_2509_18944.ex6RemarkB`, `Papers.arxiv_2509_18944.ex6RemarkB_def`,
  `Papers.arxiv_2509_18944.ex6RemarkB_apply`, `Papers.arxiv_2509_18944.ex6RemarkB_det_eq`,
  `Papers.arxiv_2509_18944.ex6RemarkA_ne_ex6RemarkB`
* `Papers.arxiv_2509_18944.ex6RemarkM`, `Papers.arxiv_2509_18944.ex6RemarkM_def`,
  `Papers.arxiv_2509_18944.ex6RemarkM_eq`, `Papers.arxiv_2509_18944.ex6RemarkM_apply`,
  `Papers.arxiv_2509_18944.ex6RemarkM_pos`
* `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_ex6RemarkM`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_ex6RemarkM`,
  `Papers.arxiv_2509_18944.perronRoot_ex6RemarkM`,
  `Papers.arxiv_2509_18944.ex6RemarkM_eigenvalues_pos`
* `Papers.arxiv_2509_18944.four_pow_le_abs_binaryRandMatProd_zero_zero_ex6Remark`,
  `Papers.arxiv_2509_18944.four_pow_le_integral_matrixMaxNorm_ex6Remark`,
  `Papers.arxiv_2509_18944.not_expected_matrixMaxNorm_le_const_mul_ex6Remark`,
  `Papers.arxiv_2509_18944.four_log_le_binaryLyapunovExponent_ex6Remark`,
  `Papers.arxiv_2509_18944.not_binaryLyapunovExponent_le_log_ex6Remark`,
  `Papers.arxiv_2509_18944.exists_example6_prose_remark_counterexample`
* `Papers.arxiv_2509_18944.ex6RemarkAbsM`, `Papers.arxiv_2509_18944.ex6RemarkAbsM_def`,
  `Papers.arxiv_2509_18944.ex6RemarkAbsM_eq`,
  `Papers.arxiv_2509_18944.ex6RemarkAbsM_apply`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_ex6RemarkAbsM`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_ex6RemarkAbsM`,
  `Papers.arxiv_2509_18944.ex6Remark_expected_matrixMaxNorm_O_abs`,
  `Papers.arxiv_2509_18944.ex6Remark_binaryLyapunovExponent_le_abs`,
  `Papers.arxiv_2509_18944.four_lt_four_add_sqrt_five`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * Introductory prose remark in Section 4, Example (6) (line 369): refutes the claim that
    positivity / Proposition 1 conditions on `M = p A + (1 - p) B` alone suffice for negative-entry
    matrices (`exists_example6_prose_remark_counterexample`).
  * Proposition 1(b) (`\label{thm1}`, lines 84–86) and Theorem 1 (`\label{thm2}`, lines 103–108):
    verified on `(ex6RemarkA, ex6RemarkB)` using `M̄ = p |A| + (1 - p) |B| = [[6, 1], [1, 2]]`
    (`ex6Remark_expected_matrixMaxNorm_O_abs`, `ex6Remark_binaryLyapunovExponent_le_abs`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

section Helpers

private lemma fin_two_spectral_of_roots_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (μ ν₂ : ℝ)
    (hμ_pos : 0 < μ) (hν_lt : ν₂ < μ)
    (hsum : μ + ν₂ = M 0 0 + M 1 1) (hmul : μ * ν₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    HasDistinctRealEigenvalues M ∧ IsLargestPosEigenvalue M μ ∧
      (∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂) := by
  have hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    have hsq : 0 < (μ - ν₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hν_lt)
    rw [← hsum, ← hmul]
    linarith
  have hdist : HasDistinctRealEigenvalues M :=
    hasDistinctRealEigenvalues_fin_two_of_disc_pos M hdisc
  have hroot_iff : ∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂ := by
    intro r
    rw [Polynomial.IsRoot.def, charpoly_fin_two M, ← hsum, ← hmul]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hfac : r ^ 2 - (μ + ν₂) * r + μ * ν₂ = (r - μ) * (r - ν₂) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨hdist, isLargestPosEigenvalue_iff.mpr
    ⟨hμ_pos, (hroot_iff μ).mpr (Or.inl rfl), fun r hr ↦ ?_⟩, hroot_iff⟩
  rcases (hroot_iff r).mp hr with rfl | rfl
  · exact le_rfl
  · exact hν_lt.le

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)

end Helpers

/-! ### Part 1: Signed `2 × 2` pair and positive expectation matrix `ex6RemarkM` -/

section CounterexampleMatrices

/-- First invertible `2 × 2` matrix `[[7, 1], [1, 2]]` of the Example (6) prose-remark
counterexample. -/
@[expose] def ex6RemarkA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![7, 1], ![1, 2]]

/-- Explicit unfolding of `ex6RemarkA`. -/
theorem ex6RemarkA_def :
    ex6RemarkA = Matrix.of ![![7, 1], ![1, 2]] := rfl

/-- Entrywise evaluation of `ex6RemarkA`. -/
@[simp, grind =]
theorem ex6RemarkA_apply (i j : Fin 2) :
    ex6RemarkA i j = ![![7, 1], ![1, 2]] i j := rfl

/-- The determinant of `ex6RemarkA` is `13`. -/
theorem ex6RemarkA_det_eq : ex6RemarkA.det = 13 := by
  rw [ex6RemarkA_def, Matrix.det_fin_two]
  norm_num

/-- Second invertible `2 × 2` matrix `[[-5, 1], [1, 2]]` of the Example (6) prose-remark
counterexample. -/
@[expose] def ex6RemarkB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-5, 1], ![1, 2]]

/-- Explicit unfolding of `ex6RemarkB`. -/
theorem ex6RemarkB_def :
    ex6RemarkB = Matrix.of ![![-5, 1], ![1, 2]] := rfl

/-- Entrywise evaluation of `ex6RemarkB`. -/
@[simp, grind =]
theorem ex6RemarkB_apply (i j : Fin 2) :
    ex6RemarkB i j = ![![-5, 1], ![1, 2]] i j := rfl

/-- The determinant of `ex6RemarkB` is `-11`. -/
theorem ex6RemarkB_det_eq : ex6RemarkB.det = -11 := by
  rw [ex6RemarkB_def, Matrix.det_fin_two]
  norm_num

/-- `ex6RemarkA` and `ex6RemarkB` are distinct matrices. -/
theorem ex6RemarkA_ne_ex6RemarkB : ex6RemarkA ≠ ex6RemarkB := by
  intro h
  have h00 : ex6RemarkA 0 0 = ex6RemarkB 0 0 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- Expectation matrix `(1 / 2) • ex6RemarkA + (1 / 2) • ex6RemarkB` at `p = 1 / 2`. -/
@[expose] noncomputable def ex6RemarkM : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) ex6RemarkA ex6RemarkB

/-- Explicit unfolding of `ex6RemarkM`. -/
theorem ex6RemarkM_def :
    ex6RemarkM = binaryExpectation (1 / 2) ex6RemarkA ex6RemarkB := rfl

/-- Explicit `2 × 2` matrix form `[[1, 1], [1, 2]]` of `ex6RemarkM`. -/
theorem ex6RemarkM_eq : ex6RemarkM = Matrix.of ![![1, 1], ![1, 2]] := by
  ext i j
  rw [ex6RemarkM_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Entrywise evaluation of `ex6RemarkM`. -/
@[simp, grind =]
theorem ex6RemarkM_apply (i j : Fin 2) :
    ex6RemarkM i j = ![![1, 1], ![1, 2]] i j := by
  rw [ex6RemarkM_eq]
  rfl

/-- Every entry of `ex6RemarkM` is strictly positive. -/
theorem ex6RemarkM_pos : ∀ i j, 0 < ex6RemarkM i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ex6RemarkM_spectral :
    HasDistinctRealEigenvalues ex6RemarkM ∧
      IsLargestPosEigenvalue ex6RemarkM ((3 + Real.sqrt 5) / 2) ∧
      (∀ r : ℝ, ex6RemarkM.charpoly.IsRoot r ↔
        r = (3 + Real.sqrt 5) / 2 ∨ r = (3 - Real.sqrt 5) / 2) := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine fin_two_spectral_of_roots_iff ((3 + Real.sqrt 5) / 2) ((3 - Real.sqrt 5) / 2)
    (by positivity) (by linarith) (by simp; ring) ?_
  simp only [ex6RemarkM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (3 + Real.sqrt 5) / 2 * ((3 - Real.sqrt 5) / 2)
      = (9 - Real.sqrt 5 ^ 2) / 4 := by ring
    _ = 1 * 2 - 1 * 1 := by rw [hsqrt_sq]; norm_num

/-- `ex6RemarkM` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_ex6RemarkM :
    HasDistinctRealEigenvalues ex6RemarkM :=
  ex6RemarkM_spectral.1

/-- The largest positive eigenvalue of `ex6RemarkM` is `(3 + Real.sqrt 5) / 2`. -/
theorem isLargestPosEigenvalue_ex6RemarkM :
    IsLargestPosEigenvalue ex6RemarkM ((3 + Real.sqrt 5) / 2) :=
  ex6RemarkM_spectral.2.1

/-- The Perron root of `ex6RemarkM` equals `(3 + Real.sqrt 5) / 2`. -/
theorem perronRoot_ex6RemarkM :
    Matrix.perronRoot ex6RemarkM = (3 + Real.sqrt 5) / 2 :=
  (abs_root_le_of_nonneg_of_isLargestPosEigenvalue
    (fun i j ↦ (ex6RemarkM_pos i j).le) isLargestPosEigenvalue_ex6RemarkM).1.symm

/-- Every real eigenvalue of `ex6RemarkM` is strictly positive. -/
theorem ex6RemarkM_eigenvalues_pos :
    ∀ r : ℝ, ex6RemarkM.charpoly.IsRoot r → 0 < r := by
  intro r hr
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rcases ex6RemarkM_spectral.2.2 r |>.mp hr with rfl | rfl
  · positivity
  · linarith [sqrt_five_lt_three]

end CounterexampleMatrices

/-! ### Part 2: Cone preservation and refutation of the `M`-based bounds -/

section CounterexampleProof

private lemma ex6Remark_cone_and_pow (n : ℕ) (ω : ℕ → Bool) :
    |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 1| ≤
        |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 0| ∧
      (4 : ℝ) ^ n ≤ |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 0| := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rcases ih with ⟨hcone, hpow⟩
    set W : Matrix (Fin 2) (Fin 2) ℝ := binaryRandMatProd ex6RemarkA ex6RemarkB n ω
    have hmul : binaryRandMatProd ex6RemarkA ex6RemarkB (n + 1) ω =
        W * boolMatChoice ex6RemarkA ex6RemarkB (ω n) := by
      simp [W]
    rw [hmul]
    cases hω : ω n
    · have h00 : (W * ex6RemarkB) 0 0 = -5 * W 0 0 + W 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have h01 : (W * ex6RemarkB) 0 1 = W 0 0 + 2 * W 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have hle_01 : |W 0 0 + 2 * W 0 1| ≤ 3 * |W 0 0| := by
        calc
          |W 0 0 + 2 * W 0 1|
            ≤ |W 0 0| + |2 * W 0 1| := abs_add_le _ _
          _ = |W 0 0| + 2 * |W 0 1| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ |W 0 0| + 2 * |W 0 0| := by linarith
          _ = 3 * |W 0 0| := by ring
      have hge_00 : 4 * |W 0 0| ≤ |-5 * W 0 0 + W 0 1| := by
        have htri : 5 * |W 0 0| ≤ |-5 * W 0 0 + W 0 1| + |W 0 1| := by
          calc
            5 * |W 0 0|
              = |-5 * W 0 0| := by rw [abs_mul, show |(-5 : ℝ)| = 5 by norm_num]
            _ = |(-5 * W 0 0 + W 0 1) + (-W 0 1)| := by ring_nf
            _ ≤ |-5 * W 0 0 + W 0 1| + |-W 0 1| := abs_add_le _ _
            _ = |-5 * W 0 0 + W 0 1| + |W 0 1| := by rw [abs_neg]
        linarith
      simp only [boolMatChoice_false, h00, h01]
      exact ⟨by linarith [abs_nonneg (W 0 0)], by rw [pow_succ]; linarith⟩
    · have h00 : (W * ex6RemarkA) 0 0 = 7 * W 0 0 + W 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have h01 : (W * ex6RemarkA) 0 1 = W 0 0 + 2 * W 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have hle_01 : |W 0 0 + 2 * W 0 1| ≤ 3 * |W 0 0| := by
        calc
          |W 0 0 + 2 * W 0 1|
            ≤ |W 0 0| + |2 * W 0 1| := abs_add_le _ _
          _ = |W 0 0| + 2 * |W 0 1| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ |W 0 0| + 2 * |W 0 0| := by linarith
          _ = 3 * |W 0 0| := by ring
      have hge_00 : 6 * |W 0 0| ≤ |7 * W 0 0 + W 0 1| := by
        have htri : 7 * |W 0 0| ≤ |7 * W 0 0 + W 0 1| + |W 0 1| := by
          calc
            7 * |W 0 0|
              = |7 * W 0 0| := by rw [abs_mul, show |(7 : ℝ)| = 7 by norm_num]
            _ = |(7 * W 0 0 + W 0 1) + (-W 0 1)| := by ring_nf
            _ ≤ |7 * W 0 0 + W 0 1| + |-W 0 1| := abs_add_le _ _
            _ = |7 * W 0 0 + W 0 1| + |W 0 1| := by rw [abs_neg]
        linarith
      simp only [boolMatChoice_true, h00, h01]
      exact ⟨by linarith [abs_nonneg (W 0 0)], by rw [pow_succ]; linarith [abs_nonneg (W 0 0)]⟩

/-- Every length-`n` binary product of `ex6RemarkA` and `ex6RemarkB` satisfies
`(4 : ℝ) ^ n ≤ |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 0|` along every path `ω`. -/
theorem four_pow_le_abs_binaryRandMatProd_zero_zero_ex6Remark (n : ℕ) (ω : ℕ → Bool) :
    (4 : ℝ) ^ n ≤ |binaryRandMatProd ex6RemarkA ex6RemarkB n ω 0 0| :=
  (ex6Remark_cone_and_pow n ω).2

/-- The expected entrywise max norm of `binaryRandMatProd ex6RemarkA ex6RemarkB n` under `p = 1 / 2`
is bounded below by `(4 : ℝ) ^ n` for every `n : ℕ`. -/
theorem four_pow_le_integral_matrixMaxNorm_ex6Remark (n : ℕ) :
    (4 : ℝ) ^ n ≤
      ∫ ω, matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) := by
  calc
    (4 : ℝ) ^ n
      = ∫ _ : ℕ → Bool, (4 : ℝ) ^ n ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) := by
          simp
    _ ≤ ∫ ω, matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)
          ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) :=
          integral_mono (integrable_const _)
            (integrable_matrixMaxNorm_binaryRandMatProd ex6RemarkA ex6RemarkB
              (by norm_num) (by norm_num) n)
            fun ω ↦ (four_pow_le_abs_binaryRandMatProd_zero_zero_ex6Remark n ω).trans
              (abs_apply_le_matrixMaxNorm _ 0 0)

/-- Refutation of `O(μ ^ n)` expected max-norm growth using the eigenvalue `μ = (3 + √5) / 2` of
`ex6RemarkM = binaryExpectation (1 / 2) ex6RemarkA ex6RemarkB`. -/
theorem not_expected_matrixMaxNorm_le_const_mul_ex6Remark :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * ((3 + Real.sqrt 5) / 2) ^ n := by
  rintro ⟨c₂, _, hc₂_bound⟩
  set μ : ℝ := (3 + Real.sqrt 5) / 2
  have hμ_pos : 0 < μ := by positivity
  have hμ_lt : μ < 4 := by
    dsimp only [μ]
    linarith [sqrt_five_lt_three]
  have hgt : 1 < 4 / μ := (one_lt_div hμ_pos).mpr hμ_lt
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually (eventually_gt_atTop c₂)).exists
  have hle : (4 : ℝ) ^ n ≤ c₂ * μ ^ n :=
    (four_pow_le_integral_matrixMaxNorm_ex6Remark n).trans (hc₂_bound n)
  have hlt : c₂ * μ ^ n < (4 / μ) ^ n * μ ^ n :=
    mul_lt_mul_of_pos_right hn (pow_pos hμ_pos n)
  have hpow : (4 / μ) ^ n * μ ^ n = (4 : ℝ) ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hμ_pos.ne']
  linarith

/-- The maximal binary Lyapunov exponent of `(ex6RemarkA, ex6RemarkB)` at `p = 1 / 2` is at least
`(Real.log 4 : EReal)`. -/
theorem four_log_le_binaryLyapunovExponent_ex6Remark :
    (Real.log 4 : EReal) ≤
      binaryLyapunovExponent ex6RemarkA ex6RemarkB (1 / 2) (by norm_num) (by norm_num) := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨ω, ht⟩ :=
    (ae_tendsto_erealLog_matrixMaxNorm_div_binaryLyapunovExponent
      ex6RemarkA ex6RemarkB hp0 hp1).exists
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h4n : (4 : ℝ) ^ n ≤ matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω) :=
    (four_pow_le_abs_binaryRandMatProd_zero_zero_ex6Remark n ω).trans
      (abs_apply_le_matrixMaxNorm _ 0 0)
  have hlog : (((n : ℝ) * Real.log 4 : ℝ) : EReal) ≤
      MeasureTheory.erealLog (matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)) := by
    calc
      (((n : ℝ) * Real.log 4 : ℝ) : EReal)
        = (Real.log ((4 : ℝ) ^ n) : EReal) := by rw [Real.log_pow]
      _ = MeasureTheory.erealLog ((4 : ℝ) ^ n) :=
            (MeasureTheory.erealLog_of_pos (pow_pos (by norm_num) n)).symm
      _ ≤ MeasureTheory.erealLog (matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)) :=
            MeasureTheory.erealLog_mono h4n
  have hn_nn : (0 : EReal) ≤ (n : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_nonneg]
    exact Nat.cast_nonneg n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (le_of_eq ?_).trans (EReal.monotone_div_right_of_nonneg hn_nn hlog)
  change (Real.log 4 : EReal) = (((n : ℝ) * Real.log 4 : ℝ) : EReal) / ((n : ℝ) : EReal)
  rw [← EReal.coe_div, mul_div_cancel_left₀ _ hn0]

/-- Refutation of `λ ≤ Real.log μ` using the eigenvalue `μ = (3 + √5) / 2` of
`ex6RemarkM = binaryExpectation (1 / 2) ex6RemarkA ex6RemarkB`. -/
theorem not_binaryLyapunovExponent_le_log_ex6Remark :
    ¬ (binaryLyapunovExponent ex6RemarkA ex6RemarkB (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log ((3 + Real.sqrt 5) / 2) : EReal)) := by
  intro hle
  have hlog_lt : Real.log ((3 + Real.sqrt 5) / 2) < Real.log 4 :=
    Real.log_lt_log (by positivity) (by linarith [sqrt_five_lt_three])
  have hcontra : (Real.log 4 : EReal) ≤ (Real.log ((3 + Real.sqrt 5) / 2) : EReal) :=
    four_log_le_binaryLyapunovExponent_ex6Remark.trans hle
  rw [EReal.coe_le_coe_iff] at hcontra
  linarith

/-- **Counterexample refuting the Example (6) prose remark (`Lyapunov_exp.tex:369`,
`arXiv:2509.18944v5`)**: there exist distinct invertible `2 × 2` matrices `A, B` and `p ∈ [0, 1]`
whose ordinary expectation matrix `M = binaryExpectation p A B` has strictly positive entries,
distinct strictly positive real eigenvalues, and Perron root `μ`, yet both `E[‖W_n‖_max] ∈ O(μ ^ n)`
and `λ ≤ Real.log μ` fail. -/
theorem exists_example6_prose_remark_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (p μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      A ≠ B ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∀ i j, 0 < (binaryExpectation p A B) i j) ∧
      HasDistinctRealEigenvalues (binaryExpectation p A B) ∧
      IsLargestPosEigenvalue (binaryExpectation p A B) μ ∧
      (∀ r : ℝ, (binaryExpectation p A B).charpoly.IsRoot r → 0 < r) ∧
      μ = Matrix.perronRoot (binaryExpectation p A B) ∧
      (¬ ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ n : ℕ,
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
            c₂ * μ ^ n) ∧
      ¬ (binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal)) := by
  refine ⟨ex6RemarkA, ex6RemarkB, 1 / 2, (3 + Real.sqrt 5) / 2, by norm_num, by norm_num,
    ex6RemarkA_ne_ex6RemarkB, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    not_expected_matrixMaxNorm_le_const_mul_ex6Remark,
    not_binaryLyapunovExponent_le_log_ex6Remark⟩
  · rw [ex6RemarkA_det_eq]
    norm_num
  · rw [ex6RemarkB_det_eq]
    norm_num
  · simpa only [← ex6RemarkM_def] using ex6RemarkM_pos
  · simpa only [← ex6RemarkM_def] using hasDistinctRealEigenvalues_ex6RemarkM
  · simpa only [← ex6RemarkM_def] using isLargestPosEigenvalue_ex6RemarkM
  · simpa only [← ex6RemarkM_def] using ex6RemarkM_eigenvalues_pos
  · simpa only [← ex6RemarkM_def] using perronRoot_ex6RemarkM.symm

end CounterexampleProof

/-! ### Part 3: Consistency with v5 Proposition 1(b) and Theorem 1 via `M̄` -/

section AbsExpectationConsistency

/-- Absolute expectation matrix `(1 / 2) • |ex6RemarkA| + (1 / 2) • |ex6RemarkB|` at `p = 1 / 2`.
-/
@[expose] noncomputable def ex6RemarkAbsM : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryAbsExpectation (1 / 2) ex6RemarkA ex6RemarkB

/-- Explicit unfolding of `ex6RemarkAbsM`. -/
theorem ex6RemarkAbsM_def :
    ex6RemarkAbsM = binaryAbsExpectation (1 / 2) ex6RemarkA ex6RemarkB := rfl

/-- Explicit `2 × 2` matrix form `[[6, 1], [1, 2]]` of `ex6RemarkAbsM`. -/
theorem ex6RemarkAbsM_eq : ex6RemarkAbsM = Matrix.of ![![6, 1], ![1, 2]] := by
  ext i j
  rw [ex6RemarkAbsM_def, binaryAbsExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Entrywise evaluation of `ex6RemarkAbsM`. -/
@[simp, grind =]
theorem ex6RemarkAbsM_apply (i j : Fin 2) :
    ex6RemarkAbsM i j = ![![6, 1], ![1, 2]] i j := by
  rw [ex6RemarkAbsM_eq]
  rfl

private lemma ex6RemarkAbsM_spectral :
    HasDistinctRealEigenvalues ex6RemarkAbsM ∧
      IsLargestPosEigenvalue ex6RemarkAbsM (4 + Real.sqrt 5) := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine (fin_two_spectral_of_roots_iff (4 + Real.sqrt 5) (4 - Real.sqrt 5)
    (by positivity) (by linarith) (by simp; ring) ?_).imp_right And.left
  simp only [ex6RemarkAbsM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (4 + Real.sqrt 5) * (4 - Real.sqrt 5)
      = 16 - Real.sqrt 5 ^ 2 := by ring
    _ = 6 * 2 - 1 * 1 := by rw [hsqrt_sq]; norm_num

/-- `ex6RemarkAbsM` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_ex6RemarkAbsM :
    HasDistinctRealEigenvalues ex6RemarkAbsM :=
  ex6RemarkAbsM_spectral.1

/-- The largest positive eigenvalue of `ex6RemarkAbsM` is `4 + Real.sqrt 5`. -/
theorem isLargestPosEigenvalue_ex6RemarkAbsM :
    IsLargestPosEigenvalue ex6RemarkAbsM (4 + Real.sqrt 5) :=
  ex6RemarkAbsM_spectral.2

/-- Consistency with v5 Proposition 1(b): using `ex6RemarkAbsM`, the expected
entrywise max norm of `binaryRandMatProd ex6RemarkA ex6RemarkB n` under `p = 1 / 2` is
`O((4 + Real.sqrt 5) ^ n)`. -/
theorem ex6Remark_expected_matrixMaxNorm_O_abs :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd ex6RemarkA ex6RemarkB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (4 + Real.sqrt 5) ^ n :=
  binary_expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues
    (by norm_num) (by norm_num)
    (by rw [← ex6RemarkAbsM_def]; exact hasDistinctRealEigenvalues_ex6RemarkAbsM)
    (by rw [← ex6RemarkAbsM_def]; exact isLargestPosEigenvalue_ex6RemarkAbsM)

/-- Consistency with v5 Theorem 1: using `ex6RemarkAbsM`, the maximal binary
Lyapunov exponent of `(ex6RemarkA, ex6RemarkB)` at `p = 1 / 2` is at most
`(Real.log (4 + Real.sqrt 5) : EReal)`. -/
theorem ex6Remark_binaryLyapunovExponent_le_abs :
    binaryLyapunovExponent ex6RemarkA ex6RemarkB (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (4 + Real.sqrt 5) : EReal) :=
  binaryLyapunovExponent_le_erealLog ex6RemarkA ex6RemarkB (by norm_num) (by norm_num)
    (by rw [← ex6RemarkAbsM_def]; exact isLargestPosEigenvalue_ex6RemarkAbsM)

/-- Comparison showing the true `M̄` Perron root `4 + Real.sqrt 5` strictly exceeds the
pathwise growth base `4`. -/
theorem four_lt_four_add_sqrt_five : (4 : ℝ) < 4 + Real.sqrt 5 :=
  lt_add_of_pos_right 4 (Real.sqrt_pos.mpr (by norm_num))

end AbsExpectationConsistency

end Papers.arxiv_2509_18944
