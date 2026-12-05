module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18944.Defs
public import Papers.arxiv_2509_18944.SpectralGrowth

/-!
# Expected Entrywise Max Norm Growth of Random Matrix Products (`arXiv:2509.18944v5`)

This module establishes asymptotic `Θ(μ^n)` and `O(μ^n)` growth rates for the expected entrywise
maximum norm `∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` of i.i.d. random matrix
products over a finite discrete alphabet `κ` and for binary `(A, B, p)` Bernoulli matrix products
following Nabahi and Shpilrain (`arXiv:2509.18944v5`):

1. **General lower bound and nonnegative norm sandwich**:
   * `expected_matrixMaxNorm_lower_bound` proves
     `matrixMaxNorm ((expectationMatrix mats ν) ^ n)` is bounded above by
     `∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` for arbitrary real matrices `mats`
     without sign restrictions via Jensen's inequality (`|E[X]| ≤ E[|X|]`) and the entrywise
     expectation identity `integral_randMatProd_apply_eq_pow`.
   * `expected_matrixMaxNorm_sandwich_of_nonneg` proves that when all factor matrices are entrywise
     nonnegative, `∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` is sandwiched between
     `matrixMaxNorm ((expectationMatrix mats ν) ^ n)` and
     `(|ι| : ℝ) ^ 2 * matrixMaxNorm ((expectationMatrix mats ν) ^ n)`.
2. **Proposition 1(a) — Expectation-matrix growth vs. nonnegative expected max-norm growth**:
   * `matrixMaxNorm_expected_randMatProd_theta` proves for general signed factor matrices that the
     max norm of the entrywise expected product
     `Matrix.of fun i j ↦ ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)` is `Θ(μ^n)` whenever
     `expectationMatrix mats ν` has distinct real eigenvalues, `0 < μ` is an eigenvalue, and every
     real eigenvalue `r` satisfies `|r| ≤ μ`.
   * `expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant` and
     `expected_matrixMaxNorm_theta_of_nonneg` prove for entrywise nonnegative factor matrices on a
     nonempty finite index type that when `expectationMatrix mats ν` has a simple dominant
     eigenvalue `μ` (or distinct real eigenvalues with largest positive eigenvalue `μ`), the
     expected max norm `∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` grows as `Θ(μ^n)`.
   * `expected_matrixMaxNorm_theta_of_pos` proves the strictly positive expectation-matrix case
     without assuming distinct or simple-dominant eigenvalues: when the factor matrices are
     entrywise nonnegative and `expectationMatrix mats ν` has strictly positive entries, the
     expected max norm grows as `Θ(Matrix.perronRoot (expectationMatrix mats ν) ^ n)`.
3. **Proposition 1(b) — Upper bounds for arbitrary signed real matrices**:
   * `expected_matrixMaxNorm_le_card_sq_mul_absExpectation` bounds the expected max norm of
     arbitrary signed random matrix products above by
     `(|ι| : ℝ) ^ 2 * matrixMaxNorm ((absExpectationMatrix mats ν) ^ n)`.
   * `expected_matrixMaxNorm_O_of_abs_of_simple_dominant`,
     `expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`,
     `expected_matrixMaxNorm_O_of_abs_of_pos`, and
     `expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps` prove `O(μ^n)` and
     `O((perronRoot (absExpectationMatrix mats ν) + ε)^n)` upper bounds without sign restrictions
     on the factor matrices.
4. **Binary Bernoulli specializations and concrete `2 × 2` witnesses**:
   * `binary_expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant`,
     `binary_expected_matrixMaxNorm_theta_of_nonneg`, and
     `binary_expected_matrixMaxNorm_theta_of_pos` specialize Proposition 1(a) to binary random
     products `binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` with expectation matrix
     `binaryExpectation p A B = p • A + (1 - p) • B`.
   * `binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant`,
     `binary_expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`,
     `binary_expected_matrixMaxNorm_O_of_abs_of_pos`, and
     `binary_expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps` specialize Proposition
     1(b) to binary signed matrices with `binaryAbsExpectation p A B = p • |A| + (1 - p) • |B|`.
   * `exists_binary_expected_matrixMaxNorm_theta_witness` and
     `exists_signed_binary_expected_matrixMaxNorm_O_witness` verify joint satisfiability on
     Pollicott's concrete `2 × 2` positive matrices `A = [[2, 1], [1, 1]]`, `B = [[3, 1], [2, 1]]`
     (`μ = (7 + √33) / 4`) and on the signed `2 × 2` pair `A = [[-2, 1], [3, 1]]`,
     `B = [[1, 0], [1, 1]]` (`μ = (5 + √17) / 4`).

## Main declarations

* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_lower_bound`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_sandwich_of_nonneg`
* `Papers.arxiv_2509_18944.matrixMaxNorm_expected_randMatProd_theta`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_theta_of_nonneg`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_theta_of_pos`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_theta_of_nonneg`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_theta_of_pos`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_le_card_sq_mul_absExpectation`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_O_of_abs_of_simple_dominant`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_O_of_abs_of_pos`
* `Papers.arxiv_2509_18944.expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_O_of_abs_of_pos`
* `Papers.arxiv_2509_18944.binary_expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps`
* `Papers.arxiv_2509_18944.exists_binary_expected_matrixMaxNorm_theta_witness`
* `Papers.arxiv_2509_18944.exists_signed_binary_expected_matrixMaxNorm_O_witness`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Proposition 1(a)` (`\label{thm1}`, L80-83) and proof (`\label{cut}`, L211-227): `Θ(μ^n)`
    asymptotic growth of the expected largest absolute entry of a random product of `n`
    nonnegative matrices via `M = p A + (1 - p) B`, formalized in
    `binary_expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant` and
    `binary_expected_matrixMaxNorm_theta_of_nonneg` (and for the expectation matrix `E[W_n] = M^n`
    of signed factors in `matrixMaxNorm_expected_randMatProd_theta`).
  * `Proposition 1(b)` (`\label{thm1}`, L84-86) and proof (`\label{cut}`, L211-227): `O(μ^n)`
    upper bound on the expected largest absolute entry of a random product of `n` arbitrary signed
    matrices via `M̄ = p |A| + (1 - p) |B|`, formalized in
    `expected_matrixMaxNorm_le_card_sq_mul_absExpectation`,
    `expected_matrixMaxNorm_O_of_abs_of_simple_dominant`,
    `expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`,
    `expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps`, and their
    `binary_expected_matrixMaxNorm_*` specializations.
  * Strictly positive Perron–Frobenius case (L90-92): application to strictly positive
    expectation matrices via the Perron–Frobenius eigenvalue without requiring distinct
    eigenvalues, formalized in `expected_matrixMaxNorm_theta_of_pos`,
    `binary_expected_matrixMaxNorm_theta_of_pos`, `expected_matrixMaxNorm_O_of_abs_of_pos`, and
    `binary_expected_matrixMaxNorm_O_of_abs_of_pos`.
  * Finite collection generalization (L110): extension from pairs `{A, B}` to arbitrary finite
    collections `{A_1, …, A_k}` of matrices, formalized in
    `expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant`,
    `expected_matrixMaxNorm_theta_of_nonneg`, `expected_matrixMaxNorm_theta_of_pos`,
    `expected_matrixMaxNorm_O_of_abs_of_simple_dominant`,
    `expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues`,
    `expected_matrixMaxNorm_O_of_abs_of_pos`, and
    `expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps`.
  * Signed `2 × 2` example (`\label{growthav1-1}`, L181-200): `A = [[-2, 1], [3, 1]]`,
    `B = [[1, 0], [1, 1]]` at `p = 1 / 2` with `M̄ = [[3/2, 1/2], [2, 1]]` and dominant eigenvalue
    `(5 + √17) / 4`, formalized in `exists_signed_binary_expected_matrixMaxNorm_O_witness`.
  * Pollicott's matrices (`\label{Pollicottmatrices}`, L251-272): concrete `2 × 2` pair
    `A = [[2, 1], [1, 1]]`, `B = [[3, 1], [2, 1]]` at `p = 1 / 2` with largest eigenvalue
    `(7 + √33) / 4`, formalized in `exists_binary_expected_matrixMaxNorm_theta_witness`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

/-! ### 1. General lower bound, nonnegative sandwich, and expected-matrix growth -/

section GeneralAlphabet

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι]

/-- For any finite discrete alphabet `κ`, probability measure `ν` on `κ`, and real matrices
`mats : κ → Matrix ι ι ℝ`, the entrywise max norm of `(expectationMatrix mats ν) ^ n` is bounded
above by the expected entrywise max norm of `randMatProd mats n` under `prodLaw ν`. -/
theorem expected_matrixMaxNorm_lower_bound
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ) :
    matrixMaxNorm ((expectationMatrix mats ν) ^ n) ≤
      ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) := by
  have hnonneg : 0 ≤ ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) :=
    integral_nonneg fun ω ↦ matrixMaxNorm_nonneg (randMatProd mats n ω)
  refine (matrixMaxNorm_le_iff hnonneg).mpr fun i j ↦ ?_
  rw [← integral_randMatProd_apply_eq_pow mats ν n i j]
  calc
    |∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)|
      ≤ ∫ ω, |(randMatProd mats n ω) i j| ∂(prodLaw ν) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) :=
        integral_mono (integrable_randMatProd_apply mats ν n i j).abs
          (integrable_matrixMaxNorm_randMatProd mats ν n)
          fun ω ↦ abs_apply_le_matrixMaxNorm (randMatProd mats n ω) i j

/-- When every factor matrix `mats c` has nonnegative entries, the expected entrywise max norm of
`randMatProd mats n` under `prodLaw ν` is sandwiched between
`matrixMaxNorm ((expectationMatrix mats ν) ^ n)` and
`(Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((expectationMatrix mats ν) ^ n)`. -/
theorem expected_matrixMaxNorm_sandwich_of_nonneg
    {mats : κ → Matrix ι ι ℝ} (ν : Measure κ) [IsProbabilityMeasure ν]
    (hm : ∀ c i j, 0 ≤ mats c i j) (n : ℕ) :
    matrixMaxNorm ((expectationMatrix mats ν) ^ n) ≤
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ∧
      ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
        (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((expectationMatrix mats ν) ^ n) := by
  refine ⟨expected_matrixMaxNorm_lower_bound mats ν n, ?_⟩
  have hint_inner : ∀ i : ι,
      Integrable (fun ω ↦ ∑ j : ι, (randMatProd mats n ω) i j) (prodLaw ν) :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_randMatProd_apply mats ν n i j
  have hint_outer :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (randMatProd mats n ω) i j) (prodLaw ν) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_inner i
  have hpow_nn : ∀ i j, 0 ≤ ((expectationMatrix mats ν) ^ n) i j :=
    Matrix.pow_apply_nonneg (expectationMatrix_nonneg hm) n
  calc
    ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)
      ≤ ∫ ω, (∑ i : ι, ∑ j : ι, (randMatProd mats n ω) i j) ∂(prodLaw ν) :=
        integral_mono (integrable_matrixMaxNorm_randMatProd mats ν n) hint_outer
          fun ω ↦ matrixMaxNorm_nonneg_le_sum (randMatProd_nonneg hm n ω)
    _ = ∑ i : ι, ∫ ω, (∑ j : ι, (randMatProd mats n ω) i j) ∂(prodLaw ν) :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_inner i
    _ = ∑ i : ι, ∑ j : ι, ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_finsetSum Finset.univ fun j _ ↦
          integrable_randMatProd_apply mats ν n i j
    _ = ∑ i : ι, ∑ j : ι, ((expectationMatrix mats ν) ^ n) i j := by
        simp_rw [integral_randMatProd_apply_eq_pow mats ν n]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((expectationMatrix mats ν) ^ n) :=
        sum_le_card_sq_mul_matrixMaxNorm_of_nonneg hpow_nn

/-- For arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ`, if `M = expectationMatrix mats ν`
has distinct real eigenvalues, `0 < μ` is a root of `M.charpoly`, and every real root `r` of
`M.charpoly` satisfies `|r| ≤ μ`, then the entrywise max norm of the expected product matrix
`Matrix.of fun i j ↦ ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)` grows as `Θ(μ ^ n)`. -/
theorem matrixMaxNorm_expected_randMatProd_theta
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hM : HasDistinctRealEigenvalues (expectationMatrix mats ν))
    (hμ_pos : 0 < μ) (hμ_root : (expectationMatrix mats ν).charpoly.IsRoot μ)
    (hle : ∀ r : ℝ, (expectationMatrix mats ν).charpoly.IsRoot r → |r| ≤ μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤
          matrixMaxNorm (Matrix.of fun i j ↦ ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)) ∧
        matrixMaxNorm (Matrix.of fun i j ↦ ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)) ≤
          c₂ * μ ^ n := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ :=
    pow_entryMax_theta_of_hasDistinctRealEigenvalues hM hμ_pos hμ_root hle
  refine ⟨c₁, c₂, hc₁, hc₂, fun n ↦ ?_⟩
  have hmat : (Matrix.of fun i j ↦ ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)) =
      (expectationMatrix mats ν) ^ n := by
    ext i j
    exact integral_randMatProd_apply_eq_pow mats ν n i j
  rw [hmat]
  obtain ⟨⟨i, j, hlow⟩, hhigh⟩ := hbounds n
  exact ⟨hlow.trans (abs_apply_le_matrixMaxNorm _ i j),
    (matrixMaxNorm_le_iff (mul_nonneg hc₂.le (pow_nonneg hμ_pos.le n))).mpr hhigh⟩

end GeneralAlphabet

/-! ### 2. Asymptotic `Θ(μ^n)` expected max-norm bounds for nonnegative factor matrices -/

section NonnegTheta

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma expected_matrixMaxNorm_theta_of_pow_entryMax
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hm : ∀ c i j, 0 ≤ mats c i j) (hμ_nn : 0 ≤ μ)
    (hpow : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, (∃ i j : ι, c₁ * μ ^ n ≤ ((expectationMatrix mats ν) ^ n) i j) ∧
        (∀ i j : ι, ((expectationMatrix mats ν) ^ n) i j ≤ c₂ * μ ^ n)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤ ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ∧
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := hpow
  have hcard_pos : 0 < (Fintype.card ι : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  have hpow_nn : ∀ n i j, 0 ≤ ((expectationMatrix mats ν) ^ n) i j :=
    Matrix.pow_apply_nonneg (expectationMatrix_nonneg hm)
  refine ⟨c₁, (Fintype.card ι : ℝ) ^ 2 * c₂, hc₁, mul_pos hcard_pos hc₂, fun n ↦ ?_⟩
  obtain ⟨⟨i, j, hlow⟩, hhigh⟩ := hbounds n
  obtain ⟨hsand_low, hsand_high⟩ := expected_matrixMaxNorm_sandwich_of_nonneg ν hm n
  refine ⟨?_, ?_⟩
  · exact (hlow.trans ((le_abs_self _).trans (abs_apply_le_matrixMaxNorm _ i j))).trans hsand_low
  · have hmax_le : matrixMaxNorm ((expectationMatrix mats ν) ^ n) ≤ c₂ * μ ^ n := by
      refine (matrixMaxNorm_le_iff (mul_nonneg hc₂.le (pow_nonneg hμ_nn n))).mpr fun a b ↦ ?_
      rw [abs_of_nonneg (hpow_nn n a b)]
      exact hhigh a b
    calc
      ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)
        ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((expectationMatrix mats ν) ^ n) := hsand_high
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * (c₂ * μ ^ n) :=
          mul_le_mul_of_nonneg_left hmax_le hcard_pos.le
      _ = ((Fintype.card ι : ℝ) ^ 2 * c₂) * μ ^ n := (mul_assoc _ _ _).symm

/-- For entrywise nonnegative factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index
type `ι`, if `expectationMatrix mats ν` has distinct real eigenvalues and largest positive
eigenvalue `μ`, then the expected entrywise max norm
`∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` grows as `Θ(μ ^ n)`. -/
theorem expected_matrixMaxNorm_theta_of_nonneg
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hM : HasDistinctRealEigenvalues (expectationMatrix mats ν))
    (hμ : IsLargestPosEigenvalue (expectationMatrix mats ν) μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤ ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ∧
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n :=
  expected_matrixMaxNorm_theta_of_pow_entryMax hm (isLargestPosEigenvalue_iff.mp hμ).1.le
    (pow_entryMax_theta_of_nonneg (expectationMatrix_nonneg hm) hM hμ)

/-- For entrywise nonnegative factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index
type `ι` whose expectation matrix `expectationMatrix mats ν` has strictly positive entries (without
assuming distinct eigenvalues), the expected entrywise max norm
`∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` grows as
`Θ(Matrix.perronRoot (expectationMatrix mats ν) ^ n)`. -/
theorem expected_matrixMaxNorm_theta_of_pos
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν]
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hpos : ∀ i j, 0 < (expectationMatrix mats ν) i j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * Matrix.perronRoot (expectationMatrix mats ν) ^ n ≤
          ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ∧
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
          c₂ * Matrix.perronRoot (expectationMatrix mats ν) ^ n :=
  expected_matrixMaxNorm_theta_of_pow_entryMax hm (Matrix.perronRoot_nonneg _)
    (pow_entryMax_theta_of_pos hpos)

/-- For entrywise nonnegative factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index
type `ι`, if `μ` is a simple dominant eigenvalue of `expectationMatrix mats ν` (without assuming
distinct eigenvalues on the remaining spectrum), then the expected entrywise max norm
`∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` grows as `Θ(μ ^ n)`. -/
theorem expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hμ : IsSimpleDominantEigenvalue (expectationMatrix mats ν) μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤ ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ∧
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n :=
  expected_matrixMaxNorm_theta_of_pow_entryMax hm hμ.1.le
    (pow_entryMax_theta_of_nonneg_of_simple_dominant (expectationMatrix_nonneg hm) hμ)

end NonnegTheta

/-! ### 3. Binary `(A, B, p)` Bernoulli specializations -/

section BinarySpecialization

private lemma boolMatChoice_nonneg {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ b i j, 0 ≤ boolMatChoice A B b i j
  | true, i, j => by simpa only [boolMatChoice_true] using hA i j
  | false, i, j => by simpa only [boolMatChoice_false] using hB i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For entrywise nonnegative matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι`
and `p ∈ [0, 1]`, if `binaryExpectation p A B = p • A + (1 - p) • B` has distinct real eigenvalues
and largest positive eigenvalue `μ`, then the expected entrywise max norm of `binaryRandMatProd A B`
under `binaryProdLaw p hp0 hp1` grows as `Θ(μ ^ n)`. -/
theorem binary_expected_matrixMaxNorm_theta_of_nonneg
    {A B : Matrix ι ι ℝ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hM : HasDistinctRealEigenvalues (binaryExpectation p A B))
    (hμ : IsLargestPosEigenvalue (binaryExpectation p A B) μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * μ ^ n := by
  have hexp : expectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryExpectation p A B :=
    expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  rw [← hexp] at hM hμ
  simpa only [binaryRandMatProd_def, binaryProdLaw_def] using
    expected_matrixMaxNorm_theta_of_nonneg (boolMatChoice_nonneg hA hB) hM hμ

/-- For entrywise nonnegative matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι`
and `p ∈ [0, 1]`, if `binaryExpectation p A B = p • A + (1 - p) • B` has strictly positive entries
(without assuming distinct eigenvalues), then the expected entrywise max norm of
`binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` grows as
`Θ(Matrix.perronRoot (binaryExpectation p A B) ^ n)`. -/
theorem binary_expected_matrixMaxNorm_theta_of_pos
    {A B : Matrix ι ι ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < (binaryExpectation p A B) i j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * Matrix.perronRoot (binaryExpectation p A B) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * Matrix.perronRoot (binaryExpectation p A B) ^ n := by
  have hexp : expectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryExpectation p A B :=
    expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  have hpos' : ∀ i j, 0 < expectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) i j := by
    simpa only [hexp] using hpos
  simpa only [binaryRandMatProd_def, binaryProdLaw_def, hexp] using
    expected_matrixMaxNorm_theta_of_pos (boolMatChoice_nonneg hA hB) hpos'

/-- For entrywise nonnegative matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι`
and `p ∈ [0, 1]`, if `μ` is a simple dominant eigenvalue of `binaryExpectation p A B`, then the
expected entrywise max norm of `binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` grows as
`Θ(μ ^ n)`. -/
theorem binary_expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant
    {A B : Matrix ι ι ℝ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hμ : IsSimpleDominantEigenvalue (binaryExpectation p A B) μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * μ ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * μ ^ n := by
  have hexp : expectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryExpectation p A B :=
    expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  rw [← hexp] at hμ
  simpa only [binaryRandMatProd_def, binaryProdLaw_def] using
    expected_matrixMaxNorm_theta_of_nonneg_of_simple_dominant (boolMatChoice_nonneg hA hB) hμ

end BinarySpecialization

/-! ### 4. Concrete `2 × 2` positive-matrix non-vacuity witness -/

/-- Joint satisfiability and non-vacuity witness for `binary_expected_matrixMaxNorm_theta_of_nonneg`
on Pollicott's concrete invertible `2 × 2` positive matrices `A = [[2, 1], [1, 1]]` and
`B = [[3, 1], [2, 1]]` with `p = 1 / 2` and largest positive eigenvalue `μ = (7 + √33) / 4`. -/
theorem exists_binary_expected_matrixMaxNorm_theta_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (p μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      A ≠ B ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∀ i j, 0 < A i j) ∧ (∀ i j, 0 < B i j) ∧
      p = 1 / 2 ∧ μ = (7 + Real.sqrt 33) / 4 ∧
      HasDistinctRealEigenvalues (binaryExpectation p A B) ∧
      IsLargestPosEigenvalue (binaryExpectation p A B) μ ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ n : ℕ,
          c₁ * μ ^ n ≤
            ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ∧
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
            c₂ * μ ^ n := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then 2 else 1)
  let p : ℝ := 1 / 2
  let μ : ℝ := (7 + Real.sqrt 33) / 4
  have hp0 : 0 ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  have hA_pos : ∀ i j, 0 < A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hB_pos : ∀ i j, 0 < B i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hAB_ne : A ≠ B := by
    intro h
    have h00 : A 0 0 = B 0 0 := congrFun (congrFun h 0) 0
    norm_num [A, B] at h00
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [B]
  set M : Matrix (Fin 2) (Fin 2) ℝ := binaryExpectation p A B
  have hM00 : M 0 0 = 5 / 2 := by norm_num [M, binaryExpectation_apply, p, A, B]
  have hM01 : M 0 1 = 1 := by norm_num [M, binaryExpectation_apply, p, A, B]
  have hM10 : M 1 0 = 3 / 2 := by norm_num [M, binaryExpectation_apply, p, A, B]
  have hM11 : M 1 1 = 1 := by norm_num [M, binaryExpectation_apply, p, A, B]
  have hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    rw [hM00, hM01, hM10, hM11]
    norm_num
  have hM_dist : HasDistinctRealEigenvalues M :=
    hasDistinctRealEigenvalues_fin_two_of_disc_pos M hdisc
  have hsqrt_pos : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    linarith
  let ν₂ : ℝ := (7 - Real.sqrt 33) / 4
  have hroot_iff : ∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂ := by
    intro r
    rw [Polynomial.IsRoot.def, charpoly_fin_two M, hM00, hM01, hM10, hM11]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hfac : r ^ 2 - (5 / 2 + 1) * r + (5 / 2 * 1 - 1 * (3 / 2)) = (r - μ) * (r - ν₂) := by
      calc
        r ^ 2 - (5 / 2 + 1) * r + (5 / 2 * 1 - 1 * (3 / 2))
          = r ^ 2 - (7 / 2) * r + (49 - 33) / 16 := by ring
        _ = r ^ 2 - (7 / 2) * r + (49 - Real.sqrt 33 ^ 2) / 16 := by rw [hsqrt_sq]
        _ = (r - μ) * (r - ν₂) := by dsimp only [μ, ν₂]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hM_largest : IsLargestPosEigenvalue M μ := by
    rw [isLargestPosEigenvalue_iff]
    refine ⟨hμ_pos, (hroot_iff μ).mpr (Or.inl rfl), fun r hr ↦ ?_⟩
    rcases (hroot_iff r).mp hr with rfl | rfl
    · exact le_rfl
    · dsimp only [μ, ν₂]
      linarith
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ (hA_pos i j).le
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hB_pos i j).le
  exact ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_pos, hB_pos, rfl, rfl,
    hM_dist, hM_largest,
    binary_expected_matrixMaxNorm_theta_of_nonneg hp0 hp1 hA_nn hB_nn hM_dist hM_largest⟩

/-! ### 5. Upper bounds for arbitrary signed matrices via `absExpectationMatrix` -/

section AbsExpectationUpperBound

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι]

/-- For arbitrary real matrices `mats : κ → Matrix ι ι ℝ` without sign restrictions, the expected
entrywise max norm of `randMatProd mats n` under `prodLaw ν` is bounded above by
`(Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((absExpectationMatrix mats ν) ^ n)`. -/
theorem expected_matrixMaxNorm_le_card_sq_mul_absExpectation
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
      (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((absExpectationMatrix mats ν) ^ n) := by
  have hle : ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
      ∫ ω, matrixMaxNorm (randMatProd (fun c ↦ absMatrix (mats c)) n ω) ∂(prodLaw ν) :=
    integral_mono
      (integrable_matrixMaxNorm_randMatProd mats ν n)
      (integrable_matrixMaxNorm_randMatProd (fun c ↦ absMatrix (mats c)) ν n)
      (fun ω ↦ matrixMaxNorm_randMatProd_le_abs mats n ω)
  have hsand := (expected_matrixMaxNorm_sandwich_of_nonneg ν
    (fun c i j ↦ absMatrix_nonneg (mats c) i j) n).2
  rw [← absExpectationMatrix_def] at hsand
  exact hle.trans hsand

private lemma expected_matrixMaxNorm_O_of_abs_pow_entryMax
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hμ_nn : 0 ≤ μ)
    (hpow : ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∀ i j : ι, |((absExpectationMatrix mats ν) ^ n) i j| ≤ c₂ * μ ^ n) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n := by
  obtain ⟨c₂, hc₂_pos, hupper⟩ := hpow
  let K : ℝ := 1 + (Fintype.card ι : ℝ) ^ 2
  have hK_pos : 0 < K := by positivity
  refine ⟨K * c₂, mul_pos hK_pos hc₂_pos, fun n ↦ ?_⟩
  have hmax_le : matrixMaxNorm ((absExpectationMatrix mats ν) ^ n) ≤ c₂ * μ ^ n :=
    (matrixMaxNorm_le_iff (mul_nonneg hc₂_pos.le (pow_nonneg hμ_nn n))).mpr (hupper n)
  calc
    ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)
      ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm ((absExpectationMatrix mats ν) ^ n) :=
        expected_matrixMaxNorm_le_card_sq_mul_absExpectation mats ν n
    _ ≤ K * (c₂ * μ ^ n) := by
        refine mul_le_mul (by linarith [sq_nonneg (Fintype.card ι : ℝ)]) hmax_le
          (matrixMaxNorm_nonneg _) hK_pos.le
    _ = (K * c₂) * μ ^ n := (mul_assoc _ _ _).symm

/-- For arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ` without sign restrictions, if `μ`
is a simple dominant eigenvalue of `absExpectationMatrix mats ν`, then
`∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` is `O(μ ^ n)`. -/
theorem expected_matrixMaxNorm_O_of_abs_of_simple_dominant
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hμ : IsSimpleDominantEigenvalue (absExpectationMatrix mats ν) μ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n :=
  expected_matrixMaxNorm_O_of_abs_pow_entryMax hμ.1.le (pow_entryMax_O_of_simple_dominant hμ)

/-- For arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type
`ι` without sign restrictions, if `absExpectationMatrix mats ν` has distinct real eigenvalues with
largest positive eigenvalue `μ`, then `∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` is
`O(μ ^ n)`. -/
theorem expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues [Nonempty ι]
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hM : HasDistinctRealEigenvalues (absExpectationMatrix mats ν))
    (hμ : IsLargestPosEigenvalue (absExpectationMatrix mats ν) μ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n := by
  have hle :=
    (abs_root_le_of_nonneg_of_isLargestPosEigenvalue (absExpectationMatrix_nonneg mats ν) hμ).2
  obtain ⟨_, c₂, _, hc₂, hbounds⟩ :=
    pow_entryMax_theta_of_hasDistinctRealEigenvalues hM hμ.1 hμ.2.1 hle
  exact expected_matrixMaxNorm_O_of_abs_pow_entryMax hμ.1.le ⟨c₂, hc₂, fun n ↦ (hbounds n).2⟩

/-- For arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type
`ι` without sign restrictions, if `absExpectationMatrix mats ν` has strictly positive entries
(without assuming distinct eigenvalues), then
`∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)` is
`O(Matrix.perronRoot (absExpectationMatrix mats ν) ^ n)`. -/
theorem expected_matrixMaxNorm_O_of_abs_of_pos [Nonempty ι]
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν]
    (hpos : ∀ i j, 0 < (absExpectationMatrix mats ν) i j) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
          c₂ * Matrix.perronRoot (absExpectationMatrix mats ν) ^ n := by
  obtain ⟨_, c₂, _, hc₂, hbounds⟩ := pow_entryMax_theta_of_pos hpos
  refine expected_matrixMaxNorm_O_of_abs_pow_entryMax (Matrix.perronRoot_nonneg _)
    ⟨c₂, hc₂, fun n i j ↦ ?_⟩
  rw [abs_of_nonneg (Matrix.pow_apply_nonneg (absExpectationMatrix_nonneg mats ν) n i j)]
  exact (hbounds n).2 i j

/-- For arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ` without sign or spectral
simplicity assumptions and any `ε > 0`, the expected entrywise max norm of `randMatProd mats n`
under `prodLaw ν` is `O((Matrix.perronRoot (absExpectationMatrix mats ν) + ε) ^ n)`. -/
theorem expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps
    {mats : κ → Matrix ι ι ℝ} {ν : Measure κ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤
          c₂ * (Matrix.perronRoot (absExpectationMatrix mats ν) + ε) ^ n :=
  expected_matrixMaxNorm_O_of_abs_pow_entryMax (add_nonneg (Matrix.perronRoot_nonneg _) hε.le)
    (pow_entryMax_le_const_mul_perronRoot_add_eps hε)

end AbsExpectationUpperBound

/-! ### 6. Binary `(A, B, p)` upper bounds for arbitrary signed real matrices -/

section BinaryAbsExpectationUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For arbitrary real matrices `A, B : Matrix ι ι ℝ` without sign restrictions and `p ∈ [0, 1]`,
if `μ` is a simple dominant eigenvalue of `binaryAbsExpectation p A B = p • |A| + (1 - p) • |B|`,
then the expected entrywise max norm of `binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` is
`O(μ ^ n)`. -/
theorem binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant
    {A B : Matrix ι ι ℝ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : IsSimpleDominantEigenvalue (binaryAbsExpectation p A B) μ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * μ ^ n := by
  have hexp : absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryAbsExpectation p A B :=
    absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  rw [← hexp] at hμ
  simpa only [binaryRandMatProd_def, binaryProdLaw_def] using
    expected_matrixMaxNorm_O_of_abs_of_simple_dominant hμ

/-- For arbitrary real matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι` without
sign restrictions and `p ∈ [0, 1]`, if `binaryAbsExpectation p A B` has distinct real eigenvalues
and largest positive eigenvalue `μ`, then the expected entrywise max norm of
`binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` is `O(μ ^ n)`. -/
theorem binary_expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues [Nonempty ι]
    {A B : Matrix ι ι ℝ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : HasDistinctRealEigenvalues (binaryAbsExpectation p A B))
    (hμ : IsLargestPosEigenvalue (binaryAbsExpectation p A B) μ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * μ ^ n := by
  have hexp : absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryAbsExpectation p A B :=
    absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  rw [← hexp] at hM hμ
  simpa only [binaryRandMatProd_def, binaryProdLaw_def] using
    expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues hM hμ

/-- For arbitrary real matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι` without
sign restrictions and `p ∈ [0, 1]`, if `binaryAbsExpectation p A B` has strictly positive entries
(without assuming distinct eigenvalues), then the expected entrywise max norm of
`binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` is
`O(Matrix.perronRoot (binaryAbsExpectation p A B) ^ n)`. -/
theorem binary_expected_matrixMaxNorm_O_of_abs_of_pos [Nonempty ι]
    {A B : Matrix ι ι ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpos : ∀ i j, 0 < (binaryAbsExpectation p A B) i j) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * Matrix.perronRoot (binaryAbsExpectation p A B) ^ n := by
  have hexp : absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryAbsExpectation p A B :=
    absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  have hpos' :
      ∀ i j, 0 < absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) i j := by
    simpa only [hexp] using hpos
  simpa only [binaryRandMatProd_def, binaryProdLaw_def, hexp] using
    expected_matrixMaxNorm_O_of_abs_of_pos hpos'

/-- For arbitrary real matrices `A, B : Matrix ι ι ℝ` without sign or spectral simplicity
assumptions, `p ∈ [0, 1]`, and `ε > 0`, the expected entrywise max norm of
`binaryRandMatProd A B` under `binaryProdLaw p hp0 hp1` is
`O((Matrix.perronRoot (binaryAbsExpectation p A B) + ε) ^ n)`. -/
theorem binary_expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps
    {A B : Matrix ι ι ℝ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
          c₂ * (Matrix.perronRoot (binaryAbsExpectation p A B) + ε) ^ n := by
  have hexp : absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryAbsExpectation p A B :=
    absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1
  simpa only [binaryRandMatProd_def, binaryProdLaw_def, hexp] using
    expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps
      (mats := boolMatChoice A B) (ν := binaryLaw p hp0 hp1) hε

end BinaryAbsExpectationUpperBound

/-! ### 7. Concrete `2 × 2` signed-matrix non-vacuity witness -/

/-- Joint satisfiability and non-vacuity witness for
`binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant` on the concrete invertible `2 × 2`
signed matrices `A = [[-2, 1], [3, 1]]` and `B = [[1, 0], [1, 1]]` with `p = 1 / 2` and simple
dominant eigenvalue `μ = (5 + √17) / 4` of `binaryAbsExpectation p A B = [[3/2, 1/2], [2, 1]]`.
-/
theorem exists_signed_binary_expected_matrixMaxNorm_O_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (p μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      A ≠ B ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∃ i j, A i j < 0) ∧
      p = 1 / 2 ∧ μ = (5 + Real.sqrt 17) / 4 ∧
      IsSimpleDominantEigenvalue (binaryAbsExpectation p A B) μ ∧
      ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ n : ℕ,
          ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤
            c₂ * μ ^ n := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then 3 else 1)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1
  let p : ℝ := 1 / 2
  let μ : ℝ := (5 + Real.sqrt 17) / 4
  have hp0 : 0 ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  have hA_neg : ∃ i j, A i j < 0 := ⟨0, 0, by norm_num [A]⟩
  have hAB_ne : A ≠ B := by
    intro h
    have h00 : A 0 0 = B 0 0 := congrFun (congrFun h 0) 0
    norm_num [A, B] at h00
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [B]
  set M : Matrix (Fin 2) (Fin 2) ℝ := binaryAbsExpectation p A B
  have hM00 : M 0 0 = 3 / 2 := by norm_num [M, binaryAbsExpectation_apply, p, A, B]
  have hM01 : M 0 1 = 1 / 2 := by norm_num [M, binaryAbsExpectation_apply, p, A, B]
  have hM10 : M 1 0 = 2 := by norm_num [M, binaryAbsExpectation_apply, p, A, B]
  have hM11 : M 1 1 = 1 := by norm_num [M, binaryAbsExpectation_apply, p, A, B]
  have hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    rw [hM00, hM01, hM10, hM11]
    norm_num
  have hM_dist : HasDistinctRealEigenvalues M :=
    hasDistinctRealEigenvalues_fin_two_of_disc_pos M hdisc
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    linarith
  let ν₂ : ℝ := (5 - Real.sqrt 17) / 4
  have hroot_iff : ∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂ := by
    intro r
    rw [Polynomial.IsRoot.def, charpoly_fin_two M, hM00, hM01, hM10, hM11]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hfac :
        r ^ 2 - (3 / 2 + 1) * r + (3 / 2 * 1 - 1 / 2 * 2) = (r - μ) * (r - ν₂) := by
      calc
        r ^ 2 - (3 / 2 + 1) * r + (3 / 2 * 1 - 1 / 2 * 2)
          = r ^ 2 - (5 / 2) * r + (25 - 17) / 16 := by ring
        _ = r ^ 2 - (5 / 2) * r + (25 - Real.sqrt 17 ^ 2) / 16 := by rw [hsqrt_sq]
        _ = (r - μ) * (r - ν₂) := by dsimp only [μ, ν₂]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hM_largest : IsLargestPosEigenvalue M μ := by
    rw [isLargestPosEigenvalue_iff]
    refine ⟨hμ_pos, (hroot_iff μ).mpr (Or.inl rfl), fun r hr ↦ ?_⟩
    rcases (hroot_iff r).mp hr with rfl | rfl
    · exact le_rfl
    · dsimp only [μ, ν₂]
      linarith
  have hM_simple : IsSimpleDominantEigenvalue M μ := by
    refine hasDistinctRealEigenvalues_unique_largest_implies_simple_dominant hM_dist hM_largest ?_
    intro r hr hne
    rcases (hroot_iff r).mp hr with rfl | rfl
    · exact (hne rfl).elim
    · exact abs_lt.mpr ⟨by dsimp only [μ, ν₂]; linarith, by dsimp only [μ, ν₂]; linarith⟩
  exact ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_neg, rfl, rfl, hM_simple,
    binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant hp0 hp1 hM_simple⟩

end Papers.arxiv_2509_18944
