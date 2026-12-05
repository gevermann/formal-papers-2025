module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2510_02156.SpectralErrorCore

import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Rank-Deficient Error-Bound Audit, Subspace Contraction, and Markov Expectation for ROR-BK

This module formalizes under standard Lean axioms the audit and sharp repairs of the
regularized block error bound (`\label{thm:err_bound}`, `\label{ew:errbound3}`) on top of
`SpectralErrorCore`:

1. **Concrete rank-deficient counterexamples**:
   `not_err_bound_rank_deficient_fin_two` and `not_expected_err_bound_rank_deficient_fin_two` on a
   consistent nonsingular high-condition `2 × 2` system (`κ₂(A) = 1000`) partitioned into `2`
   contiguous `1`-row blocks starting at `x₀ = 0`, showing that kernel modes of underdetermined
   blocks remain uncontracted in a single step and in `1`-step `orthogonalityPMF` expectation.
2. **Row-space and full-column-rank repairs**:
   `norm_regBlockStep_sub_le_of_mem_range_transpose`, `norm_regBlockStep_sub_le_of_injective`,
   and the `t`-step Markov expectation bound `expected_norm_regBlockIter_sub_le_of_injective` for
   `regBlockMarkovPMF`.
3. **Arbitrary-rank orthogonal error decomposition & unconditional expected contraction**:
   `proj_ker_regBlockStep_sub_eq`, `norm_proj_range_regBlockStep_sub_le`,
   `norm_regBlockStep_sub_sq_le_pythagorean`, `norm_regBlockStep_sub_le`, and exponential `L²` and
   `L¹` decay (`expected_norm_sq_regBlockIter_sub_le`, `expected_norm_regBlockIter_sub_le`) with
   strictly positive contraction rate `expectedContractionRate` under `orthogonalityPMF`.

## Main declarations

- `Papers.«arxiv-2510.02156».not_err_bound_rank_deficient_fin_two`,
  `Papers.«arxiv-2510.02156».not_expected_err_bound_rank_deficient_fin_two`.
- `Papers.«arxiv-2510.02156».regBlockMarkovPMF`,
  `Papers.«arxiv-2510.02156».norm_regBlockStep_sub_le_of_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».norm_regBlockStep_sub_le_of_injective`,
  `Papers.«arxiv-2510.02156».expected_norm_regBlockIter_sub_le_of_injective`.
- `Papers.«arxiv-2510.02156».proj_ker_regBlockStep_sub_eq`,
  `Papers.«arxiv-2510.02156».norm_proj_range_regBlockStep_sub_le`,
  `Papers.«arxiv-2510.02156».norm_regBlockStep_sub_sq_le_pythagorean`,
  `Papers.«arxiv-2510.02156».norm_regBlockStep_sub_le`.
- `Papers.«arxiv-2510.02156».expectedContractionMatrix`,
  `Papers.«arxiv-2510.02156».expectedContractionRate`,
  `Papers.«arxiv-2510.02156».expectedContractionRate_pos`,
  `Papers.«arxiv-2510.02156».expected_norm_sq_regBlockIter_sub_le`,
  `Papers.«arxiv-2510.02156».expected_norm_regBlockIter_sub_le`.

## Source correspondence

- `manuscript.tex`, Section 2 (`\label{sec:methods}`),
  `\label{thm:err_bound}` and `\label{ew:errbound3}` (lines 261–302).

## Formalization notes

- In `\label{thm:err_bound}` and `\label{ew:errbound3}` (lines 261–302 of `arXiv:2510.02156`),
  the deterministic contraction bound
  `‖x_{t+1} - x_⋆‖₂ ≤ (λ̃ / (λ_min⁺(A_τᵀ A_τ) + λ̃)) ‖x_t - x_⋆‖₂` and its `t`-step expectation
  counterpart `𝔼[‖x_t - x_⋆‖₂] ≤ (λ̃ / (λ_min^block + λ̃))^t 𝔼[‖x_0 - x_⋆‖₂]` omit a
  full-column-rank block hypothesis (or restriction to `range(A_τᵀ)`): when `A_τ` has nontrivial
  kernel (for instance, contiguous row blocks of size `r < n`), the resolvent
  `λ̃ (A_τᵀ A_τ + λ̃ I_n)⁻¹` acts as the identity on `ker(A_τ)` with eigenvalue `1` rather than
  `λ̃ / (λ_min⁺(A_τᵀ A_τ) + λ̃)`. Both bounds fail on a consistent nonsingular `2 × 2` system with
  condition number `1000` partitioned into `2` contiguous `1`-row blocks starting at `x_0 = 0`
  (`not_err_bound_rank_deficient_fin_two`, `not_expected_err_bound_rank_deficient_fin_two`). The
  claimed bounds hold verbatim when `x_t - x_⋆ ∈ range(A_τᵀ)` or when every block `A_τ` has full
  column rank (`norm_regBlockStep_sub_le_of_mem_range_transpose`,
  `norm_regBlockStep_sub_le_of_injective`, `expected_norm_regBlockIter_sub_le_of_injective`), and
  for general rank-deficient blocks that cover the rows of `A`, iterates initialized in `range(Aᵀ)`
  contract exponentially in expectation with strictly positive rate `expectedContractionRate`
  (`expected_norm_sq_regBlockIter_sub_le`, `expected_norm_regBlockIter_sub_le`).
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace

section CounterexamplesFinTwo

private lemma finTwo_illConditioned_setup :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ι := contiguousBlockEmbed 2 2
    IsUnit A ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧
      b ≠ 0 ∧
      minNormSol A b = WithLp.toLp 2 ![1, 1000] ∧
      (∀ t : Fin 2, blockCentroid A (ι t) ≠ 0) ∧
      (A.rowSubmatrix (ι 0))ᵀ * A.rowSubmatrix (ι 0) = Matrix.diagonal ![1, 0] ∧
      (A.rowSubmatrix (ι 1))ᵀ * A.rowSubmatrix (ι 1) =
        Matrix.diagonal ![0, (1000000 : ℝ)⁻¹] ∧
      minPosEigenvalue ((A.rowSubmatrix (ι 0))ᵀ * A.rowSubmatrix (ι 0)) = 1 ∧
      minPosEigenvalue ((A.rowSubmatrix (ι 1))ᵀ * A.rowSubmatrix (ι 1)) = (1000000 : ℝ)⁻¹ ∧
      minBlockEigenvalue A ι = (1000000 : ℝ)⁻¹ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1000]
  let ι := contiguousBlockEmbed 2 2
  have hA_unit : IsUnit A := by
    refine ⟨⟨A, Matrix.diagonal ![1, 1000], ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAx_star : A.toEuclideanLin x_star = b := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [A, b, x_star, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp [b] at h00
  have hx_mem : x_star ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    refine ⟨WithLp.toLp 2 ![1, 1000000], WithLp.ofLp_injective 2 ?_⟩
    ext i; fin_cases i <;>
      simp [A, x_star, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; norm_num
  have hminSol : minNormSol A b = x_star :=
    (eq_minNormSol_of_toEuclideanLin_eq_of_mem_range_transpose hAx_star hx_mem).symm
  have hblk0 : contiguousBlockFinset 2 2 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_contiguousBlockFinset_iff]
  have hblk1 : contiguousBlockFinset 2 2 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_contiguousBlockFinset_iff]
  have hcent : ∀ t : Fin 2, blockCentroid A (ι t) ≠ 0 := by
    intro t h0
    fin_cases t
    · have h := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
      rw [blockCentroid_apply] at h
      have h0_eq :
          (∑ x : ↥(contiguousBlockFinset 2 2 0), A (ι 0 x) 0) =
            ∑ x ∈ contiguousBlockFinset 2 2 0, A x 0 := by
        rw [Finset.univ_eq_attach]
        simpa [ι, contiguousBlockEmbed_apply] using
          Finset.sum_attach (contiguousBlockFinset 2 2 0) (fun x ↦ A x 0)
      change (∑ x : ↥(contiguousBlockFinset 2 2 0), A (ι 0 x) 0) = 0 at h
      rw [h0_eq, hblk0, Finset.sum_singleton] at h
      simp [A] at h
    · have h := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 1
      rw [blockCentroid_apply] at h
      have h1_eq :
          (∑ x : ↥(contiguousBlockFinset 2 2 1), A (ι 1 x) 1) =
            ∑ x ∈ contiguousBlockFinset 2 2 1, A x 1 := by
        rw [Finset.univ_eq_attach]
        simpa [ι, contiguousBlockEmbed_apply] using
          Finset.sum_attach (contiguousBlockFinset 2 2 1) (fun x ↦ A x 1)
      change (∑ x : ↥(contiguousBlockFinset 2 2 1), A (ι 1 x) 1) = 0 at h
      rw [h1_eq, hblk1, Finset.sum_singleton] at h
      simp [A] at h
  have hG0 : (A.rowSubmatrix (ι 0))ᵀ * A.rowSubmatrix (ι 0) = Matrix.diagonal ![1, 0] := by
    ext i j
    rw [Matrix.mul_apply, Finset.univ_eq_attach]
    simp only [Matrix.transpose_apply, Matrix.rowSubmatrix_apply]
    have hs :
        (∑ x ∈ (contiguousBlockFinset 2 2 0).attach, A (ι 0 x) i * A (ι 0 x) j) =
          ∑ x ∈ contiguousBlockFinset 2 2 0, A x i * A x j := by
      simpa [ι, contiguousBlockEmbed_apply] using
        Finset.sum_attach (contiguousBlockFinset 2 2 0) (fun x ↦ A x i * A x j)
    change (∑ x ∈ (contiguousBlockFinset 2 2 0).attach, A (ι 0 x) i * A (ι 0 x) j) = _
    rw [hs, hblk0, Finset.sum_singleton]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hG1 : (A.rowSubmatrix (ι 1))ᵀ * A.rowSubmatrix (ι 1) =
      Matrix.diagonal ![0, (1000000 : ℝ)⁻¹] := by
    ext i j
    rw [Matrix.mul_apply, Finset.univ_eq_attach]
    simp only [Matrix.transpose_apply, Matrix.rowSubmatrix_apply]
    have hs :
        (∑ x ∈ (contiguousBlockFinset 2 2 1).attach, A (ι 1 x) i * A (ι 1 x) j) =
          ∑ x ∈ contiguousBlockFinset 2 2 1, A x i * A x j := by
      simpa [ι, contiguousBlockEmbed_apply] using
        Finset.sum_attach (contiguousBlockFinset 2 2 1) (fun x ↦ A x i * A x j)
    change (∑ x ∈ (contiguousBlockFinset 2 2 1).attach, A (ι 1 x) i * A (ι 1 x) j) = _
    rw [hs, hblk1, Finset.sum_singleton]
    fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have heig0 : minPosEigenvalue ((A.rowSubmatrix (ι 0))ᵀ * A.rowSubmatrix (ι 0)) = 1 := by
    rw [hG0, minPosEigenvalue_def]
    have hset : {μ : ℝ |
        Module.End.HasEigenvalue (Matrix.diagonal ![(1 : ℝ), 0]).toEuclideanLin μ ∧ μ ≠ 0} =
        {1} := by
      ext μ
      rw [Set.mem_ofPred_eq, hasEigenvalue_diagonal_toEuclideanLin_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨i, hi⟩, hne⟩ ↦ ?_, fun hμ ↦ ⟨⟨0, by simp [hμ]⟩, by norm_num [hμ]⟩⟩
      fin_cases i
      · exact hi.symm
      · exfalso; exact hne (by simpa using hi.symm)
    rw [hset, csInf_singleton]
  have heig1 : minPosEigenvalue ((A.rowSubmatrix (ι 1))ᵀ * A.rowSubmatrix (ι 1)) =
      (1000000 : ℝ)⁻¹ := by
    rw [hG1, minPosEigenvalue_def]
    have hset : {μ : ℝ |
        Module.End.HasEigenvalue (Matrix.diagonal ![(0 : ℝ), (1000000 : ℝ)⁻¹]).toEuclideanLin μ ∧
          μ ≠ 0} = {(1000000 : ℝ)⁻¹} := by
      ext μ
      rw [Set.mem_ofPred_eq, hasEigenvalue_diagonal_toEuclideanLin_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨i, hi⟩, hne⟩ ↦ ?_, fun hμ ↦ ⟨⟨1, by simp [hμ]⟩, by norm_num [hμ]⟩⟩
      fin_cases i
      · exfalso; exact hne (by simpa using hi.symm)
      · exact hi.symm
    rw [hset, csInf_singleton]
  have hminBlk : minBlockEigenvalue A ι = (1000000 : ℝ)⁻¹ := by
    have hLeast := isLeast_minBlockEigenvalue A ι
    refine hLeast.unique ⟨⟨1, heig1⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · dsimp; rw [heig0]; norm_num
    · dsimp; rw [heig1]
  exact ⟨hA_unit, ⟨x_star, hAx_star⟩, hb_ne, hminSol, hcent, hG0, hG1, heig0, heig1, hminBlk⟩

/-- **Disproof of unconditional deterministic single-block contraction on underdetermined blocks**:
on the consistent nonsingular ill-conditioned `2 × 2` system `A = diag(1, 1000⁻¹)`, `b = (1, 1)`,
`x₀ = 0 ∈ range(Aᵀ)`, `lam = 1 / 2 > 0`, partitioned into `2` contiguous `1`-row blocks with
nonzero centroids, the update on block `0` strictly violates
`‖x₁ - x_⋆‖ ≤ (lam / (minPosEigenvalue (A₀ᵀ A₀) + lam)) * ‖x₀ - x_⋆‖`. -/
theorem not_err_bound_rank_deficient_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 1 / 2
    let ι := contiguousBlockEmbed 2 2
    IsUnit A ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧
      b ≠ 0 ∧
      x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      0 < lam ∧
      (∀ t : Fin 2, blockCentroid A (ι t) ≠ 0) ∧
      ¬ (‖regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ - minNormSol A b‖ ≤
          (lam / (minPosEigenvalue ((A.rowSubmatrix (ι 0))ᵀ * A.rowSubmatrix (ι 0)) + lam)) *
            ‖x₀ - minNormSol A b‖) := by
  dsimp only
  obtain ⟨hA_unit, hb_mem, hb_ne, hminSol, hcent, hG0, -, heig0, -, -⟩ :=
    finTwo_illConditioned_setup
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let lam : ℝ := 1 / 2
  let ι := contiguousBlockEmbed 2 2
  have hlam : 0 < lam := by norm_num [lam]
  refine ⟨hA_unit, hb_mem, hb_ne, Submodule.zero_mem _, hlam, hcent, ?_⟩
  rw [not_le]
  have hinv0 : (Matrix.diagonal ![(1 : ℝ), 0] + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![2 / 3, 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have herr0 : regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ - minNormSol A b =
      WithLp.toLp 2 ![-1 / 3, -1000] := by
    rw [regBlockStep_rowSubmatrix_sub_minNormSol hb_mem (ι 0) hlam x₀, hG0, hinv0, hminSol]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;>
      simp [x₀, lam, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; norm_num
  have hlhs_sq : ‖regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ -
      minNormSol A b‖ ^ 2 = 9000001 / 9 := by
    rw [herr0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hx0_sq : ‖x₀ - minNormSol A b‖ ^ 2 = 1000001 := by
    rw [hminSol, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
  rw [heig0]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [mul_pow, hx0_sq, hlhs_sq]
  norm_num [lam]

/-- **Disproof of unconditional expected error contraction under `orthogonalityPMF`**:
on the same consistent nonsingular `2 × 2` system `A = diag(1, 1000⁻¹)`, `b = (1, 1)`, `x₀ = 0`,
`lam = 1 / 2 > 0`, partitioned into `2` contiguous `1`-row blocks, the `1`-step expected error
under `μ = orthogonalityPMF A (contiguousBlockEmbed 2 2)` strictly exceeds
`(lam / (minBlockEigenvalue A (contiguousBlockEmbed 2 2) + lam)) ^ 1 * ‖x₀ - minNormSol A b‖`. -/
theorem not_expected_err_bound_rank_deficient_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 1 / 2
    let ι := contiguousBlockEmbed 2 2
    let μ := orthogonalityPMF A ι
    IsUnit A ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧
      b ≠ 0 ∧
      x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      0 < lam ∧
      (∀ t : Fin 2, blockCentroid A (ι t) ≠ 0) ∧
      ¬ ((∫ τ,
            ‖regBlockStep (A.rowSubmatrix (ι τ)) (rowSubvec b (ι τ)) lam x₀ - minNormSol A b‖
              ∂μ.toMeasure) ≤
          (lam / (minBlockEigenvalue A ι + lam)) ^ 1 * ‖x₀ - minNormSol A b‖) := by
  dsimp only
  obtain ⟨hA_unit, hb_mem, hb_ne, hminSol, hcent, hG0, hG1, -, -, hminBlk⟩ :=
    finTwo_illConditioned_setup
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1000 : ℝ)⁻¹]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let lam : ℝ := 1 / 2
  let ι := contiguousBlockEmbed 2 2
  let μ := orthogonalityPMF A ι
  have hlam : 0 < lam := by norm_num [lam]
  refine ⟨hA_unit, hb_mem, hb_ne, Submodule.zero_mem _, hlam, hcent, ?_⟩
  have hfin : μ.support.Finite := Set.toFinite _
  rw [not_le, μ.integral_toMeasure_eq_sum_of_support_finite hfin]
  have hsum_univ :
      ∑ x ∈ hfin.toFinset, (μ x).toReal •
          ‖regBlockStep (A.rowSubmatrix (ι x)) (rowSubvec b (ι x)) lam x₀ - minNormSol A b‖ =
        ∑ t : Fin 2, (μ t).toReal *
          ‖regBlockStep (A.rowSubmatrix (ι t)) (rowSubvec b (ι t)) lam x₀ - minNormSol A b‖ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
    have ht0 : μ t = 0 := (μ.apply_eq_zero_iff t).mpr fun hm ↦ ht (hfin.mem_toFinset.mpr hm)
    simp [ht0]
  rw [hsum_univ, Fin.sum_univ_two, hminBlk, pow_one]
  simp only [μ, toReal_orthogonalityPMF]
  let R : ℝ := (lam / ((1000000 : ℝ)⁻¹ + lam)) * ‖x₀ - minNormSol A b‖
  have hx0_sq : ‖x₀ - minNormSol A b‖ ^ 2 = 1000001 := by
    rw [hminSol, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
  have hR_sq : R ^ 2 = (500000 / 500001) ^ 2 * 1000001 := by
    dsimp [R]; rw [mul_pow, hx0_sq]; norm_num [lam]
  have hinv0 : (Matrix.diagonal ![(1 : ℝ), 0] + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![2 / 3, 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have herr0_sq : ‖regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ -
      minNormSol A b‖ ^ 2 = 9000001 / 9 := by
    have herr0 : regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ -
        minNormSol A b = WithLp.toLp 2 ![-1 / 3, -1000] := by
      rw [regBlockStep_rowSubmatrix_sub_minNormSol hb_mem (ι 0) hlam x₀, hG0, hinv0, hminSol]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [x₀, lam, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; norm_num
    rw [herr0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hinv1 :
      (Matrix.diagonal ![(0 : ℝ), (1000000 : ℝ)⁻¹] + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![2, 1000000 / 500001] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have herr1_sq : ‖regBlockStep (A.rowSubmatrix (ι 1)) (rowSubvec b (ι 1)) lam x₀ -
      minNormSol A b‖ ^ 2 = 1 + (500000000 / 500001) ^ 2 := by
    have herr1 : regBlockStep (A.rowSubmatrix (ι 1)) (rowSubvec b (ι 1)) lam x₀ -
        minNormSol A b = WithLp.toLp 2 ![-1, -500000000 / 500001] := by
      rw [regBlockStep_rowSubmatrix_sub_minNormSol hb_mem (ι 1) hlam x₀, hG1, hinv1, hminSol]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [x₀, lam, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; norm_num
    rw [herr1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hlt0 : R < ‖regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ -
      minNormSol A b‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hR_sq, herr0_sq]; norm_num
  have hlt1 : R < ‖regBlockStep (A.rowSubmatrix (ι 1)) (rowSubvec b (ι 1)) lam x₀ -
      minNormSol A b‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hR_sq, herr1_sq]; norm_num
  have hw0 : 0 < orthogonalityWeight A ι 0 := orthogonalityWeight_pos A ι 0
  have hw1 : 0 < orthogonalityWeight A ι 1 := orthogonalityWeight_pos A ι 1
  have hsum_w : orthogonalityWeight A ι 0 + orthogonalityWeight A ι 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_orthogonalityWeight A ι
  calc R = (orthogonalityWeight A ι 0 + orthogonalityWeight A ι 1) * R := by rw [hsum_w, one_mul]
    _ = orthogonalityWeight A ι 0 * R + orthogonalityWeight A ι 1 * R := add_mul _ _ _
    _ < orthogonalityWeight A ι 0 *
          ‖regBlockStep (A.rowSubmatrix (ι 0)) (rowSubvec b (ι 0)) lam x₀ - minNormSol A b‖ +
        orthogonalityWeight A ι 1 *
          ‖regBlockStep (A.rowSubmatrix (ι 1)) (rowSubvec b (ι 1)) lam x₀ - minNormSol A b‖ :=
      add_lt_add (mul_lt_mul_of_pos_left hlt0 hw0) (mul_lt_mul_of_pos_left hlt1 hw1)

end CounterexamplesFinTwo

section MarkovExpectationInfrastructure

/-- Discrete probability law of the `t`-step randomized regularized block-Kaczmarz Markov chain
sampling i.i.d. row blocks from `μ : PMF τ` starting from `x₀`. -/
noncomputable def regBlockMarkovPMF {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {r : τ → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ s, r s ↪ m) (lam : ℝ) (μ : PMF τ)
    (x₀ : EuclideanSpace ℝ n) : ℕ → PMF (EuclideanSpace ℝ n)
  | 0 => PMF.pure x₀
  | t + 1 =>
      (regBlockMarkovPMF A b ι lam μ x₀ t).bind fun x ↦
        μ.map fun s ↦ regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x

/-- Zero-step base equation for `regBlockMarkovPMF`. -/
@[simp, grind =] theorem regBlockMarkovPMF_zero {m n τ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : τ → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ s, r s ↪ m) (lam : ℝ) (μ : PMF τ)
    (x₀ : EuclideanSpace ℝ n) : regBlockMarkovPMF A b ι lam μ x₀ 0 = PMF.pure x₀ := rfl

/-- `(t + 1)`-step Markov transition equation for `regBlockMarkovPMF`. -/
@[simp, grind =] theorem regBlockMarkovPMF_succ {m n τ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : τ → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ s, r s ↪ m) (lam : ℝ) (μ : PMF τ)
    (x₀ : EuclideanSpace ℝ n) (t : ℕ) :
    regBlockMarkovPMF A b ι lam μ x₀ (t + 1) =
      (regBlockMarkovPMF A b ι lam μ x₀ t).bind fun x ↦
        μ.map fun s ↦ regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x := rfl

private lemma support_bind_map_finite {α β τ : Type*} [Finite τ] {p : PMF α}
    (hp : p.support.Finite) (μ : PMF τ) (h : α → τ → β) :
    (p.bind fun x ↦ μ.map (h x)).support.Finite := by
  rw [PMF.support_bind]
  refine hp.biUnion fun x _ ↦ ?_
  rw [PMF.support_map]
  exact (Set.toFinite _).image _

private lemma discreteIntegral_bind_map {α τ : Type*} [Fintype τ]
    {p : PMF α} (hp : p.support.Finite) (μ : PMF τ) (h : α → τ → α) (f : α → ℝ) :
    ∑ y ∈ (support_bind_map_finite hp μ h).toFinset,
        ((p.bind fun x ↦ μ.map (h x)) y).toReal * f y =
      ∑ x ∈ hp.toFinset, (p x).toReal * ∑ s : τ, (μ s).toReal * f (h x s) := by
  classical
  let q := p.bind fun x ↦ μ.map (h x)
  have hq : q.support.Finite := support_bind_map_finite hp μ h
  let Y : Finset α := hp.toFinset.biUnion fun x ↦ Finset.univ.image (h x)
  have hsub : hq.toFinset ⊆ Y := by
    intro y hy
    have hy_supp : y ∈ q.support := hq.mem_toFinset.mp hy
    rw [PMF.mem_support_bind_iff] at hy_supp
    obtain ⟨x, hx, hy_map⟩ := hy_supp
    rw [PMF.mem_support_map_iff] at hy_map
    obtain ⟨s, -, rfl⟩ := hy_map
    exact Finset.mem_biUnion.mpr ⟨x, hp.mem_toFinset.mpr hx, Finset.mem_image_of_mem _ (by simp)⟩
  have hext : ∑ y ∈ hq.toFinset, (q y).toReal * f y = ∑ y ∈ Y, (q y).toReal * f y := by
    refine Finset.sum_subset hsub fun y _ hy_not ↦ ?_
    have hqy0 : q y = 0 := (q.apply_eq_zero_iff y).mpr fun hm ↦ hy_not (hq.mem_toFinset.mpr hm)
    simp [hqy0]
  change ∑ y ∈ hq.toFinset, (q y).toReal * f y = _
  rw [hext]
  have hqy_toReal (y : α) :
      (q y).toReal =
        ∑ x ∈ hp.toFinset, (p x).toReal * ∑ s : τ, if y = h x s then (μ s).toReal else 0 := by
    have hq_eq : q y = ∑ x ∈ hp.toFinset, p x * ∑ s : τ, if y = h x s then μ s else 0 := by
      change (p.bind fun x ↦ μ.map (h x)) y = _
      rw [PMF.bind_apply]
      have htsum : (∑' x, p x * (μ.map (h x)) y) =
          ∑ x ∈ hp.toFinset, p x * (μ.map (h x)) y := by
        refine tsum_eq_sum fun x hx ↦ ?_
        have hx0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)
        simp [hx0]
      rw [htsum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype]
    rw [hq_eq, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
      · congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp
      · intro s _; split_ifs
        · exact μ.apply_ne_top s
        · exact ENNReal.zero_ne_top
    · intro x _
      refine ENNReal.mul_ne_top (p.apply_ne_top x) ?_
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun s _ ↦ ?_)
      split_ifs
      · exact lt_top_iff_ne_top.mpr (μ.apply_ne_top s)
      · exact ENNReal.zero_lt_top
  simp_rw [hqy_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  calc ∑ y ∈ Y, ((p x).toReal * ∑ s : τ, if y = h x s then (μ s).toReal else 0) * f y
      = ∑ y ∈ Y, ∑ s : τ, (p x).toReal * ((if y = h x s then (μ s).toReal else 0) * f y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
    _ = ∑ s : τ, (p x).toReal * ∑ y ∈ Y, (if y = h x s then (μ s).toReal else 0) * f y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (p x).toReal * ∑ s : τ, ∑ y ∈ Y, (if y = h x s then (μ s).toReal else 0) * f y :=
          (Finset.mul_sum _ _ _).symm
    _ = (p x).toReal * ∑ s : τ, (μ s).toReal * f (h x s) := by
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hmemY : h x s ∈ Y :=
            Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (by simp)⟩
          calc ∑ y ∈ Y, (if y = h x s then (μ s).toReal else 0) * f y
              = ∑ y ∈ Y, if y = h x s then (μ s).toReal * f y else 0 := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
            _ = (μ s).toReal * f (h x s) := by rw [Finset.sum_ite_eq']; simp [hmemY]

private lemma integral_bind_map_toMeasure {α τ : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype τ] {p : PMF α} (hp : p.support.Finite) (μ : PMF τ)
    (h : α → τ → α) (f : α → ℝ) :
    ∫ y, f y ∂(p.bind fun x ↦ μ.map (h x)).toMeasure =
      ∑ x ∈ hp.toFinset, (p x).toReal * ∑ s : τ, (μ s).toReal * f (h x s) := by
  let q := p.bind fun x ↦ μ.map (h x)
  have hq : q.support.Finite := support_bind_map_finite hp μ h
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hq f]
  simp only [smul_eq_mul]
  exact discreteIntegral_bind_map hp μ h f

/-- Under `[Finite τ]`, `regBlockMarkovPMF A b ι lam μ x₀ t` has finite support for all `t`. -/
theorem support_regBlockMarkovPMF_finite {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Finite τ] {r : τ → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ s, r s ↪ m) (lam : ℝ) (μ : PMF τ)
    (x₀ : EuclideanSpace ℝ n) (t : ℕ) :
    (regBlockMarkovPMF A b ι lam μ x₀ t).support.Finite := by
  induction t with
  | zero => rw [regBlockMarkovPMF_zero, PMF.support_pure]; exact Set.finite_singleton x₀
  | succ t ih => rw [regBlockMarkovPMF_succ]; exact support_bind_map_finite ih μ _

/-- Every state in the support of `regBlockMarkovPMF A b ι lam μ x₀ t` belongs to
`LinearMap.range Aᵀ.toEuclideanLin` whenever `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem mem_range_transpose_of_mem_support_regBlockMarkovPMF {m n τ : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {r : τ → Type*} [∀ s, Fintype (r s)]
    [∀ s, DecidableEq (r s)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ s, r s ↪ m)
    (lam : ℝ) (μ : PMF τ) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (t : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ (regBlockMarkovPMF A b ι lam μ x₀ t).support) :
    x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction t generalizing x with
  | zero =>
      rw [regBlockMarkovPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hx
      exact hx ▸ hx₀
  | succ t ih =>
      rw [regBlockMarkovPMF_succ, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx_map⟩ := hx
      rw [PMF.mem_support_map_iff] at hx_map
      obtain ⟨s, -, rfl⟩ := hx_map
      exact regBlockStep_rowSubmatrix_mem_range_transpose A b (ι s) lam (ih hy)

private lemma sum_toReal_pmf_eq_one {τ : Type*} [Fintype τ] (μ : PMF τ) :
    ∑ s : τ, (μ s).toReal = 1 := by
  have hsum : ∑ s : τ, μ s = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun s _ ↦ μ.apply_ne_top s), hsum, ENNReal.toReal_one]

end MarkovExpectationInfrastructure

section RepairedTheorem23a

variable {m n r τ : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- **Sharp row-space error bound**: if `B.toEuclideanLin x_star = b_B`, `0 < lam`, and
`x - x_star ∈ LinearMap.range Bᵀ.toEuclideanLin`, then
`‖regBlockStep B b_B lam x - x_star‖ ≤ (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖x - x_star‖`. -/
theorem norm_regBlockStep_sub_le_of_mem_range_transpose {B : Matrix r n ℝ}
    {b_B : EuclideanSpace ℝ r} {lam : ℝ} (hlam : 0 < lam) {x x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B)
    (hmem : x - x_star ∈ LinearMap.range Bᵀ.toEuclideanLin) :
    ‖regBlockStep B b_B lam x - x_star‖ ≤
      (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖x - x_star‖ := by
  rw [regBlockStep_sub_eq_smul_gram_inv hlam x hx_star]
  have horth : x - x_star ∈ (LinearMap.ker (Bᵀ * B).toEuclideanLin)ᗮ := by
    rw [ker_transpose_mul_self_toEuclideanLin, ← range_transpose_eq_ker_orthogonal]
    exact hmem
  exact norm_smul_inv_add_smul_one_le_of_mem_orthogonal_ker
    (posSemidef_transpose_mul_self_real B) hlam horth

/-- **Full-column-rank block error bound**: if `Function.Injective B.toEuclideanLin`,
`B.toEuclideanLin x_star = b_B`, and `0 < lam`, then for every `x : EuclideanSpace ℝ n`,
`‖regBlockStep B b_B lam x - x_star‖ ≤ (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖x - x_star‖`. -/
theorem norm_regBlockStep_sub_le_of_injective {B : Matrix r n ℝ}
    (hinj : Function.Injective B.toEuclideanLin) {b_B : EuclideanSpace ℝ r} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    ‖regBlockStep B b_B lam x - x_star‖ ≤
      (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖x - x_star‖ := by
  refine norm_regBlockStep_sub_le_of_mem_range_transpose hlam hx_star ?_
  rw [range_transpose_eq_ker_orthogonal, LinearMap.ker_eq_bot.mpr hinj,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- **Expected multi-step error bound in the full-column-rank block regime**: for `t` i.i.d.
block updates sampled from `μ : PMF τ` (`[Finite τ]`), if `b ∈ LinearMap.range A.toEuclideanLin`,
`0 < lam`, and every block `A.rowSubmatrix (ι s)` is Euclidean-injective, then
`𝔼[‖x_t - minNormSol A b‖] ≤ (lam / (minBlockEigenvalue A ι + lam)) ^ t * ‖x₀ - minNormSol A b‖`. -/
theorem expected_norm_regBlockIter_sub_le_of_injective [Fintype m] [DecidableEq m] [Finite τ]
    {r_fam : τ → Type*} [∀ s, Fintype (r_fam s)] [∀ s, DecidableEq (r_fam s)]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (ι : ∀ s, r_fam s ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ)
    (hinj : ∀ s : τ, Function.Injective (A.rowSubmatrix (ι s)).toEuclideanLin)
    (x₀ : EuclideanSpace ℝ n) (t : ℕ) :
    ∫ x, ‖x - minNormSol A b‖ ∂(regBlockMarkovPMF A b ι lam μ x₀ t).toMeasure ≤
      (lam / (minBlockEigenvalue A ι + lam)) ^ t * ‖x₀ - minNormSol A b‖ := by
  let _ : Fintype τ := Fintype.ofFinite τ
  let α : ℝ := lam / (minBlockEigenvalue A ι + lam)
  have hα_nn : 0 ≤ α :=
    div_nonneg hlam.le (add_pos_of_nonneg_of_pos (minBlockEigenvalue_nonneg A ι) hlam).le
  induction t with
  | zero =>
      rw [regBlockMarkovPMF_zero, PMF.toMeasure_pure, integral_dirac, pow_zero, one_mul]
  | succ t ih =>
      have hp := support_regBlockMarkovPMF_finite A b ι lam μ x₀ t
      rw [regBlockMarkovPMF_succ, integral_bind_map_toMeasure hp μ]
      have hstep (x : EuclideanSpace ℝ n) :
          ∑ s : τ, (μ s).toReal *
              ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x - minNormSol A b‖ ≤
            α * ‖x - minNormSol A b‖ := by
        calc ∑ s : τ, (μ s).toReal *
              ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x - minNormSol A b‖
            ≤ ∑ s : τ, (μ s).toReal * (α * ‖x - minNormSol A b‖) := by
              refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hx_star : (A.rowSubmatrix (ι s)).toEuclideanLin (minNormSol A b) =
                  rowSubvec b (ι s) := by
                rw [toEuclideanLin_rowSubmatrix, toEuclideanLin_minNormSol_of_consistent hb]
              have h1 := norm_regBlockStep_sub_le_of_injective (hinj s) hlam x hx_star
              have hpos_min : 0 < minBlockEigenvalue A ι + lam :=
                add_pos_of_nonneg_of_pos (minBlockEigenvalue_nonneg A ι) hlam
              have hfrac :
                  lam / (minPosEigenvalue ((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s)) + lam) ≤
                    α :=
                div_le_div_of_nonneg_left hlam.le hpos_min
                  (add_le_add_left (minBlockEigenvalue_le A ι s) lam)
              exact h1.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))
          _ = (∑ s : τ, (μ s).toReal) * (α * ‖x - minNormSol A b‖) := (Finset.sum_mul _ _ _).symm
          _ = α * ‖x - minNormSol A b‖ := by rw [sum_toReal_pmf_eq_one μ, one_mul]
      calc ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              ∑ s : τ, (μ s).toReal *
                ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x - minNormSol A b‖
          ≤ ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              (α * ‖x - minNormSol A b‖) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg
        _ = α * ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              ‖x - minNormSol A b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = α * ∫ x, ‖x - minNormSol A b‖ ∂(regBlockMarkovPMF A b ι lam μ x₀ t).toMeasure := by
            rw [(regBlockMarkovPMF A b ι lam μ x₀ t).integral_toMeasure_eq_sum_of_support_finite hp]
            simp [smul_eq_mul]
        _ ≤ α * (α ^ t * ‖x₀ - minNormSol A b‖) := mul_le_mul_of_nonneg_left ih hα_nn
        _ = α ^ (t + 1) * ‖x₀ - minNormSol A b‖ := by rw [pow_succ']; ring

end RepairedTheorem23a

section RepairedTheorem23b

variable {m n r τ : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- **Kernel error invariance**: for any `B : Matrix r n ℝ`, `b_B`, `lam`, `x`, and `x_star`, the
orthogonal projection onto `LinearMap.ker B.toEuclideanLin` of `regBlockStep B b_B lam x - x_star`
equals that of `x - x_star`. -/
theorem proj_ker_regBlockStep_sub_eq (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r) (lam : ℝ)
    (x x_star : EuclideanSpace ℝ n) :
    (LinearMap.ker B.toEuclideanLin).starProjection (regBlockStep B b_B lam x - x_star) =
      (LinearMap.ker B.toEuclideanLin).starProjection (x - x_star) := by
  let u := (Bᵀ * (B * Bᵀ + lam • (1 : Matrix r r ℝ))⁻¹).toEuclideanLin (b_B - B.toEuclideanLin x)
  have hsplit : regBlockStep B b_B lam x - x_star = (x - x_star) + u := by
    rw [regBlockStep_def]; abel
  have hu_mem : u ∈ LinearMap.range Bᵀ.toEuclideanLin := by
    refine ⟨(B * Bᵀ + lam • (1 : Matrix r r ℝ))⁻¹.toEuclideanLin (b_B - B.toEuclideanLin x), ?_⟩
    apply WithLp.ofLp_injective 2
    change Bᵀ *ᵥ ((B * Bᵀ + lam • 1)⁻¹ *ᵥ _) = (Bᵀ * (B * Bᵀ + lam • 1)⁻¹) *ᵥ _
    rw [Matrix.mulVec_mulVec]
  have hu_orth : u ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rwa [← range_transpose_eq_ker_orthogonal]
  have hproj0 : (LinearMap.ker B.toEuclideanLin).starProjection u = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := LinearMap.ker B.toEuclideanLin)).mpr hu_orth
  rw [hsplit, map_add, hproj0, add_zero]

private lemma proj_range_regBlockStep_sub_eq {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    (LinearMap.range Bᵀ.toEuclideanLin).starProjection (regBlockStep B b_B lam x - x_star) =
      lam • (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
        ((LinearMap.range Bᵀ.toEuclideanLin).starProjection (x - x_star)) := by
  let S := LinearMap.range Bᵀ.toEuclideanLin
  let P_B := S.starProjection
  let Q_B := (LinearMap.ker B.toEuclideanLin).starProjection
  let e := x - x_star
  let R : Matrix n n ℝ := lam • (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹
  have hkerS : LinearMap.ker B.toEuclideanLin = Sᗮ := by
    dsimp [S]; rw [range_transpose_eq_ker_orthogonal, Submodule.orthogonal_orthogonal]
  have he_decomp : e = P_B e + Q_B e := by
    have hsum := (Submodule.starProjection_add_starProjection_orthogonal (K := S) e).symm
    change e = P_B e + (LinearMap.ker B.toEuclideanLin).starProjection e
    rw [hkerS]
    exact hsum
  have hR_ker_apply (z : EuclideanSpace ℝ n) (hz : z ∈ LinearMap.ker B.toEuclideanLin) :
      R.toEuclideanLin z = z := by
    have hBBz : (Bᵀ * B).toEuclideanLin z = 0 := by
      rw [← LinearMap.mem_ker, ker_transpose_mul_self_toEuclideanLin]; exact hz
    have hdet : IsUnit (Bᵀ * B + lam • (1 : Matrix n n ℝ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_add_smul_one B hlam)
    have hshift : (Bᵀ * B + lam • (1 : Matrix n n ℝ)).toEuclideanLin z = lam • z := by
      rw [map_add, LinearMap.add_apply, hBBz, zero_add, map_smul, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    calc R.toEuclideanLin z
        = (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (lam • z) := by
          simp [R, map_smul, LinearMap.smul_apply]
      _ = z := by
          rw [← hshift]
          apply WithLp.ofLp_injective 2
          change (Bᵀ * B + lam • 1)⁻¹ *ᵥ ((Bᵀ * B + lam • 1) *ᵥ z.ofLp) = z.ofLp
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hR_ker : R.toEuclideanLin (Q_B e) = Q_B e :=
    hR_ker_apply (Q_B e) (Submodule.starProjection_apply_mem _ _)
  have hR_range : R.toEuclideanLin (P_B e) ∈ S := by
    dsimp [S]
    rw [range_transpose_eq_ker_orthogonal, Submodule.mem_orthogonal]
    intro z hz
    have hsymmR : Rᴴ = R := by
      have hTh : (Bᵀ * B + lam • (1 : Matrix n n ℝ)).IsHermitian :=
        (posDef_transpose_mul_add_smul_one B hlam).isHermitian
      have hinvH : (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ᴴ =
          (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, hTh.eq]
      dsimp [R]
      rw [Matrix.conjTranspose_smul, star_trivial, hinvH]
    have hp_orth : P_B e ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
      rw [← range_transpose_eq_ker_orthogonal]; exact Submodule.starProjection_apply_mem _ _
    calc ⟪z, R.toEuclideanLin (P_B e)⟫_ℝ
        = ⟪Rᴴ.toEuclideanLin z, P_B e⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪z, P_B e⟫_ℝ := by rw [hsymmR, hR_ker_apply z hz]
      _ = 0 := (Submodule.mem_orthogonal _ _).mp hp_orth z hz
  have herr : regBlockStep B b_B lam x - x_star = R.toEuclideanLin (P_B e) + Q_B e := by
    calc regBlockStep B b_B lam x - x_star
        = R.toEuclideanLin e := by
          rw [regBlockStep_sub_eq_smul_gram_inv hlam x hx_star]; simp [R, e]
      _ = R.toEuclideanLin (P_B e + Q_B e) := by rw [← he_decomp]
      _ = R.toEuclideanLin (P_B e) + Q_B e := by rw [map_add, hR_ker]
  have hPB_Q : P_B (Q_B e) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff (K := S)).mpr ?_
    rw [← hkerS]; exact Submodule.starProjection_apply_mem _ _
  have hstep : P_B (regBlockStep B b_B lam x - x_star) = R.toEuclideanLin (P_B e) := by
    rw [herr, map_add, Submodule.starProjection_eq_self_iff.mpr hR_range, hPB_Q, add_zero]
  simpa [R, P_B, S, e] using hstep

/-- **Row-space error projection contraction**: for any `B : Matrix r n ℝ`, `B x_star = b_B`, and
`0 < lam`, `P_B = (LinearMap.range Bᵀ.toEuclideanLin).starProjection` satisfies
`‖P_B (regBlockStep B b_B lam x - x_star)‖ ≤
  (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖P_B (x - x_star)‖`. -/
theorem norm_proj_range_regBlockStep_sub_le {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    let P_B := (LinearMap.range Bᵀ.toEuclideanLin).starProjection
    ‖P_B (regBlockStep B b_B lam x - x_star)‖ ≤
      (lam / (minPosEigenvalue (Bᵀ * B) + lam)) * ‖P_B (x - x_star)‖ := by
  intro P_B
  dsimp only [P_B]
  rw [proj_range_regBlockStep_sub_eq hlam x hx_star]
  have hmem : (LinearMap.range Bᵀ.toEuclideanLin).starProjection (x - x_star) ∈
      (LinearMap.ker (Bᵀ * B).toEuclideanLin)ᗮ := by
    rw [ker_transpose_mul_self_toEuclideanLin, ← range_transpose_eq_ker_orthogonal]
    exact Submodule.starProjection_apply_mem _ _
  exact norm_smul_inv_add_smul_one_le_of_mem_orthogonal_ker
    (posSemidef_transpose_mul_self_real B) hlam hmem

/-- **Pythagorean squared-error contraction on arbitrary-rank blocks**: for any `B : Matrix r n ℝ`,
`B.toEuclideanLin x_star = b_B`, `0 < lam`, and
`P_B = (LinearMap.range Bᵀ.toEuclideanLin).starProjection`,
`‖regBlockStep B b_B lam x - x_star‖ ^ 2 ≤
  ‖x - x_star‖ ^ 2 -
    (1 - (lam / (minPosEigenvalue (Bᵀ * B) + lam)) ^ 2) * ‖P_B (x - x_star)‖ ^ 2`. -/
theorem norm_regBlockStep_sub_sq_le_pythagorean {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    let P_B := (LinearMap.range Bᵀ.toEuclideanLin).starProjection
    ‖regBlockStep B b_B lam x - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 -
        (1 - (lam / (minPosEigenvalue (Bᵀ * B) + lam)) ^ 2) * ‖P_B (x - x_star)‖ ^ 2 := by
  intro P_B
  let S := LinearMap.range Bᵀ.toEuclideanLin
  have hS_orth : Sᗮ = LinearMap.ker B.toEuclideanLin := by
    dsimp [S]; rw [range_transpose_eq_ker_orthogonal, Submodule.orthogonal_orthogonal]
  let e' := regBlockStep B b_B lam x - x_star
  let e := x - x_star
  have hpyth' := Submodule.norm_sq_eq_add_norm_sq_starProjection e' S
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection e S
  have hker_eq : (LinearMap.ker B.toEuclideanLin).starProjection e' =
      (LinearMap.ker B.toEuclideanLin).starProjection e :=
    proj_ker_regBlockStep_sub_eq B b_B lam x x_star
  have hker_orth : Sᗮ.starProjection e' = Sᗮ.starProjection e := by
    simpa only [hS_orth] using hker_eq
  have hproj_le := norm_proj_range_regBlockStep_sub_le hlam x hx_star
  dsimp only at hproj_le
  have hsq_le : ‖S.starProjection e'‖ ^ 2 ≤
      (lam / (minPosEigenvalue (Bᵀ * B) + lam)) ^ 2 * ‖S.starProjection e‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _)
      (hproj_le : ‖S.starProjection e'‖ ≤ _ * ‖S.starProjection e‖) 2
    rwa [mul_pow] at this
  change ‖e'‖ ^ 2 ≤ ‖e‖ ^ 2 - _ * ‖S.starProjection e‖ ^ 2
  rw [hpyth', hpyth, hker_orth]
  linarith

/-- **Unconditional non-expansiveness of `regBlockStep`**: for any `B : Matrix r n ℝ`,
`B.toEuclideanLin x_star = b_B`, and `0 < lam`,
`‖regBlockStep B b_B lam x - x_star‖ ≤ ‖x - x_star‖`. -/
theorem norm_regBlockStep_sub_le {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    ‖regBlockStep B b_B lam x - x_star‖ ≤ ‖x - x_star‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth := norm_regBlockStep_sub_sq_le_pythagorean hlam x hx_star
  dsimp only at hpyth
  have hmin_nn := minPosEigenvalue_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real B)
  have hden_pos : 0 < minPosEigenvalue (Bᵀ * B) + lam := add_pos_of_nonneg_of_pos hmin_nn hlam
  have hsq_le : (lam / (minPosEigenvalue (Bᵀ * B) + lam)) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (div_nonneg hlam.le hden_pos.le)
      ((div_le_one hden_pos).mpr (by linarith)) 2
    simpa using this
  have hterm_nn : 0 ≤ (1 - (lam / (minPosEigenvalue (Bᵀ * B) + lam)) ^ 2) *
      ‖(LinearMap.range Bᵀ.toEuclideanLin).starProjection (x - x_star)‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hsq_le) (sq_nonneg _)
  linarith

end RepairedTheorem23b

section ExpectedExponentialConvergence

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype τ]
  {r : τ → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- Expected squared-error contraction operator
`∑ s : τ, orthogonalityWeight A ι s • (1 - (lam ^ 2) • ((A_sᵀ * A_s + lam • 1)⁻¹ ^ 2))`. -/
noncomputable def expectedContractionMatrix (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) (lam : ℝ) :
    Matrix n n ℝ :=
  ∑ s : τ,
    orthogonalityWeight A ι s •
      ((1 : Matrix n n ℝ) -
        (lam ^ 2) • (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
          lam • (1 : Matrix n n ℝ))⁻¹ ^ 2))

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- Definitional expansion of `expectedContractionMatrix`. -/
theorem expectedContractionMatrix_def (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) (lam : ℝ) :
    expectedContractionMatrix A ι lam =
      ∑ s : τ,
        orthogonalityWeight A ι s •
          ((1 : Matrix n n ℝ) -
            (lam ^ 2) • (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
              lam • (1 : Matrix n n ℝ))⁻¹ ^ 2)) := rfl

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- Expected squared-error contraction rate `minPosEigenvalue (expectedContractionMatrix A ι lam)`
under `orthogonalityPMF A ι`. -/
noncomputable def expectedContractionRate (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) (lam : ℝ) : ℝ :=
  minPosEigenvalue (expectedContractionMatrix A ι lam)

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- Definitional expansion of `expectedContractionRate`. -/
theorem expectedContractionRate_def (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) (lam : ℝ) :
    expectedContractionRate A ι lam =
      minPosEigenvalue
        (∑ s : τ,
          orthogonalityWeight A ι s •
            ((1 : Matrix n n ℝ) -
              (lam ^ 2) • (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
                lam • (1 : Matrix n n ℝ))⁻¹ ^ 2))) := rfl

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
private lemma blockDropMatrix_properties {r₀ : Type*} [Fintype r₀] (B : Matrix r₀ n ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let D : Matrix n n ℝ :=
      (1 : Matrix n n ℝ) - (lam ^ 2) • ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2)
    D.PosSemidef ∧
      (∀ v : EuclideanSpace ℝ n, ⟪v, D.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ n,
        ‖lam • (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin v‖ ^ 2 =
          ‖v‖ ^ 2 - ⟪v, D.toEuclideanLin v⟫_ℝ) ∧
      (∀ v : EuclideanSpace ℝ n,
        ⟪v, D.toEuclideanLin v⟫_ℝ = 0 ↔ (Bᵀ * B).toEuclideanLin v = 0) := by
  intro D
  have hH := posSemidef_transpose_mul_self_real B
  let w := hH.isHermitian.eigenvectorBasis
  let μ := hH.isHermitian.eigenvalues
  have hTh : (Bᵀ * B + lam • (1 : Matrix n n ℝ)).IsHermitian :=
    (posDef_transpose_mul_add_smul_one B hlam).isHermitian
  have hDherm : D.IsHermitian := by
    have hinv_h : (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hTh.eq]
    have hsq_h : ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2).IsHermitian := by
      rw [sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, hinv_h.eq]
    have hsm : ((lam ^ 2) • ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hsq_h.eq]
    simpa [D] using Matrix.isHermitian_one.sub hsm
  have hLD (j : n) : D.toEuclideanLin (w j) = (1 - (lam / (μ j + lam)) ^ 2) • w j := by
    have hinv1 := inv_add_smul_one_toEuclideanLin_eigenvectorBasis hH hlam j
    have hinv2 : ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2).toEuclideanLin (w j) =
        ((μ j + lam)⁻¹ ^ 2) • w j := by
      have hcomp : ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2).toEuclideanLin (w j) =
          (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
            ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (w j)) := by
        apply WithLp.ofLp_injective 2
        simp [sq, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp, hinv1, map_smul, hinv1, smul_smul, ← sq]
    dsimp [D]
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, ← Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply, hinv2,
      smul_smul, sub_smul, one_smul]
    congr 1; ring_nf
  have hLR (j : n) :
      (lam • (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin) (w j) =
        (lam / (μ j + lam)) • w j := by
    rw [LinearMap.smul_apply, inv_add_smul_one_toEuclideanLin_eigenvectorBasis hH hlam j,
      smul_smul, div_eq_mul_inv]
  have hcoeff_bounds (k : n) :
      0 ≤ 1 - (lam / (μ k + lam)) ^ 2 ∧ 1 - (lam / (μ k + lam)) ^ 2 ≤ 1 := by
    have hpos : 0 < μ k + lam := add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg k) hlam
    have hle1 : lam / (μ k + lam) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith [hH.eigenvalues_nonneg k])
    have hsq_le1 : (lam / (μ k + lam)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (div_nonneg hlam.le hpos.le) hle1 2; simpa using this
    exact ⟨sub_nonneg.mpr hsq_le1, sub_le_self _ (sq_nonneg _)⟩
  have hinner_eq (v : EuclideanSpace ℝ n) :
      ⟪v, D.toEuclideanLin v⟫_ℝ =
        ∑ k : n, (1 - (lam / (μ k + lam)) ^ 2) * ((w.repr v).ofLp k) ^ 2 :=
    eigenbasis_diag_inner hLD v
  have hpsdD : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDherm fun x ↦ ?_
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ (D *ᵥ x) = ⟪v, D.toEuclideanLin v⟫_ℝ := by
      simp [v, PiLp.inner_apply, Matrix.toEuclideanLin, dotProduct, mul_comm]
    rw [hdot, hinner_eq v]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hcoeff_bounds k).1 (sq_nonneg _)
  refine ⟨hpsdD, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hinner_eq v, eigenbasis_norm_sq w v]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa using mul_le_mul_of_nonneg_right (hcoeff_bounds k).2 (sq_nonneg ((w.repr v).ofLp k))
  · have hnormR := eigenbasis_diag_norm_sq hLR v
    rw [LinearMap.smul_apply] at hnormR
    rw [hnormR, hinner_eq v, eigenbasis_norm_sq w v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hLBB : ∀ j : n, (Bᵀ * B).toEuclideanLin (w j) = (μ j) • w j :=
      toEuclideanLin_eigenvectorBasis_of_isHermitian hH.isHermitian
    have hnormBB : (Bᵀ * B).toEuclideanLin v = 0 ↔
        ∑ k : n, μ k ^ 2 * ((w.repr v).ofLp k) ^ 2 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖(Bᵀ * B).toEuclideanLin v‖),
        eigenbasis_diag_norm_sq hLBB v]
    rw [hinner_eq v, hnormBB,
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hcoeff_bounds k).1 (sq_nonneg _)),
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · rcases mul_eq_zero.mp (h k hk) with hc0 | hr0
      · have hpos : 0 < μ k + lam := add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg k) hlam
        have hμ0 : μ k = 0 := by
          have h1 : (lam / (μ k + lam)) ^ 2 = 1 := by linarith
          have h2 : (μ k + lam) ^ 2 = lam ^ 2 := by
            rw [div_pow, div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at h1
            exact h1.symm
          nlinarith [hH.eigenvalues_nonneg k]
        simp [hμ0]
      · simp [hr0]
    · rcases mul_eq_zero.mp (h k hk) with hμ0 | hr0
      · have hμ0' : μ k = 0 := sq_eq_zero_iff.mp hμ0
        simp [hμ0', div_self hlam.ne']
      · simp [hr0]

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- For `0 < lam`, `expectedContractionMatrix A ι lam` is positive semidefinite. -/
theorem posSemidef_expectedContractionMatrix (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) {lam : ℝ}
    (hlam : 0 < lam) : (expectedContractionMatrix A ι lam).PosSemidef := by
  rw [expectedContractionMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun s _ ↦
    (blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam).1.smul
      (orthogonalityWeight_nonneg A ι s)

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- For `0 < lam`, `expectedContractionRate A ι lam ≤ 1`. -/
theorem expectedContractionRate_le_one (A : Matrix m n ℝ) (ι : ∀ s, r s ↪ m) {lam : ℝ}
    (hlam : 0 < lam) : expectedContractionRate A ι lam ≤ 1 := by
  let G := expectedContractionMatrix A ι lam
  have hG := posSemidef_expectedContractionMatrix A ι hlam
  rcases eq_or_ne G 0 with hG0 | hGne
  · change minPosEigenvalue G ≤ 1; rw [hG0, minPosEigenvalue_zero]; exact zero_le_one
  · have hLeast := isLeast_minPosEigenvalue_of_posSemidef hG hGne
    obtain ⟨k, hk⟩ := (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hG.isHermitian).mp
      hLeast.1.1
    let uk : EuclideanSpace ℝ n := hG.isHermitian.eigenvectorBasis k
    have huk_norm : ‖uk‖ ^ 2 = 1 := by
      have h1 : ‖uk‖ = 1 := hG.isHermitian.eigenvectorBasis.orthonormal.1 k
      rw [h1, one_pow]
    have hquad_eq : ⟪uk, G.toEuclideanLin uk⟫_ℝ = minPosEigenvalue G := by
      rw [toEuclideanLin_eigenvectorBasis_of_isHermitian hG.isHermitian k, hk,
        real_inner_smul_right, real_inner_self_eq_norm_sq, huk_norm, mul_one]
    have hquad_le : ⟪uk, G.toEuclideanLin uk⟫_ℝ ≤ 1 := by
      rcases isEmpty_or_nonempty τ with hEmpty | hNe
      · exfalso; apply hGne; simp [G, expectedContractionMatrix_def]
      · dsimp [G]
        rw [expectedContractionMatrix_def, map_sum, LinearMap.sum_apply, inner_sum]
        have hterm (s : τ) :
            ⟪uk, (orthogonalityWeight A ι s •
              ((1 : Matrix n n ℝ) - (lam ^ 2) •
                (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
                  lam • (1 : Matrix n n ℝ))⁻¹ ^ 2))).toEuclideanLin uk⟫_ℝ ≤
              orthogonalityWeight A ι s * ‖uk‖ ^ 2 := by
          rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left
            ((blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam).2.1 uk)
            (orthogonalityWeight_nonneg A ι s)
        calc ∑ s : τ, ⟪uk, (orthogonalityWeight A ι s •
                  ((1 : Matrix n n ℝ) - (lam ^ 2) •
                    (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
                      lam • (1 : Matrix n n ℝ))⁻¹ ^ 2))).toEuclideanLin uk⟫_ℝ
            ≤ ∑ s : τ, orthogonalityWeight A ι s * ‖uk‖ ^ 2 :=
              Finset.sum_le_sum fun s _ ↦ hterm s
          _ = (∑ s : τ, orthogonalityWeight A ι s) * ‖uk‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = 1 := by rw [sum_orthogonalityWeight A ι, huk_norm, one_mul]
    rw [expectedContractionRate]
    exact hquad_eq ▸ hquad_le

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
private lemma ker_expectedContractionMatrix_eq [Nonempty τ] (A : Matrix m n ℝ)
    (ι : ∀ s, r s ↪ m) {lam : ℝ} (hlam : 0 < lam)
    (hcov : ∀ i : m, ∃ s : τ, i ∈ Set.range (ι s)) :
    LinearMap.ker (expectedContractionMatrix A ι lam).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin := by
  classical
  let D : τ → Matrix n n ℝ := fun s ↦
    (1 : Matrix n n ℝ) - (lam ^ 2) •
      (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) + lam • (1 : Matrix n n ℝ))⁻¹ ^ 2)
  let G := expectedContractionMatrix A ι lam
  ext v
  simp only [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h0 : ⟪v, G.toEuclideanLin v⟫_ℝ = 0 := by rw [hv, inner_zero_right]
    dsimp [G] at h0
    rw [expectedContractionMatrix_def, map_sum, LinearMap.sum_apply, inner_sum] at h0
    have hnonneg (s : τ) : 0 ≤ ⟪v, (orthogonalityWeight A ι s • D s).toEuclideanLin v⟫_ℝ := by
      rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
      have hDs := (blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam).1
      have hdot : star v.ofLp ⬝ᵥ (D s *ᵥ v.ofLp) = ⟪v, (D s).toEuclideanLin v⟫_ℝ := by
        simp [PiLp.inner_apply, Matrix.toEuclideanLin, dotProduct, mul_comm]
      exact mul_nonneg (orthogonalityWeight_nonneg A ι s)
        (hdot ▸ hDs.dotProduct_mulVec_nonneg v.ofLp)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hnonneg s).mp h0
    apply WithLp.ofLp_injective 2
    ext i
    obtain ⟨s, j, rfl⟩ := hcov i
    have hs0 := hall s (Finset.mem_univ s)
    change ⟪v, (orthogonalityWeight A ι s • D s).toEuclideanLin v⟫_ℝ = 0 at hs0
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, mul_eq_zero] at hs0
    have hDs0 := hs0.resolve_left (orthogonalityWeight_pos A ι s).ne'
    have hBB0 := ((blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam).2.2.2 v).mp hDs0
    have hBs0 : (A.rowSubmatrix (ι s)).toEuclideanLin v = 0 := by
      rw [← LinearMap.mem_ker, ← ker_transpose_mul_self_toEuclideanLin]; exact hBB0
    have hj := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hBs0) j
    change ((A.rowSubmatrix (ι s)) *ᵥ v.ofLp) j = 0 at hj
    simpa [Matrix.rowSubmatrix_apply, Matrix.mulVec, dotProduct] using hj
  · rw [expectedContractionMatrix_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_zero]
    right
    have hBs0 : (A.rowSubmatrix (ι s)).toEuclideanLin v = 0 := by
      apply WithLp.ofLp_injective 2
      ext j
      have hv0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) (ι s j)
      simpa [Matrix.rowSubmatrix_apply, Matrix.mulVec, dotProduct] using hv0
    have hBB0 : ((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s)).toEuclideanLin v = 0 := by
      rw [← LinearMap.mem_ker, ker_transpose_mul_self_toEuclideanLin]; exact hBs0
    have hDs := blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam
    have hinner0 : ⟪v, (D s).toEuclideanLin v⟫_ℝ = 0 := (hDs.2.2.2 v).mpr hBB0
    let w := hDs.1.isHermitian.eigenvectorBasis
    have hL : ∀ j : n, (D s).toEuclideanLin (w j) = (hDs.1.isHermitian.eigenvalues j) • w j :=
      toEuclideanLin_eigenvectorBasis_of_isHermitian hDs.1.isHermitian
    rw [eigenbasis_diag_inner hL v,
      Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hDs.1.eigenvalues_nonneg k) (sq_nonneg _))] at hinner0
    change (D s).toEuclideanLin v = 0
    rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖(D s).toEuclideanLin v‖),
      eigenbasis_diag_norm_sq hL v]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases mul_eq_zero.mp (hinner0 k hk) with hμ0 | hr0
    · rw [hμ0, zero_pow two_ne_zero, zero_mul]
    · simp [hr0]

omit [Fintype m] [DecidableEq m] [∀ s, DecidableEq (r s)] in
/-- **Strict positivity of `expectedContractionRate`**: whenever `A ≠ 0`, `0 < lam`, and the row
blocks `ι s` jointly cover every row `i : m`, `0 < expectedContractionRate A ι lam`. -/
theorem expectedContractionRate_pos {A : Matrix m n ℝ} (hA : A ≠ 0) {ι : ∀ s, r s ↪ m}
    {lam : ℝ} (hlam : 0 < lam) (hcov : ∀ i : m, ∃ s : τ, i ∈ Set.range (ι s)) :
    0 < expectedContractionRate A ι lam := by
  have hm : Nonempty m := by
    by_contra hEmp; have : IsEmpty m := not_nonempty_iff.mp hEmp
    exact hA (Matrix.ext fun i ↦ isEmptyElim i)
  obtain ⟨i₀⟩ := hm
  obtain ⟨s₀, -⟩ := hcov i₀
  let _ : Nonempty τ := ⟨s₀⟩
  have hG := posSemidef_expectedContractionMatrix A ι hlam
  rw [expectedContractionRate, minPosEigenvalue_pos_iff_of_posSemidef hG]
  intro hG0
  have hker := ker_expectedContractionMatrix_eq A ι hlam hcov
  rw [hG0, map_zero, LinearMap.ker_zero, eq_comm, LinearMap.ker_eq_top,
    Matrix.toEuclideanLin.map_eq_zero_iff] at hker
  exact hA hker

/-- **Expected exponential `L²` convergence for arbitrary-rank blocks**: under
`orthogonalityPMF A ι`, when `b ∈ LinearMap.range A.toEuclideanLin`, `0 < lam`,
`x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`, and `ι s` cover `m` (`[Nonempty τ]`),
`𝔼[‖x_t - minNormSol A b‖ ^ 2] ≤
  (1 - expectedContractionRate A ι lam) ^ t * ‖x₀ - minNormSol A b‖ ^ 2`. -/
theorem expected_norm_sq_regBlockIter_sub_le [Nonempty τ] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin) (ι : ∀ s, r s ↪ m)
    (hcov : ∀ i : m, ∃ s : τ, i ∈ Set.range (ι s)) {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (t : ℕ) :
    ∫ x, ‖x - minNormSol A b‖ ^ 2
        ∂(regBlockMarkovPMF A b ι lam (orthogonalityPMF A ι) x₀ t).toMeasure ≤
      (1 - expectedContractionRate A ι lam) ^ t * ‖x₀ - minNormSol A b‖ ^ 2 := by
  let μ := orthogonalityPMF A ι
  let γ := expectedContractionRate A ι lam
  have h1_sub_nn : 0 ≤ 1 - γ := sub_nonneg.mpr (expectedContractionRate_le_one A ι hlam)
  induction t with
  | zero =>
      rw [regBlockMarkovPMF_zero, PMF.toMeasure_pure, integral_dirac, pow_zero, one_mul]
  | succ t ih =>
      have hp := support_regBlockMarkovPMF_finite A b ι lam μ x₀ t
      rw [regBlockMarkovPMF_succ, integral_bind_map_toMeasure hp μ]
      have hstep {x : EuclideanSpace ℝ n} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
          ∑ s : τ, (μ s).toReal *
              ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x -
                minNormSol A b‖ ^ 2 ≤
            (1 - γ) * ‖x - minNormSol A b‖ ^ 2 := by
        let e := x - minNormSol A b
        have he_mem : e ∈ (LinearMap.ker (expectedContractionMatrix A ι lam).toEuclideanLin)ᗮ := by
          rw [ker_expectedContractionMatrix_eq A ι hlam hcov, ← range_transpose_eq_ker_orthogonal]
          exact Submodule.sub_mem _ hx (minNormSol_mem_range_transpose A b)
        have hexp_eq :
            ∑ s : τ, (μ s).toReal *
                ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x -
                  minNormSol A b‖ ^ 2 =
              ‖e‖ ^ 2 - ⟪e, (expectedContractionMatrix A ι lam).toEuclideanLin e⟫_ℝ := by
          have hterm (s : τ) :
              (μ s).toReal *
                  ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x -
                    minNormSol A b‖ ^ 2 =
                orthogonalityWeight A ι s * ‖e‖ ^ 2 -
                  ⟪e, (orthogonalityWeight A ι s •
                    ((1 : Matrix n n ℝ) - (lam ^ 2) •
                      (((A.rowSubmatrix (ι s))ᵀ * A.rowSubmatrix (ι s) +
                        lam • (1 : Matrix n n ℝ))⁻¹ ^ 2))).toEuclideanLin e⟫_ℝ := by
            simp only [μ, toReal_orthogonalityPMF]
            rw [regBlockStep_rowSubmatrix_sub_minNormSol hb (ι s) hlam x]
            have hDs := (blockDropMatrix_properties (A.rowSubmatrix (ι s)) hlam).2.2.1 e
            rw [hDs, map_smul, LinearMap.smul_apply, real_inner_smul_right]; ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_orthogonalityWeight A ι,
            one_mul, expectedContractionMatrix_def, map_sum, LinearMap.sum_apply, inner_sum]
        have hcoerc := minPosEigenvalue_mul_norm_sq_le_inner_of_mem_orthogonal_ker
          (posSemidef_expectedContractionMatrix A ι hlam) he_mem
        rw [hexp_eq]
        change ‖e‖ ^ 2 - _ ≤ (1 - minPosEigenvalue (expectedContractionMatrix A ι lam)) * ‖e‖ ^ 2
        linarith
      calc ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              ∑ s : τ, (μ s).toReal *
                ‖regBlockStep (A.rowSubmatrix (ι s)) (rowSubvec b (ι s)) lam x -
                  minNormSol A b‖ ^ 2
          ≤ ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              ((1 - γ) * ‖x - minNormSol A b‖ ^ 2) :=
            Finset.sum_le_sum fun x hx_fin ↦ mul_le_mul_of_nonneg_left
              (hstep (mem_range_transpose_of_mem_support_regBlockMarkovPMF A b ι lam μ hx₀ t
                (hp.mem_toFinset.mp hx_fin)))
              ENNReal.toReal_nonneg
        _ = (1 - γ) * ∑ x ∈ hp.toFinset, (regBlockMarkovPMF A b ι lam μ x₀ t x).toReal *
              ‖x - minNormSol A b‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (1 - γ) * ∫ x, ‖x - minNormSol A b‖ ^ 2
              ∂(regBlockMarkovPMF A b ι lam μ x₀ t).toMeasure := by
            rw [(regBlockMarkovPMF A b ι lam μ x₀ t).integral_toMeasure_eq_sum_of_support_finite hp]
            simp [smul_eq_mul]
        _ ≤ (1 - γ) * ((1 - γ) ^ t * ‖x₀ - minNormSol A b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih h1_sub_nn
        _ = (1 - γ) ^ (t + 1) * ‖x₀ - minNormSol A b‖ ^ 2 := by rw [pow_succ']; ring

/-- **Expected exponential `L¹` convergence for arbitrary-rank blocks**: under
`orthogonalityPMF A ι`, when `b ∈ LinearMap.range A.toEuclideanLin`, `0 < lam`,
`x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`, and `ι s` cover `m` (`[Nonempty τ]`),
`𝔼[‖x_t - minNormSol A b‖] ≤
  Real.sqrt ((1 - expectedContractionRate A ι lam) ^ t) * ‖x₀ - minNormSol A b‖`. -/
theorem expected_norm_regBlockIter_sub_le [Nonempty τ] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin) (ι : ∀ s, r s ↪ m)
    (hcov : ∀ i : m, ∃ s : τ, i ∈ Set.range (ι s)) {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (t : ℕ) :
    ∫ x, ‖x - minNormSol A b‖
        ∂(regBlockMarkovPMF A b ι lam (orthogonalityPMF A ι) x₀ t).toMeasure ≤
      Real.sqrt ((1 - expectedContractionRate A ι lam) ^ t) * ‖x₀ - minNormSol A b‖ := by
  let p := regBlockMarkovPMF A b ι lam (orthogonalityPMF A ι) x₀ t
  have hp := support_regBlockMarkovPMF_finite A b ι lam (orthogonalityPMF A ι) x₀ t
  have h1_sub_nn : 0 ≤ 1 - expectedContractionRate A ι lam :=
    sub_nonneg.mpr (expectedContractionRate_le_one A ι hlam)
  have hsum_p : ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
    have hp1 : ∑ x ∈ hp.toFinset, p x = 1 := by
      rw [← p.tsum_coe]
      exact (tsum_eq_sum fun x hx ↦
        (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)).symm
    rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), hp1, ENNReal.toReal_one]
  have hjensen :
      (∫ x, ‖x - minNormSol A b‖ ∂p.toMeasure) ^ 2 ≤
        ∫ x, ‖x - minNormSol A b‖ ^ 2 ∂p.toMeasure := by
    rw [p.integral_toMeasure_eq_sum_of_support_finite hp,
      p.integral_toMeasure_eq_sum_of_support_finite hp]
    simp only [smul_eq_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq hp.toFinset
      (fun x ↦ Real.sqrt (p x).toReal)
      (fun x ↦ Real.sqrt (p x).toReal * ‖x - minNormSol A b‖)
    have hlhs :
        ∑ x ∈ hp.toFinset,
            Real.sqrt (p x).toReal * (Real.sqrt (p x).toReal * ‖x - minNormSol A b‖) =
          ∑ x ∈ hp.toFinset, (p x).toReal * ‖x - minNormSol A b‖ :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : ∑ x ∈ hp.toFinset, Real.sqrt (p x).toReal ^ 2 = 1 :=
      (Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg).trans hsum_p
    have hrhs2 :
        ∑ x ∈ hp.toFinset, (Real.sqrt (p x).toReal * ‖x - minNormSol A b‖) ^ 2 =
          ∑ x ∈ hp.toFinset, (p x).toReal * ‖x - minNormSol A b‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    exact hcs
  have hexp_nn : 0 ≤ ∫ x, ‖x - minNormSol A b‖ ∂p.toMeasure := integral_nonneg fun _ ↦ norm_nonneg _
  have hrhs_nn :
      0 ≤ Real.sqrt ((1 - expectedContractionRate A ι lam) ^ t) * ‖x₀ - minNormSol A b‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (sq_le_sq₀ hexp_nn hrhs_nn).mp ?_
  rw [mul_pow, Real.sq_sqrt (pow_nonneg h1_sub_nn t)]
  exact hjensen.trans (expected_norm_sq_regBlockIter_sub_le hb ι hcov hlam hx₀ t)

end ExpectedExponentialConvergence

end Papers.arxiv_2510_02156

end
