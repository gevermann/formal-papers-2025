module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ivan Oseledets,
   Ekaterina Muravleva, "Spectral Analysis of the Weighted Frobenius Objective",
   arXiv:2509.16783v1, https://arxiv.org/abs/2509.16783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.IncompleteCholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_16783.ObjectivesAndSpectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Triangular Preconditioner Factorizations, Hutchinson Trace Estimation, and CG Convergence

This module connects Sections 1–4 of Vladislav Trifonov, Ivan Oseledets, and Ekaterina
Muravleva, *Spectral Analysis of the Weighted Frobenius Objective* (`arXiv:2509.16783v1`) to
lower-triangular Cholesky / IC(0) factorizations `P = L * Lᵀ`, variational existence over closed
structured preconditioner classes, directional factor gradients, Gaussian Hutchinson stochastic
trace estimation (single-probe and mini-batch) of both Frobenius objectives, and spectral
conditioning and Conjugate Gradient convergence guarantees for the preconditioned system:

1. **Triangular Cholesky, IC(0) sparsity pattern, and variational existence**: invertibility,
   positive definiteness, and spectral modal decomposition for positive-diagonal lower-triangular
   factorizations `P = L * Lᵀ`, breakdown-free IC(0) factor membership in
   `Matrix.sparsitySubmodule ℝ A.icZeroSparsity`, preservation of positive definiteness under
   sparsity-preserving factor updates, and existence of a weighted Frobenius minimizer over any
   nonempty closed structured matrix class.
2. **Factor gradients and Gaussian Hutchinson stochastic trace estimation**: exact directional
   derivatives at `t = 0` of both the unweighted and weighted Frobenius objectives along factor
   perturbations `L + t • D`, trace representations, equivalence between probe residual norms and
   `ProbabilityTheory.hutchinsonEst` / `ProbabilityTheory.hutchinsonSampleEst`, and unbiasedness
   under independent standard Gaussian probes `𝒩(0, 1)` for both single-probe and mini-batch
   estimators.
3. **Preconditioned spectrum, conditioning, CG convergence, and witnesses**: Euclidean
   operator-norm error bound `‖P * A⁻¹ - 1‖_2 ≤ √(weightedFrobeniusObjective P A)`, eigenvalue
   localization of `A⁻¹/² * P * A⁻¹/²` inside `[1 - ε, 1 + ε]`, similarity of `P⁻¹ * A` and
   `P⁻¹/² * A * P⁻¹/²` preserving the spectrum, eigenvalue localization and extremal/condition-
   number bounds for `P⁻¹/² * A * P⁻¹/²`, Chebyshev CG convergence rate, and unconditional
   non-degenerate witnesses for both preconditioned conditioning improvement and the Gaussian
   Hutchinson probability space.

## Main declarations

All declarations live in `namespace Papers.arxiv_2509_16783`:

- `isUnit_of_isLowerTriangular_diag_pos`, `posDef_mul_transpose_of_isLowerTriangular_diag_pos`,
  `spectral_decomposition_choleskyFactor`, `posDef_icFactor_mul_transpose`,
  `isLowerTriangular_of_mem_icZeroSparsity`, `posDef_mul_transpose_of_mem_icZeroSparsity`,
  `exists_isMinOn_weightedFrobeniusObjective`: Cholesky/IC(0) sparsity-pattern guarantees and
  variational existence over closed structured classes.
- `hasDerivAt_unweightedFrobeniusObjective_factor`,
  `hasDerivAt_weightedFrobeniusObjective_factor`, `unweightedFrobeniusObjective_eq_trace`,
  `weightedFrobeniusObjective_eq_trace`, `sum_sq_mulVec_eq_hutchinsonEst`,
  `integral_sum_sq_mulVec_gaussian_eq_unweightedFrobeniusObjective`,
  `integral_sum_sq_mulVec_gaussian_eq_weightedFrobeniusObjective`,
  `hutchinsonSampleEst_eq_mean_sum_sq_mulVec`,
  `integral_hutchinsonSampleEst_eq_weightedFrobeniusObjective`: directional factor gradients,
  trace identities, and single-probe and mini-batch Gaussian Hutchinson unbiasedness.
- `l2_opNorm_mul_inv_sub_one_le_sqrt_weightedFrobeniusObjective`,
  `eigenvalues_inv_sqrt_conj_mem_Icc_of_weightedFrobeniusObjective_le`,
  `spectrum_inv_mul_eq_inv_sqrt_conj`,
  `eigenvalues_preconditioned_mem_Icc_of_weightedFrobeniusObjective_lt_one`,
  `spectralCond_preconditioned_le_of_weightedFrobeniusObjective_lt_one`,
  `cgIterate_preconditioned_le_of_weightedFrobeniusObjective_lt_one`,
  `exists_nontrivial_precond_conditioning_witness`,
  `exists_nontrivial_gaussian_hutchinson_witness`: preconditioned spectrum, eigenvalue clustering,
  condition-number bound, CG convergence rate, and non-vacuity witnesses.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 1, Eq. (1)–(2) (`IEEE-conference-template-062824.tex:77-87`),
    Section 2, Lemma 2.1 (`IEEE-conference-template-062824.tex:99-130`),
    Section 3 (`IEEE-conference-template-062824.tex:150-192`: IC(0) triangular factorizations,
    factor gradient updates, and Gaussian Hutchinson estimation), and
    Section 4 (`IEEE-conference-template-062824.tex:194-238`: spectral conditioning of `P⁻¹ * A`
    and Conjugate Gradient convergence).
-/

public section

namespace Papers.arxiv_2509_16783

open MeasureTheory Matrix
open scoped MatrixOrder

/-! ### 1. Triangular Cholesky, IC(0) Sparsity Pattern, and Variational Existence -/

section TriangularCholesky

/-- Any real lower-triangular matrix with strictly positive diagonal entries is a unit. -/
theorem isUnit_of_isLowerTriangular_diag_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {L : Matrix ι ι ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 < L i i) :
    IsUnit L := by
  have hdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne'
  exact L.isUnit_iff_isUnit_det.mpr hdet

/-- For any real lower-triangular matrix `L` with strictly positive diagonal entries, the factored
preconditioner `L * Lᵀ` is symmetric positive definite. -/
theorem posDef_mul_transpose_of_isLowerTriangular_diag_pos
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : Matrix ι ι ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 < L i i) :
    (L * Lᵀ).PosDef := by
  classical
  exact posDef_self_mul_transpose_of_isUnit (isUnit_of_isLowerTriangular_diag_pos hL hdiag)

/-- Joint SPD guarantee and spectral modal decomposition for a positive-diagonal lower-triangular
factorization `P = L * Lᵀ` against an SPD matrix `A = Q * Matrix.diagonal lam * Qᵀ`. -/
theorem spectral_decomposition_choleskyFactor
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A Q L : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 < L i i) :
    (L * Lᵀ).PosDef ∧
      unweightedFrobeniusObjective (L * Lᵀ) A = ∑ j : ι, modalErrorEnergy Q (L * Lᵀ - A) j ∧
      weightedFrobeniusObjective (L * Lᵀ) A =
        ∑ j : ι, modalErrorEnergy Q (L * Lᵀ - A) j / lam j ^ 2 :=
  ⟨posDef_mul_transpose_of_isLowerTriangular_diag_pos hL hdiag,
    spectral_decomposition_objectives hA hQ hEig⟩

/-- For a breakdown-free matrix `A` on its zero-fill incomplete Cholesky sparsity pattern
`A.icZeroSparsity`, the canonical IC(0) factor `L₀ := A.icFactor A.icZeroSparsity` is an
incomplete Cholesky factor lying in `Matrix.sparsitySubmodule ℝ A.icZeroSparsity`, is lower
triangular with strictly positive diagonal entries, and induces an SPD preconditioner
`L₀ * L₀ᵀ`. -/
theorem posDef_icFactor_mul_transpose
    {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℝ}
    (hbf : A.IsICBreakdownFree A.icZeroSparsity) :
    let L₀ := A.icFactor A.icZeroSparsity
    A.IsIncompleteCholesky L₀ A.icZeroSparsity ∧
      L₀ ∈ Matrix.sparsitySubmodule ℝ A.icZeroSparsity ∧
      L₀.IsLowerTriangular ∧
      (∀ i, 0 < L₀ i i) ∧
      (L₀ * L₀ᵀ).PosDef := by
  intro L₀
  have hIC : A.IsIncompleteCholesky L₀ A.icZeroSparsity :=
    hbf.isIncompleteCholesky_icFactor (Matrix.isLowerSparsityPattern_icZeroSparsity A)
  refine ⟨hIC,
    Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mpr hIC.supportPattern_subset,
    hIC.isLowerTriangular, hIC.diag_pos, hIC.posDef_mul_transpose⟩

/-- Every matrix supported on the IC(0) sparsity pattern `A.icZeroSparsity` is lower triangular. -/
theorem isLowerTriangular_of_mem_icZeroSparsity
    {ι : Type*} [LinearOrder ι] {A L : Matrix ι ι ℝ}
    (hL : L ∈ Matrix.sparsitySubmodule ℝ A.icZeroSparsity) :
    L.IsLowerTriangular :=
  Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mp
    (Matrix.sparsitySubmodule_mono ℝ
      (Matrix.isLowerSparsityPattern_iff.mp (Matrix.isLowerSparsityPattern_icZeroSparsity A)).2 hL)

/-- Any factor `L` supported on `A.icZeroSparsity` with strictly positive diagonal entries defines
an SPD preconditioner `L * Lᵀ`. In particular, sparsity-preserving gradient updates initialized at
IC(0) remain SPD whenever the diagonal entries stay positive. -/
theorem posDef_mul_transpose_of_mem_icZeroSparsity
    {ι : Type*} [Fintype ι] [LinearOrder ι] {A L : Matrix ι ι ℝ}
    (hL : L ∈ Matrix.sparsitySubmodule ℝ A.icZeroSparsity) (hdiag : ∀ i, 0 < L i i) :
    (L * Lᵀ).PosDef :=
  posDef_mul_transpose_of_isLowerTriangular_diag_pos
    (isLowerTriangular_of_mem_icZeroSparsity hL) hdiag

/-- Variational existence for the weighted Frobenius objective: for an SPD matrix `A` and any
nonempty closed structured matrix class `S : Set (Matrix n n ℝ)`, there exists a minimizer
`Phat ∈ S` of `P ↦ weightedFrobeniusObjective P A` over `S`. -/
theorem exists_isMinOn_weightedFrobeniusObjective
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    {S : Set (Matrix n n ℝ)} (hSne : S.Nonempty) (hSclosed : IsClosed S) :
    ∃ Phat ∈ S, ∀ P ∈ S, weightedFrobeniusObjective Phat A ≤ weightedFrobeniusObjective P A := by
  have hAsymm : A.IsSymm := hA.isHermitian.isSymm
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsymm.eq]
  have hAinv_sq : (A⁻¹ * A⁻¹).PosDef := by
    simpa only [hAinv_symm] using posDef_self_mul_transpose_of_isUnit hA.inv.isUnit
  obtain ⟨Phat, hPhatS, hmin⟩ :=
    Matrix.exists_isMinOn_colWeightedFrobeniusNormSq hAinv_sq hSne hSclosed A
  refine ⟨Phat, hPhatS, fun P hP ↦ ?_⟩
  rw [weightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq hAsymm,
    weightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq hAsymm]
  exact hmin P hP

end TriangularCholesky

/-! ### 2. Factor Gradients and Gaussian Hutchinson Trace Estimation -/

section HutchinsonObjectives

private lemma hasDerivAt_quadratic_sq_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a + t * b + t ^ 2 * c) ^ 2) (2 * a * b) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b + t ^ 2 * c) b 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t * b) (0 + 1 * b) 0 :=
      (hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * c) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)
    convert h1.add h2 using 1
    ring
  convert hlin.pow 2 using 1
  ring

private lemma factor_perturbation_sub_eq {n : Type*} [Fintype n] (L D A : Matrix n n ℝ) (t : ℝ) :
    (L + t • D) * (L + t • D)ᵀ - A =
      (L * Lᵀ - A) + t • (D * Lᵀ + L * Dᵀ) + (t ^ 2) • (D * Dᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma sum_mul_transpose_eq_sum_mul_left {n : Type*} [Fintype n]
    (X L D : Matrix n n ℝ) :
    ∑ i : n, ∑ j : n, X i j * (D * Lᵀ) i j = ∑ i : n, ∑ j : n, (X * L) i j * D i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : n, ∑ j : n, X i j * ∑ k : n, D i k * L j k
        = ∑ i : n, ∑ j : n, ∑ k : n, X i j * L j k * D i k := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : n, ∑ k : n, ∑ j : n, X i j * L j k * D i k :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : n, ∑ k : n, (∑ j : n, X i j * L j k) * D i k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]

private lemma sum_mul_left_transpose_eq_sum_transpose_mul {n : Type*} [Fintype n]
    (X L D : Matrix n n ℝ) :
    ∑ i : n, ∑ j : n, X i j * (L * Dᵀ) i j = ∑ i : n, ∑ j : n, (Xᵀ * L) i j * D i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : n, ∑ j : n, X i j * ∑ k : n, L i k * D j k
        = ∑ i : n, ∑ j : n, ∑ k : n, X i j * L i k * D j k := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : n, ∑ i : n, ∑ k : n, X i j * L i k * D j k := Finset.sum_comm
    _ = ∑ j : n, ∑ k : n, ∑ i : n, X i j * L i k * D j k :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : n, ∑ k : n, (∑ i : n, X i j * L i k) * D j k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]

/-- Exact directional derivative at `t = 0` of the unweighted Frobenius objective
`t ↦ unweightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A` for symmetric `A`, giving
the Euclidean factor gradient `4 * (L * Lᵀ - A) * L`. -/
theorem hasDerivAt_unweightedFrobeniusObjective_factor
    {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (L D : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ unweightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A)
      (4 * ∑ i : n, ∑ j : n, ((L * Lᵀ - A) * L) i j * D i j) 0 := by
  let E : Matrix n n ℝ := L * Lᵀ - A
  let B : Matrix n n ℝ := D * Lᵀ + L * Dᵀ
  let C : Matrix n n ℝ := D * Dᵀ
  have hfun : (fun t : ℝ ↦ unweightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A) =
      fun t : ℝ ↦ ∑ i : n, ∑ j : n, (E i j + t * B i j + t ^ 2 * C i j) ^ 2 := by
    funext t
    rw [unweightedFrobeniusObjective_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt := congrFun (congrFun (factor_perturbation_sub_eq L D A t) i) j
    simpa only [E, B, C, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (· ^ 2) hpt
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ ∑ i : n, ∑ j : n, (E i j + t * B i j + t ^ 2 * C i j) ^ 2)
        (∑ i : n, ∑ j : n, 2 * E i j * B i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact hasDerivAt_quadratic_sq_zero (E i j) (B i j) (C i j)
  have hE_symm : Eᵀ = E := by
    dsimp [E]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq]
  have hval : ∑ i : n, ∑ j : n, 2 * E i j * B i j =
      4 * ∑ i : n, ∑ j : n, (E * L) i j * D i j := by
    have hsplit : ∑ i : n, ∑ j : n, 2 * E i j * B i j =
        2 * (∑ i : n, ∑ j : n, E i j * (D * Lᵀ) i j +
          ∑ i : n, ∑ j : n, E i j * (L * Dᵀ) i j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [B, Matrix.add_apply]
      ring
    rw [hsplit, sum_mul_transpose_eq_sum_mul_left, sum_mul_left_transpose_eq_sum_transpose_mul,
      hE_symm]
    ring
  rw [hfun, ← hval]
  exact hderiv

/-- Exact directional derivative at `t = 0` of the weighted Frobenius objective
`t ↦ weightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A` for SPD `A`, giving the
symmetrized factor gradient
`2 * ((L * Lᵀ - A) * (A⁻¹ * A⁻¹) + (A⁻¹ * A⁻¹) * (L * Lᵀ - A)) * L`. -/
theorem hasDerivAt_weightedFrobeniusObjective_factor
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (L D : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A)
      (2 * ∑ i : n, ∑ j : n,
        (((L * Lᵀ - A) * (A⁻¹ * A⁻¹) + (A⁻¹ * A⁻¹) * (L * Lᵀ - A)) * L) i j * D i j) 0 := by
  let E : Matrix n n ℝ := L * Lᵀ - A
  let B : Matrix n n ℝ := D * Lᵀ + L * Dᵀ
  let C : Matrix n n ℝ := D * Dᵀ
  let W : Matrix n n ℝ := A⁻¹ * A⁻¹
  have hAsymm : A.IsSymm := hA.isHermitian.isSymm
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsymm.eq]
  have hE_symm : Eᵀ = E := by
    dsimp [E]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm.eq]
  have hfun : (fun t : ℝ ↦ weightedFrobeniusObjective ((L + t • D) * (L + t • D)ᵀ) A) =
      fun t : ℝ ↦ ∑ i : n, ∑ j : n,
        ((E * A⁻¹) i j + t * (B * A⁻¹) i j + t ^ 2 * (C * A⁻¹) i j) ^ 2 := by
    funext t
    rw [weightedFrobeniusObjective_def, frobenius_norm_sq_eq_trace_transpose_mul_self]
    have htr : ∀ M : Matrix n n ℝ, (Mᵀ * M).trace = ∑ i : n, ∑ j : n, M i j ^ 2 := fun M ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [htr]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ((L + t • D) * (L + t • D)ᵀ - A) * A⁻¹ =
        E * A⁻¹ + t • (B * A⁻¹) + (t ^ 2) • (C * A⁻¹) := by
      rw [factor_perturbation_sub_eq L D A t, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul]
    have hpt := congrFun (congrFun hmul i) j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (· ^ 2) hpt
  have hderiv :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i : n, ∑ j : n,
          ((E * A⁻¹) i j + t * (B * A⁻¹) i j + t ^ 2 * (C * A⁻¹) i j) ^ 2)
        (∑ i : n, ∑ j : n, 2 * (E * A⁻¹) i j * (B * A⁻¹) i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact hasDerivAt_quadratic_sq_zero ((E * A⁻¹) i j) ((B * A⁻¹) i j) ((C * A⁻¹) i j)
  have hsum_mul_right : ∀ X Y : Matrix n n ℝ,
      ∑ i : n, ∑ j : n, (X * A⁻¹) i j * (Y * A⁻¹) i j =
        ∑ i : n, ∑ j : n, (X * W) i j * Y i j := fun X Y ↦ by
    have htr1 : ∑ i : n, ∑ j : n, (X * A⁻¹) i j * (Y * A⁻¹) i j =
        ((X * A⁻¹)ᵀ * (Y * A⁻¹)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    have htr2 : ∑ i : n, ∑ j : n, (X * W) i j * Y i j = ((X * W)ᵀ * Y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [htr1, htr2, Matrix.transpose_mul, hAinv_symm, Matrix.transpose_mul]
    have hW_symm : Wᵀ = W := by
      dsimp [W]
      rw [Matrix.transpose_mul, hAinv_symm]
    rw [hW_symm]
    calc
      (A⁻¹ * Xᵀ * (Y * A⁻¹)).trace = ((A⁻¹ * Xᵀ * Y) * A⁻¹).trace := by
            simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * (A⁻¹ * Xᵀ * Y)).trace := Matrix.trace_mul_comm _ _
      _ = (W * Xᵀ * Y).trace := by
            dsimp [W]
            simp only [Matrix.mul_assoc]
  have hEW_symm : (E * W)ᵀ = W * E := by
    dsimp [W]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAinv_symm, hE_symm, Matrix.mul_assoc]
  have hval : ∑ i : n, ∑ j : n, 2 * (E * A⁻¹) i j * (B * A⁻¹) i j =
      2 * ∑ i : n, ∑ j : n, ((E * W + W * E) * L) i j * D i j := by
    have hfactor : ∑ i : n, ∑ j : n, 2 * (E * A⁻¹) i j * (B * A⁻¹) i j =
        2 * ∑ i : n, ∑ j : n, (E * A⁻¹) i j * (B * A⁻¹) i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hsum_mul_right E B]
    congr 1
    calc
      ∑ i : n, ∑ j : n, (E * W) i j * B i j
          = ∑ i : n, ∑ j : n, (E * W) i j * (D * Lᵀ) i j +
              ∑ i : n, ∑ j : n, (E * W) i j * (L * Dᵀ) i j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [B, Matrix.add_apply]
              ring
      _ = ∑ i : n, ∑ j : n, (E * W * L) i j * D i j +
            ∑ i : n, ∑ j : n, ((E * W)ᵀ * L) i j * D i j := by
            rw [sum_mul_transpose_eq_sum_mul_left, sum_mul_left_transpose_eq_sum_transpose_mul]
      _ = ∑ i : n, ∑ j : n, ((E * W + W * E) * L) i j * D i j := by
            rw [hEW_symm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.add_mul, Matrix.add_apply, add_mul]
  rw [hfun, ← hval]
  exact hderiv

/-- Trace representation of the unweighted Frobenius objective:
`unweightedFrobeniusObjective P A = ((P - A)ᵀ * (P - A)).trace`. -/
theorem unweightedFrobeniusObjective_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) :
    unweightedFrobeniusObjective P A = ((P - A)ᵀ * (P - A)).trace := by
  rw [unweightedFrobeniusObjective_def, frobenius_norm_sq_eq_trace_transpose_mul_self]

/-- Trace representation of the weighted Frobenius objective:
`weightedFrobeniusObjective P A = (((P - A) * A⁻¹)ᵀ * ((P - A) * A⁻¹)).trace`. -/
theorem weightedFrobeniusObjective_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) :
    weightedFrobeniusObjective P A = (((P - A) * A⁻¹)ᵀ * ((P - A) * A⁻¹)).trace := by
  rw [weightedFrobeniusObjective_def, frobenius_norm_sq_eq_trace_transpose_mul_self]

/-- Squared Euclidean norm of a matrix-vector probe equals the Hutchinson form on `Mᵀ * M`:
`∑ i, (M *ᵥ (fun j ↦ z j ω)) i ^ 2 = ProbabilityTheory.hutchinsonEst (Mᵀ * M) z ω`. -/
theorem sum_sq_mulVec_eq_hutchinsonEst {m n Ω : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (z : n → Ω → ℝ) (ω : Ω) :
    ∑ i : m, (M *ᵥ (fun j ↦ z j ω)) i ^ 2 = ProbabilityTheory.hutchinsonEst (Mᵀ * M) z ω := by
  rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  simp only [Matrix.mulVec, dotProduct, sq, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : m, (∑ j : n, M i j * z j ω) * (∑ k : n, M i k * z k ω)
        = ∑ i : m, ∑ j : n, ∑ k : n, M i j * M i k * z j ω * z k ω := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : n, ∑ i : m, ∑ k : n, M i j * M i k * z j ω * z k ω := Finset.sum_comm
    _ = ∑ j : n, ∑ k : n, ∑ i : m, M i j * M i k * z j ω * z k ω :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : n, ∑ k : n, (∑ i : m, M i j * M i k) * z j ω * z k ω := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]

/-- Unbiased Gaussian Hutchinson estimation of the unweighted Frobenius objective: for independent
standard normal probe coordinates `Z`, the expected squared residual norm
`∫ ω, ∑ i, ((P - A) *ᵥ (fun j ↦ Z j ω)) i ^ 2 ∂μ` equals `unweightedFrobeniusObjective P A`. -/
theorem integral_sum_sq_mulVec_gaussian_eq_unweightedFrobeniusObjective
    {m n Ω : Type*} [Fintype m] [Fintype n] [MeasurableSpace Ω] {μ : Measure Ω}
    (P A : Matrix m n ℝ) {Z : n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hZ : ∀ i, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) μ) :
    ∫ ω, ∑ i : m, ((P - A) *ᵥ (fun j ↦ Z j ω)) i ^ 2 ∂μ =
      unweightedFrobeniusObjective P A := by
  simp_rw [sum_sq_mulVec_eq_hutchinsonEst]
  rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian _ hindep hZ,
    ← unweightedFrobeniusObjective_eq_trace]

/-- Unbiased Gaussian Hutchinson estimation of the weighted Frobenius objective: for independent
standard normal probe coordinates `Z`, the expected squared preconditioned residual norm
`∫ ω, ∑ i, (((P - A) * A⁻¹) *ᵥ (fun j ↦ Z j ω)) i ^ 2 ∂μ` equals
`weightedFrobeniusObjective P A`. -/
theorem integral_sum_sq_mulVec_gaussian_eq_weightedFrobeniusObjective
    {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    (P A : Matrix n n ℝ) {Z : n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hZ : ∀ i, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) μ) :
    ∫ ω, ∑ i : n, (((P - A) * A⁻¹) *ᵥ (fun j ↦ Z j ω)) i ^ 2 ∂μ =
      weightedFrobeniusObjective P A := by
  simp_rw [sum_sq_mulVec_eq_hutchinsonEst]
  rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian _ hindep hZ,
    ← weightedFrobeniusObjective_eq_trace]

/-- Mini-batch sample mean of squared matrix-vector probe norms equals the mini-batch Hutchinson
sample estimator `ProbabilityTheory.hutchinsonSampleEst (Eᵀ * E) M Z ω`. -/
theorem hutchinsonSampleEst_eq_mean_sum_sq_mulVec {m n Ω : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℝ) (M : ℕ) (Z : Fin M → n → Ω → ℝ) (ω : Ω) :
    (M : ℝ)⁻¹ * ∑ q : Fin M, ∑ i : m, (E *ᵥ (fun j ↦ Z q j ω)) i ^ 2 =
      ProbabilityTheory.hutchinsonSampleEst (Eᵀ * E) M Z ω := by
  rw [ProbabilityTheory.hutchinsonSampleEst_def]
  simp_rw [sum_sq_mulVec_eq_hutchinsonEst]

private lemma integrable_sum_sq_mulVec_gaussian
    {m n Ω : Type*} [Fintype m] [Fintype n] [MeasurableSpace Ω] {μ : Measure Ω}
    (E : Matrix m n ℝ) {Z : n → Ω → ℝ}
    (hZ : ∀ j, ProbabilityTheory.HasLaw (Z j) (ProbabilityTheory.gaussianReal 0 1) μ) :
    Integrable (fun ω ↦ ∑ i : m, (E *ᵥ (fun j ↦ Z j ω)) i ^ 2) μ := by
  have hmem : ∀ j : n, MemLp (Z j) 2 μ := fun j ↦ by
    have hid : MemLp (id : ℝ → ℝ) 2 (μ.map (Z j)) := by
      rw [(hZ j).map_eq]
      exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hid.aestronglyMeasurable (hZ j).aemeasurable).mp hid
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hlin : MemLp (fun ω ↦ (E *ᵥ (fun j ↦ Z j ω)) i) 2 μ := by
    have hsum : (fun ω ↦ (E *ᵥ (fun j ↦ Z j ω)) i) = fun ω ↦ ∑ j : n, E i j * Z j ω := by
      funext ω
      simp only [Matrix.mulVec, dotProduct]
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (E i j)
  exact hlin.integrable_sq

/-- Unbiased mini-batch Gaussian Hutchinson estimation of the weighted Frobenius objective: for
`0 < M` batches of independent standard normal probe coordinates `Z q`, the expected batch average
of squared preconditioned residual norms equals `weightedFrobeniusObjective P A`. -/
theorem integral_hutchinsonSampleEst_eq_weightedFrobeniusObjective
    {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    (P A : Matrix n n ℝ) {M : ℕ} (hM : 0 < M) {Z : Fin M → n → Ω → ℝ}
    (hindep : ∀ q : Fin M, ProbabilityTheory.iIndepFun (Z q) μ)
    (hZ : ∀ q : Fin M, ∀ j : n,
      ProbabilityTheory.HasLaw (Z q j) (ProbabilityTheory.gaussianReal 0 1) μ) :
    ∫ ω, (M : ℝ)⁻¹ * ∑ q : Fin M,
        ∑ i : n, (((P - A) * A⁻¹) *ᵥ (fun j ↦ Z q j ω)) i ^ 2 ∂μ =
      weightedFrobeniusObjective P A := by
  rw [integral_const_mul,
    integral_finsetSum _ fun q _ ↦ integrable_sum_sq_mulVec_gaussian ((P - A) * A⁻¹) (hZ q)]
  simp_rw [integral_sum_sq_mulVec_gaussian_eq_weightedFrobeniusObjective P A (hindep _) (hZ _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne')]

end HutchinsonObjectives

/-! ### 3. Preconditioned Spectrum, Conditioning, CG Convergence, and Witnesses -/

section PreconditionedCG

private lemma isUnit_sqrt_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma isSymm_minEigenvalue_congr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) :
    hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_congr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma posDef_spectralCond_congr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A = B) :
    hA.spectralCond = hB.spectralCond := by
  subst h; rfl

/-- For an SPD matrix `A`, the Euclidean operator norm of `P * A⁻¹ - 1` is bounded above by the
square root of `weightedFrobeniusObjective P A`. -/
theorem l2_opNorm_mul_inv_sub_one_le_sqrt_weightedFrobeniusObjective
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (open scoped Matrix.Norms.L2Operator in ‖P * A⁻¹ - 1‖) ≤
      Real.sqrt (weightedFrobeniusObjective P A) := by
  open scoped Matrix.Norms.Frobenius in
  rw [weightedFrobeniusObjective_eq_sub_one hA.isUnit, Real.sqrt_sq (norm_nonneg _)]
  exact l2_opNorm_le_frobenius (P * A⁻¹ - 1)

private lemma mem_Icc_of_inv_sqrt_conj_mulVec_eq_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (hobj : weightedFrobeniusObjective P A ≤ ε ^ 2)
    {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (heig : ((CFC.sqrt A)⁻¹ * P * (CFC.sqrt A)⁻¹) *ᵥ v = μ • v) :
    μ ∈ Set.Icc (1 - ε) (1 + ε) := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef hA
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_inv_mul : S⁻¹ * S = 1 := nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := mul_nonsing_inv S hS_det
  have hinv_inv : S⁻¹ * S⁻¹ = A⁻¹ := by rw [← Matrix.mul_inv_rev, hSS]
  have hconj : S * (S⁻¹ * P * S⁻¹) * S⁻¹ = P * A⁻¹ := by
    calc
      S * (S⁻¹ * P * S⁻¹) * S⁻¹ = (S * S⁻¹) * P * (S⁻¹ * S⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = P * A⁻¹ := by rw [hS_mul_inv, Matrix.one_mul, hinv_inv]
  let w : ι → ℝ := S *ᵥ v
  have hw_ne : w ≠ 0 := fun h0 ↦
    hv (mulVec_injective_iff_isUnit.mpr hS_unit (by simpa [w] using h0))
  have hS_inv_mulVec : S⁻¹ *ᵥ (S *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hS_inv_mul, Matrix.one_mulVec]
  have hw_eig : (P * A⁻¹) *ᵥ w = μ • w := by
    calc
      (P * A⁻¹) *ᵥ w = (S * (S⁻¹ * P * S⁻¹) * S⁻¹) *ᵥ (S *ᵥ v) := by rw [hconj]
      _ = (S * (S⁻¹ * P * S⁻¹)) *ᵥ (S⁻¹ *ᵥ (S *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
      _ = (S * (S⁻¹ * P * S⁻¹)) *ᵥ v := by rw [hS_inv_mulVec]
      _ = S *ᵥ ((S⁻¹ * P * S⁻¹) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = S *ᵥ (μ • v) := by rw [heig]
      _ = μ • w := by rw [Matrix.mulVec_smul]
  have hw_sub : (P * A⁻¹ - 1) *ᵥ w = (μ - 1) • w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw_eig, sub_smul, one_smul]
  open scoped Matrix.Norms.L2Operator in
  let wLp : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  open scoped Matrix.Norms.L2Operator in
  have hwLp_pos : 0 < ‖wLp‖ := norm_pos_iff.mpr fun h0 ↦
    hw_ne (by simpa [wLp] using congrArg WithLp.ofLp h0)
  open scoped Matrix.Norms.L2Operator in
  have hlin : (P * A⁻¹ - 1).toEuclideanLin wLp = (μ - 1) • wLp := by
    apply WithLp.ofLp_injective 2
    change (P * A⁻¹ - 1) *ᵥ w = (μ - 1) • w
    exact hw_sub
  open scoped Matrix.Norms.L2Operator in
  have hle : ‖(P * A⁻¹ - 1).toEuclideanLin wLp‖ ≤ ‖P * A⁻¹ - 1‖ * ‖wLp‖ :=
    (P * A⁻¹ - 1).l2_opNorm_mulVec wLp
  open scoped Matrix.Norms.L2Operator in
  rw [hlin, norm_smul, Real.norm_eq_abs] at hle
  have habs : |μ - 1| ≤ (open scoped Matrix.Norms.L2Operator in ‖P * A⁻¹ - 1‖) :=
    le_of_mul_le_mul_right hle hwLp_pos
  have hsqrt : Real.sqrt (weightedFrobeniusObjective P A) ≤ ε := by
    rw [← Real.sqrt_sq hε]
    exact Real.sqrt_le_sqrt hobj
  have habs_le : |μ - 1| ≤ ε :=
    habs.trans ((l2_opNorm_mul_inv_sub_one_le_sqrt_weightedFrobeniusObjective hA).trans hsqrt)
  rcases abs_le.mp habs_le with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Eigenvalue clustering for `A⁻¹/² * P * A⁻¹/²`: if `A` and `P` are SPD, `0 ≤ ε`, and
`weightedFrobeniusObjective P A ≤ ε ^ 2`, then every eigenvalue of `(CFC.sqrt A)⁻¹ * P *
(CFC.sqrt A)⁻¹` lies in `[1 - ε, 1 + ε]`. -/
theorem eigenvalues_inv_sqrt_conj_mem_Icc_of_weightedFrobeniusObjective_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (hobj : weightedFrobeniusObjective P A ≤ ε ^ 2) (i : ι) :
    (hA.inv_sqrt_conj hP).isHermitian.eigenvalues i ∈ Set.Icc (1 - ε) (1 + ε) := by
  let hB := hA.inv_sqrt_conj hP
  let v : ι → ℝ := ⇑(hB.isHermitian.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := hB.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hvec : hB.isHermitian.eigenvectorBasis i = 0 :=
      WithLp.ofLp_injective 2 (by simpa [v] using h0)
    simp [hvec] at hnorm
  exact mem_Icc_of_inv_sqrt_conj_mulVec_eq_smul hA hε hobj hv_ne
    (hB.isHermitian.mulVec_eigenvectorBasis i)

/-- Spectral similarity between the left-preconditioned matrix `P⁻¹ * A` and its symmetric
preconditioned form `(CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹` for any SPD preconditioner `P`. -/
theorem spectrum_inv_mul_eq_inv_sqrt_conj
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    spectrum ℝ (P⁻¹ * A) = spectrum ℝ ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹) := by
  let S : Matrix ι ι ℝ := CFC.sqrt P
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef hP
  let u : (Matrix ι ι ℝ)ˣ := hS_unit.unit
  have hu : (u : Matrix ι ι ℝ) = S := hS_unit.unit_spec
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hu_inv : ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = S⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← hu]
    exact u.inv_mul
  have hinv_sq : S⁻¹ * S⁻¹ = P⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hconj : (u : Matrix ι ι ℝ) * (P⁻¹ * A) * ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) =
      S⁻¹ * A * S⁻¹ := by
    rw [hu, hu_inv, ← hinv_sq]
    calc
      S * (S⁻¹ * S⁻¹ * A) * S⁻¹ = (S * S⁻¹) * S⁻¹ * A * S⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = S⁻¹ * A * S⁻¹ := by
            rw [mul_nonsing_inv S hS_det, Matrix.one_mul]
  rw [← spectrum.units_conjugate (a := P⁻¹ * A) (u := u), hconj]

/-- Extremal eigenvalue and spectral condition-number bounds for the symmetrized preconditioned
system `P⁻¹/² * A * P⁻¹/²`: when `A` and `P` are SPD, `0 ≤ ε < 1`, and
`weightedFrobeniusObjective P A ≤ ε ^ 2`, we have
`(1 + ε)⁻¹ ≤ λ_min(P⁻¹/² A P⁻¹/²)`, `λ_max(P⁻¹/² A P⁻¹/²) ≤ (1 - ε)⁻¹`, and
`κ₂(P⁻¹/² A P⁻¹/²) ≤ (1 + ε) / (1 - ε)`. -/
theorem spectralCond_preconditioned_le_of_weightedFrobeniusObjective_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hobj : weightedFrobeniusObjective P A ≤ ε ^ 2) :
    (1 + ε)⁻¹ ≤ (hP.inv_sqrt_conj hA).isHermitian.isSymm.minEigenvalue ∧
      (hP.inv_sqrt_conj hA).isHermitian.isSymm.maxEigenvalue ≤ (1 - ε)⁻¹ ∧
      (hP.inv_sqrt_conj hA).spectralCond ≤ (1 + ε) / (1 - ε) := by
  let B : Matrix ι ι ℝ := (CFC.sqrt A)⁻¹ * P * (CFC.sqrt A)⁻¹
  have hB : B.PosDef := hA.inv_sqrt_conj hP
  have hB_min_ge : 1 - ε ≤ hB.isHermitian.isSymm.minEigenvalue := by
    obtain ⟨v, hv1, hveig⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (mem_Icc_of_inv_sqrt_conj_mulVec_eq_smul hA hε0 hobj hv_ne hveig).1
  have hB_max_le : hB.isHermitian.isSymm.maxEigenvalue ≤ 1 + ε := by
    obtain ⟨w, hw1, hweig⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    exact (mem_Icc_of_inv_sqrt_conj_mulVec_eq_smul hA hε0 hobj hw_ne hweig).2
  let X : Matrix ι ι ℝ := CFC.sqrt A * (CFC.sqrt P)⁻¹
  have hSA_unit : IsUnit (CFC.sqrt A) := isUnit_sqrt_of_posDef hA
  have hSP_unit : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef hP
  have hX : IsUnit X := hSA_unit.mul (isUnit_nonsing_inv_iff.mpr hSP_unit)
  have hSA_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSP_symm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hSP_inv_symm : (CFC.sqrt P)⁻¹ᵀ = (CFC.sqrt P)⁻¹ := by
    rw [transpose_nonsing_inv, hSP_symm]
  have hXtX : Xᵀ * X = (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹ := by
    dsimp [X]
    rw [transpose_mul, hSA_symm, hSP_inv_symm]
    calc
      (CFC.sqrt P)⁻¹ * CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt P)⁻¹)
          = (CFC.sqrt P)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt P)⁻¹ := by
              simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hXXt : X * Xᵀ = B⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hSA_det : IsUnit (CFC.sqrt A).det :=
      (CFC.sqrt A).isUnit_iff_isUnit_det.mp hSA_unit
    have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
    have hSP_inv_sq : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
      rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    dsimp [B, X]
    rw [transpose_mul, hSA_symm, hSP_inv_symm]
    calc
      (CFC.sqrt A)⁻¹ * P * (CFC.sqrt A)⁻¹ *
          (CFC.sqrt A * (CFC.sqrt P)⁻¹ * ((CFC.sqrt P)⁻¹ * CFC.sqrt A))
          = (CFC.sqrt A)⁻¹ * P * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) *
              ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) * CFC.sqrt A := by
              simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A)⁻¹ * (P * P⁻¹) * CFC.sqrt A := by
            rw [nonsing_inv_mul (CFC.sqrt A) hSA_det, Matrix.mul_one, hSP_inv_sq]
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A)⁻¹ * CFC.sqrt A := by
            rw [mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul (CFC.sqrt A) hSA_det
  have hXXt_pd := posDef_self_mul_transpose_of_isUnit hX
  have hXtX_pd := posDef_transpose_mul_self_of_isUnit hX
  have hmin_eq :
      (hP.inv_sqrt_conj hA).isHermitian.isSymm.minEigenvalue =
        (hB.isHermitian.isSymm.maxEigenvalue)⁻¹ := by
    rw [isSymm_minEigenvalue_congr _ hXtX_pd.isHermitian.isSymm hXtX.symm,
      ← minEigenvalue_mul_transpose_self_eq_of_isUnit hX,
      isSymm_minEigenvalue_congr _ hB.inv.isHermitian.isSymm hXXt,
      hB.minEigenvalue_inv]
  have hmax_eq :
      (hP.inv_sqrt_conj hA).isHermitian.isSymm.maxEigenvalue =
        (hB.isHermitian.isSymm.minEigenvalue)⁻¹ := by
    rw [isSymm_maxEigenvalue_congr _ hXtX_pd.isHermitian.isSymm hXtX.symm,
      ← maxEigenvalue_mul_transpose_self_eq X hXXt_pd.isHermitian.isSymm hXtX_pd.isHermitian.isSymm,
      isSymm_maxEigenvalue_congr _ hB.inv.isHermitian.isSymm hXXt,
      hB.maxEigenvalue_inv]
  have hcond_eq : (hP.inv_sqrt_conj hA).spectralCond = hB.spectralCond := by
    rw [posDef_spectralCond_congr (hP.inv_sqrt_conj hA) hXtX_pd hXtX.symm,
      ← PosDef.spectralCond_mul_transpose_self_eq hX,
      posDef_spectralCond_congr hXXt_pd hB.inv hXXt,
      hB.spectralCond_inv]
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1add_pos : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin_eq]
    exact inv_anti₀ hB.maxEigenvalue_pos hB_max_le
  · rw [hmax_eq]
    exact inv_anti₀ h1sub_pos hB_min_ge
  · rw [hcond_eq, PosDef.spectralCond_def]
    exact div_le_div₀ h1add_pos.le hB_max_le h1sub_pos hB_min_ge

/-- Eigenvalue localization for the symmetrized preconditioned matrix `P⁻¹/² * A * P⁻¹/²`: when
`A` and `P` are SPD, `0 ≤ ε < 1`, and `weightedFrobeniusObjective P A ≤ ε ^ 2`, every eigenvalue
of `(CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹` lies in `[(1 + ε)⁻¹, (1 - ε)⁻¹]`. -/
theorem eigenvalues_preconditioned_mem_Icc_of_weightedFrobeniusObjective_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hobj : weightedFrobeniusObjective P A ≤ ε ^ 2) (i : ι) :
    (hP.inv_sqrt_conj hA).isHermitian.eigenvalues i ∈ Set.Icc ((1 + ε)⁻¹) ((1 - ε)⁻¹) := by
  have : Nonempty ι := ⟨i⟩
  let hM := hP.inv_sqrt_conj hA
  obtain ⟨hmin_ge, hmax_le, _⟩ :=
    spectralCond_preconditioned_le_of_weightedFrobeniusObjective_lt_one hA hP hε0 hε1 hobj
  let v : ι → ℝ := ⇑(hM.isHermitian.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := hM.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hvec : hM.isHermitian.eigenvectorBasis i = 0 :=
      WithLp.ofLp_injective 2 (by simpa [v] using h0)
    simp [hvec] at hnorm
  have hmem := hM.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
    (hM.isHermitian.mulVec_eigenvectorBasis i)
  exact ⟨hmin_ge.trans hmem.1, hmem.2.trans hmax_le⟩

/-- Chebyshev Conjugate Gradient convergence bound for the preconditioned SPD system
`M_pre := (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹`: when `A` and `P` are SPD, `0 ≤ ε < 1`, and
`weightedFrobeniusObjective P A ≤ ε ^ 2`, the `k`-th CG iterate converges at rate at most
`((Real.sqrt ((1 + ε) / (1 - ε)) - 1) / (Real.sqrt ((1 + ε) / (1 - ε)) + 1)) ^ k`. -/
theorem cgIterate_preconditioned_le_of_weightedFrobeniusObjective_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hobj : weightedFrobeniusObjective P A ≤ ε ^ 2)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let M_pre := (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹
    let x_star := M_pre⁻¹.toEuclideanLin b
    M_pre.energyNorm (M_pre.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt ((1 + ε) / (1 - ε)) - 1) / (Real.sqrt ((1 + ε) / (1 - ε)) + 1)) ^ k *
        M_pre.energyNorm (x₀ - x_star) := by
  intro M_pre x_star
  let hM : M_pre.PosDef := hP.inv_sqrt_conj hA
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1add_pos : 0 < 1 + ε := by linarith
  have hμ_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1add_pos
  have hμL : (1 + ε)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h1sub_pos (by linarith)
  have heig : ∀ i : ι, hM.isHermitian.eigenvalues i ∈ Set.Icc ((1 + ε)⁻¹) ((1 - ε)⁻¹) :=
    eigenvalues_preconditioned_mem_Icc_of_weightedFrobeniusObjective_lt_one hA hP hε0 hε1 hobj
  have hbound := energyNorm_cgIterate_sub_le_chebyshev hM hμ_pos hμL heig b x₀ k
  have hdiv : (1 - ε)⁻¹ / (1 + ε)⁻¹ = (1 + ε) / (1 - ε) := inv_div_inv (1 - ε) (1 + ε)
  simpa only [hdiv] using hbound

/-- Concrete non-diagonal `2 × 2` SPD witness: for the `2 × 2` SPD matrix
`A = Matrix.of fun i j ↦ if i = j then 2 else 1` (`hA.spectralCond = 3`), there exists a
non-diagonal lower-triangular positive-diagonal factor `L` whose Cholesky preconditioner
`P = L * Lᵀ` achieves `weightedFrobeniusObjective P A < 1` and strictly improves spectral
conditioning: `(hP.inv_sqrt_conj hA).spectralCond < hA.spectralCond`. -/
theorem exists_nontrivial_precond_conditioning_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (hP : (L * Lᵀ).PosDef),
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L 1 0 ≠ 0 ∧
      hA.spectralCond = 3 ∧
      weightedFrobeniusObjective (L * Lᵀ) A < 1 ∧
      (hP.inv_sqrt_conj hA).spectralCond < hA.spectralCond := by
  intro A
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (3 / 2 : ℝ)
    else if i = 1 ∧ j = 0 then 2 / 3
    else if i = 1 ∧ j = 1 then 4 / 3
    else 0
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hdiag : ∀ i : Fin 2, 0 < L i i := fun i ↦ by
    fin_cases i <;> simp [L]
  have hL10 : L 1 0 ≠ 0 := by simp [L]
  have hA_symm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_quad : ∀ c : Fin 2 → ℝ,
      dotProduct c (A *ᵥ c) = 2 * c 0 ^ 2 + 2 * c 0 * c 1 + 2 * c 1 ^ 2 := fun c ↦ by
    simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
    ring
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA_symm) fun c hc ↦ ?_
    rw [star_trivial, hA_quad]
    have hsq : 0 < c 0 ^ 2 + c 1 ^ 2 := by
      have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hc (funext fun i ↦ by fin_cases i <;> simp [h0])
      rcases hne with h0 | h1
      · positivity
      · positivity
    nlinarith [sq_nonneg (c 0 + c 1)]
  have hP : (L * Lᵀ).PosDef := posDef_mul_transpose_of_isLowerTriangular_diag_pos hL hdiag
  have hA_min : hA.isHermitian.isSymm.minEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0; norm_num at this
      have heig : A *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
        ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
      exact (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · refine hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      rw [hA_quad]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0 + c 1)]
  have hA_max : hA.isHermitian.isSymm.maxEigenvalue = 3 := by
    refine le_antisymm ?_ ?_
    · refine hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      rw [hA_quad]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0 - c 1)]
    · have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0; norm_num at this
      have heig : A *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] := by
        ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
      exact (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  have hA_cond : hA.spectralCond = 3 := by
    rw [PosDef.spectralCond_def, hA_max, hA_min, div_one]
  have hA_inv : A⁻¹ = Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else -1 / 3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hobj_val : weightedFrobeniusObjective (L * Lᵀ) A = 725 / 11664 := by
    rw [weightedFrobeniusObjective_eq_trace, hA_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, A, L, Matrix.of_apply]
    norm_num
  have hobj_lt : weightedFrobeniusObjective (L * Lᵀ) A < 1 := by
    rw [hobj_val]; norm_num
  have hobj_le : weightedFrobeniusObjective (L * Lᵀ) A ≤ (1 / 3 : ℝ) ^ 2 := by
    rw [hobj_val]; norm_num
  have hcond_le := (spectralCond_preconditioned_le_of_weightedFrobeniusObjective_lt_one hA hP
    (ε := 1 / 3) (by norm_num) (by norm_num) hobj_le).2.2
  have hcond_lt : (hP.inv_sqrt_conj hA).spectralCond < hA.spectralCond := by
    rw [hA_cond]
    linarith
  exact ⟨L, hA, hP, hL, hdiag, hL10, hA_cond, hobj_lt, hcond_lt⟩

/-- Unconditional non-vacuity witness for the Gaussian Hutchinson probe hypotheses: the product
measure `Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)` on `Fin 2 → ℝ` is a
probability space carrying independent standard normal coordinate projections. -/
theorem exists_nontrivial_gaussian_hutchinson_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Fin 2 → Ω → ℝ),
      ProbabilityTheory.iIndepFun Z μ ∧
        ∀ i : Fin 2, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) μ := by
  let μ : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
  refine ⟨Fin 2 → ℝ, inferInstance, μ, inferInstance, fun i ω ↦ ω i, ?_, ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  · intro i
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1) i).map_eq⟩

end PreconditionedCG

end Papers.arxiv_2509_16783
