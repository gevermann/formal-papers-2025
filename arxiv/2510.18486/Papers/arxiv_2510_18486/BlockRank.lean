module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Data.List.FinRange
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shifted Upper-Triangular Block Pencils and Block Rank Reduction

This module establishes the two linear-algebraic and spectral-norm pillars underlying optimal
southeast and main-diagonal submatrix perturbations in `arXiv:2510.18486v1`:

1. **Shifted upper-triangular Kronecker block pencils (`upperOffDiagMatrix`, `blockDiagShift`,
   `shiftedPencil`)**:
   - Construction of the `k × k` strictly upper-triangular parameter matrix `upperOffDiagMatrix`,
     the shifted block-diagonal matrix `blockDiagShift`, and the shifted upper-triangular block
     pencil `shiftedPencil T lam γ = blockDiagShift T lam + upperOffDiagMatrix k γ ⊗ₖ 1`, together
     with conjugate-transpose, left-difference `shiftedPencil X lam γ - shiftedPencil D lam γ =
     1 ⊗ₖ (X - D)`, block-partition reindexing on `n₁ ⊕ n₂`, and Euclidean spectral-norm
     preservation `‖(1 : Matrix p p 𝕜) ⊗ₖ M‖ = ‖M‖` for nonempty `p`.
   - Flag-compression kernel dimension bound over any field `F`: whenever
     `∏ i : Fin k, (X - C (lam i)) ∣ T.charpoly` (equivalently `↑(List.ofFn lam) ≤
     T.charpoly.roots`, and in particular whenever `lam` lists `k` pairwise distinct eigenvalues of
     `T`), every parameter family `γ` satisfies `(shiftedPencil T lam γ).rank ≤ k * d - k`, with
     consequent vanishing of the `(k * d - k)`-th ordered singular value over `RCLike` scalars and
     specializations to `k = 3` and `ℂ`.

2. **Southeast block rank formula and minimum spectral-norm rank reduction (`seBlockPerturb`,
   `blockBorderRank`, `colDefect`, `rowDefect`, `compressedSchur`)**:
   - Exact algebraic proof of the Marsaglia–Styan / González de Durana–Gracia rank identity
     `(seBlockPerturb A B C X).rank = blockBorderRank A B C + (compressedSchur A B C X).rank` over
     any `RCLike` scalar field via Moore–Penrose orthogonal range/row-space defect projections,
     together with full simplification `blockBorderRank A B C = Fintype.card n₁` and
     `compressedSchur A B C X = X - C * A⁻¹ * B` when `IsUnit A`.
   - Exact variational attainment (`IsLeast` and `sInf` formulas) for the minimum Euclidean
     spectral-norm distance `min { ‖X - D‖ | (seBlockPerturb A B C X).rank ≤ r } =
     σ_{r - ρ}(compressedSchur A B C D)` whenever `ρ = blockBorderRank A B C ≤ r`, proved by
     combining Weyl's singular-value perturbation inequality with truncated singular-value
     projection.

## Main declarations

- `Papers.arxiv_2510_18486.upperOffDiagMatrix`: strictly upper-triangular `k × k` parameter
  matrix with `(i, j)`-entry `γ i j` for `i < j`.
- `Papers.arxiv_2510_18486.blockDiagShift`: block-diagonal matrix with `i`-th diagonal block
  `T - lam i • 1`.
- `Papers.arxiv_2510_18486.shiftedPencil`: shifted upper-triangular `k × k` block pencil
  `Q_T(γ)` on `Fin k × ι`.
- `Papers.arxiv_2510_18486.l2_opNorm_one_kronecker`: Euclidean spectral operator norm identity
  `‖(1 : Matrix p p 𝕜) ⊗ₖ M‖ = ‖M‖` for nonempty `p`.
- `Papers.arxiv_2510_18486.rank_shiftedPencil_le_of_prod_dvd_charpoly`,
  `Papers.arxiv_2510_18486.rank_shiftedPencil_le_of_roots`,
  `Papers.arxiv_2510_18486.rank_shiftedPencil_le_of_injective_eigenvalues`: general `k`-block
  rank upper bound `rank(Q_T(γ)) ≤ k * d - k` under algebraic-multiplicity or distinct-eigenvalue
  hypotheses, specialized to `k = 3` in
  `Papers.arxiv_2510_18486.rank_shiftedPencil_three_le_of_roots` and
  `Papers.arxiv_2510_18486.rank_shiftedPencil_three_le_of_injective_mem_spectrum`.
- `Papers.arxiv_2510_18486.singularValues_shiftedPencil_eq_zero_of_prod_dvd_charpoly`,
  `Papers.arxiv_2510_18486.singularValues_shiftedPencil_three_eq_zero_of_injective_mem_spectrum`:
  vanishing of the `(k * d - k)`-th (0-based) singular value of `Q_T(γ)`.
- `Papers.arxiv_2510_18486.seBlockPerturb`, `Papers.arxiv_2510_18486.blockBorderRank`,
  `Papers.arxiv_2510_18486.colDefect`, `Papers.arxiv_2510_18486.rowDefect`,
  `Papers.arxiv_2510_18486.compressedSchur`: southeast-perturbed `2 × 2` block matrix `K_X`,
  border rank invariant `ρ`, column/row Moore–Penrose defects `M, N`, and compressed Schur
  complement `S(X)`.
- `Papers.arxiv_2510_18486.rank_seBlockPerturb`: exact block rank identity
  `rank(K_X) = ρ + rank(S(X))`.
- `Papers.arxiv_2510_18486.isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le`,
  `Papers.arxiv_2510_18486.sInf_l2_opNorm_sub_of_rank_seBlockPerturb_le`,
  `Papers.arxiv_2510_18486.min_l2_opNorm_sub_seBlockPerturb_complex`: exact spectral-norm rank
  reduction attainment and infimum formulas.

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 2.1 (`\label{lowe}`, lines
  113–129) and Corollary 2.1:
  `upperOffDiagMatrix`, `shiftedPencil`,
  `singularValues_shiftedPencil_three_eq_zero_of_roots`,
  `singularValues_shiftedPencil_three_eq_zero_of_injective_mem_spectrum`,
  `rank_shiftedPencil_three_le_of_roots`,
  `rank_shiftedPencil_three_le_of_injective_mem_spectrum`.
- Section 3.1 (`\label{lowek}`, lines 404–417) and Corollary 3.1:
  `singularValues_shiftedPencil_eq_zero_of_prod_dvd_charpoly`,
  `singularValues_shiftedPencil_eq_zero_of_roots`,
  `singularValues_shiftedPencil_eq_zero_of_injective_mem_spectrum`,
  `rank_shiftedPencil_le_of_prod_dvd_charpoly`,
  `rank_shiftedPencil_le_of_roots`,
  `rank_shiftedPencil_le_of_injective_eigenvalues`,
  `rank_shiftedPencil_le_of_injective_mem_spectrum`.
- Section 2.1, Theorem 2.2 (`\label{mainrank3}`, lines 132–150) and border-rank identities
  (`\label{mains3}`, lines 180–207 and 429–454):
  `seBlockPerturb`, `blockBorderRank`, `blockBorderRank_of_isUnit`, `colDefect`, `rowDefect`,
  `compressedSchur`, `compressedSchur_of_isUnit`, `shiftedPencil_seBlockPerturb_reindex`,
  `rank_shiftedPencil_seBlockPerturb`, `rank_seBlockPerturb`,
  `isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le`,
  `sInf_l2_opNorm_sub_of_rank_seBlockPerturb_le`,
  `min_l2_opNorm_sub_seBlockPerturb_complex`.

## Formalization Notes

- In Theorem 2.2 (`\label{mainrank3}`, lines 138–141 and equations `\label{rho}` at lines
  203–206 and 450–453 of `arXiv:2510.18486v1`), the second term of `\rho` is printed with stacked
  `[A; B]` instead of `[A; C]` (`Matrix.fromRows A C`), and on line 149 the right-hand side of the
  minimum-norm formula prints `s_{r - \rho + 1}(S(X))` (referencing the bound minimization variable
  `X`) instead of `s_{r - \rho + 1}(S(D))` (`0`-based index `r - \rho` of `compressedSchur A B C D`,
  matching the cited Theorem 1.1 of González de Durana–Gracia 2002 and Theorem 5 of Gracia–Velasco
  2009). Both corrected statements are formalized in `blockBorderRank`, `rank_seBlockPerturb`,
  `isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le`, and
  `sInf_l2_opNorm_sub_of_rank_seBlockPerturb_le`; see `Papers/arxiv_2510_18486/README.md`
  (`## Formalization Notes`).
-/

public section

open Matrix Polynomial Module WithLp
open scoped Kronecker ComplexOrder InnerProductSpace

namespace Papers.arxiv_2510_18486

/-! ### Part 1: Shifted upper-triangular block pencils and Kronecker spectral norm -/

section ShiftedPencilDefs

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι]

/-- The strictly upper-triangular `k × k` parameter matrix whose `(i, j)`-entry is `γ i j` for
`i < j` and `0` otherwise. -/
@[expose] def upperOffDiagMatrix (k : ℕ) (γ : Fin k → Fin k → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i < j then γ i j else 0

/-- Definitional formula for `upperOffDiagMatrix`. -/
theorem upperOffDiagMatrix_def (k : ℕ) (γ : Fin k → Fin k → R) :
    upperOffDiagMatrix k γ = Matrix.of fun i j ↦ if i < j then γ i j else 0 := rfl

/-- Entrywise evaluation of `upperOffDiagMatrix`. -/
@[simp, grind =]
theorem upperOffDiagMatrix_apply (k : ℕ) (γ : Fin k → Fin k → R) (i j : Fin k) :
    upperOffDiagMatrix k γ i j = if i < j then γ i j else 0 := rfl

/-- Diagonal entries of `upperOffDiagMatrix` vanish. -/
theorem upperOffDiagMatrix_apply_self (k : ℕ) (γ : Fin k → Fin k → R) (i : Fin k) :
    upperOffDiagMatrix k γ i i = 0 := by simp

/-- At `γ = 0`, `upperOffDiagMatrix k 0` is the zero matrix. -/
@[simp]
theorem upperOffDiagMatrix_zero (k : ℕ) :
    upperOffDiagMatrix k (0 : Fin k → Fin k → R) = 0 := by
  ext i j; simp

/-- Block-diagonal shift matrix on `Fin k × ι` whose `i`-th diagonal block is `T - lam i • 1`. -/
@[expose] def blockDiagShift {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R) :
    Matrix (Fin k × ι) (Fin k × ι) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2 else 0

/-- Definitional formula for `blockDiagShift`. -/
theorem blockDiagShift_def {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R) :
    blockDiagShift T lam =
      Matrix.of fun p q ↦ if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockDiagShift`. -/
@[simp, grind =]
theorem blockDiagShift_apply {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R) (p q : Fin k × ι) :
    blockDiagShift T lam p q =
      if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2 else 0 := rfl

/-- Shifted upper-triangular `k × k` block pencil `Q_T(γ)` on `Fin k × ι`, with `(i, i)` block
`T - lam i • 1`, `(i, j)` block `γ i j • 1` for `i < j`, and `0` for `j < i`. -/
@[expose] def shiftedPencil {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R) (γ : Fin k → Fin k → R) :
    Matrix (Fin k × ι) (Fin k × ι) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2
    else if p.1 < q.1 then (γ p.1 q.1 • (1 : Matrix ι ι R)) p.2 q.2
    else 0

/-- Definitional formula for `shiftedPencil`. -/
theorem shiftedPencil_def {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) :
    shiftedPencil T lam γ =
      Matrix.of fun p q ↦
        if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2
        else if p.1 < q.1 then (γ p.1 q.1 • (1 : Matrix ι ι R)) p.2 q.2
        else 0 := rfl

/-- Entrywise evaluation of `shiftedPencil`. -/
@[simp, grind =]
theorem shiftedPencil_apply {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) (p q : Fin k × ι) :
    shiftedPencil T lam γ p q =
      if p.1 = q.1 then (T - lam p.1 • (1 : Matrix ι ι R)) p.2 q.2
      else if p.1 < q.1 then (γ p.1 q.1 • (1 : Matrix ι ι R)) p.2 q.2
      else 0 := rfl

/-- Decomposition of `shiftedPencil` into its block-diagonal shifted part plus the Kronecker
product `upperOffDiagMatrix k γ ⊗ₖ 1`. -/
theorem shiftedPencil_eq_diag_add_kronecker {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) :
    shiftedPencil T lam γ =
      blockDiagShift T lam + upperOffDiagMatrix k γ ⊗ₖ (1 : Matrix ι ι R) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hlt : i < j <;> simp [hij, hlt, smul_eq_mul]

/-- Decomposition of `blockDiagShift` as `1 ⊗ₖ T - diagonal lam ⊗ₖ 1`. -/
theorem blockDiagShift_eq_one_kronecker_sub_diagonal_kronecker {k : ℕ} (T : Matrix ι ι R)
    (lam : Fin k → R) :
    blockDiagShift T lam =
      (1 : Matrix (Fin k) (Fin k) R) ⊗ₖ T - diagonal lam ⊗ₖ (1 : Matrix ι ι R) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, smul_eq_mul]
  · simp [hij, Matrix.one_apply]

/-- Subtracting two shifted pencils with identical `lam` and `γ` cancels all diagonal shifts and
upper-triangular couplings, leaving `(1 : Matrix (Fin k) (Fin k) R) ⊗ₖ (X - D)`. -/
theorem shiftedPencil_sub_shiftedPencil_left {k : ℕ} (X D : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) :
    shiftedPencil X lam γ - shiftedPencil D lam γ =
      (1 : Matrix (Fin k) (Fin k) R) ⊗ₖ (X - D) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, sub_sub_sub_cancel_right]
  · simp [hij, Matrix.one_apply]

/-- Conjugate transpose of `shiftedPencil` over a star ring. -/
theorem shiftedPencil_conjTranspose [StarRing R] {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) (p q : Fin k × ι) :
    (shiftedPencil T lam γ)ᴴ p q =
      if p.1 = q.1 then (Tᴴ - star (lam p.1) • (1 : Matrix ι ι R)) p.2 q.2
      else if q.1 < p.1 then (star (γ q.1 p.1) • (1 : Matrix ι ι R)) p.2 q.2
      else 0 := by
  rcases p with ⟨i, r⟩
  rcases q with ⟨j, s⟩
  simp only [conjTranspose_apply, shiftedPencil_apply]
  by_cases hij : j = i
  · subst hij
    by_cases hrs : s = r
    · subst hrs; simp
    · have hrs' : r ≠ s := fun h ↦ hrs h.symm
      simp [hrs, hrs']
  · have hij' : i ≠ j := fun h ↦ hij h.symm
    by_cases hlt : j < i
    · by_cases hrs : s = r
      · subst hrs; simp [hij, hij', hlt]
      · have hrs' : r ≠ s := fun h ↦ hrs h.symm
        simp [hij, hij', hlt, hrs, hrs']
    · simp [hij, hij', hlt]

end ShiftedPencilDefs

/-! ### Spectral norm of Kronecker identity lifts -/

section KroneckerOpNorm

variable {𝕜 : Type*} [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
/-- Tensoring on the left with a nonempty identity matrix `(1 : Matrix p p 𝕜)` preserves the
Euclidean spectral operator norm of any rectangular matrix `M : Matrix m n 𝕜`. -/
theorem l2_opNorm_one_kronecker {p m n : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) :
    ‖(1 : Matrix p p 𝕜) ⊗ₖ M‖ = ‖M‖ := by
  let K : Matrix (p × m) (p × n) 𝕜 := (1 : Matrix p p 𝕜) ⊗ₖ M
  have hmulVec (x : EuclideanSpace 𝕜 (p × n)) (i : p) (r : m) :
      (K.toEuclideanLin x) (i, r) = (M.toEuclideanLin (toLp 2 fun s ↦ x (i, s))) r := by
    simp [K, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply]
  have hrowNormSq (x : EuclideanSpace 𝕜 (p × n)) :
      ‖K.toEuclideanLin x‖ ^ 2 =
        ∑ i : p, ‖M.toEuclideanLin (toLp 2 fun s ↦ x (i, s))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hmulVec]
  have hdomNormSq (x : EuclideanSpace 𝕜 (p × n)) :
      ‖x‖ ^ 2 = ∑ i : p, ‖(toLp 2 fun s ↦ x (i, s) : EuclideanSpace 𝕜 n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
    change ‖K.toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2
    rw [hrowNormSq, mul_pow, hdomNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (toLp 2 fun s ↦ x (i, s))) 2
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun y ↦ ?_
    obtain ⟨i₀⟩ := ‹Nonempty p›
    let x : EuclideanSpace 𝕜 (p × n) := toLp 2 fun q ↦ if q.1 = i₀ then y q.2 else 0
    have hx_slice_eq : (toLp 2 fun s ↦ x (i₀, s) : EuclideanSpace 𝕜 n) = y := by
      ext s; change (if i₀ = i₀ then y s else 0) = y s; simp
    have hx_slice_zero (i : p) (hi : i ≠ i₀) :
        (toLp 2 fun s ↦ x (i, s) : EuclideanSpace 𝕜 n) = 0 := by
      ext s; change (if i = i₀ then y s else 0) = 0; simp [hi]
    have hx_norm : ‖x‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hdomNormSq, Finset.sum_eq_single i₀]
      · rw [hx_slice_eq]
      · intro i _ hi; rw [hx_slice_zero i hi, norm_zero, zero_pow two_ne_zero]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    have hKx_norm : ‖K.toEuclideanLin x‖ = ‖M.toEuclideanLin y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hrowNormSq, Finset.sum_eq_single i₀]
      · rw [hx_slice_eq]
      · intro i _ hi; rw [hx_slice_zero i hi, map_zero, norm_zero, zero_pow two_ne_zero]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    calc ‖M.toEuclideanLin y‖
        = ‖K.toEuclideanLin x‖ := hKx_norm.symm
      _ ≤ ‖K‖ * ‖x‖ := K.l2_opNorm_mulVec x
      _ = ‖K‖ * ‖y‖ := by rw [hx_norm]

/-- `Matrix.toEuclideanCLM` operator-norm invariance under left Kronecker tensoring by a nonempty
identity matrix `(1 : Matrix p p 𝕜)`. -/
theorem norm_toEuclideanCLM_one_kronecker {p n : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    [Fintype n] [DecidableEq n] (M : Matrix n n 𝕜) :
    ‖Matrix.toEuclideanCLM (n := p × n) (𝕜 := 𝕜) ((1 : Matrix p p 𝕜) ⊗ₖ M)‖ =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, l2_opNorm_one_kronecker]

end KroneckerOpNorm

/-! ### Eigenvalue flag compression and rank bounds for `shiftedPencil` -/

section PencilRankBounds

/-- **Invariant partial-flag existence from characteristic-polynomial divisibility.**
Over any field `F`, if `∏ i : Fin k, (X - C (lam i))` divides the characteristic polynomial of a
linear endomorphism `L : Module.End F E` of a finite-dimensional vector space `E`, then there
exists a monotone chain of subspaces `W : Fin (k + 1) → Submodule F E` with `W 0 = ⊥`,
`finrank F (W r) = r`, and `(L - lam i • 1)(W (k - i)) ⊆ W (k - 1 - i)` for every `i : Fin k`. -/
private lemma exists_flag_of_prod_dvd_charpoly {F : Type*} [Field F] :
    ∀ (k : ℕ) {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
      (L : Module.End F E) (lam : Fin k → F),
      (∏ i : Fin k, (X - C (lam i))) ∣ L.charpoly →
      ∃ W : Fin (k + 1) → Submodule F E,
        W 0 = ⊥ ∧
        Monotone W ∧
        (∀ r : Fin (k + 1), finrank F (W r) = r) ∧
        (∀ (i : Fin k) {x : E},
          x ∈ W ⟨k - i, by omega⟩ →
            (L - lam i • (1 : Module.End F E)) x ∈ W ⟨k - 1 - i, by omega⟩)
  | 0, E, _, _, _, _, _, _ =>
      ⟨fun _ ↦ ⊥, rfl, monotone_const, fun ⟨r, hr⟩ ↦ by
        interval_cases r; exact finrank_bot F E, fun i ↦ Fin.elim0 i⟩
  | k + 1, E, _, _, _, L, lam, hdvd => by
      let μ : F := lam (Fin.last k)
      have hprod : (∏ i : Fin (k + 1), (X - C (lam i))) =
          (∏ i : Fin k, (X - C (lam i.castSucc))) * (X - C μ) :=
        Fin.prod_univ_castSucc fun i ↦ X - C (lam i)
      have hroot : L.charpoly.IsRoot μ :=
        dvd_iff_isRoot.mp ((dvd_mul_left (X - C μ) _).trans (hprod ▸ hdvd))
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly L μ).mpr hroot)
      rw [Module.End.mem_eigenspace_iff] at hv₀_mem
      let W₁ : Submodule F E := F ∙ v₀
      have hW₁_inv : W₁ ≤ W₁.comap L := by
        rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hv₀_mem]
        exact Submodule.smul_mem W₁ μ (Submodule.mem_span_singleton_self v₀)
      have hW₁_finrank : finrank F W₁ = 1 := finrank_span_singleton hv₀_ne
      let L_sub : Module.End F W₁ := L.restrict hW₁_inv
      have hchar_sub : L_sub.charpoly = X - C μ := by
        have hL_sub_eq : L_sub = (0 : Module.End F W₁) - (-μ) • 1 := by
          ext ⟨w, hw⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          change L (c • v₀) = 0 - (-μ) • (c • v₀)
          rw [map_smul, hv₀_mem, zero_sub, neg_smul, neg_neg, smul_comm]
        rw [hL_sub_eq, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, hW₁_finrank]
        simp [sub_eq_add_neg]
      let L_quot : Module.End F (E ⧸ W₁) := W₁.mapQ W₁ L hW₁_inv
      have hchar_split : L.charpoly = (X - C μ) * L_quot.charpoly := by
        rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W₁ L hW₁_inv, hchar_sub]
      have hdvd_quot : (∏ i : Fin k, (X - C (lam i.castSucc))) ∣ L_quot.charpoly := by
        rw [hprod, mul_comm, hchar_split] at hdvd
        exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero μ)).mp hdvd
      obtain ⟨Wq, hWq0, hWq_mono, hWq_dim, hWq_step⟩ :=
        exists_flag_of_prod_dvd_charpoly k L_quot (fun i ↦ lam i.castSucc) hdvd_quot
      let W : Fin (k + 2) → Submodule F E := Fin.cases ⊥ (fun r ↦ (Wq r).comap W₁.mkQ)
      refine ⟨W, rfl, ?_, ?_, ?_⟩
      · intro a b
        refine Fin.cases (fun _ ↦ bot_le) (fun a' ↦ ?_) a
        refine Fin.cases (fun h ↦ absurd h (not_le_of_gt (Fin.succ_pos a'))) (fun b' h ↦ ?_) b
        exact Submodule.comap_mono (hWq_mono (Fin.succ_le_succ_iff.mp h))
      · intro r
        refine Fin.cases (finrank_bot F E) (fun r' ↦ ?_) r
        change finrank F ((Wq r').comap W₁.mkQ) = r'.val + 1
        let res : (Wq r').comap W₁.mkQ →ₗ[F] Wq r' :=
          LinearMap.codRestrict (Wq r') (W₁.mkQ.domRestrict ((Wq r').comap W₁.mkQ)) fun x ↦ x.2
        have hres_surj : Function.Surjective res := fun ⟨y, hy⟩ ↦ by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W₁ y; exact ⟨⟨x, hy⟩, rfl⟩
        let e : W₁ ≃ₗ[F] LinearMap.ker res :=
          { toFun := fun w ↦
              have hw0 : W₁.mkQ w.1 = 0 := LinearMap.mem_ker.mp (W₁.ker_mkQ.symm ▸ w.2)
              ⟨⟨w.1, by change W₁.mkQ w.1 ∈ Wq r'; rw [hw0]; exact (Wq r').zero_mem⟩,
               LinearMap.mem_ker.mpr (Subtype.ext hw0)⟩
            invFun := fun z ↦ ⟨z.1.1, by
                have hz0 : z.1.1 ∈ LinearMap.ker W₁.mkQ :=
                  LinearMap.mem_ker.mpr (congrArg Subtype.val z.2)
                rwa [W₁.ker_mkQ] at hz0⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hrn := LinearMap.finrank_range_add_finrank_ker res
        rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, hWq_dim r', ← e.finrank_eq,
          hW₁_finrank] at hrn
        exact hrn.symm
      · intro i x
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · intro hx_last
          have hidx1 : (⟨k + 1 - (Fin.last k : ℕ), by omega⟩ : Fin (k + 2)) = Fin.succ 0 := by
            ext; simp
          have hidx0 : (⟨k + 1 - 1 - (Fin.last k : ℕ), by omega⟩ : Fin (k + 2)) = 0 := by
            ext; simp
          rw [hidx1] at hx_last; rw [hidx0]
          have hxW₁ : x ∈ W₁ := by
            change W₁.mkQ x ∈ Wq 0 at hx_last
            rwa [hWq0, Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hx_last
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxW₁
          change (L - μ • (1 : Module.End F E)) (c • v₀) ∈ (⊥ : Submodule F E)
          rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hv₀_mem,
            sub_self, smul_zero]
          exact Submodule.zero_mem ⊥
        · intro hx_cast
          have hidx_in : (⟨k + 1 - (j.castSucc : ℕ), by omega⟩ : Fin (k + 2)) =
              Fin.succ ⟨k - j, by omega⟩ := by ext; simp [Fin.val_castSucc]; omega
          have hidx_out : (⟨k + 1 - 1 - (j.castSucc : ℕ), by omega⟩ : Fin (k + 2)) =
              Fin.succ ⟨k - 1 - j, by omega⟩ := by ext; simp [Fin.val_castSucc]; omega
          rw [hidx_in] at hx_cast; rw [hidx_out]
          change W₁.mkQ ((L - lam j.castSucc • (1 : Module.End F E)) x) ∈ Wq ⟨k - 1 - j, by omega⟩
          have hmkQ : W₁.mkQ ((L - lam j.castSucc • (1 : Module.End F E)) x) =
              (L_quot - lam j.castSucc • (1 : Module.End F (E ⧸ W₁))) (W₁.mkQ x) := by
            simp [L_quot, Submodule.mapQ_apply]
          rw [hmkQ]
          exact hWq_step j hx_cast

/-- **Kernel dimension bound for `shiftedPencil` under characteristic-polynomial divisibility.**
Over any field `F`, if `∏ i : Fin k, (X - C (lam i)) ∣ T.charpoly`, then the kernel of
`(shiftedPencil T lam γ).mulVecLin` has dimension at least `k`. -/
theorem le_finrank_ker_shiftedPencil_of_prod_dvd_charpoly {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) (lam : Fin k → F)
    (γ : Fin k → Fin k → F) (hdvd : (∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly) :
    k ≤ finrank F (LinearMap.ker (shiftedPencil T lam γ).mulVecLin) := by
  have hdvd' : (∏ i : Fin k, (X - C (lam i))) ∣ T.mulVecLin.charpoly := by
    rwa [Matrix.charpoly_mulVecLin]
  obtain ⟨W, _, hW_mono, hW_dim, hW_step⟩ :=
    exists_flag_of_prod_dvd_charpoly k T.mulVecLin lam hdvd'
  -- Trial space `U = ∀ i : Fin k, W (k - i)` and target `Y = ∀ i : Fin k, W (k - 1 - i)`.
  let U := ∀ i : Fin k, W ⟨k - i, by omega⟩
  let Y := ∀ i : Fin k, W ⟨k - 1 - i, by omega⟩
  let incl : U →ₗ[F] (Fin k × ι → F) :=
    { toFun := fun u pq ↦ (u pq.1).1 pq.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hincl_inj : Function.Injective incl := fun u₁ u₂ h ↦ by
    ext i r; exact congr_fun h (i, r)
  have hQ_mem (u : U) (i : Fin k) :
      (fun r : ι ↦ ((shiftedPencil T lam γ).mulVecLin (incl u)) (i, r)) ∈
        W ⟨k - 1 - i, by omega⟩ := by
    have hrow : (fun r : ι ↦ ((shiftedPencil T lam γ).mulVecLin (incl u)) (i, r)) =
        (T.mulVecLin - lam i • (1 : Module.End F (ι → F))) (u i).1 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), γ i j • (u j).1 := by
      ext r
      have hLHS : ((shiftedPencil T lam γ).mulVecLin (incl u)) (i, r) =
          ∑ j : Fin k, ∑ s : ι, shiftedPencil T lam γ (i, r) (j, s) * (u j).1 s := by
        simp [mulVec, dotProduct, Fintype.sum_prod_type, incl]
      have hRHS : ((T.mulVecLin - lam i • (1 : Module.End F (ι → F))) (u i).1 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), γ i j • (u j).1) r =
          ((T *ᵥ (u i).1) r - lam i * (u i).1 r) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), γ i j * (u j).1 r := by
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hLHS, hRHS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [shiftedPencil_apply, sub_mul, Matrix.one_apply, Finset.sum_sub_distrib,
          mulVec, dotProduct]
      · have hterm (j : Fin k) (hj : j ∈ Finset.univ.erase i) :
            (∑ s : ι, shiftedPencil T lam γ (i, r) (j, s) * (u j).1 s) =
              if i < j then γ i j * (u j).1 r else 0 := by
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          by_cases hlt : i < j
          · simp [shiftedPencil_apply, hij, hlt, Matrix.one_apply]
          · simp [shiftedPencil_apply, hij, hlt]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    rw [hrow]
    refine Submodule.add_mem _ (hW_step i (u i).2) (Submodule.sum_mem _ fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hle : (⟨k - j, by omega⟩ : Fin (k + 1)) ≤ ⟨k - 1 - i, by omega⟩ := by
      change k - (j : ℕ) ≤ k - 1 - (i : ℕ); omega
    exact Submodule.smul_mem _ _ (hW_mono hle (u j).2)
  let Φ : U →ₗ[F] Y :=
    { toFun := fun u i ↦ ⟨fun r ↦ ((shiftedPencil T lam γ).mulVecLin (incl u)) (i, r), hQ_mem u i⟩
      map_add' := fun u₁ u₂ ↦ by
        ext i r; change ((shiftedPencil T lam γ).mulVecLin (incl (u₁ + u₂))) (i, r) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun c u ↦ by
        ext i r; change ((shiftedPencil T lam γ).mulVecLin (incl (c • u))) (i, r) = _
        rw [map_smul, map_smul]; rfl }
  have hker_incl :
      ∀ u ∈ LinearMap.ker Φ, incl u ∈ LinearMap.ker (shiftedPencil T lam γ).mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    ext ⟨i, r⟩; exact congr_fun (congrArg Subtype.val (congr_fun hu i)) r
  let kerEmbed : LinearMap.ker Φ →ₗ[F] LinearMap.ker (shiftedPencil T lam γ).mulVecLin :=
    { toFun := fun u ↦ ⟨incl u.1, hker_incl u.1 u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hkerEmbed_inj : Function.Injective kerEmbed := fun u₁ u₂ h ↦ by
    ext1; exact hincl_inj (congrArg Subtype.val h)
  have hdimU : finrank F U = ∑ i : Fin k, (k - (i : ℕ)) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ hW_dim ⟨k - i, by omega⟩
  have hdimY : finrank F Y = ∑ i : Fin k, (k - 1 - (i : ℕ)) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ hW_dim ⟨k - 1 - i, by omega⟩
  have hsum_eq : ∑ i : Fin k, (k - (i : ℕ)) = ∑ i : Fin k, (k - 1 - (i : ℕ)) + k := by
    have hsplit : ∀ i : Fin k, k - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 := fun i ↦ by omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : finrank F (LinearMap.range Φ) ≤ finrank F Y := Submodule.finrank_le _
  have hker_ge : k ≤ finrank F (LinearMap.ker Φ) := by omega
  exact hker_ge.trans (LinearMap.finrank_le_finrank_of_injective hkerEmbed_inj)

/-- **Rank bound for `shiftedPencil` under characteristic-polynomial divisibility.**
Over any field `F`, if `∏ i : Fin k, (X - C (lam i)) ∣ T.charpoly`, then for every parameter
family `γ`, `(shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k`. -/
theorem rank_shiftedPencil_le_of_prod_dvd_charpoly {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) (lam : Fin k → F)
    (γ : Fin k → Fin k → F) (hdvd : (∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly) :
    (shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k := by
  have hker := le_finrank_ker_shiftedPencil_of_prod_dvd_charpoly T lam γ hdvd
  have hrn := (shiftedPencil T lam γ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hrn
  omega

/-- **Rank bound for `shiftedPencil` from root multiplicity.**
Whenever `(↑(List.ofFn lam) : Multiset F) ≤ T.charpoly.roots`, both distinct and repeated/defective
eigenvalues satisfy `(shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k`. -/
theorem rank_shiftedPencil_le_of_roots {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) (lam : Fin k → F)
    (γ : Fin k → Fin k → F)
    (hroots : (↑(List.ofFn lam) : Multiset F) ≤ T.charpoly.roots) :
    (shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k := by
  refine rank_shiftedPencil_le_of_prod_dvd_charpoly T lam γ ?_
  have hmap : (((↑(List.ofFn lam) : Multiset F)).map fun a : F ↦ X - C a).prod =
      ∏ i : Fin k, (X - C (lam i)) := by
    rw [List.ofFn_eq_map, Fin.prod_univ_def]
    simp [Function.comp_def]
  rw [← hmap]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hroots)).trans
    (Polynomial.prod_multiset_X_sub_C_dvd T.charpoly)

/-- Pairwise distinct eigenvalues of `T` yield `(∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly`. -/
theorem prod_X_sub_C_dvd_charpoly_of_injective_eigenvalues {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) {lam : Fin k → F}
    (hinj : Function.Injective lam)
    (heig : ∀ i : Fin k, ∃ v : ι → F, v ≠ 0 ∧ T *ᵥ v = lam i • v) :
    (∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (hinj.ne hij)).isUnit)
  · intro i _
    rw [Polynomial.dvd_iff_isRoot, ← Matrix.charpoly_mulVecLin,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff]
    obtain ⟨v, hv_ne, hv_eq⟩ := heig i
    intro hbot
    have hmem : v ∈ (⊥ : Submodule F (ι → F)) :=
      hbot ▸ Module.End.mem_eigenspace_iff.mpr hv_eq
    exact hv_ne ((Submodule.mem_bot F).mp hmem)

/-- Pairwise distinct spectral values `lam i ∈ spectrum F T` yield
`(∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly`. -/
theorem prod_X_sub_C_dvd_charpoly_of_injective_mem_spectrum {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) {lam : Fin k → F}
    (hinj : Function.Injective lam) (hspec : ∀ i : Fin k, lam i ∈ spectrum F T) :
    (∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (hinj.ne hij)).isUnit)
  · intro i _
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hnu : ¬ IsUnit (algebraMap F (Matrix ι ι F) (lam i) - T) := hspec i
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
    have hmap : Matrix.scalar ι (lam i) - T = algebraMap F (Matrix ι ι F) (lam i) - T := by
      ext r s; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
    rwa [hmap]

/-- **General `k`-eigenvalue shifted-pencil rank bound (distinct-eigenvector form).** -/
theorem rank_shiftedPencil_le_of_injective_eigenvalues {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) {lam : Fin k → F}
    (γ : Fin k → Fin k → F) (hinj : Function.Injective lam)
    (heig : ∀ i : Fin k, ∃ v : ι → F, v ≠ 0 ∧ T *ᵥ v = lam i • v) :
    (shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k :=
  rank_shiftedPencil_le_of_prod_dvd_charpoly T lam γ
    (prod_X_sub_C_dvd_charpoly_of_injective_eigenvalues T hinj heig)

/-- **General `k`-eigenvalue shifted-pencil rank bound (`spectrum` form).** -/
theorem rank_shiftedPencil_le_of_injective_mem_spectrum {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι F) {lam : Fin k → F}
    (γ : Fin k → Fin k → F) (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin k, lam i ∈ spectrum F T) :
    (shiftedPencil T lam γ).rank ≤ k * Fintype.card ι - k :=
  rank_shiftedPencil_le_of_prod_dvd_charpoly T lam γ
    (prod_X_sub_C_dvd_charpoly_of_injective_mem_spectrum T hinj hspec)

/-- **Three-eigenvalue shifted-pencil rank bound (algebraic-multiplicity form).** -/
theorem rank_shiftedPencil_three_le_of_roots {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (T : Matrix ι ι F) (lam : Fin 3 → F)
    (γ : Fin 3 → Fin 3 → F)
    (hroots : (↑(List.ofFn lam) : Multiset F) ≤ T.charpoly.roots) :
    (shiftedPencil T lam γ).rank ≤ 3 * Fintype.card ι - 3 :=
  rank_shiftedPencil_le_of_roots T lam γ hroots

/-- **Three-eigenvalue shifted-pencil rank bound (`spectrum` form).** -/
theorem rank_shiftedPencil_three_le_of_injective_mem_spectrum {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (T : Matrix ι ι F) {lam : Fin 3 → F}
    (γ : Fin 3 → Fin 3 → F) (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin 3, lam i ∈ spectrum F T) :
    (shiftedPencil T lam γ).rank ≤ 3 * Fintype.card ι - 3 :=
  rank_shiftedPencil_le_of_injective_mem_spectrum T γ hinj hspec

/-- **Singular-value vanishing for `shiftedPencil` under characteristic-polynomial divisibility.**
Over `RCLike` scalars, the `0`-based `(k * Fintype.card ι - k)`-th singular value (corresponding
to `1`-based index `k * d - (k - 1)` when `1 ≤ k` and `1 ≤ d`) of `shiftedPencil T lam γ` is `0`. -/
theorem singularValues_shiftedPencil_eq_zero_of_prod_dvd_charpoly {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (hdvd : (∏ i : Fin k, (X - C (lam i))) ∣ T.charpoly) :
    (toEuclideanLin (shiftedPencil T lam γ)).singularValues (k * Fintype.card ι - k) = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact rank_shiftedPencil_le_of_prod_dvd_charpoly T lam γ hdvd

/-- **Singular-value vanishing for `shiftedPencil` from root multiplicity.** -/
theorem singularValues_shiftedPencil_eq_zero_of_roots {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜)
    (hroots : (↑(List.ofFn lam) : Multiset 𝕜) ≤ T.charpoly.roots) :
    (toEuclideanLin (shiftedPencil T lam γ)).singularValues (k * Fintype.card ι - k) = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact rank_shiftedPencil_le_of_roots T lam γ hroots

/-- **Singular-value vanishing for `shiftedPencil` under distinct spectral values.** -/
theorem singularValues_shiftedPencil_eq_zero_of_injective_mem_spectrum {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι 𝕜) {lam : Fin k → 𝕜}
    (γ : Fin k → Fin k → 𝕜) (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin k, lam i ∈ spectrum 𝕜 T) :
    (toEuclideanLin (shiftedPencil T lam γ)).singularValues (k * Fintype.card ι - k) = 0 :=
  singularValues_shiftedPencil_eq_zero_of_prod_dvd_charpoly T lam γ
    (prod_X_sub_C_dvd_charpoly_of_injective_mem_spectrum T hinj hspec)

/-- **Three-eigenvalue singular-value vanishing (root-multiplicity form).** -/
theorem singularValues_shiftedPencil_three_eq_zero_of_roots {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (T : Matrix ι ι 𝕜) (lam : Fin 3 → 𝕜)
    (γ : Fin 3 → Fin 3 → 𝕜)
    (hroots : (↑(List.ofFn lam) : Multiset 𝕜) ≤ T.charpoly.roots) :
    (toEuclideanLin (shiftedPencil T lam γ)).singularValues (3 * Fintype.card ι - 3) = 0 :=
  singularValues_shiftedPencil_eq_zero_of_roots T lam γ hroots

/-- **Three-eigenvalue singular-value vanishing (`spectrum` form).** -/
theorem singularValues_shiftedPencil_three_eq_zero_of_injective_mem_spectrum {𝕜 ι : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (T : Matrix ι ι 𝕜) {lam : Fin 3 → 𝕜}
    (γ : Fin 3 → Fin 3 → 𝕜) (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin 3, lam i ∈ spectrum 𝕜 T) :
    (toEuclideanLin (shiftedPencil T lam γ)).singularValues (3 * Fintype.card ι - 3) = 0 :=
  singularValues_shiftedPencil_eq_zero_of_injective_mem_spectrum T γ hinj hspec

/-- Specialization over `ℂ` on `Fin d` for general `k`: if `↑(List.ofFn lam) ≤ T.charpoly.roots`,
then `(shiftedPencil T lam γ).rank ≤ k * d - k` and the `(k * d - k)`-th singular value vanishes. -/
theorem rank_and_singularValues_shiftedPencil_complex_of_roots {d k : ℕ}
    (T : Matrix (Fin d) (Fin d) ℂ) (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (hroots : (↑(List.ofFn lam) : Multiset ℂ) ≤ T.charpoly.roots) :
    (shiftedPencil T lam γ).rank ≤ k * d - k ∧
      (toEuclideanLin (shiftedPencil T lam γ)).singularValues (k * d - k) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_fin] using rank_shiftedPencil_le_of_roots T lam γ hroots
  · simpa [Fintype.card_fin] using singularValues_shiftedPencil_eq_zero_of_roots T lam γ hroots

/-- Specialization over `ℂ` on `Fin d` for `k = 3` distinct eigenvalues in `spectrum ℂ T`. -/
theorem rank_and_singularValues_shiftedPencil_three_complex {d : ℕ}
    (T : Matrix (Fin d) (Fin d) ℂ) {lam : Fin 3 → ℂ} (γ : Fin 3 → Fin 3 → ℂ)
    (hinj : Function.Injective lam) (hspec : ∀ i : Fin 3, lam i ∈ spectrum ℂ T) :
    (shiftedPencil T lam γ).rank ≤ 3 * d - 3 ∧
      (toEuclideanLin (shiftedPencil T lam γ)).singularValues (3 * d - 3) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_fin] using
      rank_shiftedPencil_three_le_of_injective_mem_spectrum T γ hinj hspec
  · simpa [Fintype.card_fin] using
      singularValues_shiftedPencil_three_eq_zero_of_injective_mem_spectrum T γ hinj hspec

end PencilRankBounds

/-! ### Part 2: Southeast block perturbation, border rank, and minimum-norm rank reduction -/

section SeBlockPerturbBasic

/-- Southeast-block perturbed `2 × 2` partitioned matrix `K_X = [[A, B], [C, X]]`. -/
@[expose] def seBlockPerturb {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
  Matrix.fromBlocks A B C X

/-- Definitional formula for `seBlockPerturb`. -/
theorem seBlockPerturb_def {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) :
    seBlockPerturb A B C X = Matrix.fromBlocks A B C X := rfl

@[simp]
theorem seBlockPerturb_apply₁₁ {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) (i j : n₁) :
    seBlockPerturb A B C X (Sum.inl i) (Sum.inl j) = A i j := rfl

@[simp]
theorem seBlockPerturb_apply₁₂ {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) (i : n₁) (j : n₂) :
    seBlockPerturb A B C X (Sum.inl i) (Sum.inr j) = B i j := rfl

@[simp]
theorem seBlockPerturb_apply₂₁ {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) (i : n₂) (j : n₁) :
    seBlockPerturb A B C X (Sum.inr i) (Sum.inl j) = C i j := rfl

@[simp]
theorem seBlockPerturb_apply₂₂ {R n₁ n₂ : Type*} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) (i j : n₂) :
    seBlockPerturb A B C X (Sum.inr i) (Sum.inr j) = X i j := rfl

/-- Reindexing `shiftedPencil (seBlockPerturb A B C X) lam γ` along `Equiv.prodSumDistrib` yields
`seBlockPerturb (shiftedPencil A lam γ) (1 ⊗ₖ B) (1 ⊗ₖ C) (shiftedPencil X lam γ)`. -/
theorem shiftedPencil_seBlockPerturb_reindex {R n₁ n₂ : Type*} [Ring R] [DecidableEq n₁]
    [DecidableEq n₂] {k : ℕ} (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
    (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R) (lam : Fin k → R) (γ : Fin k → Fin k → R) :
    Matrix.reindex (Equiv.prodSumDistrib (Fin k) n₁ n₂) (Equiv.prodSumDistrib (Fin k) n₁ n₂)
        (shiftedPencil (seBlockPerturb A B C X) lam γ) =
      seBlockPerturb (shiftedPencil A lam γ) ((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ B)
        ((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ C) (shiftedPencil X lam γ) := by
  ext (⟨i, r⟩ | ⟨i, r⟩) (⟨j, s⟩ | ⟨j, s⟩)
  · by_cases hij : i = j
    · subst hij; simp [seBlockPerturb, Matrix.one_apply]
    · simp [seBlockPerturb, hij, Matrix.one_apply]
  · by_cases hij : i = j
    · subst hij; simp [seBlockPerturb]
    · simp [seBlockPerturb, hij]
  · by_cases hij : i = j
    · subst hij; simp [seBlockPerturb]
    · simp [seBlockPerturb, hij]
  · by_cases hij : i = j
    · subst hij; simp [seBlockPerturb, Matrix.one_apply]
    · simp [seBlockPerturb, hij, Matrix.one_apply]

/-- Rank equality between `shiftedPencil (seBlockPerturb A B C X) lam γ` and the block matrix
`seBlockPerturb (shiftedPencil A lam γ) (1 ⊗ₖ B) (1 ⊗ₖ C) (shiftedPencil X lam γ)`. -/
theorem rank_shiftedPencil_seBlockPerturb {R n₁ n₂ : Type*} [CommRing R]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {k : ℕ}
    (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R) (C : Matrix n₂ n₁ R) (X : Matrix n₂ n₂ R)
    (lam : Fin k → R) (γ : Fin k → Fin k → R) :
    (shiftedPencil (seBlockPerturb A B C X) lam γ).rank =
      (seBlockPerturb (shiftedPencil A lam γ) ((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ B)
        ((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ C) (shiftedPencil X lam γ)).rank := by
  rw [← shiftedPencil_seBlockPerturb_reindex, Matrix.rank_reindex]

end SeBlockPerturbBasic

section BlockRankDefs

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Border rank invariant `ρ(A, B, C) = rank([A, B]) + rank([A; C]) - rank(A)` of the fixed
northwest/off-diagonal border `(A, B, C)`. -/
@[expose] noncomputable def blockBorderRank {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) : ℕ :=
  (Matrix.fromCols A B).rank + (Matrix.fromRows A C).rank - A.rank

/-- Definitional formula for `blockBorderRank`. -/
theorem blockBorderRank_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) :
    blockBorderRank A B C = (Matrix.fromCols A B).rank + (Matrix.fromRows A C).rank - A.rank := rfl

/-- Column-space residual defect `M = (1 - A * A.pinv) * B`. -/
@[expose] noncomputable def colDefect {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) : Matrix n₁ n₂ 𝕜 :=
  (1 - A * A.pinv) * B

/-- Definitional formula for `colDefect`. -/
theorem colDefect_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) :
    colDefect A B = (1 - A * A.pinv) * B := rfl

/-- Row-space residual defect `N = C * (1 - A.pinv * A)`. -/
@[expose] noncomputable def rowDefect {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A : Matrix n₁ n₁ 𝕜) (C : Matrix n₂ n₁ 𝕜) : Matrix n₂ n₁ 𝕜 :=
  C * (1 - A.pinv * A)

/-- Definitional formula for `rowDefect`. -/
theorem rowDefect_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A : Matrix n₁ n₁ 𝕜) (C : Matrix n₂ n₁ 𝕜) :
    rowDefect A C = C * (1 - A.pinv * A) := rfl

/-- Compressed generalized Schur complement
`S(X) = (1 - N * N.pinv) * (X - C * A.pinv * B) * (1 - M.pinv * M)`. -/
@[expose] noncomputable def compressedSchur {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) (X : Matrix n₂ n₂ 𝕜) :
    Matrix n₂ n₂ 𝕜 :=
  (1 - rowDefect A C * (rowDefect A C).pinv) * (X - C * A.pinv * B) *
    (1 - (colDefect A B).pinv * colDefect A B)

/-- Definitional formula for `compressedSchur`. -/
theorem compressedSchur_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) (X : Matrix n₂ n₂ 𝕜) :
    compressedSchur A B C X =
      (1 - rowDefect A C * (rowDefect A C).pinv) * (X - C * A.pinv * B) *
        (1 - (colDefect A B).pinv * colDefect A B) := rfl

/-- When `A` is invertible (`IsUnit A`), `colDefect A B = 0`. -/
@[simp]
theorem colDefect_of_isUnit {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    {A : Matrix n₁ n₁ 𝕜} (hA : IsUnit A) (B : Matrix n₁ n₂ 𝕜) : colDefect A B = 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [colDefect_def, hA.pinv_eq_inv, Matrix.mul_nonsing_inv A hdet, sub_self, Matrix.zero_mul]

/-- When `A` is invertible (`IsUnit A`), `rowDefect A C = 0`. -/
@[simp]
theorem rowDefect_of_isUnit {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    {A : Matrix n₁ n₁ 𝕜} (hA : IsUnit A) (C : Matrix n₂ n₁ 𝕜) : rowDefect A C = 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [rowDefect_def, hA.pinv_eq_inv, Matrix.nonsing_inv_mul A hdet, sub_self, Matrix.mul_zero]

/-- When `A` is invertible (`IsUnit A`), `compressedSchur A B C X` simplifies to the classical
Schur complement `X - C * A⁻¹ * B`. -/
@[simp]
theorem compressedSchur_of_isUnit {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {A : Matrix n₁ n₁ 𝕜}
    (hA : IsUnit A) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) (X : Matrix n₂ n₂ 𝕜) :
    compressedSchur A B C X = X - C * A⁻¹ * B := by
  rw [compressedSchur_def, colDefect_of_isUnit hA, rowDefect_of_isUnit hA, hA.pinv_eq_inv]
  simp

/-- When `A` is invertible (`IsUnit A`), `blockBorderRank A B C = Fintype.card n₁`. -/
@[simp]
theorem blockBorderRank_of_isUnit {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {A : Matrix n₁ n₁ 𝕜} (hA : IsUnit A) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) :
    blockBorderRank A B C = Fintype.card n₁ := by
  classical
  have hArank : A.rank = Fintype.card n₁ := Matrix.rank_of_isUnit A hA
  have hCol : (Matrix.fromCols A B).rank = Fintype.card n₁ := by
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have hfac : Matrix.fromCols A B * Matrix.fromRows 1 0 = A := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
    calc Fintype.card n₁ = A.rank := hArank.symm
      _ = (Matrix.fromCols A B * Matrix.fromRows 1 0).rank := congrArg Matrix.rank hfac.symm
      _ ≤ (Matrix.fromCols A B).rank := Matrix.rank_mul_le_left _ _
  have hRow : (Matrix.fromRows A C).rank = Fintype.card n₁ := by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have hfac : Matrix.fromCols 1 0 * Matrix.fromRows A C = A := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    calc Fintype.card n₁ = A.rank := hArank.symm
      _ = (Matrix.fromCols 1 0 * Matrix.fromRows A C).rank := congrArg Matrix.rank hfac.symm
      _ ≤ (Matrix.fromRows A C).rank := Matrix.rank_mul_le_right _ _
  rw [blockBorderRank_def, hCol, hRow, hArank, Nat.add_sub_cancel]

end BlockRankDefs

/-! ### Proof of Part (a) of Theorem 2.2: Marsaglia–Styan block rank identity -/

section MarsagliaStyan

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnit_det_fromBlocks_upper {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (U : Matrix m₁ m₂ 𝕜) :
    IsUnit (Matrix.fromBlocks (1 : Matrix m₁ m₁ 𝕜) U 0 (1 : Matrix m₂ m₂ 𝕜)).det := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  exact isUnit_one

private lemma isUnit_det_fromBlocks_lower {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (L : Matrix m₂ m₁ 𝕜) :
    IsUnit (Matrix.fromBlocks (1 : Matrix m₁ m₁ 𝕜) 0 L (1 : Matrix m₂ m₂ 𝕜)).det := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  exact isUnit_one

private lemma mulVec_eq_zero_of_conjTranspose_mul_self_mulVec_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] (P : Matrix m n 𝕜) {x : n → 𝕜}
    (hx : (Pᴴ * P) *ᵥ x = 0) : P *ᵥ x = 0 := by
  have hdot : star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = 0 := by
    calc star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)
        = (star x ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.star_mulVec]
      _ = star x ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ x)) := (Matrix.dotProduct_mulVec (star x) Pᴴ (P *ᵥ x)).symm
      _ = 0 := by rw [Matrix.mulVec_mulVec, hx, dotProduct_zero]
  exact dotProduct_star_self_eq_zero.mp hdot

/-- Additivity of column-block rank when the two blocks have mutually orthogonal column spaces
(`Pᴴ * Q = 0`). -/
private lemma rank_fromCols_of_conjTranspose_mul_eq_zero {m k₁ k₂ : Type*}
    [Fintype m] [Fintype k₁] [Fintype k₂]
    (P : Matrix m k₁ 𝕜) (Q : Matrix m k₂ 𝕜) (horth : Pᴴ * Q = 0) :
    (Matrix.fromCols P Q).rank = P.rank + Q.rank := by
  have hker : ∀ (x₁ : k₁ → 𝕜) (x₂ : k₂ → 𝕜),
      Matrix.fromCols P Q *ᵥ Sum.elim x₁ x₂ = 0 ↔ P *ᵥ x₁ = 0 ∧ Q *ᵥ x₂ = 0 := by
    intro x₁ x₂
    rw [Matrix.fromCols_mulVec_sumElim]
    refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, add_zero]⟩
    have hP : (Pᴴ * P) *ᵥ x₁ = 0 := by
      have hm := congrArg (Pᴴ *ᵥ ·) h
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, horth,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero] at hm
      exact hm
    have hx₁ : P *ᵥ x₁ = 0 := mulVec_eq_zero_of_conjTranspose_mul_self_mulVec_eq_zero P hP
    rw [hx₁, zero_add] at h
    exact ⟨hx₁, h⟩
  let eKer : LinearMap.ker (Matrix.fromCols P Q).mulVecLin ≃ₗ[𝕜]
      (LinearMap.ker P.mulVecLin × LinearMap.ker Q.mulVecLin) :=
    { toFun := fun z ↦
        have hz : Matrix.fromCols P Q *ᵥ Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) = 0 := by
          have hz' := z.2
          change Matrix.fromCols P Q *ᵥ z.1 = 0 at hz'
          rwa [show z.1 = Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) by ext (_ | _) <;> rfl] at hz'
        ⟨⟨z.1 ∘ Sum.inl, (hker _ _).mp hz |>.1⟩, ⟨z.1 ∘ Sum.inr, (hker _ _).mp hz |>.2⟩⟩
      invFun := fun pq ↦
        ⟨Sum.elim pq.1.1 pq.2.1, (hker pq.1.1 pq.2.1).mpr ⟨pq.1.2, pq.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ by ext (i | j) <;> rfl
      right_inv := fun pq ↦ by ext <;> rfl }
  have hker_dim : finrank 𝕜 (LinearMap.ker (Matrix.fromCols P Q).mulVecLin) =
      finrank 𝕜 (LinearMap.ker P.mulVecLin) + finrank 𝕜 (LinearMap.ker Q.mulVecLin) := by
    rw [eKer.finrank_eq, Module.finrank_prod]
  have hrnPQ := (Matrix.fromCols P Q).mulVecLin.finrank_range_add_finrank_ker
  have hrnP := P.mulVecLin.finrank_range_add_finrank_ker
  have hrnQ := Q.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hrnPQ
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hrnP hrnQ
  omega

/-- Additivity of row-block rank when the two blocks have mutually orthogonal row spaces
(`P * Qᴴ = 0`). -/
private lemma rank_fromRows_of_mul_conjTranspose_eq_zero {k₁ k₂ n : Type*}
    [Finite k₁] [Finite k₂] [Fintype n]
    (P : Matrix k₁ n 𝕜) (Q : Matrix k₂ n 𝕜) (horth : P * Qᴴ = 0) :
    (Matrix.fromRows P Q).rank = P.rank + Q.rank := by
  let _ : Fintype k₁ := Fintype.ofFinite k₁
  let _ : Fintype k₂ := Fintype.ofFinite k₂
  have htr : (Matrix.fromRows P Q)ᴴ = Matrix.fromCols Pᴴ Qᴴ :=
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose P Q
  rw [← Matrix.rank_conjTranspose (Matrix.fromRows P Q), htr,
    rank_fromCols_of_conjTranspose_mul_eq_zero Pᴴ Qᴴ (by simpa using horth),
    Matrix.rank_conjTranspose, Matrix.rank_conjTranspose]

/-- Dimension of the joint kernel `ker P.mulVecLin ⊓ ker Q.mulVecLin` equals
`Fintype.card n - (fromRows P Q).rank`. -/
private lemma finrank_ker_inf_ker_eq {k₁ k₂ n : Type*}
    [Finite k₁] [Finite k₂] [Fintype n]
    (P : Matrix k₁ n 𝕜) (Q : Matrix k₂ n 𝕜) :
    finrank 𝕜 ↥(LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin) =
      Fintype.card n - (Matrix.fromRows P Q).rank := by
  let _ : Fintype k₁ := Fintype.ofFinite k₁
  let _ : Fintype k₂ := Fintype.ofFinite k₂
  have hker_eq : LinearMap.ker (Matrix.fromRows P Q).mulVecLin =
      LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf, mulVecLin_apply, Matrix.fromRows_mulVec]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]; ext (_ | _) <;> rfl⟩
    · ext i; exact congr_fun h (Sum.inl i)
    · ext j; exact congr_fun h (Sum.inr j)
  rw [← hker_eq]
  have hrn := (Matrix.fromRows P Q).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- Helper identity `Qᴴ * (Q * Q.pinv) = Qᴴ` from Penrose `{1,3}`. -/
private lemma conjTranspose_mul_mul_pinv {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n 𝕜) : Qᴴ * (Q * Q.pinv) = Qᴴ := by
  have h := congrArg conjTranspose (Matrix.mul_pinv_mul_self Q)
  rw [conjTranspose_mul, (Matrix.isHermitian_mul_pinv Q).eq] at h
  exact h

/-- Decomposition of `blockBorderRank A B C` as
`A.rank + (colDefect A B).rank + (rowDefect A C).rank`. -/
theorem blockBorderRank_eq_rank_add {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) :
    blockBorderRank A B C = A.rank + (colDefect A B).rank + (rowDefect A C).rank := by
  classical
  have hCol_eq : Matrix.fromCols A B * Matrix.fromBlocks 1 (-A.pinv * B) 0 1 =
      Matrix.fromCols A (colDefect A B) := by
    rw [Matrix.fromCols_mul_fromBlocks]
    congr 1
    · simp
    · rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, colDefect_def, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc]
      abel
  have hCol_rank : (Matrix.fromCols A B).rank = A.rank + (colDefect A B).rank := by
    have hU := isUnit_det_fromBlocks_upper (-A.pinv * B)
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det _ (Matrix.fromCols A B) hU, hCol_eq]
    refine rank_fromCols_of_conjTranspose_mul_eq_zero A (colDefect A B) ?_
    rw [colDefect_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      conjTranspose_mul_mul_pinv, sub_self, Matrix.zero_mul]
  have hRow_eq : Matrix.fromBlocks 1 0 (-C * A.pinv) 1 * Matrix.fromRows A C =
      Matrix.fromRows A (rowDefect A C) := by
    rw [Matrix.fromBlocks_mul_fromRows]
    congr 1
    · simp
    · rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.one_mul, rowDefect_def, Matrix.mul_sub,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
  have hRow_rank : (Matrix.fromRows A C).rank = A.rank + (rowDefect A C).rank := by
    have hL := isUnit_det_fromBlocks_lower (-C * A.pinv)
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ (Matrix.fromRows A C) hL, hRow_eq]
    refine rank_fromRows_of_mul_conjTranspose_eq_zero A (rowDefect A C) ?_
    rw [rowDefect_def, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      (Matrix.isHermitian_pinv_mul A).eq, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  rw [blockBorderRank_def, hCol_rank, hRow_rank]
  omega

section FullDecidable

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **Marsaglia–Styan / González de Durana–Gracia block rank identity.**
For every `A, B, C, X` over an `RCLike` scalar field `𝕜`,
`(seBlockPerturb A B C X).rank = blockBorderRank A B C + (compressedSchur A B C X).rank`. -/
theorem rank_seBlockPerturb (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜)
    (X : Matrix n₂ n₂ 𝕜) :
    (seBlockPerturb A B C X).rank =
      blockBorderRank A B C + (compressedSchur A B C X).rank := by
  let M := colDefect A B
  let N := rowDefect A C
  let Z := X - C * A.pinv * B
  let S := compressedSchur A B C X
  have hpinv_kill : (1 - A.pinv * A) * A.pinv = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.pinv_mul_self_mul_pinv, sub_self]
  have hstep1 :
      Matrix.fromBlocks 1 0 (-C * A.pinv) 1 * seBlockPerturb A B C X *
          Matrix.fromBlocks 1 (-A.pinv * B) 0 1 =
        Matrix.fromBlocks A M N Z := by
    rw [seBlockPerturb_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.neg_mul,
        Matrix.mul_neg]
      rw [show M = (1 - A * A.pinv) * B from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul]
      rw [show N = C * (1 - A.pinv * A) from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
      have hrw : -(C * A.pinv * A) + C = C * (1 - A.pinv * A) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
      have hmid : -((-(C * A.pinv * A) + C) * (A.pinv * B)) = 0 := by
        rw [hrw, ← Matrix.mul_assoc (C * (1 - A.pinv * A)) A.pinv B,
          Matrix.mul_assoc C (1 - A.pinv * A) A.pinv, hpinv_kill, Matrix.mul_zero,
          Matrix.zero_mul, neg_zero]
      rw [hmid, zero_add]
      change -(C * A.pinv * B) + X = X - C * A.pinv * B
      abel
  have hAM : (A * A.pinv) * M = 0 := by
    change (A * A.pinv) * ((1 - A * A.pinv) * B) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hMpinvA : M.pinv * A = 0 := by
    have hMH : Mᴴ * (A * A.pinv) = 0 := by
      simpa [(Matrix.isHermitian_mul_pinv A).eq] using congrArg conjTranspose hAM
    have hMpinv_proj : M.pinv * (A * A.pinv) = 0 := by
      have h1 : M.pinv * M * M.pinv = M.pinv * (M * M.pinv)ᴴ := by
        rw [Matrix.mul_assoc M.pinv M M.pinv, (Matrix.isHermitian_mul_pinv M).eq]
      calc M.pinv * (A * A.pinv)
          = (M.pinv * M * M.pinv) * (A * A.pinv) := by rw [Matrix.pinv_mul_self_mul_pinv]
        _ = (M.pinv * (M * M.pinv)ᴴ) * (A * A.pinv) := by rw [h1]
        _ = M.pinv * M.pinvᴴ * (Mᴴ * (A * A.pinv)) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hMH, Matrix.mul_zero]
    calc M.pinv * A
        = M.pinv * (A * A.pinv * A) := by rw [Matrix.mul_pinv_mul_self]
      _ = (M.pinv * (A * A.pinv)) * A := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hMpinv_proj, Matrix.zero_mul]
  have hNA : N * (A.pinv * A) = 0 := by
    change (C * (1 - A.pinv * A)) * (A.pinv * A) = 0
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (A.pinv * A),
      Matrix.pinv_mul_self_mul_pinv, sub_self, Matrix.mul_zero]
  have hANpinv : A * N.pinv = 0 := by
    have hNH : (A.pinv * A) * Nᴴ = 0 := by
      simpa [(Matrix.isHermitian_pinv_mul A).eq] using congrArg conjTranspose hNA
    have hproj_Npinv : (A.pinv * A) * N.pinv = 0 := by
      have h1 : N.pinv * N * N.pinv = (N.pinv * N)ᴴ * N.pinv := by
        rw [(Matrix.isHermitian_pinv_mul N).eq]
      calc (A.pinv * A) * N.pinv
          = (A.pinv * A) * (N.pinv * N * N.pinv) := by rw [Matrix.pinv_mul_self_mul_pinv]
        _ = (A.pinv * A) * ((N.pinv * N)ᴴ * N.pinv) := by rw [h1]
        _ = ((A.pinv * A) * Nᴴ) * N.pinvᴴ * N.pinv := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hNH, Matrix.zero_mul, Matrix.zero_mul]
    calc A * N.pinv
        = (A * A.pinv * A) * N.pinv := by rw [Matrix.mul_pinv_mul_self]
      _ = A * ((A.pinv * A) * N.pinv) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hproj_Npinv, Matrix.mul_zero]
  have hstep2 :
      Matrix.fromBlocks 1 0 (-Z * M.pinv) 1 * Matrix.fromBlocks A M N Z *
          Matrix.fromBlocks 1 (-N.pinv * Z * (1 - M.pinv * M)) 0 1 =
        Matrix.fromBlocks A M N S := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one]
      have hz : A * (-N.pinv * Z * (1 - M.pinv * M)) = 0 := by
        calc A * (-N.pinv * Z * (1 - M.pinv * M))
            = -(A * N.pinv) * Z * (1 - M.pinv * M) := by
                simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hANpinv]; simp
      rw [hz, zero_add]
    · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
      rw [Matrix.mul_assoc (-Z) M.pinv A, hMpinvA, Matrix.mul_zero, zero_add]
    · simp only [Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_assoc (-Z) M.pinv A, hMpinvA, Matrix.mul_zero, zero_add]
      have hz1 : -Z * M.pinv * M + Z = Z * (1 - M.pinv * M) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      rw [hz1]
      have hcalc22 : ∀ (Y W : Matrix n₂ n₂ 𝕜),
          N * (-N.pinv * Y * W) + Y * W = (1 - N * N.pinv) * Y * W := by
        intro Y W
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
        abel
      exact hcalc22 Z (1 - M.pinv * M)
  have hrank_eq_H : (seBlockPerturb A B C X).rank = (Matrix.fromBlocks A M N S).rank := by
    have hL1 := isUnit_det_fromBlocks_lower (-C * A.pinv)
    have hR1 := isUnit_det_fromBlocks_upper (-A.pinv * B)
    have hL2 := isUnit_det_fromBlocks_lower (-Z * M.pinv)
    have hR2 := isUnit_det_fromBlocks_upper (-N.pinv * Z * (1 - M.pinv * M))
    calc (seBlockPerturb A B C X).rank
        = (Matrix.fromBlocks 1 0 (-C * A.pinv) 1 * seBlockPerturb A B C X *
            Matrix.fromBlocks 1 (-A.pinv * B) 0 1).rank := by
            rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR1,
              Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL1]
      _ = (Matrix.fromBlocks A M N Z).rank := congrArg Matrix.rank hstep1
      _ = (Matrix.fromBlocks 1 0 (-Z * M.pinv) 1 * Matrix.fromBlocks A M N Z *
            Matrix.fromBlocks 1 (-N.pinv * Z * (1 - M.pinv * M)) 0 1).rank := by
            rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR2,
              Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL2]
      _ = (Matrix.fromBlocks A M N S).rank := congrArg Matrix.rank hstep2
  have horth_AM : Aᴴ * M = 0 := by
    change Aᴴ * ((1 - A * A.pinv) * B) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_mul_pinv, sub_self,
      Matrix.zero_mul]
  have horth_NS : Nᴴ * S = 0 := by
    have hNS0 : Nᴴ * (1 - N * N.pinv) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_mul_pinv, sub_self]
    calc Nᴴ * S
        = (Nᴴ * (1 - N * N.pinv)) * Z * (1 - M.pinv * M) := by
            change Nᴴ * ((1 - N * N.pinv) * Z * (1 - M.pinv * M)) = _
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hNS0, Matrix.zero_mul, Matrix.zero_mul]
  have horth_AN : A * Nᴴ = 0 := by
    change A * (C * (1 - A.pinv * A))ᴴ = 0
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      (Matrix.isHermitian_pinv_mul A).eq, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have horth_MS : M * Sᴴ = 0 := by
    change M * ((1 - N * N.pinv) * Z * (1 - M.pinv * M))ᴴ = 0
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      (Matrix.isHermitian_pinv_mul M).eq, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hkerH : ∀ (x₁ : n₁ → 𝕜) (x₂ : n₂ → 𝕜),
      Matrix.fromBlocks A M N S *ᵥ Sum.elim x₁ x₂ = 0 ↔
        (A *ᵥ x₁ = 0 ∧ N *ᵥ x₁ = 0) ∧ (M *ᵥ x₂ = 0 ∧ S *ᵥ x₂ = 0) := by
    intro x₁ x₂
    have hfb : Matrix.fromBlocks A M N S *ᵥ Sum.elim x₁ x₂ =
        Sum.elim (A *ᵥ x₁ + M *ᵥ x₂) (N *ᵥ x₁ + S *ᵥ x₂) := by
      rw [Matrix.fromBlocks_mulVec]; rfl
    rw [hfb]
    refine ⟨fun h ↦ ?_, fun ⟨⟨hA, hN⟩, ⟨hM, hS⟩⟩ ↦ by
      rw [hA, hM, hN, hS, add_zero, add_zero]; ext (_ | _) <;> rfl⟩
    have htop : A *ᵥ x₁ + M *ᵥ x₂ = 0 := by ext i; exact congr_fun h (Sum.inl i)
    have hbot : N *ᵥ x₁ + S *ᵥ x₂ = 0 := by ext j; exact congr_fun h (Sum.inr j)
    have hA0 : A *ᵥ x₁ = 0 := by
      apply mulVec_eq_zero_of_conjTranspose_mul_self_mulVec_eq_zero A
      have hm := congrArg (Aᴴ *ᵥ ·) htop
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, horth_AM,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero] at hm
      exact hm
    rw [hA0, zero_add] at htop
    have hN0 : N *ᵥ x₁ = 0 := by
      apply mulVec_eq_zero_of_conjTranspose_mul_self_mulVec_eq_zero N
      have hm := congrArg (Nᴴ *ᵥ ·) hbot
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, horth_NS,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero] at hm
      exact hm
    rw [hN0, zero_add] at hbot
    exact ⟨⟨hA0, hN0⟩, ⟨htop, hbot⟩⟩
  let eKerH : LinearMap.ker (Matrix.fromBlocks A M N S).mulVecLin ≃ₗ[𝕜]
      (↥(LinearMap.ker A.mulVecLin ⊓ LinearMap.ker N.mulVecLin) ×
       ↥(LinearMap.ker M.mulVecLin ⊓ LinearMap.ker S.mulVecLin)) :=
    { toFun := fun z ↦
        have hz : Matrix.fromBlocks A M N S *ᵥ Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) = 0 := by
          have hz' := z.2
          change Matrix.fromBlocks A M N S *ᵥ z.1 = 0 at hz'
          rwa [show z.1 = Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) by ext (_ | _) <;> rfl] at hz'
        ⟨⟨z.1 ∘ Sum.inl, (hkerH _ _).mp hz |>.1⟩, ⟨z.1 ∘ Sum.inr, (hkerH _ _).mp hz |>.2⟩⟩
      invFun := fun pq ↦
        ⟨Sum.elim pq.1.1 pq.2.1, (hkerH pq.1.1 pq.2.1).mpr ⟨pq.1.2, pq.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ by ext (i | j) <;> rfl
      right_inv := fun pq ↦ by ext <;> rfl }
  have hkerH_dim : finrank 𝕜 (LinearMap.ker (Matrix.fromBlocks A M N S).mulVecLin) =
      (Fintype.card n₁ - (A.rank + N.rank)) + (Fintype.card n₂ - (M.rank + S.rank)) := by
    rw [eKerH.finrank_eq, Module.finrank_prod, finrank_ker_inf_ker_eq A N,
      finrank_ker_inf_ker_eq M S, rank_fromRows_of_mul_conjTranspose_eq_zero A N horth_AN,
      rank_fromRows_of_mul_conjTranspose_eq_zero M S horth_MS]
  have hAN_le : A.rank + N.rank ≤ Fintype.card n₁ := by
    rw [← rank_fromRows_of_mul_conjTranspose_eq_zero A N horth_AN]
    exact Matrix.rank_le_card_width _
  have hMS_le : M.rank + S.rank ≤ Fintype.card n₂ := by
    rw [← rank_fromRows_of_mul_conjTranspose_eq_zero M S horth_MS]
    exact Matrix.rank_le_card_width _
  have hrnH := (Matrix.fromBlocks A M N S).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hkerH_dim] at hrnH
  have hH_rank : (Matrix.fromBlocks A M N S).rank = A.rank + M.rank + N.rank + S.rank := by
    omega
  rw [hrank_eq_H, hH_rank, blockBorderRank_eq_rank_add]

end FullDecidable

/-- For every southeast block `X`, `blockBorderRank A B C ≤ (seBlockPerturb A B C X).rank`. -/
theorem blockBorderRank_le_rank_seBlockPerturb {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜) (C : Matrix n₂ n₁ 𝕜) (X : Matrix n₂ n₂ 𝕜) :
    blockBorderRank A B C ≤ (seBlockPerturb A B C X).rank := by
  classical
  rw [rank_seBlockPerturb]
  exact Nat.le_add_right _ _

/-! ### Proof of Part (b) of Theorem 2.2: Minimum spectral-norm rank reduction -/

section MinRankReduction

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_one_of_isHermitian_idempotent {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hH : P.IsHermitian) (hIdem : P * P = P) :
    ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P‖ := by rw [hH.eq, hIdem]
  by_cases h0 : ‖P‖ = 0
  · linarith
  · exact (mul_right_cancel₀ h0 (hsq.trans (one_mul ‖P‖).symm)).le

private lemma isHermitian_one_sub_mul_pinv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Q : Matrix m n 𝕜) : (1 - Q * Q.pinv).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_pinv Q)

private lemma idempotent_one_sub_mul_pinv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Q : Matrix m n 𝕜) : (1 - Q * Q.pinv) * (1 - Q * Q.pinv) = 1 - Q * Q.pinv := by
  have hidem : (Q * Q.pinv) * (Q * Q.pinv) = Q * Q.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, hidem]
  abel

private lemma isHermitian_one_sub_pinv_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n 𝕜) : (1 - Q.pinv * Q).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul Q)

private lemma idempotent_one_sub_pinv_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n 𝕜) : (1 - Q.pinv * Q) * (1 - Q.pinv * Q) = 1 - Q.pinv * Q := by
  have hidem : (Q.pinv * Q) * (Q.pinv * Q) = Q.pinv * Q := by
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, hidem]
  abel

/-- Difference of two compressed Schur complements with the same border `(A, B, C)`. -/
theorem compressedSchur_sub_compressedSchur (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜)
    (C : Matrix n₂ n₁ 𝕜) (X D : Matrix n₂ n₂ 𝕜) :
    compressedSchur A B C X - compressedSchur A B C D =
      (1 - rowDefect A C * (rowDefect A C).pinv) * (X - D) *
        (1 - (colDefect A B).pinv * colDefect A B) := by
  simp only [compressedSchur_def]
  have hmid : (X - C * A.pinv * B) - (D - C * A.pinv * B) = X - D := sub_sub_sub_cancel_right X D _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hmid]

open scoped Matrix.Norms.L2Operator in
/-- `compressedSchur A B C` is `1`-Lipschitz in its southeast argument with respect to the
Euclidean spectral operator norm. -/
theorem l2_opNorm_compressedSchur_sub_le (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜)
    (C : Matrix n₂ n₁ 𝕜) (X D : Matrix n₂ n₂ 𝕜) :
    ‖compressedSchur A B C X - compressedSchur A B C D‖ ≤ ‖X - D‖ := by
  let P_N := 1 - rowDefect A C * (rowDefect A C).pinv
  let P_M := 1 - (colDefect A B).pinv * colDefect A B
  have hPN : ‖P_N‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idempotent
    (isHermitian_one_sub_mul_pinv _) (idempotent_one_sub_mul_pinv _)
  have hPM : ‖P_M‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idempotent
    (isHermitian_one_sub_pinv_mul _) (idempotent_one_sub_pinv_mul _)
  rw [compressedSchur_sub_compressedSchur]
  calc ‖P_N * (X - D) * P_M‖
      ≤ ‖P_N * (X - D)‖ * ‖P_M‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖P_N‖ * ‖X - D‖) * ‖P_M‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X - D‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPN (norm_nonneg _)) hPM
          (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖X - D‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm lower bound for rank-reducing southeast perturbations.**
Whenever `(seBlockPerturb A B C X).rank ≤ r`, the singular value
`(toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C)` is at most
`‖X - D‖` (with `blockBorderRank A B C ≤ r` automatic from `(seBlockPerturb A B C X).rank ≤ r`). -/
theorem singularValues_compressedSchur_le_l2_opNorm_sub (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜)
    (C : Matrix n₂ n₁ 𝕜) (D : Matrix n₂ n₂ 𝕜) {X : Matrix n₂ n₂ 𝕜} {r : ℕ}
    (hX : (seBlockPerturb A B C X).rank ≤ r) :
    (toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C) ≤
      ‖X - D‖ := by
  let ρ := blockBorderRank A B C
  have hSX_rank : (compressedSchur A B C X).rank ≤ r - ρ := by
    rw [rank_seBlockPerturb] at hX; omega
  have hSX_sv : (toEuclideanLin (compressedSchur A B C X)).singularValues (r - ρ) = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hSX_rank
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (compressedSchur A B C D))
    (toEuclideanLin (compressedSchur A B C X)) (r - ρ)
  have hclm : ‖LinearMap.toContinuousLinearMap
      (toEuclideanLin (compressedSchur A B C D) - toEuclideanLin (compressedSchur A B C X))‖ =
      ‖compressedSchur A B C X - compressedSchur A B C D‖ := by
    rw [← map_sub, norm_sub_rev (compressedSchur A B C X)]
    exact (Matrix.l2_opNorm_def _).symm
  rw [hSX_sv, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), hclm] at hweyl
  exact hweyl.trans (l2_opNorm_compressedSchur_sub_le A B C X D)

open scoped Matrix.Norms.L2Operator in
/-- **Exact spectral-norm attainment (`IsLeast`) for rank-reducing southeast perturbations.**
For any `A, B, C, D` and any integer `r ≥ ρ = blockBorderRank A B C`, the minimum of `‖X - D‖`
over all `X : Matrix n₂ n₂ 𝕜` satisfying `(seBlockPerturb A B C X).rank ≤ r` is attained and equals
`(toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C)`. -/
theorem isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜)
    (C : Matrix n₂ n₁ 𝕜) (D : Matrix n₂ n₂ 𝕜) {r : ℕ} (hρ : blockBorderRank A B C ≤ r) :
    IsLeast { t : ℝ | ∃ X : Matrix n₂ n₂ 𝕜, (seBlockPerturb A B C X).rank ≤ r ∧ ‖X - D‖ = t }
      ((toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C)) := by
  let ρ := blockBorderRank A B C
  let P_N := 1 - rowDefect A C * (rowDefect A C).pinv
  let P_M := 1 - (colDefect A B).pinv * colDefect A B
  let S := compressedSchur A B C D
  let S_k := S.truncatedSVD (r - ρ)
  let X_opt : Matrix n₂ n₂ 𝕜 := D - P_N * (S - S_k) * P_M
  have hPN_idem : P_N * P_N = P_N := idempotent_one_sub_mul_pinv _
  have hPM_idem : P_M * P_M = P_M := idempotent_one_sub_pinv_mul _
  have hPNS_PM : P_N * S * P_M = S := by
    change P_N * (P_N * (D - C * A.pinv * B) * P_M) * P_M = P_N * (D - C * A.pinv * B) * P_M
    calc P_N * (P_N * (D - C * A.pinv * B) * P_M) * P_M
        = (P_N * P_N) * (D - C * A.pinv * B) * (P_M * P_M) := by simp only [Matrix.mul_assoc]
      _ = P_N * (D - C * A.pinv * B) * P_M := by rw [hPN_idem, hPM_idem]
  have hSX_opt : compressedSchur A B C X_opt = P_N * S_k * P_M := by
    have hdiff := compressedSchur_sub_compressedSchur A B C X_opt D
    have hXD : X_opt - D = -(P_N * (S - S_k) * P_M) := sub_sub_cancel_left D _
    rw [hXD] at hdiff
    have hdistrib : ∀ (P Q A₁ A₂ : Matrix n₂ n₂ 𝕜),
        P * (A₁ - A₂) * Q = P * A₁ * Q - P * A₂ * Q := by
      intro P Q A₁ A₂; rw [Matrix.mul_sub, Matrix.sub_mul]
    have hrhs : P_N * -(P_N * (S - S_k) * P_M) * P_M = -(S - P_N * S_k * P_M) := by
      calc P_N * -(P_N * (S - S_k) * P_M) * P_M
          = -((P_N * P_N) * (S - S_k) * (P_M * P_M)) := by
              rw [Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
        _ = -(P_N * (S - S_k) * P_M) := by rw [hPN_idem, hPM_idem]
        _ = -(P_N * S * P_M - P_N * S_k * P_M) := congrArg Neg.neg (hdistrib P_N P_M S S_k)
        _ = -(S - P_N * S_k * P_M) := by rw [hPNS_PM]
    change compressedSchur A B C X_opt - S = P_N * -(P_N * (S - S_k) * P_M) * P_M at hdiff
    rw [hrhs] at hdiff
    exact sub_eq_iff_eq_add.mp hdiff |>.trans (by abel)
  have hrank_X_opt : (seBlockPerturb A B C X_opt).rank ≤ r := by
    rw [rank_seBlockPerturb, hSX_opt]
    have hrk : (P_N * S_k * P_M).rank ≤ r - ρ :=
      (Matrix.rank_mul_le_left _ P_M).trans
        ((Matrix.rank_mul_le_right P_N S_k).trans (S.rank_truncatedSVD_le (r - ρ)))
    omega
  have hnorm_upper : ‖X_opt - D‖ ≤ (toEuclideanLin S).singularValues (r - ρ) := by
    have hXD : X_opt - D = -(P_N * (S - S_k) * P_M) := sub_sub_cancel_left D _
    have hPN : ‖P_N‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idempotent
      (isHermitian_one_sub_mul_pinv _) hPN_idem
    have hPM : ‖P_M‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idempotent
      (isHermitian_one_sub_pinv_mul _) hPM_idem
    rw [hXD, norm_neg]
    calc ‖P_N * (S - S_k) * P_M‖
        ≤ ‖P_N * (S - S_k)‖ * ‖P_M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P_N‖ * ‖S - S_k‖) * ‖P_M‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖S - S_k‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPN (norm_nonneg _)) hPM
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖S - S_k‖ := by ring
      _ = (toEuclideanLin S).singularValues (r - ρ) := S.l2_opNorm_sub_truncatedSVD (r - ρ)
  have hnorm_eq : ‖X_opt - D‖ = (toEuclideanLin S).singularValues (r - ρ) :=
    le_antisymm hnorm_upper (singularValues_compressedSchur_le_l2_opNorm_sub A B C D hrank_X_opt)
  refine ⟨⟨X_opt, hrank_X_opt, hnorm_eq⟩, ?_⟩
  rintro t ⟨X, hX, rfl⟩
  exact singularValues_compressedSchur_le_l2_opNorm_sub A B C D hX

open scoped Matrix.Norms.L2Operator in
/-- **`sInf` formulation of minimum spectral-norm southeast rank reduction.**
Whenever `blockBorderRank A B C ≤ r`,
`sInf { t | ∃ X, (seBlockPerturb A B C X).rank ≤ r ∧ ‖X - D‖ = t } =
  (toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C)`. -/
theorem sInf_l2_opNorm_sub_of_rank_seBlockPerturb_le (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₁ n₂ 𝕜)
    (C : Matrix n₂ n₁ 𝕜) (D : Matrix n₂ n₂ 𝕜) {r : ℕ} (hρ : blockBorderRank A B C ≤ r) :
    sInf { t : ℝ | ∃ X : Matrix n₂ n₂ 𝕜, (seBlockPerturb A B C X).rank ≤ r ∧ ‖X - D‖ = t } =
      (toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C) :=
  (isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le A B C D hρ).csInf_eq

end MinRankReduction

open scoped Matrix.Norms.L2Operator in
/-- Specialization over `ℂ` on `Fin n` and `Fin m` with `blockBorderRank A B C ≤ r` and
`r < (seBlockPerturb A B C D).rank`: the rank identity holds, the spectral-norm minimum
`s_{r - ρ}(S(D))` is attained, and `s_{r - ρ}(S(D)) > 0` because `S(D)` has rank strictly greater
than `r - ρ`. -/
theorem min_l2_opNorm_sub_seBlockPerturb_complex {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin n) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hρ : blockBorderRank A B C ≤ r) (hr : r < (seBlockPerturb A B C D).rank) :
    (∀ X : Matrix (Fin m) (Fin m) ℂ,
      (seBlockPerturb A B C X).rank =
        blockBorderRank A B C + (compressedSchur A B C X).rank) ∧
    IsLeast { t : ℝ |
        ∃ X : Matrix (Fin m) (Fin m) ℂ, (seBlockPerturb A B C X).rank ≤ r ∧ ‖X - D‖ = t }
      ((toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C)) ∧
    0 < (toEuclideanLin (compressedSchur A B C D)).singularValues (r - blockBorderRank A B C) := by
  refine ⟨rank_seBlockPerturb A B C,
    isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le A B C D hρ, ?_⟩
  have hS_gt : r - blockBorderRank A B C < (compressedSchur A B C D).rank := by
    rw [rank_seBlockPerturb] at hr; omega
  have hne : (toEuclideanLin (compressedSchur A B C D)).singularValues
      (r - blockBorderRank A B C) ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact not_le_of_gt hS_gt
  exact lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) hne.symm

end MarsagliaStyan

end Papers.arxiv_2510_18486
