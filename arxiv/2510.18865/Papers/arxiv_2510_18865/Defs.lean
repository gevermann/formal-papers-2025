module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions and Foundational APIs for Flexible and Inexact Golub-Kahan Methods

Formalizes the foundational matrix factorizations, weighted data-fitting functionals,
iteratively reweighted least-squares (IRLS) weight operators, Eiermann-Ernst residual
projection predicates, and Fréchet gradient APIs from `arXiv:2510.18865v1` under standard
Lean axioms:

1. **Matrix and column-subspace primitives**: Euclidean column extraction `colVec`, Euclidean
   column space `colRange`, leading-$k$-row truncation `firstRows`, columnwise preconditioned
   basis `precondCols`, aggregated preconditioner `aggPrecMatrix`, symmetric part `symmPart`,
   stepwise preconditioner discrepancies `precErrorMatrix`, inexactness perturbation matrices
   `inexactPerturbMatrix` and `arnoldiPerturbMatrix`, and projected Hessenberg product
   `lanczosHessenberg`, together with orthonormal-column and perturbation identities.
2. **Golub-Kahan factorizations**: flexible Golub-Kahan factorizations `IsFlexibleGK1` and
   `IsFlexibleGK2`, inexact Golub-Kahan factorization `IsInexactGK`, and fixed-preconditioner
   Golub-Kahan bidiagonalization `IsPrecondGKBidiag`.
3. **Weighted least-squares, Fréchet gradients, IRLS weights, and solver projections**:
   quadratic data-fitting functional `weightedQuadFunctional` and subspace restriction
   `restrictedQuadFunctional` (with exact Fréchet `HasGradientAt` and `gradient` formulas),
   inexact gradient `inexactGrad`, smoothed $\ell_p$ IRLS weights `irlsWeightEntry`,
   `irlsWeightSqrt`, `irlsPrecMatrix`, smoothed $\ell_p$ objective `smoothedLpObjective`,
   nonlinearly weighted functional `nonlinearWeightedObjective`, oblique/orthogonal residual
   projection predicates `IsObliqueResUpdate` and `IsMinimalResUpdate`, and projected coordinate
   systems `IsClassicalProjectedSol`, `IsDAPLSMRProjectedSol`, and `IsFlexibleProjectedSol`.

## Main declarations

- `Papers.«arxiv-2510.18865».colVec`, `Papers.«arxiv-2510.18865».colRange`,
  `Papers.«arxiv-2510.18865».firstRows`, `Papers.«arxiv-2510.18865».precondCols`,
  `Papers.«arxiv-2510.18865».aggPrecMatrix`, `Papers.«arxiv-2510.18865».symmPart`.
- `Papers.«arxiv-2510.18865».precErrorMatrix`,
  `Papers.«arxiv-2510.18865».inexactPerturbMatrix`,
  `Papers.«arxiv-2510.18865».lanczosHessenberg`,
  `Papers.«arxiv-2510.18865».arnoldiPerturbMatrix`.
- `Papers.«arxiv-2510.18865».IsFlexibleGK1`, `Papers.«arxiv-2510.18865».IsFlexibleGK2`,
  `Papers.«arxiv-2510.18865».IsInexactGK`, `Papers.«arxiv-2510.18865».IsPrecondGKBidiag`.
- `Papers.«arxiv-2510.18865».weightedQuadFunctional`,
  `Papers.«arxiv-2510.18865».restrictedQuadFunctional`,
  `Papers.«arxiv-2510.18865».hasGradientAt_weightedQuadFunctional`,
  `Papers.«arxiv-2510.18865».gradient_weightedQuadFunctional_of_isSymm`,
  `Papers.«arxiv-2510.18865».gradient_restrictedQuadFunctional_of_isSymm`,
  `Papers.«arxiv-2510.18865».inexactGrad`.
- `Papers.«arxiv-2510.18865».irlsWeightEntry`, `Papers.«arxiv-2510.18865».irlsWeightSqrt`,
  `Papers.«arxiv-2510.18865».irlsPrecMatrix`, `Papers.«arxiv-2510.18865».smoothedLpObjective`,
  `Papers.«arxiv-2510.18865».nonlinearWeightedObjective`.
- `Papers.«arxiv-2510.18865».IsObliqueResUpdate`,
  `Papers.«arxiv-2510.18865».IsMinimalResUpdate`,
  `Papers.«arxiv-2510.18865».IsClassicalProjectedSol`,
  `Papers.«arxiv-2510.18865».IsDAPLSMRProjectedSol`,
  `Papers.«arxiv-2510.18865».IsFlexibleProjectedSol`.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  - Equations `\label{eq: LS}`, `\label{eq: LSR}`, `\label{eq: LSp}`, `\label{eq:weights_lp}`:
    `weightedQuadFunctional`, `irlsWeightEntry`, `irlsWeightSqrt`, `irlsPrecMatrix`,
    `smoothedLpObjective`.
  - Equations `\label{eq:FGK_1}`, `\label{eq:FGK_2}`, `\label{defRkbar}`, `\label{eq:iGK}`,
    `\label{eq:errors1}`, `\label{eq:iLanczos}`, Remark `\label{rem: iArnoldi}`:
    `precondCols`, `aggPrecMatrix`, `precErrorMatrix`, `inexactPerturbMatrix`,
    `lanczosHessenberg`, `arnoldiPerturbMatrix`, `IsFlexibleGK1`, `IsFlexibleGK2`, `IsInexactGK`.
  - Equations `\label{eq: g}`, `\label{eq: NE1_PetrovGalerkin}`, `\label{eq: pGKB}`,
    `\label{eq: gk_exact}`, `\label{eq:inexact_gradient}`, `\label{eq:projected_classic}`,
    `\label{eq:LSMR_inexact}`, `\label{def:itdep_obj}`, `\label{eq: gkbars}`, `\label{eq: NE2}`,
    `\label{eq:MM_f}`, Table `\label{tab:meth_summary}`:
    `IsObliqueResUpdate`, `IsMinimalResUpdate`, `IsPrecondGKBidiag`, `restrictedQuadFunctional`,
    `inexactGrad`, `symmPart`, `IsClassicalProjectedSol`, `IsDAPLSMRProjectedSol`,
    `IsFlexibleProjectedSol`, `nonlinearWeightedObjective`.

## Formalization notes

See `README.md#formalization-notes` for statement analyses in downstream modules.
-/

public section

namespace Papers.arxiv_2510_18865

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Matrix, column-subspace, and factorization primitives -/

section Primitives
variable {m n J K : Type*}

/-- The $j$-th column of a real matrix `M : Matrix m J ℝ` viewed in `EuclideanSpace ℝ m`. -/
def colVec (M : Matrix m J ℝ) (j : J) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ M i j

theorem colVec_def (M : Matrix m J ℝ) (j : J) :
    colVec M j = WithLp.toLp 2 fun i ↦ M i j := by rfl

@[simp, grind =] theorem colVec_ofLp_apply (M : Matrix m J ℝ) (j : J) (i : m) :
    (colVec M j).ofLp i = M i j := by rfl

@[simp, grind =] theorem colVec_zero (j : J) : colVec (0 : Matrix m J ℝ) j = 0 := by
  ext i; rfl

/-- Applying `M.toEuclideanLin` to the $j$-th standard basis vector extracts `colVec M j`. -/
theorem toEuclideanLin_single_eq_colVec [Fintype J] [DecidableEq J]
    (M : Matrix m J ℝ) (j : J) :
    M.toEuclideanLin (EuclideanSpace.single j 1) = colVec M j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]

/-- Euclidean inner product of two extracted columns equals the entry of `Mᵀ * N`. -/
theorem inner_colVec_colVec [Fintype m] (M : Matrix m J ℝ) (N : Matrix m K ℝ) (j : J) (l : K) :
    ⟪colVec M j, colVec N l⟫_ℝ = (Mᵀ * N) j l := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mul_apply, dotProduct, mul_comm]

/-- Every column of a matrix with orthonormal columns has unit Euclidean norm. -/
theorem norm_colVec_eq_one_of_isUnitaryCols [Fintype m] [DecidableEq J]
    {U : Matrix m J ℝ} (hU : U.IsUnitaryCols) (j : J) :
    ‖colVec U j‖ = 1 := by
  have hsq : ‖colVec U j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_colVec_colVec]
    have h1 := hU
    rw [Matrix.isUnitaryCols_iff] at h1
    have hj := congr_fun (congr_fun h1 j) j
    simpa [conjTranspose_eq_transpose_of_trivial] using hj
  nlinarith [norm_nonneg (colVec U j)]

/-- The Euclidean column space $\mathcal{R}(M) \subseteq \mathbb{R}^m$ of `M : Matrix m J ℝ`. -/
noncomputable def colRange [Fintype J] [DecidableEq J] (M : Matrix m J ℝ) :
    Submodule ℝ (EuclideanSpace ℝ m) :=
  LinearMap.range M.toEuclideanLin

theorem colRange_def [Fintype J] [DecidableEq J] (M : Matrix m J ℝ) :
    colRange M = LinearMap.range M.toEuclideanLin := by rfl

@[simp, grind =] theorem mem_colRange_iff [Fintype J] [DecidableEq J]
    {M : Matrix m J ℝ} {u : EuclideanSpace ℝ m} :
    u ∈ colRange M ↔ ∃ c : EuclideanSpace ℝ J, M.toEuclideanLin c = u := by rfl

/-- A vector $w$ is orthogonal to $\mathcal{R}(V)$ iff $V^\top w = 0$. -/
theorem orthog_colRange_iff [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J]
    (V : Matrix m J ℝ) (w : EuclideanSpace ℝ m) :
    (∀ z ∈ colRange V, ⟪w, z⟫_ℝ = 0) ↔ Vᵀ.toEuclideanLin w = 0 := by
  have hAdj : ∀ c : EuclideanSpace ℝ J,
      ⟪w, V.toEuclideanLin c⟫_ℝ = ⟪Vᵀ.toEuclideanLin w, c⟫_ℝ := fun c ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [toEuclideanLin, toLpLin_apply, dotProduct_mulVec, vecMul_transpose]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro c
    rw [inner_zero_left, ← hAdj c]
    exact h _ ⟨c, rfl⟩
  · rintro h _ ⟨c, rfl⟩
    rw [hAdj c, h, inner_zero_left]

/-- Leading-$k$-row truncation $T_{k, J} \in \mathbb{R}^{k \times J}$ of a $(k+1) \times J$
matrix, obtained by removing its last row. -/
def firstRows {k : ℕ} (T : Matrix (Fin (k + 1)) J ℝ) : Matrix (Fin k) J ℝ :=
  Matrix.of fun i j ↦ T i.castSucc j

theorem firstRows_def {k : ℕ} (T : Matrix (Fin (k + 1)) J ℝ) :
    firstRows T = Matrix.of fun i j ↦ T i.castSucc j := by rfl

@[simp, grind =] theorem firstRows_apply {k : ℕ} (T : Matrix (Fin (k + 1)) J ℝ)
    (i : Fin k) (j : J) :
    firstRows T i j = T i.castSucc j := by rfl

@[simp, grind =] theorem firstRows_zero {k : ℕ} :
    firstRows (0 : Matrix (Fin (k + 1)) J ℝ) = 0 := by
  ext i j; rfl

/-- Left-multiplying `V * A` by `V.firstColsᵀ` when `V` has orthonormal columns extracts
`firstRows A`. -/
theorem firstCols_transpose_mul_eq_firstRows [Fintype m] {k : ℕ}
    {V : Matrix m (Fin (k + 1)) ℝ} (hV : V.IsUnitaryCols)
    (A : Matrix (Fin (k + 1)) J ℝ) :
    V.firstColsᵀ * (V * A) = firstRows A := by
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hV
  have hProj : V.firstColsᵀ * V = Matrix.of fun (i : Fin k) (l : Fin (k + 1)) ↦
      if i.castSucc = l then (1 : ℝ) else 0 := by
    ext i l
    have hEntry := congr_fun (congr_fun hVtV i.castSucc) l
    simpa [Matrix.mul_apply, Matrix.firstCols_apply, Matrix.one_apply] using hEntry
  rw [← Matrix.mul_assoc, hProj]
  ext i j
  simp [Matrix.mul_apply]

/-- Columnwise preconditioned matrix
$Y = [P_0 u_0, \dots, P_{r-1} u_{r-1}] \in \mathbb{R}^{m \times r}$ whose $j$-th column applies
`P j` to the $j$-th column of `U`. -/
def precondCols [Fintype m] {r : ℕ} (P : Fin r → Matrix m m ℝ) (U : Matrix m (Fin r) ℝ) :
    Matrix m (Fin r) ℝ :=
  Matrix.of fun i j ↦ (P j *ᵥ fun s ↦ U s j) i

theorem precondCols_def [Fintype m] {r : ℕ} (P : Fin r → Matrix m m ℝ)
    (U : Matrix m (Fin r) ℝ) :
    precondCols P U = Matrix.of fun i j ↦ (P j *ᵥ fun s ↦ U s j) i := by rfl

@[simp, grind =] theorem precondCols_apply [Fintype m] {r : ℕ} (P : Fin r → Matrix m m ℝ)
    (U : Matrix m (Fin r) ℝ) (i : m) (j : Fin r) :
    precondCols P U i j = (P j *ᵥ fun s ↦ U s j) i := by rfl

@[simp, grind =] theorem precondCols_zero_right [Fintype m] {r : ℕ}
    (P : Fin r → Matrix m m ℝ) :
    precondCols P (0 : Matrix m (Fin r) ℝ) = 0 := by
  ext i j; simp [precondCols_apply, mulVec, dotProduct]

/-- The $j$-th Euclidean column of `precondCols P U` is `(P j).toEuclideanLin (colVec U j)`. -/
theorem colVec_precondCols [Fintype m] [DecidableEq m] {r : ℕ}
    (P : Fin r → Matrix m m ℝ) (U : Matrix m (Fin r) ℝ) (j : Fin r) :
    colVec (precondCols P U) j = (P j).toEuclideanLin (colVec U j) := by
  apply WithLp.ofLp_injective 2
  ext i
  change (P j *ᵥ fun s ↦ U s j) i = (P j *ᵥ fun s ↦ U s j) i
  rfl

/-- Aggregated flexible preconditioner $\bar{R}_{k+1} = \sum_{i=0}^k R_i^{-1} u_i u_i^\top$. -/
def aggPrecMatrix [Fintype m] {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) : Matrix m m ℝ :=
  ∑ i : Fin (k + 1), Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i)

theorem aggPrecMatrix_def [Fintype m] {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) :
    aggPrecMatrix Rinv U =
      ∑ i : Fin (k + 1), Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) := by rfl

/-- When `U` has orthonormal columns, $\bar{R}_{k+1} U = Y_{k+1}$. -/
theorem aggPrecMatrix_mul_eq_precondCols [Fintype m] {k : ℕ}
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {U : Matrix m (Fin (k + 1)) ℝ}
    (hU : U.IsUnitaryCols) :
    aggPrecMatrix Rinv U * U = precondCols Rinv U := by
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hU
  ext r j
  rw [aggPrecMatrix_def, precondCols_apply, Matrix.mul_apply]
  simp_rw [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (k + 1),
      (∑ b : m, (Rinv i * Matrix.vecMulVec (fun a ↦ U a i) (fun c ↦ U c i)) r b * U b j) =
        if i = j then (Rinv j *ᵥ fun s ↦ U s j) r else 0 := fun i ↦ by
    have horth : ∑ b : m, U b i * U b j = if i = j then 1 else 0 := by
      have hEntry := congr_fun (congr_fun hUtU i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using hEntry
    have hswap : (∑ b : m,
        (Rinv i * Matrix.vecMulVec (fun a ↦ U a i) (fun c ↦ U c i)) r b * U b j) =
        ∑ a : m, Rinv i r a * U a i * (∑ b : m, U b i * U b j) := by
      simp_rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hswap, horth]
    split_ifs with hij
    · subst hij
      simp [mulVec, dotProduct]
    · simp
  simp [hterm]

/-- When every $R_i^{-1}$ is symmetric, $\bar{R}_{k+1}^\top = U_{k+1} Y_{k+1}^\top$. -/
theorem aggPrecMatrix_transpose [Fintype m] {k : ℕ}
    {Rinv : Fin (k + 1) → Matrix m m ℝ} (hSymm : ∀ i, (Rinv i).IsSymm)
    (U : Matrix m (Fin (k + 1)) ℝ) :
    (aggPrecMatrix Rinv U)ᵀ = U * (precondCols Rinv U)ᵀ := by
  rw [aggPrecMatrix_def, Matrix.transpose_sum]
  ext r s
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEntry : ∀ x : m, Rinv i x s = Rinv i s x := fun x ↦
    congr_fun (congr_fun (hSymm i) s) x
  rw [Matrix.transpose_mul, (hSymm i).eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, precondCols_apply,
    mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hEntry x]
  ring

/-- Symmetric part $M^{(S)} = \frac{1}{2}(M + M^\top)$ of a square real matrix $M$. -/
noncomputable def symmPart (M : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmPart_def (M : Matrix m m ℝ) : symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =] theorem symmPart_apply (M : Matrix m m ℝ) (i j : m) :
    symmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  simp [symmPart_def]

@[simp] theorem isSymm_symmPart (M : Matrix m m ℝ) : (symmPart M).IsSymm := by
  ext i j; simp [symmPart_apply, add_comm]

@[simp, grind =] theorem symmPart_eq_self {M : Matrix m m ℝ} (hM : M.IsSymm) :
    symmPart M = M := by
  ext i j
  have hij : M j i = M i j := congr_fun (congr_fun hM i) j
  rw [symmPart_apply, hij]
  ring

/-- Quadratic forms agree on a matrix $M$ and its symmetric part $M^{(S)}$. -/
theorem inner_symmPart_self [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) :
    ⟪u, (symmPart M).toEuclideanLin u⟫_ℝ = ⟪u, M.toEuclideanLin u⟫_ℝ := by
  have htr : ⟪u, Mᵀ.toEuclideanLin u⟫_ℝ = ⟪u, M.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i : m, (∑ j : m, M j i * u.ofLp j) * u.ofLp i) =
      ∑ i : m, (∑ j : m, M i j * u.ofLp j) * u.ofLp i
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (symmPart M).toEuclideanLin u =
      (1 / 2 : ℝ) • (M.toEuclideanLin u + Mᵀ.toEuclideanLin u) := by
    rw [symmPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
  rw [hlin, inner_smul_right, inner_add_right, htr]
  ring

/-- Stepwise preconditioner discrepancy $E_i^{(k)} = R_i^{-1} - R_{k+1}^{-1}$. -/
def precErrorMatrix {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ) (i : Fin (k + 1)) :
    Matrix m m ℝ :=
  Rinv i - Rinv (Fin.last k)

theorem precErrorMatrix_def {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ) (i : Fin (k + 1)) :
    precErrorMatrix Rinv i = Rinv i - Rinv (Fin.last k) := by rfl

@[simp, grind =] theorem precErrorMatrix_apply {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (i : Fin (k + 1)) (r s : m) :
    precErrorMatrix Rinv i r s = Rinv i r s - Rinv (Fin.last k) r s := by rfl

@[simp, grind =] theorem precErrorMatrix_last {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ) :
    precErrorMatrix Rinv (Fin.last k) = 0 :=
  sub_self _

/-- Iteration-dependent inexactness matrix
$\mathcal{E}_{k+1}^{(k)} = R_{k+1} \left(\sum_{i=0}^k u_i u_i^\top E_i^{(k)}\right) A$. -/
def inexactPerturbMatrix [Fintype m] {k : ℕ} (A : Matrix m n ℝ) (Rlast : Matrix m m ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ) : Matrix m n ℝ :=
  Rlast * (∑ i : Fin (k + 1),
    Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) * precErrorMatrix Rinv i) * A

theorem inexactPerturbMatrix_def [Fintype m] {k : ℕ} (A : Matrix m n ℝ) (Rlast : Matrix m m ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ) :
    inexactPerturbMatrix A Rlast Rinv U =
      Rlast * (∑ i : Fin (k + 1),
        Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) * precErrorMatrix Rinv i) * A := by
  rfl

/-- Algebraic simplification of $(\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1}$ under symmetric
preconditioners satisfying $R_{k+1} R_{k+1}^{-1} = I$. -/
theorem inexactPerturbMatrix_transpose_mul [Fintype m] [DecidableEq m] {k : ℕ}
    (A : Matrix m n ℝ) {Rlast : Matrix m m ℝ} (hRlast : Rlast.IsSymm)
    {Rinv : Fin (k + 1) → Matrix m m ℝ} (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (U : Matrix m (Fin (k + 1)) ℝ) :
    (inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) =
      Aᵀ * ∑ i : Fin (k + 1),
        precErrorMatrix Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) := by
  have hESymm : ∀ i, (precErrorMatrix Rinv i).IsSymm := fun i ↦
    (hSymm i).sub (hSymm (Fin.last k))
  have hVecSymm : ∀ i : Fin (k + 1),
      (Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i))ᵀ =
        Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) := fun i ↦ by
    ext r s; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [inexactPerturbMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, hRlast.eq,
    Matrix.mul_assoc, Matrix.mul_assoc, hInv, Matrix.mul_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, (hESymm i).eq, hVecSymm i]

/-- Projected Hessenberg matrix $\widehat{H}_k = T_{k+1} M_k \in \mathbb{R}^{(k+1) \times k}$. -/
def lanczosHessenberg {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  T * M

theorem lanczosHessenberg_def {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) :
    lanczosHessenberg T M = T * M := by rfl

@[simp, grind =] theorem lanczosHessenberg_apply {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (i : Fin (k + 1)) (j : Fin k) :
    lanczosHessenberg T M i j = (T * M) i j := by rfl

/-- Inexact Arnoldi system-matrix perturbation
$\widetilde{\mathcal{E}}_k^{(k)} = A^\top \sum_{i=0}^{k-1} E_i^{(k)} A v_i v_i^\top$. -/
def arnoldiPerturbMatrix [Fintype m] [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (V : Matrix n (Fin (k + 1)) ℝ) : Matrix n n ℝ :=
  Aᵀ * ∑ i : Fin k,
    precErrorMatrix Rinv i.castSucc * A *
      Matrix.vecMulVec (fun r ↦ V r i.castSucc) (fun s ↦ V s i.castSucc)

theorem arnoldiPerturbMatrix_def [Fintype m] [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (V : Matrix n (Fin (k + 1)) ℝ) :
    arnoldiPerturbMatrix A Rinv V =
      Aᵀ * ∑ i : Fin k,
        precErrorMatrix Rinv i.castSucc * A *
          Matrix.vecMulVec (fun r ↦ V r i.castSucc) (fun s ↦ V s i.castSucc) := by rfl

end Primitives

/-! ### 2. Flexible and inexact Golub-Kahan factorization predicates -/

section Factorizations
variable {m n : Type*} [Fintype m] [Fintype n]

/-- First flexible Golub-Kahan (FGK) factorization:
$A V_k = U_{k+1} M_k$ and $A^\top Y_{k+1} = V_{k+1} T_{k+1}$ with orthonormal columns in
$U_{k+1}$ and $V_{k+1}$, $\|\hat{u}\|_2 u_1 = \hat{u}$, rectangular upper Hessenberg $M_k$,
upper triangular $T_{k+1}$, and $Y_{k+1} = [R_1^{-1} u_1, \dots, R_{k+1}^{-1} u_{k+1}]$. -/
def IsFlexibleGK1 {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Prop :=
  ‖uHat‖ • colVec U 0 = uHat ∧
    U.IsUnitaryCols ∧
    V.IsUnitaryCols ∧
    M.IsRectUpperHessenberg ∧
    T.BlockTriangular id ∧
    A * V.firstCols = U * M ∧
    Aᵀ * precondCols Rinv U = V * T

theorem isFlexibleGK1_def {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsFlexibleGK1 A uHat Rinv U V M T ↔
      ‖uHat‖ • colVec U 0 = uHat ∧ U.IsUnitaryCols ∧ V.IsUnitaryCols ∧
        M.IsRectUpperHessenberg ∧ T.BlockTriangular id ∧
        A * V.firstCols = U * M ∧ Aᵀ * precondCols Rinv U = V * T := by rfl

/-- Second flexible Golub-Kahan factorization:
$A V_k = U_{k+1} M_k$ and $A^\top \bar{R}_{k+1} U_{k+1} = V_{k+1} T_{k+1}$ with
$\bar{R}_{k+1} = \sum_{i=1}^{k+1} R_i^{-1} u_i u_i^\top$. -/
def IsFlexibleGK2 {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Prop :=
  ‖uHat‖ • colVec U 0 = uHat ∧
    U.IsUnitaryCols ∧
    V.IsUnitaryCols ∧
    M.IsRectUpperHessenberg ∧
    T.BlockTriangular id ∧
    A * V.firstCols = U * M ∧
    Aᵀ * aggPrecMatrix Rinv U * U = V * T

theorem isFlexibleGK2_def {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsFlexibleGK2 A uHat Rinv U V M T ↔
      ‖uHat‖ • colVec U 0 = uHat ∧ U.IsUnitaryCols ∧ V.IsUnitaryCols ∧
        M.IsRectUpperHessenberg ∧ T.BlockTriangular id ∧
        A * V.firstCols = U * M ∧ Aᵀ * aggPrecMatrix Rinv U * U = V * T := by rfl

/-- Inexact Golub-Kahan (iGK) factorization: $A V_k = U_{k+1} M_k$ and
$(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} U_{k+1} = V_{k+1} T_{k+1}$. -/
def IsInexactGK {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rlast : Matrix m m ℝ) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Prop :=
  ‖uHat‖ • colVec U 0 = uHat ∧
    U.IsUnitaryCols ∧
    V.IsUnitaryCols ∧
    M.IsRectUpperHessenberg ∧
    T.BlockTriangular id ∧
    A * V.firstCols = U * M ∧
    (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * U = V * T

theorem isInexactGK_def {k : ℕ} (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m)
    (Rlast : Matrix m m ℝ) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsInexactGK A uHat Rlast Rinv U V M T ↔
      ‖uHat‖ • colVec U 0 = uHat ∧ U.IsUnitaryCols ∧ V.IsUnitaryCols ∧
        M.IsRectUpperHessenberg ∧ T.BlockTriangular id ∧
        A * V.firstCols = U * M ∧
        (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * U = V * T := by rfl

/-- Fixed-preconditioner Golub-Kahan bidiagonalization relation
$A V_k = U_{k+1} B_{k+1,k}$ and $A^\top R^{-1} U_{k+1} = V_{k+1} B_{k+1}^\top$ with
orthonormal $V_{k+1}$, lower bidiagonal $B_{k+1}$, and $\beta u_1 = r_0$. -/
def IsPrecondGKBidiag {k : ℕ} (A : Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (β : ℝ)
    (Rinv : Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Prop :=
  β • colVec U 0 = r₀ ∧
    V.IsUnitaryCols ∧
    B.IsLowerBidiagonal ∧
    A * V.firstCols = U * B.firstCols ∧
    Aᵀ * Rinv * U = V * Bᵀ

theorem isPrecondGKBidiag_def {k : ℕ} (A : Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (β : ℝ)
    (Rinv : Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsPrecondGKBidiag A r₀ β Rinv U V B ↔
      β • colVec U 0 = r₀ ∧ V.IsUnitaryCols ∧ B.IsLowerBidiagonal ∧
        A * V.firstCols = U * B.firstCols ∧ Aᵀ * Rinv * U = V * Bᵀ := by rfl

end Factorizations

/-! ### 3. Weighted data-fitting functionals, Fréchet gradients, IRLS weights, and projections -/

section WeightedFunctionals
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Quadratic data-fitting functional
$g_W(x) = \frac{1}{2} \langle A x - r_0, W (A x - r_0) \rangle$. -/
noncomputable def weightedQuadFunctional (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin x - r₀, W.toEuclideanLin (A.toEuclideanLin x - r₀)⟫_ℝ

theorem weightedQuadFunctional_def (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W r₀ x =
      (1 / 2 : ℝ) * ⟪A.toEuclideanLin x - r₀, W.toEuclideanLin (A.toEuclideanLin x - r₀)⟫_ℝ :=
  by rfl

@[simp, grind =] theorem weightedQuadFunctional_apply (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W r₀ x =
      (1 / 2 : ℝ) * ⟪A.toEuclideanLin x - r₀, W.toEuclideanLin (A.toEuclideanLin x - r₀)⟫_ℝ :=
  by rfl

/-- Evaluating `weightedQuadFunctional` with `symmPart W` agrees identically with `W`. -/
theorem weightedQuadFunctional_symmPart (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A (symmPart W) r₀ x = weightedQuadFunctional A W r₀ x := by
  rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply, inner_symmPart_self]

/-- Subspace-restricted quadratic functional $g_{W, V_k}(s) = g_W(V_k s)$ for
$s \in \mathbb{R}^k$. -/
noncomputable def restrictedQuadFunctional {k : ℕ} (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ) (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  weightedQuadFunctional A W r₀ (Vk.toEuclideanLin s)

theorem restrictedQuadFunctional_def {k : ℕ} (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    restrictedQuadFunctional A W r₀ Vk s =
      weightedQuadFunctional A W r₀ (Vk.toEuclideanLin s) := by rfl

@[simp, grind =] theorem restrictedQuadFunctional_apply {k : ℕ} (A : Matrix m n ℝ)
    (W : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    restrictedQuadFunctional A W r₀ Vk s =
      weightedQuadFunctional A W r₀ (Vk.toEuclideanLin s) := by rfl

private lemma toEuclideanLin_mul_apply {I J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (v : EuclideanSpace ℝ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (B : Matrix I J ℝ)
    (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J) :
    ⟪u, B.toEuclideanLin v⟫_ℝ = ⟪Bᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [toEuclideanLin, toLpLin_apply, dotProduct_mulVec, vecMul_transpose]

/-- Exact Fréchet gradient of `weightedQuadFunctional A W r₀` at any $x \in \mathbb{R}^n$:
$\nabla g_W(x) = A^\top W^{(S)} (A x - r_0)$. -/
theorem hasGradientAt_weightedQuadFunctional (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    HasGradientAt (weightedQuadFunctional A W r₀)
      ((Aᵀ * symmPart W).toEuclideanLin (A.toEuclideanLin x - r₀)) x := by
  let L₁ : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    A.toEuclideanLin.toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (W * A).toEuclideanLin.toContinuousLinearMap
  have hf : HasFDerivAt (fun y ↦ A.toEuclideanLin y - r₀) L₁ x :=
    L₁.hasFDerivAt.sub_const r₀
  have hg : HasFDerivAt (fun y ↦ W.toEuclideanLin (A.toEuclideanLin y - r₀)) L₂ x := by
    have hEq : (fun y ↦ W.toEuclideanLin (A.toEuclideanLin y - r₀)) =
        fun y ↦ L₂ y - W.toEuclideanLin r₀ := by
      ext y i
      rw [map_sub, ← toEuclideanLin_mul_apply]
      rfl
    rw [hEq]
    exact L₂.hasFDerivAt.sub_const _
  have hInner := (hf.inner ℝ hg).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hInner.congr_fderiv ?_
  ext dx
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have h1 : ⟪A.toEuclideanLin x - r₀, L₂ dx⟫_ℝ =
      ⟪(Aᵀ * Wᵀ).toEuclideanLin (A.toEuclideanLin x - r₀), dx⟫_ℝ := by
    change ⟪A.toEuclideanLin x - r₀, (W * A).toEuclideanLin dx⟫_ℝ = _
    rw [inner_toEuclideanLin_left, Matrix.transpose_mul]
  have h2 : ⟪L₁ dx, W.toEuclideanLin (A.toEuclideanLin x - r₀)⟫_ℝ =
      ⟪(Aᵀ * W).toEuclideanLin (A.toEuclideanLin x - r₀), dx⟫_ℝ := by
    change ⟪A.toEuclideanLin dx, W.toEuclideanLin (A.toEuclideanLin x - r₀)⟫_ℝ = _
    rw [real_inner_comm, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
  rw [h1, h2]
  have hsum : (Aᵀ * symmPart W).toEuclideanLin (A.toEuclideanLin x - r₀) =
      (1 / 2 : ℝ) • ((Aᵀ * W).toEuclideanLin (A.toEuclideanLin x - r₀) +
        (Aᵀ * Wᵀ).toEuclideanLin (A.toEuclideanLin x - r₀)) := by
    simp [symmPart_def, Matrix.mul_smul, Matrix.mul_add, LinearMap.add_apply]
  rw [hsum, inner_smul_left, inner_add_left]
  simp only [conj_trivial]
  ring

/-- For symmetric $W$, $\nabla g_W(x) = A^\top W (A x - r_0)$. -/
theorem gradient_weightedQuadFunctional_of_isSymm (A : Matrix m n ℝ) {W : Matrix m m ℝ}
    (hW : W.IsSymm) (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    gradient (weightedQuadFunctional A W r₀) x =
      (Aᵀ * W).toEuclideanLin (A.toEuclideanLin x - r₀) := by
  have h := (hasGradientAt_weightedQuadFunctional A W r₀ x).gradient
  rwa [symmPart_eq_self hW] at h

/-- Exact Fréchet gradient of `restrictedQuadFunctional A W r₀ Vk`:
$\nabla g_{W, V_k}(s) = V_k^\top A^\top W^{(S)} (A V_k s - r_0)$. -/
theorem hasGradientAt_restrictedQuadFunctional {k : ℕ} (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (restrictedQuadFunctional A W r₀ Vk)
      ((Vkᵀ * Aᵀ * symmPart W).toEuclideanLin
        (A.toEuclideanLin (Vk.toEuclideanLin s) - r₀)) s := by
  have hEq : restrictedQuadFunctional A W r₀ Vk =
      weightedQuadFunctional (A * Vk) W r₀ := by
    ext t
    rw [restrictedQuadFunctional_apply, weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      toEuclideanLin_mul_apply]
  rw [hEq]
  have h := hasGradientAt_weightedQuadFunctional (A * Vk) W r₀ s
  have hgrad : ((A * Vk)ᵀ * symmPart W).toEuclideanLin ((A * Vk).toEuclideanLin s - r₀) =
      (Vkᵀ * Aᵀ * symmPart W).toEuclideanLin (A.toEuclideanLin (Vk.toEuclideanLin s) - r₀) := by
    rw [Matrix.transpose_mul, toEuclideanLin_mul_apply A Vk]
  rwa [hgrad] at h

/-- For symmetric $W$, $\nabla g_{W, V_k}(s) = V_k^\top A^\top W (A V_k s - r_0)$. -/
theorem gradient_restrictedQuadFunctional_of_isSymm {k : ℕ} (A : Matrix m n ℝ)
    {W : Matrix m m ℝ} (hW : W.IsSymm) (r₀ : EuclideanSpace ℝ m)
    (Vk : Matrix n (Fin k) ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    gradient (restrictedQuadFunctional A W r₀ Vk) s =
      (Vkᵀ * Aᵀ * W).toEuclideanLin (A.toEuclideanLin (Vk.toEuclideanLin s) - r₀) := by
  have h := (hasGradientAt_restrictedQuadFunctional A W r₀ Vk s).gradient
  rwa [symmPart_eq_self hW] at h

/-- Inexact normal-equations residual (approximate gradient)
$\widehat{\nabla g^{(k)}}(x) = (A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} (A x - r_0)$. -/
noncomputable def inexactGrad {k : ℕ} (A : Matrix m n ℝ) (Rlast : Matrix m m ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin
    (A.toEuclideanLin x - r₀)

theorem inexactGrad_def {k : ℕ} (A : Matrix m n ℝ) (Rlast : Matrix m m ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    inexactGrad A Rlast Rinv U r₀ x =
      ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin
        (A.toEuclideanLin x - r₀) := by rfl

@[simp, grind =] theorem inexactGrad_apply {k : ℕ} (A : Matrix m n ℝ) (Rlast : Matrix m m ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    inexactGrad A Rlast Rinv U r₀ x =
      ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin
        (A.toEuclideanLin x - r₀) := by rfl

end WeightedFunctionals

section IRLSWeights
variable {m n : Type*}

/-- Scalar IRLS weight $(r^2 + \tau^2)^{(p - 2) / 2}$ with exponent $p$ and smoothing $\tau$. -/
noncomputable def irlsWeightEntry (p τ r : ℝ) : ℝ :=
  (r ^ 2 + τ ^ 2) ^ ((p - 2) / 2)

theorem irlsWeightEntry_def (p τ r : ℝ) :
    irlsWeightEntry p τ r = (r ^ 2 + τ ^ 2) ^ ((p - 2) / 2) := by rfl

@[simp, grind =] theorem irlsWeightEntry_apply (p τ r : ℝ) :
    irlsWeightEntry p τ r = (r ^ 2 + τ ^ 2) ^ ((p - 2) / 2) := by rfl

/-- Diagonal square-root IRLS weight matrix
$W(\widetilde{x}) = \mathrm{diag}(((A\widetilde{x} - b)^2 + \tau^2)^{(p - 2) / 4})$. -/
noncomputable def irlsWeightSqrt [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    Matrix m m ℝ :=
  Matrix.diagonal fun i ↦ ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ ((p - 2) / 4)

theorem irlsWeightSqrt_def [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    irlsWeightSqrt A b p τ x =
      Matrix.diagonal fun i ↦ ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ ((p - 2) / 4) := by
  rfl

/-- Diagonal IRLS inverse-covariance weight matrix
$R^{-1}(\widetilde{x}) = \mathrm{diag}(((A\widetilde{x} - b)^2 + \tau^2)^{(p - 2) / 2})$. -/
noncomputable def irlsPrecMatrix [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    Matrix m m ℝ :=
  Matrix.diagonal fun i ↦ irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i)

theorem irlsPrecMatrix_def [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    irlsPrecMatrix A b p τ x =
      Matrix.diagonal fun i ↦ irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) := by rfl

@[simp, grind =] theorem irlsPrecMatrix_apply_self [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ)
    (x : EuclideanSpace ℝ n) (i : m) :
    irlsPrecMatrix A b p τ x i i = irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) := by
  simp [irlsPrecMatrix_def]

/-- Smoothed $\ell_p$ data-fitting functional
$\Phi_{p,\tau}(x) = \frac{1}{p} \sum_{i} ([A x - b]_i^2 + \tau^2)^{p / 2}$. -/
noncomputable def smoothedLpObjective [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / p) * ∑ i : m, ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2)

theorem smoothedLpObjective_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    smoothedLpObjective A b p τ x =
      (1 / p) * ∑ i : m, ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2) := by rfl

@[simp, grind =] theorem smoothedLpObjective_apply [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    smoothedLpObjective A b p τ x =
      (1 / p) * ∑ i : m, ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2) := by rfl

/-- Self-weighted nonlinear functional
$f(x) = \frac{1}{2} \|A x - b\|_{R^{-1}(x)}^2$ evaluated with state-dependent IRLS weights. -/
noncomputable def nonlinearWeightedObjective [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  weightedQuadFunctional A (irlsPrecMatrix A b p τ x) b x

theorem nonlinearWeightedObjective_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    nonlinearWeightedObjective A b p τ x =
      weightedQuadFunctional A (irlsPrecMatrix A b p τ x) b x := by rfl

end IRLSWeights

section ProjectionsAndSystems
variable {m I : Type*} [Fintype m] [Fintype I]

/-- Eiermann-Ernst orthogonal-residual (O-`R`, oblique projection) condition:
$\check{w} \in \check{\mathcal{W}}$ and $\check{r}_0 - \check{w} \perp \check{\mathcal{V}}$. -/
def IsObliqueResUpdate (Wsub Vsub : Submodule ℝ (EuclideanSpace ℝ I))
    (rInit w : EuclideanSpace ℝ I) : Prop :=
  w ∈ Wsub ∧ ∀ v ∈ Vsub, ⟪rInit - w, v⟫_ℝ = 0

theorem isObliqueResUpdate_def (Wsub Vsub : Submodule ℝ (EuclideanSpace ℝ I))
    (rInit w : EuclideanSpace ℝ I) :
    IsObliqueResUpdate Wsub Vsub rInit w ↔
      w ∈ Wsub ∧ ∀ v ∈ Vsub, ⟪rInit - w, v⟫_ℝ = 0 := by rfl

@[simp, grind =] theorem isObliqueResUpdate_iff {Wsub Vsub : Submodule ℝ (EuclideanSpace ℝ I)}
    {rInit w : EuclideanSpace ℝ I} :
    IsObliqueResUpdate Wsub Vsub rInit w ↔
      w ∈ Wsub ∧ ∀ v ∈ Vsub, ⟪rInit - w, v⟫_ℝ = 0 := by rfl

/-- Eiermann-Ernst minimal-residual (M-`R`, orthogonal projection) condition:
$\check{w} \in \check{\mathcal{W}}$ minimizes $\|\check{r}_0 - \check{w}'\|_2$ over
$\check{w}' \in \check{\mathcal{W}}$. -/
def IsMinimalResUpdate (Wsub : Submodule ℝ (EuclideanSpace ℝ I))
    (rInit w : EuclideanSpace ℝ I) : Prop :=
  w ∈ Wsub ∧ ∀ w' ∈ Wsub, ‖rInit - w‖ ≤ ‖rInit - w'‖

theorem isMinimalResUpdate_def (Wsub : Submodule ℝ (EuclideanSpace ℝ I))
    (rInit w : EuclideanSpace ℝ I) :
    IsMinimalResUpdate Wsub rInit w ↔
      w ∈ Wsub ∧ ∀ w' ∈ Wsub, ‖rInit - w‖ ≤ ‖rInit - w'‖ := by rfl

@[simp, grind =] theorem isMinimalResUpdate_iff {Wsub : Submodule ℝ (EuclideanSpace ℝ I)}
    {rInit w : EuclideanSpace ℝ I} :
    IsMinimalResUpdate Wsub rInit w ↔
      w ∈ Wsub ∧ ∀ w' ∈ Wsub, ‖rInit - w‖ ≤ ‖rInit - w'‖ := by rfl

/-- Equivalence of M-`R` orthogonal projection and self-orthogonal O-`R` projection
($\check{\mathcal{V}} = \check{\mathcal{W}}$). -/
theorem isMinimalResUpdate_iff_isObliqueResUpdate_self
    {Wsub : Submodule ℝ (EuclideanSpace ℝ I)} {rInit w : EuclideanSpace ℝ I} :
    IsMinimalResUpdate Wsub rInit w ↔ IsObliqueResUpdate Wsub Wsub rInit w := by
  rw [isMinimalResUpdate_iff, isObliqueResUpdate_iff]
  refine and_congr_right fun hw ↦ ?_
  constructor
  · intro hmin v hv
    by_contra hne
    let t : ℝ := ⟪rInit - w, v⟫_ℝ / ‖v‖ ^ 2
    have hv0 : v ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hmem : w + t • v ∈ Wsub := Wsub.add_mem hw (Wsub.smul_mem t hv)
    have hle := hmin (w + t • v) hmem
    have hsq : ‖rInit - w‖ ^ 2 ≤ ‖rInit - (w + t • v)‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
    have hexp : ‖rInit - (w + t • v)‖ ^ 2 =
        ‖rInit - w‖ ^ 2 - 2 * t * ⟪rInit - w, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [show rInit - (w + t • v) = (rInit - w) - t • v by abel,
        norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hpos : 0 < ⟪rInit - w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 :=
      div_pos (sq_pos_of_ne_zero hne) hvpos
    have hsimp : -2 * t * ⟪rInit - w, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 =
        -(⟪rInit - w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
      dsimp only [t]
      field_simp [hvpos.ne']
      ring
    linarith
  · intro horth w' hw'
    have hdiff : w - w' ∈ Wsub := Wsub.sub_mem hw hw'
    have h0 : ⟪rInit - w, w - w'⟫_ℝ = 0 := horth (w - w') hdiff
    have hpyth : ‖rInit - w'‖ ^ 2 = ‖rInit - w‖ ^ 2 + ‖w - w'‖ ^ 2 := by
      rw [show rInit - w' = (rInit - w) + (w - w') by abel, norm_add_sq_real, h0]
      ring
    nlinarith [norm_nonneg (rInit - w'), norm_nonneg (rInit - w), sq_nonneg ‖w - w'‖]

/-- Projected coordinate system $T_{k,k+1} M_k s_k = \beta t_{1,1} e_1$ common to the classical
inexact DAP, DPA, and PDA solvers. -/
def IsClassicalProjectedSol {k : ℕ} [NeZero k] (r₀ : EuclideanSpace ℝ m)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : Prop :=
  (firstRows T * M).toEuclideanLin s = (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1

theorem isClassicalProjectedSol_def {k : ℕ} [NeZero k] (r₀ : EuclideanSpace ℝ m)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    IsClassicalProjectedSol r₀ M T s ↔
      (firstRows T * M).toEuclideanLin s = (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by rfl

/-- Projected normal-equations coordinate system
$(T_{k+1} M_k)^\top (T_{k+1} M_k) s_k = \beta t_{1,1} (T_{k+1} M_k)^\top e_1$ of DAP-LSMR. -/
def IsDAPLSMRProjectedSol {k : ℕ} (r₀ : EuclideanSpace ℝ m)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : Prop :=
  ((T * M)ᵀ * (T * M)).toEuclideanLin s =
    (‖r₀‖ * T 0 0) • (T * M)ᵀ.toEuclideanLin (EuclideanSpace.single 0 1)

theorem isDAPLSMRProjectedSol_def {k : ℕ} (r₀ : EuclideanSpace ℝ m)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    IsDAPLSMRProjectedSol r₀ M T s ↔
      ((T * M)ᵀ * (T * M)).toEuclideanLin s =
        (‖r₀‖ * T 0 0) • (T * M)ᵀ.toEuclideanLin (EuclideanSpace.single 0 1) := by rfl

/-- Projected symmetric coordinate system
$(T_{k,k+1} M_k + (T_{k,k+1} M_k)^\top) s_k = \beta t_{1,1} e_1 + M_k^\top Y_{k+1}^\top r_0$
common to the flexible APD, ADP, and PAD solvers. -/
def IsFlexibleProjectedSol [DecidableEq m] {k : ℕ} [NeZero k] (r₀ : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : Prop :=
  (firstRows T * M + (firstRows T * M)ᵀ).toEuclideanLin s =
    (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 + (Mᵀ * (precondCols Rinv U)ᵀ).toEuclideanLin r₀

theorem isFlexibleProjectedSol_def [DecidableEq m] {k : ℕ} [NeZero k] (r₀ : EuclideanSpace ℝ m)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    IsFlexibleProjectedSol r₀ Rinv U M T s ↔
      (firstRows T * M + (firstRows T * M)ᵀ).toEuclideanLin s =
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 +
          (Mᵀ * (precondCols Rinv U)ᵀ).toEuclideanLin r₀ := by rfl

end ProjectionsAndSystems

end Papers.arxiv_2510_18865
