module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02303.FlexibleKrylov
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Unified Projected Flexible Krylov Problem and Outer Iteration Frameworks

Formalization under standard Lean axioms of Section 2.3 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`):
1. The unified projected flexible Krylov variational functional `projectedFKSObj`, stacked
   least-squares matrix `projectedFKSMatrix`, canonical minimum-norm solution `projectedFKSCoeff`,
   global optimality `isLeast_projectedFKSObj`, and uniqueness criterion
   `existsUnique_isLeast_projectedFKSObj`.
2. Exact Euclidean residual factorization $\|A(x_0 + Z_k y) - b\|_2^2 = \|T_k y - \beta e_0\|_2^2$
   for both `Matrix.IsFlexibleArnoldi` and `IsPartialFlexibleGolubKahan` / `IsFlexibleGolubKahan`.
3. Sub-classification 1 (FGMRES / FLSQR, $\lambda = 0$): coincidence with `Matrix.fgmresCoeff` and
   `Matrix.fgmresUpdate`, and residual optimality.
4. Sub-classification 2 (H-FGMRES / H-FLSQR, $P = I_k$): coincidence with
   `Matrix.tikhonovObjective` and `Matrix.tikhonovMatrix`.
5. Sub-classification 3 (IRW-FGMRES / IRW-FLSQR, $P = W_k L Z_k$ vs. economic thin QR
   $W_k L Z_k = Q_k R_k$ via `Matrix.exists_thin_qr_factorization`): identical objective values,
   joint-kernel criterion `ker_inf_eq_bot_of_factorization`, and unique global minimizer existence.
6. Outer iteration states and transitions (`FAOuterState`, `faOuterInit`, `faOuterStep`,
   `FGKOuterState`, `fgkOuterInit`, `fgkOuterStep`) preserving `Matrix.IsFlexibleArnoldi` and
   `IsPartialFlexibleGolubKahan` across inner/outer steps.

## Main declarations

- `Papers.«arxiv-2502.02303».projectedFKSObj`, `Papers.«arxiv-2502.02303».projectedFKSMatrix`,
  `Papers.«arxiv-2502.02303».projectedFKSCoeff`, `Papers.«arxiv-2502.02303».projectedFKSIterate`,
  `Papers.«arxiv-2502.02303».isLeast_projectedFKSObj`,
  `Papers.«arxiv-2502.02303».existsUnique_isLeast_projectedFKSObj`.
- `Papers.«arxiv-2502.02303».projectedFKSCoeff_zero_lam`,
  `Papers.«arxiv-2502.02303».projectedFKSIterate_zero_lam_eq_fgmresUpdate`,
  `Papers.«arxiv-2502.02303».projectedFKSCoeff_one_eq_tikhonovMatrix`,
  `Papers.«arxiv-2502.02303».projectedFKSObj_thin_qr_eq`,
  `Papers.«arxiv-2502.02303».exists_thin_qr_projectedFKSObj_eq`,
  `Papers.«arxiv-2502.02303».existsUnique_isLeast_projectedFKSObj_irw`.
- `Papers.«arxiv-2502.02303».FAOuterState`, `Papers.«arxiv-2502.02303».faOuterInit`,
  `Papers.«arxiv-2502.02303».faOuterStep`,
  `Papers.«arxiv-2502.02303».faOuterStep_isFlexibleArnoldi`,
  `Papers.«arxiv-2502.02303».FGKOuterState`, `Papers.«arxiv-2502.02303».fgkOuterInit`,
  `Papers.«arxiv-2502.02303».fgkOuterStep`,
  `Papers.«arxiv-2502.02303».fgkOuterStep_isPartialFlexibleGolubKahan`.

## Source correspondence

- `main_final.tex`, Section `\label{Sec:Flexible}`
  (Section 2.3): eqs. `\label{projected_general_FKS}`–`\label{projected_IRW_FKS}`, Algorithms 3–4.

## Formalization notes

None.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

/-! ### 1. Unified projected flexible Krylov problem and sub-classifications -/

section ProjectedFKS
variable {m n p s : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype s]

omit [Fintype m] [Fintype n] [Fintype s] in
/-- The unified projected flexible Krylov objective functional:
$\|T_k y - \beta e_0\|_2^2 + \lambda \|P y\|_2^2$ for $T_k \in \mathbb{R}^{(k + 1) \times k}$,
$P \in \mathbb{R}^{p \times k}$, and $\lambda, \beta \in \mathbb{R}$. -/
noncomputable def projectedFKSObj {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖T.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 + lam * ‖P.toEuclideanLin y‖ ^ 2

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Definitional expansion of `projectedFKSObj`. -/
theorem projectedFKSObj_def {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta P lam y =
      ‖T.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 +
        lam * ‖P.toEuclideanLin y‖ ^ 2 := by rfl

omit [Fintype m] [Fintype n] [Fintype s] in
@[simp, grind =] theorem projectedFKSObj_zero_lam {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) (P : Matrix p (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta P 0 y =
      ‖T.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 := by
  simp [projectedFKSObj]

omit [Fintype m] [Fintype n] [Fintype s] in
@[simp, grind =] theorem projectedFKSObj_zero_reg {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta (0 : Matrix p (Fin k) ℝ) lam y =
      ‖T.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 := by
  simp [projectedFKSObj]

omit [Fintype m] [Fintype n] [Fintype s] in
@[simp, grind =] theorem projectedFKSObj_at_zero {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) (P : Matrix p (Fin k) ℝ) (lam : ℝ) :
    projectedFKSObj T beta P lam 0 = beta ^ 2 := by
  simp [projectedFKSObj, norm_smul]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- Stacked normal-equation system matrix
$\begin{bmatrix} T_k \\ \sqrt{\lambda} P \end{bmatrix}$ associated with `projectedFKSObj`. -/
noncomputable def projectedFKSMatrix {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) : Matrix (Fin (k + 1) ⊕ p) (Fin k) ℝ :=
  Matrix.fromRows T (Real.sqrt lam • P)

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- Definitional expansion of `projectedFKSMatrix`. -/
theorem projectedFKSMatrix_def {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) :
    projectedFKSMatrix T P lam = Matrix.fromRows T (Real.sqrt lam • P) := by rfl

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- Right-hand side $\begin{bmatrix} \beta e_0 \\ 0 \end{bmatrix}$ for the stacked projected
least-squares formulation of `projectedFKSObj`. -/
noncomputable def projectedFKSRhs {k : ℕ} (beta : ℝ) : EuclideanSpace ℝ (Fin (k + 1) ⊕ p) :=
  WithLp.toLp 2 (Sum.elim (fun i : Fin (k + 1) ↦ (beta • EuclideanSpace.single 0 1).ofLp i)
    (fun _ : p ↦ 0))

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Exact Euclidean identity equating `projectedFKSObj` (for $\lambda \ge 0$) with the squared
least-squares residual of the stacked matrix `projectedFKSMatrix`. -/
theorem projectedFKSObj_eq_norm_fromRows_sq {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) (P : Matrix p (Fin k) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta P lam y =
      ‖(projectedFKSMatrix T P lam).toEuclideanLin y - projectedFKSRhs beta‖ ^ 2 := by
  classical
  let lhs := (projectedFKSMatrix T P lam).toEuclideanLin y - projectedFKSRhs beta
  have hsq : ‖lhs‖ ^ 2 =
      (∑ i : Fin (k + 1), ‖(T.toEuclideanLin y - beta • EuclideanSpace.single 0 1).ofLp i‖ ^ 2) +
        ∑ j : p, ‖(Real.sqrt lam • P.toEuclideanLin y).ofLp j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp [lhs, projectedFKSMatrix, projectedFKSRhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    · simp only [lhs, projectedFKSMatrix, projectedFKSRhs, PiLp.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Sum.elim_inr, sub_zero,
        Matrix.fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
        Real.norm_eq_abs, sq_abs]
      congr 1
      have hmul : ∑ i : Fin k, Real.sqrt lam * P j i * y.ofLp i =
          Real.sqrt lam * ∑ i : Fin k, P j i * y.ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      exact hmul
  rw [hsq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg lam), mul_pow, Real.sq_sqrt hlam, projectedFKSObj_def]

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Canonical minimum-norm coefficient vector minimizing `projectedFKSObj T beta P lam`:
`WithLp.toLp 2 ((projectedFKSMatrix T P lam).pinv *ᵥ (projectedFKSRhs beta).ofLp)`. -/
noncomputable def projectedFKSCoeff {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (beta : ℝ) (P : Matrix p (Fin k) ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((projectedFKSMatrix T P lam).pinv *ᵥ (projectedFKSRhs beta).ofLp)

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Definitional expansion of `projectedFKSCoeff`. -/
theorem projectedFKSCoeff_def {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (beta : ℝ) (P : Matrix p (Fin k) ℝ) (lam : ℝ) :
    projectedFKSCoeff T beta P lam =
      WithLp.toLp 2 ((projectedFKSMatrix T P lam).pinv *ᵥ (projectedFKSRhs beta).ofLp) := by rfl

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Canonical projected flexible Krylov iterate $x_k = x_0 + Z_k y_k$. -/
noncomputable def projectedFKSIterate {k : ℕ} (x₀ : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) : EuclideanSpace ℝ n :=
  x₀ + Z.toEuclideanLin (projectedFKSCoeff T beta P lam)

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Definitional expansion of `projectedFKSIterate`. -/
theorem projectedFKSIterate_def {k : ℕ} (x₀ : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin k) ℝ) (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ)
    (P : Matrix p (Fin k) ℝ) (lam : ℝ) :
    projectedFKSIterate x₀ Z T beta P lam =
      x₀ + Z.toEuclideanLin (projectedFKSCoeff T beta P lam) := by rfl

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Global optimality of `projectedFKSCoeff` for `0 ≤ lam`. -/
theorem isLeast_projectedFKSObj {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (beta : ℝ) (P : Matrix p (Fin k) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLeast (Set.range (projectedFKSObj T beta P lam))
      (projectedFKSObj T beta P lam (projectedFKSCoeff T beta P lam)) := by
  classical
  refine ⟨⟨projectedFKSCoeff T beta P lam, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [projectedFKSObj_eq_norm_fromRows_sq T beta P hlam,
    projectedFKSObj_eq_norm_fromRows_sq T beta P hlam, projectedFKSCoeff_def]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact Matrix.isLeastSquaresSol_pinv (projectedFKSMatrix T P lam) (projectedFKSRhs beta) y

omit [Fintype m] [Fintype n] [Fintype s] in
/-- Normal-equations identity for the Gram matrix `Tᵀ * T + lam • Pᵀ * P` of `projectedFKSObj`. -/
theorem gram_projectedFKSMatrix_eq {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (P : Matrix p (Fin k) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (projectedFKSMatrix T P lam)ᵀ * projectedFKSMatrix T P lam = Tᵀ * T + lam • (Pᵀ * P) := by
  ext i j
  simp only [projectedFKSMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc (Real.sqrt lam * P s i) * (Real.sqrt lam * P s j)
      = (Real.sqrt lam ^ 2) * (P s i * P s j) := by ring
    _ = lam * (P s i * P s j) := by rw [Real.sq_sqrt hlam]

omit [Fintype m] [Fintype n] [Fintype s] in
/-- **Uniqueness criterion for `projectedFKSObj`**: when $0 \le \lambda$ and
$\ker(T) \sqcap \ker(\sqrt{\lambda} P) = \bot$, `projectedFKSObj T beta P lam` admits a unique
global minimizer, which coincides with `projectedFKSCoeff T beta P lam`. -/
theorem existsUnique_isLeast_projectedFKSObj {k : ℕ}
    {T : Matrix (Fin (k + 1)) (Fin k) ℝ} (beta : ℝ) {P : Matrix p (Fin k) ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hker : LinearMap.ker T.toEuclideanLin ⊓
      LinearMap.ker (Real.sqrt lam • P).toEuclideanLin = ⊥) :
    ∃! y_star : EuclideanSpace ℝ (Fin k),
      IsLeast (Set.range (projectedFKSObj T beta P lam)) (projectedFKSObj T beta P lam y_star) := by
  classical
  have hinj : Function.Injective (projectedFKSMatrix T P lam).mulVec := by
    intro y₁ y₂ hy
    have hlin : (projectedFKSMatrix T P lam).toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext idx
      have hsub := congr_fun hy idx
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply, Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    have hT0 : T.toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      simpa [projectedFKSMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct] using congr_fun (congr_arg WithLp.ofLp hlin) (Sum.inl i)
    have hP0 : (Real.sqrt lam • P).toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext j
      have hj := congr_fun (congr_arg WithLp.ofLp hlin) (Sum.inr j)
      simpa only [projectedFKSMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] using hj
    have hmem : WithLp.toLp 2 (y₁ - y₂) ∈
        LinearMap.ker T.toEuclideanLin ⊓ LinearMap.ker (Real.sqrt lam • P).toEuclideanLin :=
      ⟨hT0, hP0⟩
    rw [hker, Submodule.mem_bot] at hmem
    ext r
    have hr := congr_fun (congr_arg WithLp.ofLp hmem) r
    simpa [sub_eq_zero] using hr
  refine ⟨projectedFKSCoeff T beta P lam, isLeast_projectedFKSObj T beta P hlam, fun y hy ↦ ?_⟩
  have hle1 : ‖(projectedFKSMatrix T P lam).toEuclideanLin y - projectedFKSRhs beta‖ ≤
      ‖(projectedFKSMatrix T P lam).toEuclideanLin (projectedFKSCoeff T beta P lam) -
        projectedFKSRhs beta‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← projectedFKSObj_eq_norm_fromRows_sq T beta P hlam,
      ← projectedFKSObj_eq_norm_fromRows_sq T beta P hlam]
    exact hy.2 ⟨projectedFKSCoeff T beta P lam, rfl⟩
  have hls : (projectedFKSMatrix T P lam).IsLeastSquaresSol (projectedFKSRhs beta) y := by
    intro z
    rw [projectedFKSCoeff_def] at hle1
    exact hle1.trans
      (Matrix.isLeastSquaresSol_pinv (projectedFKSMatrix T P lam) (projectedFKSRhs beta) z)
  have heq_img : (projectedFKSMatrix T P lam).toEuclideanLin y =
      (projectedFKSMatrix T P lam).toEuclideanLin (projectedFKSCoeff T beta P lam) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls, projectedFKSCoeff_def]
    exact (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_pinv (projectedFKSMatrix T P lam) (projectedFKSRhs beta))).symm
  apply WithLp.ofLp_injective 2
  exact hinj (congr_arg WithLp.ofLp heq_img)

omit [Fintype n] [Fintype p] [Fintype s] in
/-- **Exact Euclidean residual factorization for `Matrix.IsFlexibleArnoldi`**:
when $r_0 = b - A x_0 = \beta v_1$, $\|A(x_0 + Z_k y) - b\|_2^2 = \|H_{k + 1} y - \beta e_0\|_2^2$
for all $y \in \mathbb{R}^k$. -/
theorem isFlexibleArnoldi_norm_residual_sq_eq [DecidableEq m] {A : Matrix m m ℝ} {k : ℕ}
    {Z : Matrix m (Fin k) ℝ} {V : Matrix m (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hFA : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace ℝ m} {beta : ℝ}
    (hres₀ : b - A.toEuclideanLin x₀ = beta • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b‖ ^ 2 =
      ‖H.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 := by
  have hres := hFA.norm_linearResidual_eq hres₀ y
  rw [Matrix.linearResidual_def, norm_sub_rev] at hres
  rw [hres, norm_sub_rev]

omit [Fintype n] [Fintype p] [Fintype s] in
/-- Specialization of the Flexible Arnoldi residual factorization to $x_0 = 0$ and
$\beta = \|b\|_2$. -/
theorem isFlexibleArnoldi_norm_residual_sq_eq_zero [DecidableEq m] {A : Matrix m m ℝ} {k : ℕ}
    {Z : Matrix m (Fin k) ℝ} {V : Matrix m (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hFA : A.IsFlexibleArnoldi Z V H)
    {b : EuclideanSpace ℝ m}
    (hb : b = ‖b‖ • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (Z.toEuclideanLin y) - b‖ ^ 2 =
      ‖H.toEuclideanLin y - ‖b‖ • EuclideanSpace.single 0 1‖ ^ 2 := by
  have hres₀ : b - A.toEuclideanLin 0 = ‖b‖ • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simpa [map_zero, sub_zero] using hb
  simpa [zero_add] using isFlexibleArnoldi_norm_residual_sq_eq hFA hres₀ y

omit [Fintype p] [Fintype s] in
/-- **Exact Euclidean residual factorization for `IsPartialFlexibleGolubKahan`**:
when $r_0 = b - A x_0 = \beta u_1$, $\|A(x_0 + Z_k y) - b\|_2^2 = \|M_{k + 1} y - \beta e_0\|_2^2$
for all $y \in \mathbb{R}^k$. -/
theorem IsPartialFlexibleGolubKahan.norm_residual_sq_eq [DecidableEq n] {A : Matrix m n ℝ}
    {k : ℕ} {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hFGK : IsPartialFlexibleGolubKahan A Z U M V S)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {beta : ℝ}
    (hres₀ : b - A.toEuclideanLin x₀ = beta • U.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b‖ ^ 2 =
      ‖M.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 := by
  classical
  have hlin : A.toEuclideanLin (Z.toEuclideanLin y) = U.toEuclideanLin (M.toEuclideanLin y) := by
    have hcomp : (A * Z).toEuclideanLin y = (U * M).toEuclideanLin y := by
      rw [hFGK.2.2.2.2.1]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  have hvec : A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b =
      U.toEuclideanLin (M.toEuclideanLin y - beta • EuclideanSpace.single 0 1) := by
    rw [map_add, hlin, map_sub, map_smul, ← hres₀]
    abel
  rw [hvec, hFGK.1.norm_toEuclideanLin]

omit [Fintype p] [Fintype s] in
/-- **Exact Euclidean residual factorization for full `IsFlexibleGolubKahan`**:
$\|A(x_0 + Z_k y) - b\|_2^2 = \|M_{k + 1} y - \beta e_0\|_2^2$. -/
theorem IsFlexibleGolubKahan.norm_residual_sq_eq [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hFGK : IsFlexibleGolubKahan A Z U M V S)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {beta : ℝ}
    (hres₀ : b - A.toEuclideanLin x₀ = beta • U.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b‖ ^ 2 =
      ‖M.toEuclideanLin y - beta • EuclideanSpace.single 0 1‖ ^ 2 :=
  hFGK.isPartialFlexibleGolubKahan.norm_residual_sq_eq hres₀ y

omit [Fintype p] [Fintype s] in
/-- Specialization of the Flexible Golub–Kahan residual factorization to $x_0 = 0$ and
$\beta = \|b\|_2$. -/
theorem IsFlexibleGolubKahan.norm_residual_sq_eq_zero [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hFGK : IsFlexibleGolubKahan A Z U M V S)
    {b : EuclideanSpace ℝ m}
    (hb : b = ‖b‖ • U.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (Z.toEuclideanLin y) - b‖ ^ 2 =
      ‖M.toEuclideanLin y - ‖b‖ • EuclideanSpace.single 0 1‖ ^ 2 := by
  have hres₀ : b - A.toEuclideanLin (0 : EuclideanSpace ℝ n) =
      ‖b‖ • U.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simpa [map_zero, sub_zero] using hb
  have hsq := hFGK.norm_residual_sq_eq hres₀ y
  simpa only [zero_add] using hsq

/-! #### 1a. Sub-classification 1: Standard Flexible Krylov (FGMRES / FLSQR) -/

omit [Fintype m] [Fintype n] [Fintype s] in
/-- When $\lambda = 0$, the stacked matrix `(projectedFKSMatrix T P 0).pinv` projects out the zero
bottom block, so `projectedFKSCoeff T beta P 0` coincides identically with `Matrix.fgmresCoeff
T beta`. -/
theorem projectedFKSCoeff_zero_lam {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (beta : ℝ) (P : Matrix p (Fin k) ℝ) :
    projectedFKSCoeff T beta P 0 = Matrix.fgmresCoeff T beta := by
  classical
  let A_stack : Matrix (Fin (k + 1) ⊕ p) (Fin k) ℝ := Matrix.fromRows T 0
  have hstack : projectedFKSMatrix T P 0 = A_stack := by
    ext i j
    cases i <;> simp [projectedFKSMatrix_def, A_stack]
  let G : Matrix (Fin k) (Fin (k + 1) ⊕ p) ℝ := Matrix.fromCols T.pinv 0
  have hGA : G * A_stack = T.pinv * T := by
    ext i j
    simp [A_stack, G, Matrix.mul_apply, Fintype.sum_sum_type]
  have hMP : A_stack.IsMoorePenroseInverse G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hGA]
      ext r c
      cases r with
      | inl r1 =>
        have h1 : (A_stack * (T.pinv * T)) (Sum.inl r1) c = (T * (T.pinv * T)) r1 c := by
          simp [A_stack, Matrix.mul_apply]
        rw [h1, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
        rfl
      | inr r2 =>
        simp [A_stack, Matrix.mul_apply]
    · rw [hGA]
      ext r c
      cases c with
      | inl c1 =>
        have h1 : ((T.pinv * T) * G) r (Sum.inl c1) = ((T.pinv * T) * T.pinv) r c1 := by
          simp [G, Matrix.mul_apply]
        rw [h1, Matrix.pinv_mul_self_mul_pinv]
        rfl
      | inr c2 =>
        simp [G, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]
      ext r s
      cases r with
      | inl r1 =>
        cases s with
        | inl s1 =>
          simp only [A_stack, G, Matrix.conjTranspose_apply, Matrix.mul_apply,
            Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl, star_trivial]
          have heq := congr_fun (congr_fun (Matrix.isHermitian_mul_pinv T).eq s1) r1
          simpa [Matrix.conjTranspose_apply, Matrix.mul_apply, star_trivial] using heq.symm
        | inr s2 =>
          simp [A_stack, G, Matrix.mul_apply]
      | inr r2 =>
        cases s with
        | inl s1 =>
          simp [A_stack, G, Matrix.mul_apply]
        | inr s2 =>
          simp [A_stack, G, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]
      ext r s
      have heq := congr_fun (congr_fun (Matrix.isHermitian_pinv_mul T).eq s) r
      simpa only [Matrix.conjTranspose_apply, hGA, star_trivial] using heq.symm
  have hpinv : (projectedFKSMatrix T P 0).pinv = G := by
    rw [hstack]
    exact hMP.eq_pinv.symm
  rw [projectedFKSCoeff_def, Matrix.fgmresCoeff_def, hpinv]
  apply WithLp.ofLp_injective 2
  ext i
  simp only [G, projectedFKSRhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]

omit [Fintype m] [Fintype n] [Fintype s] in
/-- For $\lambda = 0$, the canonical iterate `projectedFKSIterate x₀ Z T beta P 0` coincides
identically with `Matrix.fgmresUpdate x₀ Z T beta`. -/
theorem projectedFKSIterate_zero_lam_eq_fgmresUpdate {k : ℕ}
    (x₀ : EuclideanSpace ℝ n) (Z : Matrix n (Fin k) ℝ)
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) (P : Matrix p (Fin k) ℝ) :
    projectedFKSIterate x₀ Z T beta P 0 = Matrix.fgmresUpdate x₀ Z T beta := by
  rw [projectedFKSIterate_def, Matrix.fgmresUpdate_def, projectedFKSCoeff_zero_lam]

omit [Fintype s] in
/-- **Sub-classification 1 (Standard Flexible Krylov optimality)**: when $\lambda = 0$,
`projectedFKSIterate x₀ Z T beta P 0` minimizes $\|A(x_0 + Z y) - b\|_2$ over all
$y \in \mathbb{R}^k$ for `IsPartialFlexibleGolubKahan`. -/
theorem isLeast_residual_projectedFKSIterate_zero_lam_of_partialFGK [DecidableEq n]
    {A : Matrix m n ℝ} {k : ℕ} {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hFGK : IsPartialFlexibleGolubKahan A Z U M V S)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {beta : ℝ}
    (hres₀ : b - A.toEuclideanLin x₀ = beta • U.toEuclideanLin (EuclideanSpace.single 0 1))
    (P : Matrix p (Fin k) ℝ) :
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin k) ↦
        ‖A.toEuclideanLin (x₀ + Z.toEuclideanLin y) - b‖)
      ‖A.toEuclideanLin (projectedFKSIterate x₀ Z M beta P 0) - b‖ := by
  refine ⟨⟨projectedFKSCoeff M beta P 0, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [projectedFKSIterate_def, hFGK.norm_residual_sq_eq hres₀, hFGK.norm_residual_sq_eq hres₀,
    ← projectedFKSObj_zero_lam M beta P, ← projectedFKSObj_zero_lam M beta P]
  exact (isLeast_projectedFKSObj M beta P le_rfl).2 ⟨y, rfl⟩

/-! #### 1b. Sub-classification 2: Hybrid Flexible Krylov (H-FGMRES / H-FLSQR) -/

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- When $P = I_k$, `projectedFKSObj T beta 1 lam` coincides identically with
`T.tikhonovObjective (beta • e₀) lam`. -/
theorem projectedFKSObj_one_eq_tikhonovObjective {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta (1 : Matrix (Fin k) (Fin k) ℝ) lam y =
      T.tikhonovObjective (beta • EuclideanSpace.single 0 1) lam y := by
  rw [projectedFKSObj_def, Matrix.tikhonovObjective_def]
  simp [Matrix.toEuclideanLin]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- **Sub-classification 2 (Hybrid Flexible Krylov unique solution)**: for $P = I_k$ and
$0 < \lambda$, `T.tikhonovMatrix lam` applied to $\beta e_0$ is the unique global minimizer of
`projectedFKSObj T beta 1 lam`, and therefore equals `projectedFKSCoeff T beta 1 lam`. -/
theorem projectedFKSCoeff_one_eq_tikhonovMatrix {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    projectedFKSCoeff T beta (1 : Matrix (Fin k) (Fin k) ℝ) lam =
      (T.tikhonovMatrix lam).toEuclideanLin (beta • EuclideanSpace.single 0 1) := by
  have hker : LinearMap.ker T.toEuclideanLin ⊓
      LinearMap.ker (Real.sqrt lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hy1 : (Real.sqrt lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin y = 0 := hy.2
    have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hy2 : Real.sqrt lam • y = 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using hy1
    exact (smul_eq_zero.mp hy2).resolve_left hsq
  obtain ⟨y_star, -, hy_uniq⟩ :=
    existsUnique_isLeast_projectedFKSObj beta hlam.le hker (T := T)
  have hmin_tik : IsLeast (Set.range (projectedFKSObj T beta (1 : Matrix (Fin k) (Fin k) ℝ) lam))
      (projectedFKSObj T beta (1 : Matrix (Fin k) (Fin k) ℝ) lam
        ((T.tikhonovMatrix lam).toEuclideanLin (beta • EuclideanSpace.single 0 1))) := by
    have hfun : projectedFKSObj T beta (1 : Matrix (Fin k) (Fin k) ℝ) lam =
        T.tikhonovObjective (beta • EuclideanSpace.single 0 1) lam := by
      funext y
      exact projectedFKSObj_one_eq_tikhonovObjective T beta lam y
    rw [hfun]
    exact Matrix.isLeast_tikhonovObjective T (beta • EuclideanSpace.single 0 1) hlam
  have h1 := hy_uniq (projectedFKSCoeff T beta 1 lam)
    (isLeast_projectedFKSObj T beta 1 hlam.le)
  have h2 := hy_uniq ((T.tikhonovMatrix lam).toEuclideanLin (beta • EuclideanSpace.single 0 1))
    hmin_tik
  exact h1.trans h2.symm

/-! #### 1c. Sub-classification 3: Iteratively Reweighted Flexible Krylov (IRW-FGMRES / IRW-FLSQR)
-/

omit [Fintype m] [Fintype n] [Fintype p] in
/-- **Thin-QR invariance for IRW-FKS**: if $W_k L Z_k = Q_k R_k$ is an economic QR factorization
with orthonormal columns (`Q_k.IsUnitaryCols`), then $\|R_k y\|_2 = \|(W_k L Z_k) y\|_2$ for
every $y \in \mathbb{R}^k$, so replacing $P = W_k L Z_k$ by $P = R_k$ leaves `projectedFKSObj`
**identically equal** for every $y$. -/
theorem projectedFKSObj_thin_qr_eq {k : ℕ}
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta lam : ℝ)
    {WLZ : Matrix s (Fin k) ℝ} {Q : Matrix s (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsUnitaryCols) (hQR : WLZ = Q * R) (y : EuclideanSpace ℝ (Fin k)) :
    projectedFKSObj T beta WLZ lam y = projectedFKSObj T beta R lam y := by
  classical
  have hnorm : ‖WLZ.toEuclideanLin y‖ = ‖R.toEuclideanLin y‖ := by
    have hcomp : WLZ.toEuclideanLin y = Q.toEuclideanLin (R.toEuclideanLin y) := by
      rw [hQR]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hQ.norm_toEuclideanLin]
  rw [projectedFKSObj_def, projectedFKSObj_def, hnorm]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype s] in
/-- Existence of a tall-and-skinny economic QR factorization $W_k L Z_k = Q_k R_k$ (when
$k \le s$) preserving `projectedFKSObj` identically, using `Matrix.exists_thin_qr_factorization`. -/
theorem exists_thin_qr_projectedFKSObj_eq {sVal k : ℕ} (hks : k ≤ sVal)
    (T : Matrix (Fin (k + 1)) (Fin k) ℝ) (beta lam : ℝ) (WLZ : Matrix (Fin sVal) (Fin k) ℝ) :
    ∃ (Q : Matrix (Fin sVal) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin k, 0 ≤ R j j) ∧
        WLZ = Q * R ∧
        (∀ y : EuclideanSpace ℝ (Fin k),
          projectedFKSObj T beta WLZ lam y = projectedFKSObj T beta R lam y) := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hQR, -⟩ := Matrix.exists_thin_qr_factorization hks WLZ
  exact ⟨Q, R, hQ, hR_tri, hR_nn, hQR,
    fun y ↦ projectedFKSObj_thin_qr_eq T beta lam hQ hQR y⟩

omit [Fintype m] [Fintype p] [Fintype s] in
/-- Joint-kernel criterion under a Flexible Arnoldi / Flexible Golub–Kahan factorization
$A Z_k = X_{k + 1} T_k$: if $\ker(A) \sqcap \ker(W_k L) = \bot$ and $Z_k$ has injective action,
then $\ker(T_k) \sqcap \ker(\sqrt{\lambda} (W_k L Z_k)) = \bot$ for $0 < \lambda$. -/
theorem ker_inf_eq_bot_of_factorization [DecidableEq n] {k : ℕ}
    {A : Matrix m n ℝ} {Z : Matrix n (Fin k) ℝ} {X : Matrix m (Fin (k + 1)) ℝ}
    {T : Matrix (Fin (k + 1)) (Fin k) ℝ} (hAZ : A * Z = X * T)
    (WL : Matrix s n ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hZinj : LinearMap.ker Z.toEuclideanLin = ⊥)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker WL.toEuclideanLin = ⊥) :
    LinearMap.ker T.toEuclideanLin ⊓
      LinearMap.ker (Real.sqrt lam • (WL * Z)).toEuclideanLin = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro y hy
  have hTy : T.toEuclideanLin y = 0 := hy.1
  have hWZy : (Real.sqrt lam • (WL * Z)).toEuclideanLin y = 0 := hy.2
  have hAZy : A.toEuclideanLin (Z.toEuclideanLin y) = 0 := by
    have hcomp : (A * Z).toEuclideanLin y = X.toEuclideanLin (T.toEuclideanLin y) := by
      rw [hAZ]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have h1 : A.toEuclideanLin (Z.toEuclideanLin y) = (A * Z).toEuclideanLin y := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, hcomp, hTy, map_zero]
  have hWZy' : WL.toEuclideanLin (Z.toEuclideanLin y) = 0 := by
    have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have h2 : Real.sqrt lam • (WL * Z).toEuclideanLin y = 0 := by
      have h0 : (Real.sqrt lam • (WL * Z)).toEuclideanLin =
          Real.sqrt lam • (WL * Z).toEuclideanLin := by
        ext v i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
      rwa [h0] at hWZy
    have h3 : (WL * Z).toEuclideanLin y = 0 := (smul_eq_zero.mp h2).resolve_left hsq
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h3
  have hZy : Z.toEuclideanLin y = 0 := by
    have hmem : Z.toEuclideanLin y ∈
        LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker WL.toEuclideanLin := ⟨hAZy, hWZy'⟩
    rwa [hker, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp (hker_mem hZinj hZy)
where
  hker_mem {f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ n}
      (hf : LinearMap.ker f = ⊥) {y : EuclideanSpace ℝ (Fin k)} (hy : f y = 0) :
      y ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
    rwa [← hf]

omit [Fintype m] [Fintype p] in
/-- **Sub-classification 3 (IRW-FKS existence & uniqueness)**: for $0 < \lambda$ and
$\ker(A Z_k) \sqcap \ker(W_k L Z_k) = \bot$ (with $A Z_k = X_{k + 1} T_k$), the IRW projected
objective `projectedFKSObj T beta (WL * Z) lam` admits a unique global minimizer. -/
theorem existsUnique_isLeast_projectedFKSObj_irw {k : ℕ}
    {A : Matrix m n ℝ} {Z : Matrix n (Fin k) ℝ} {X : Matrix m (Fin (k + 1)) ℝ}
    {T : Matrix (Fin (k + 1)) (Fin k) ℝ} (hAZ : A * Z = X * T)
    (beta : ℝ) (WL : Matrix s n ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker (A * Z).toEuclideanLin ⊓
      LinearMap.ker (WL * Z).toEuclideanLin = ⊥) :
    ∃! y_star : EuclideanSpace ℝ (Fin k),
      IsLeast (Set.range (projectedFKSObj T beta (WL * Z) lam))
        (projectedFKSObj T beta (WL * Z) lam y_star) := by
  classical
  refine existsUnique_isLeast_projectedFKSObj beta hlam.le ?_
  rw [eq_bot_iff]
  intro y hy
  have hTy : T.toEuclideanLin y = 0 := hy.1
  have hAZy : (A * Z).toEuclideanLin y = 0 := by
    have hcomp : (A * Z).toEuclideanLin y = X.toEuclideanLin (T.toEuclideanLin y) := by
      rw [hAZ]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hTy, map_zero]
  have hWZy : (WL * Z).toEuclideanLin y = 0 := by
    have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have h2 : Real.sqrt lam • (WL * Z).toEuclideanLin y = 0 := by
      have h0 : (Real.sqrt lam • (WL * Z)).toEuclideanLin =
          Real.sqrt lam • (WL * Z).toEuclideanLin := by
        ext v i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
      have hy2 : (Real.sqrt lam • (WL * Z)).toEuclideanLin y = 0 := hy.2
      rwa [h0] at hy2
    exact (smul_eq_zero.mp h2).resolve_left hsq
  have hmem : y ∈ LinearMap.ker (A * Z).toEuclideanLin ⊓
      LinearMap.ker (WL * Z).toEuclideanLin := ⟨hAZy, hWZy⟩
  rwa [hker, Submodule.mem_bot] at hmem

omit [Fintype m] [Fintype p] in
/-- **Sub-classification 3 (full-space kernel + injective $Z_k$ version)**: if
$\ker(A) \sqcap \ker(W_k L) = \bot$ and $Z_k$ is injective, then for $0 < \lambda$ the IRW
projected problem admits a unique global minimizer. -/
theorem existsUnique_isLeast_projectedFKSObj_irw_of_ker_inf [DecidableEq n] {k : ℕ}
    {A : Matrix m n ℝ} {Z : Matrix n (Fin k) ℝ} {X : Matrix m (Fin (k + 1)) ℝ}
    {T : Matrix (Fin (k + 1)) (Fin k) ℝ} (hAZ : A * Z = X * T)
    (beta : ℝ) (WL : Matrix s n ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hZinj : LinearMap.ker Z.toEuclideanLin = ⊥)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker WL.toEuclideanLin = ⊥) :
    ∃! y_star : EuclideanSpace ℝ (Fin k),
      IsLeast (Set.range (projectedFKSObj T beta (WL * Z) lam))
        (projectedFKSObj T beta (WL * Z) lam y_star) := by
  refine existsUnique_isLeast_projectedFKSObj beta hlam.le
    (ker_inf_eq_bot_of_factorization hAZ WL hlam hZinj hker)

end ProjectedFKS

/-! ### 2. Outer iteration transitions of Flexible Arnoldi and Flexible Golub–Kahan methods -/

section OuterAlgorithms

/-- State of one outer cycle at inner step `k` of the Flexible Arnoldi Krylov framework. -/
structure FAOuterState (n : Type*) (k : ℕ) where
  /-- Search-direction basis matrix $Z_k \in \mathbb{R}^{n \times k}$. -/
  Z : Matrix n (Fin k) ℝ
  /-- Rectangular upper-Hessenberg matrix $H_k \in \mathbb{R}^{(k + 1) \times k}$. -/
  H : Matrix (Fin (k + 1)) (Fin k) ℝ
  /-- Orthonormal Arnoldi basis matrix $V_{k + 1} \in \mathbb{R}^{n \times (k + 1)}$. -/
  V : Matrix n (Fin (k + 1)) ℝ
  /-- Current diagonal IRN weight matrix $W_{k + 1} \in \mathbb{R}^{n \times n}$. -/
  W : Matrix n n ℝ
  /-- Current approximate solution $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ n

/-- State of one outer cycle at inner step `k` of the Flexible Golub–Kahan Krylov framework. -/
structure FGKOuterState (m n : Type*) (k : ℕ) where
  /-- Search-direction basis matrix $Z_k \in \mathbb{R}^{n \times k}$. -/
  Z : Matrix n (Fin k) ℝ
  /-- Upper-triangular matrix $S_k \in \mathbb{R}^{k \times k}$. -/
  S : Matrix (Fin k) (Fin k) ℝ
  /-- Orthonormal right basis matrix $V_k \in \mathbb{R}^{n \times k}$. -/
  V : Matrix n (Fin k) ℝ
  /-- Orthonormal left basis matrix $U_{k + 1} \in \mathbb{R}^{m \times (k + 1)}$. -/
  U : Matrix m (Fin (k + 1)) ℝ
  /-- Rectangular upper-Hessenberg matrix $M_k \in \mathbb{R}^{(k + 1) \times k}$. -/
  M : Matrix (Fin (k + 1)) (Fin k) ℝ
  /-- Current diagonal IRN weight matrix $W_{k + 1} \in \mathbb{R}^{n \times n}$. -/
  W : Matrix n n ℝ
  /-- Current approximate solution $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ n

/-- Initial state of the Flexible Arnoldi outer loop: `W₁ = 1`, `Z₀ = []`, `H₀ = []`, and
`V₁ = [r₀ / ‖r₀‖₂]` where `r₀ = b - A x₀`. -/
noncomputable def faOuterInit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n) : FAOuterState n 0 :=
  { Z := 0
    H := 0
    V := initUnitCol (b - A.toEuclideanLin x₀)
    W := 1
    x := x₀ }

/-- When `b - A x₀ ≠ 0`, `faOuterInit A b x₀` satisfies `Matrix.IsFlexibleArnoldi` at `k = 0`. -/
theorem faOuterInit_isFlexibleArnoldi {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {b x₀ : EuclideanSpace ℝ n} (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) :
    A.IsFlexibleArnoldi (faOuterInit A b x₀).Z (faOuterInit A b x₀).V
      (faOuterInit A b x₀).H := by
  rw [Matrix.isFlexibleArnoldi_iff]
  refine ⟨isUnitaryCols_initUnitCol hr₀, ?_, ?_⟩
  · rw [Matrix.isRectUpperHessenberg_iff]
    intro _ j
    exact Fin.elim0 j
  · ext _ j
    exact Fin.elim0 j

/-- One step of the Flexible Arnoldi outer framework. -/
noncomputable def faOuterStep {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {k : ℕ} (A L : Matrix n n ℝ) (beta : ℝ)
    (P : Matrix n (Fin (k + 1)) ℝ → Matrix n n ℝ → Matrix p (Fin (k + 1)) ℝ)
    (lam : ℝ) (weightUpdate : EuclideanSpace ℝ n → Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (st : FAOuterState n k) : FAOuterState n (k + 1) :=
  let (z_k, h_k, v_next) := stepFA A st.V (st.W * L) (Nat.succ_pos k)
  let Z' := appendCol st.Z z_k
  let H' := extendRectHessenberg st.H h_k
  let V' := appendCol st.V v_next
  let x' := projectedFKSIterate x₀ Z' H' beta (P Z' st.W) lam
  { Z := Z'
    H := H'
    V := V'
    W := weightUpdate (L.toEuclideanLin x')
    x := x' }

/-- **Flexible Arnoldi outer-step invariant preservation**: if the current state satisfies
`Matrix.IsFlexibleArnoldi` and `stepFAH` has nonzero trailing entry, then `faOuterStep`
preserves `Matrix.IsFlexibleArnoldi`. -/
theorem faOuterStep_isFlexibleArnoldi {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {k : ℕ} (A L : Matrix n n ℝ) (beta : ℝ)
    (P : Matrix n (Fin (k + 1)) ℝ → Matrix n n ℝ → Matrix p (Fin (k + 1)) ℝ)
    (lam : ℝ) (weightUpdate : EuclideanSpace ℝ n → Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (st : FAOuterState n k)
    (hFA : A.IsFlexibleArnoldi st.Z st.V st.H)
    (hbreak : stepFAH A st.V (st.W * L) (Nat.succ_pos k) (Fin.last (k + 1)) ≠ 0) :
    A.IsFlexibleArnoldi
      (faOuterStep A L beta P lam weightUpdate x₀ st).Z
      (faOuterStep A L beta P lam weightUpdate x₀ st).V
      (faOuterStep A L beta P lam weightUpdate x₀ st).H :=
  isFlexibleArnoldi_stepFA hFA (st.W * L) hbreak

/-- Initial state of the Flexible Golub–Kahan outer loop: `W₁ = 1`, `Z₀ = []`, `S₀ = []`,
`V₀ = []`, `M₀ = []`, and `U₁ = [r₀ / ‖r₀‖₂]` where `r₀ = b - A x₀`. -/
noncomputable def fgkOuterInit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    FGKOuterState m n 0 :=
  { Z := 0
    S := 0
    V := 0
    U := initUnitCol (b - A.toEuclideanLin x₀)
    M := 0
    W := 1
    x := x₀ }

/-- When `b - A x₀ ≠ 0`, `fgkOuterInit A b x₀` satisfies `IsPartialFlexibleGolubKahan` at `k = 0`.
-/
theorem fgkOuterInit_isPartialFlexibleGolubKahan {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n}
    (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) :
    IsPartialFlexibleGolubKahan A (fgkOuterInit A b x₀).Z (fgkOuterInit A b x₀).U
      (fgkOuterInit A b x₀).M (fgkOuterInit A b x₀).V (fgkOuterInit A b x₀).S :=
  isPartialFlexibleGolubKahan_zero A hr₀

/-- One step of the Flexible Golub–Kahan outer framework. -/
noncomputable def fgkOuterStep {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] {k : ℕ}
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (beta : ℝ)
    (P : Matrix n (Fin (k + 1)) ℝ → Matrix n n ℝ → Matrix p (Fin (k + 1)) ℝ)
    (lam : ℝ) (weightUpdate : EuclideanSpace ℝ n → Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (st : FGKOuterState m n k) : FGKOuterState m n (k + 1) :=
  let (z_k, s_k, v_k, m_k, u_next) := stepFGK A st.U st.V (st.W * L)
  let Z' := appendCol st.Z z_k
  let S' := extendUpperTriangular st.S s_k
  let V' := appendCol st.V v_k
  let U' := appendCol st.U u_next
  let M' := extendRectHessenberg st.M m_k
  let x' := projectedFKSIterate x₀ Z' M' beta (P Z' st.W) lam
  { Z := Z'
    S := S'
    V := V'
    U := U'
    M := M'
    W := weightUpdate (L.toEuclideanLin x')
    x := x' }

/-- **Flexible Golub–Kahan outer-step invariant preservation**: if the current state satisfies
`IsPartialFlexibleGolubKahan` and neither `stepFGK` breakdown occurs, then `fgkOuterStep`
preserves `IsPartialFlexibleGolubKahan`. -/
theorem fgkOuterStep_isPartialFlexibleGolubKahan {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] {k : ℕ}
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (beta : ℝ)
    (P : Matrix n (Fin (k + 1)) ℝ → Matrix n n ℝ → Matrix p (Fin (k + 1)) ℝ)
    (lam : ℝ) (weightUpdate : EuclideanSpace ℝ n → Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (st : FGKOuterState m n k)
    (hP : IsPartialFlexibleGolubKahan A st.Z st.U st.M st.V st.S)
    (hSbreak : stepFGKS A st.U st.V (Fin.last k) ≠ 0)
    (hMbreak : stepFGKM A st.U st.V (st.W * L) (Fin.last (k + 1)) ≠ 0) :
    IsPartialFlexibleGolubKahan A
      (fgkOuterStep A L beta P lam weightUpdate x₀ st).Z
      (fgkOuterStep A L beta P lam weightUpdate x₀ st).U
      (fgkOuterStep A L beta P lam weightUpdate x₀ st).M
      (fgkOuterStep A L beta P lam weightUpdate x₀ st).V
      (fgkOuterStep A L beta P lam weightUpdate x₀ st).S :=
  isPartialFlexibleGolubKahan_stepFGK hP (st.W * L) hSbreak hMbreak

end OuterAlgorithms

end Papers.arxiv_2502_02303
