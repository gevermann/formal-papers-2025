module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun
   Hou, "T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via
   Sampling Kaczmarz-Motzkin Method", arXiv:2512.10461 (v1), https://arxiv.org/abs/2512.10461v1,
   DOI: https://doi.org/10.1609/aaai.v40i17.38459. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2512_10461.SKMProjection
public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# T-SKM-Net Framework, Nullspace Transformation, and Theorem 2 ($L_2$ Projection Approximation)

This module formalizes the T-SKM-Net algorithm pipeline (Section 4.1–4.2, Algorithm 1) and
Theorem 2 (Section 4.3 and Appendix A.1.2) of `arXiv:2512.10461v1`:

1. **Constraint Transformation (`equalityProj`, `projError`, `transformedMatrix`,
   `transformedRhs`, `transformedPolyhedron`)**: decomposes mixed linear constraints
   $A z \le b,\; C z = d$ via the Moore–Penrose pseudoinverse projection
   $z_{\mathrm{proj}} = y_0 - C^\dagger (C y_0 - d)$ and a nullspace basis matrix $N$ of $C$ into
   the pure inequality system $(A N) w \le b - A z_{\mathrm{proj}}$.
2. **SKM Iteration and Solution Recovery (`recoverSolution`, `tskmSubspaceIter`, `tskmIter`)**:
   runs SKM from $w_0 = 0$ in the nullspace coordinates and maps back via
   $z_k = z_{\mathrm{proj}} + N w_k$, satisfying equality constraints $C z_k = d$ by construction
   and preserving orthogonality $e = y_0 - z_{\mathrm{proj}} \perp N w$.
3. **Nullspace Basis Singular Values and Condition Number (`IsNullspaceBasis`,
   `IsOrthonormalNullspaceBasis`, `maxSingularValue`, `minSingularValue`,
   `nullspaceCondNumber`)**: proves the singular-value stretch inequalities
   $\sigma_{\min}(N) \|w\| \le \|N w\| \le \sigma_{\max}(N) \|w\|$ and shows $\kappa(N) = 1$ for
   any SVD orthonormal nullspace basis ($N^\top N = I$).
4. **Theorem 2 (`tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq`,
   `tskm_expected_dist_le_sqrt_five_of_orthonormal`,
   `integral_dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq`,
   `integral_dist_tskmIter_le_sqrt_five_of_orthonormal`)**: proves the T-SKM-Net $L_2$
   projection approximation bound
   $$\mathbb{E}[d(z_k, y_0)] \le \sqrt{1 + 4 \kappa(N)^2} \cdot d(y_0, P(y_0)),$$
   and its SVD specialization $\mathbb{E}[d(z_k, y_0)] \le \sqrt{5} \cdot d(y_0, P(y_0))$.

## Main declarations

- `Papers.arxiv_2512_10461.equalityProj`, `Papers.arxiv_2512_10461.projError`,
  `Papers.arxiv_2512_10461.transformedMatrix`, `Papers.arxiv_2512_10461.transformedRhs`,
  `Papers.arxiv_2512_10461.transformedPolyhedron`: Algorithm 1 constraint transformation steps.
- `Papers.arxiv_2512_10461.recoverSolution`, `Papers.arxiv_2512_10461.tskmSubspaceIter`,
  `Papers.arxiv_2512_10461.tskmIter`: Algorithm 1 SKM subspace iteration and solution recovery.
- `Papers.arxiv_2512_10461.IsNullspaceBasis`,
  `Papers.arxiv_2512_10461.IsOrthonormalNullspaceBasis`: nullspace basis and SVD orthonormal
  nullspace basis predicates.
- `Papers.arxiv_2512_10461.inner_projError_mulVec_eq_zero`,
  `Papers.arxiv_2512_10461.norm_sub_recoverSolution_sq`: orthogonality $e \perp N w$ and
  Pythagorean decomposition $\|y_0 - (z_{\mathrm{proj}} + N w)\|^2 = \|e\|^2 + \|N w\|^2$.
- `Papers.arxiv_2512_10461.maxSingularValue`, `Papers.arxiv_2512_10461.minSingularValue`,
  `Papers.arxiv_2512_10461.nullspaceCondNumber`,
  `Papers.arxiv_2512_10461.nullspaceCondNumber_eq_one_of_transpose_mul_self`: singular values and
  condition number $\kappa(N) = \sigma_{\max}(N) / \sigma_{\min}(N)$.
- `Papers.arxiv_2512_10461.add_two_mul_le_sqrt_one_add_four_mul_sq`: two-term Cauchy–Schwarz
  inequality $a + 2 \kappa b \le \sqrt{1 + 4 \kappa^2} \sqrt{a^2 + b^2}$.
- `Papers.arxiv_2512_10461.tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq`,
  `Papers.arxiv_2512_10461.tskm_expected_dist_le_sqrt_five_of_orthonormal`,
  `Papers.arxiv_2512_10461.integral_dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq`,
  `Papers.arxiv_2512_10461.integral_dist_tskmIter_le_sqrt_five_of_orthonormal`: Theorem 2.

## Source correspondence

- `paper.tex`:
  - Section 4.1–4.2, Algorithm 1 (`\label{alg:tskm}`, lines 266–298): `equalityProj`, `projError`,
    `transformedMatrix`, `transformedRhs`, `transformedPolyhedron`, `recoverSolution`,
    `tskmSubspaceIter`, `tskmIter`, `equalityProj_mem_equalitySet`,
    `recoverSolution_mem_equalitySet`, `tskmIter_mem_equalitySet`,
    `recoverSolution_mem_polyhedron_iff`, `recoverSolution_mem_feasibleRegion_iff`.
  - Theorem 2 (`\label{thm:tskm-l2}`, lines 315–325):
    `tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq`,
    `tskm_expected_dist_le_sqrt_five_of_orthonormal`.
- `appendix/appendix.tex`:
  - Theorem 2 (`\label{thm:appendix-tskm-l2}`, lines 154–211): `inner_projError_mulVec_eq_zero`,
    `norm_sub_recoverSolution_sq`, `norm_mulVec_le_maxSingularValue_mul`,
    `minSingularValue_mul_norm_le_norm_mulVec`, `norm_tskmSubspaceProj_le_div_minSingularValue`,
    `expected_norm_mulVec_tskmSubspaceIter_le`, `expected_dist_tskmIter_le_add_two_mul_cond`,
    `add_two_mul_le_sqrt_one_add_four_mul_sq`,
    `tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq`,
    `tskm_expected_dist_le_sqrt_five_of_orthonormal`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Module
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_10461

/-! ### Section 4.1 & 4.2: T-SKM-Net Algorithm Pipeline and Nullspace Transformation -/

section TransformedMatrixBasic

variable {p n m : Type*} [Fintype n]

/-- Transformed inequality matrix $A_{\mathrm{new}} = A N$ (Algorithm 1, line 4). -/
def transformedMatrix (A : Matrix p n ℝ) (N : Matrix n m ℝ) : Matrix p m ℝ :=
  A * N

/-- Definitional expansion of `transformedMatrix`. -/
theorem transformedMatrix_def (A : Matrix p n ℝ) (N : Matrix n m ℝ) :
    transformedMatrix A N = A * N := rfl

end TransformedMatrixBasic

section AlgorithmPipeline

variable {p q n m : Type*} [Fintype q] [Fintype n] [Fintype m]

/-- Equality constraint projection $z_{\mathrm{proj}} = y_0 - C^\dagger (C y_0 - d)$ (Algorithm 1,
line 3; Appendix A.1.2, line 165). -/
noncomputable def equalityProj (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  y₀ - WithLp.toLp 2 (C.pinv *ᵥ (C *ᵥ y₀.ofLp - d.ofLp))

/-- Definitional expansion of `equalityProj`. -/
theorem equalityProj_def (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) :
    equalityProj C d y₀ = y₀ - WithLp.toLp 2 (C.pinv *ᵥ (C *ᵥ y₀.ofLp - d.ofLp)) := rfl

/-- The equality projection error vector $e = y_0 - z_{\mathrm{proj}} = C^\dagger (C y_0 - d)$
(Appendix A.1.2, line 167). -/
noncomputable def projError (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  y₀ - equalityProj C d y₀

/-- Definitional expansion of `projError`. -/
theorem projError_def (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) :
    projError C d y₀ = y₀ - equalityProj C d y₀ := rfl

/-- Explicit Moore–Penrose formula $e = C^\dagger (C y_0 - d)$ for `projError`. -/
theorem projError_eq_pinv_mulVec (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) :
    projError C d y₀ = WithLp.toLp 2 (C.pinv *ᵥ (C *ᵥ y₀.ofLp - d.ofLp)) := by
  rw [projError_def, equalityProj_def, sub_sub_cancel]

/-- Decomposition $y_0 = z_{\mathrm{proj}} + e$. -/
@[simp, grind =]
theorem equalityProj_add_projError (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (y₀ : EuclideanSpace ℝ n) :
    equalityProj C d y₀ + projError C d y₀ = y₀ :=
  add_sub_cancel _ _

/-- Transformed inequality right-hand side $b_{\mathrm{new}} = b - A z_{\mathrm{proj}}$
(Algorithm 1, line 4). -/
noncomputable def transformedRhs (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (y₀ : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ p :=
  b - WithLp.toLp 2 (A *ᵥ (equalityProj C d y₀).ofLp)

/-- Definitional expansion of `transformedRhs`. -/
theorem transformedRhs_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (y₀ : EuclideanSpace ℝ n) :
    transformedRhs A b C d y₀ = b - WithLp.toLp 2 (A *ᵥ (equalityProj C d y₀).ofLp) := rfl

/-- Transformed feasible polyhedron
$\mathcal{P}_w = \{w \in \mathbb{R}^m : (A N) w \le b - A z_{\mathrm{proj}}\}$
(Appendix A.1.2, line 169). -/
noncomputable def transformedPolyhedron (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (y₀ : EuclideanSpace ℝ n) : Set (EuclideanSpace ℝ m) :=
  polyhedron (transformedMatrix A N) (transformedRhs A b C d y₀)

/-- Definitional expansion of `transformedPolyhedron`. -/
theorem transformedPolyhedron_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (y₀ : EuclideanSpace ℝ n) :
    transformedPolyhedron A b C d N y₀ =
      polyhedron (transformedMatrix A N) (transformedRhs A b C d y₀) := rfl

/-- Solution recovery map $z = z_{\mathrm{proj}} + N w$ (Algorithm 1, line 12; Appendix A.1.2,
line 164). -/
noncomputable def recoverSolution (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (N : Matrix n m ℝ) (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  equalityProj C d y₀ + WithLp.toLp 2 (N *ᵥ w.ofLp)

/-- Definitional expansion of `recoverSolution`. -/
theorem recoverSolution_def (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (N : Matrix n m ℝ) (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    recoverSolution C d N y₀ w = equalityProj C d y₀ + WithLp.toLp 2 (N *ᵥ w.ofLp) := rfl

/-- At $w = 0$, `recoverSolution` returns $z_{\mathrm{proj}}$. -/
@[simp, grind =]
theorem recoverSolution_zero (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (N : Matrix n m ℝ) (y₀ : EuclideanSpace ℝ n) :
    recoverSolution C d N y₀ 0 = equalityProj C d y₀ := by
  simp [recoverSolution_def]

variable [LinearOrder p]

/-- Subspace SKM iterate $w_k \in \mathbb{R}^m$ in the transformed constraint space starting from
$w_0 = 0$ (Algorithm 1, lines 6–10). -/
noncomputable def tskmSubspaceIter (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    EuclideanSpace ℝ m :=
  skmIter (transformedMatrix A N) (transformedRhs A b C d y₀) δ 0 ω k

/-- Definitional expansion of `tskmSubspaceIter`. -/
theorem tskmSubspaceIter_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    tskmSubspaceIter A b C d N δ y₀ ω k =
      skmIter (transformedMatrix A N) (transformedRhs A b C d y₀) δ 0 ω k := rfl

/-- Initial subspace iterate $w_0 = 0$. -/
@[simp, grind =]
theorem tskmSubspaceIter_zero (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) :
    tskmSubspaceIter A b C d N δ y₀ ω 0 = 0 := rfl

/-- Recovered T-SKM-Net output $z_k = z_{\mathrm{proj}} + N w_k$ after $k$ SKM iterations
(Algorithm 1, line 12). -/
noncomputable def tskmIter (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    EuclideanSpace ℝ n :=
  recoverSolution C d N y₀ (tskmSubspaceIter A b C d N δ y₀ ω k)

/-- Definitional expansion of `tskmIter`. -/
theorem tskmIter_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    tskmIter A b C d N δ y₀ ω k =
      recoverSolution C d N y₀ (tskmSubspaceIter A b C d N δ y₀ ω k) := rfl

/-- At $k = 0$, $z_0 = z_{\mathrm{proj}}$. -/
@[simp, grind =]
theorem tskmIter_zero (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) :
    tskmIter A b C d N δ y₀ ω 0 = equalityProj C d y₀ := by
  simp [tskmIter_def]

end AlgorithmPipeline

/-! ### Exact Constraint Satisfaction and Nullspace Orthogonality -/

section ConstraintSatisfactionAndOrthogonality

variable {p q n m : Type*} [Fintype q] [Fintype n] [Fintype m]

/-- Predicate asserting that $N \in \mathbb{R}^{n \times m}$ is a nullspace basis matrix for
$C \in \mathbb{R}^{q \times n}$: $C N = 0$, the columns of $N$ span $\ker(C)$, and $N$ has
linearly independent columns. -/
structure IsNullspaceBasis (C : Matrix q n ℝ) (N : Matrix n m ℝ) : Prop where
  /-- Every column of $N$ lies in $\ker(C)$: $C N = 0$. -/
  mul_eq_zero : C * N = 0
  /-- Every vector in $\ker(C)$ lies in the column space of $N$. -/
  ker_subset_range : ∀ z : n → ℝ, C *ᵥ z = 0 → ∃ w : m → ℝ, N *ᵥ w = z
  /-- The columns of $N$ are linearly independent. -/
  mulVec_injective : Function.Injective N.mulVec

/-- Predicate asserting that $N \in \mathbb{R}^{n \times m}$ is an SVD orthonormal nullspace basis
matrix for $C \in \mathbb{R}^{q \times n}$: $N$ is a nullspace basis of $C$ with orthonormal
columns $N^\top N = I_m$ (Appendix A.1.2, line 209). -/
structure IsOrthonormalNullspaceBasis (C : Matrix q n ℝ) (N : Matrix n m ℝ) : Prop
    extends IsNullspaceBasis C N where
  /-- Orthonormality of columns: $N^\top N = I_m$. -/
  transpose_mul_self [DecidableEq m] : Nᵀ * N = 1

/-- Whenever the equality constraint system $C z = d$ is consistent ($\exists z_0, C z_0 = d$),
the projection $z_{\mathrm{proj}} = y_0 - C^\dagger (C y_0 - d)$ satisfies
$C z_{\mathrm{proj}} = d$. -/
theorem equalityProj_mem_equalitySet {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q}
    (hcons : (equalitySet C d).Nonempty) (y₀ : EuclideanSpace ℝ n) :
    equalityProj C d y₀ ∈ equalitySet C d := by
  obtain ⟨z₀, hz₀⟩ := hcons
  have hz₀_eq : C *ᵥ z₀.ofLp = d.ofLp := mem_equalitySet_iff_mulVec.mp hz₀
  rw [mem_equalitySet_iff_mulVec]
  change C *ᵥ (y₀.ofLp - C.pinv *ᵥ (C *ᵥ y₀.ofLp - d.ofLp)) = d.ofLp
  rw [← hz₀_eq, ← Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, C.mul_pinv_mul_self, Matrix.mulVec_sub, sub_sub_cancel]

/-- Whenever $C z = d$ is consistent and $C N = 0$, every recovered point
$z = z_{\mathrm{proj}} + N w$ satisfies the equality constraint $C z = d$
(Section 4.2, line 297). -/
theorem recoverSolution_mem_equalitySet {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q}
    {N : Matrix n m ℝ} (hCN : C * N = 0) (hcons : (equalitySet C d).Nonempty)
    (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    recoverSolution C d N y₀ w ∈ equalitySet C d := by
  have hproj := mem_equalitySet_iff_mulVec.mp (equalityProj_mem_equalitySet hcons y₀)
  rw [mem_equalitySet_iff_mulVec]
  change C *ᵥ ((equalityProj C d y₀).ofLp + N *ᵥ w.ofLp) = d.ofLp
  rw [Matrix.mulVec_add, hproj, Matrix.mulVec_mulVec, hCN, Matrix.zero_mulVec, add_zero]

/-- In Algorithm 1, every iterate $z_k = z_{\mathrm{proj}} + N w_k$ satisfies the equality
constraints $C z_k = d$ by construction whenever $C z = d$ is consistent and $C N = 0$
(Section 4.2, line 297). -/
theorem tskmIter_mem_equalitySet [LinearOrder p] (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hCN : C * N = 0) (hcons : (equalitySet C d).Nonempty)
    (δ : ℝ) (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    tskmIter A b C d N δ y₀ ω k ∈ equalitySet C d :=
  recoverSolution_mem_equalitySet hCN hcons y₀ _

/-- Equivalence of inequality constraint satisfaction between original and transformed spaces:
$z_{\mathrm{proj}} + N w \in \mathcal{P} \iff w \in \mathcal{P}_w$. -/
theorem recoverSolution_mem_polyhedron_iff (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    recoverSolution C d N y₀ w ∈ polyhedron A b ↔
      w ∈ transformedPolyhedron A b C d N y₀ := by
  rw [transformedPolyhedron_def, mem_polyhedron_iff_mulVec, mem_polyhedron_iff_mulVec]
  refine forall_congr' fun i ↦ ?_
  simp only [recoverSolution_def, transformedMatrix_def, transformedRhs_def,
    WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $C z = d$ is consistent and $C N = 0$, a recovered vector $z_{\mathrm{proj}} + N w$ lies
in the mixed feasible region $\mathcal{F}$ if and only if $w \in \mathcal{P}_w$. -/
theorem recoverSolution_mem_feasibleRegion_iff (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hCN : C * N = 0) (hcons : (equalitySet C d).Nonempty)
    (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    recoverSolution C d N y₀ w ∈ feasibleRegion A b C d ↔
      w ∈ transformedPolyhedron A b C d N y₀ := by
  rw [feasibleRegion_def, Set.mem_inter_iff, recoverSolution_mem_polyhedron_iff]
  exact and_iff_left (recoverSolution_mem_equalitySet hCN hcons y₀ w)

/-- If $N$ is a nullspace basis of $C$, then every feasible point $z \in \mathcal{F}$ admits a
representation $z = z_{\mathrm{proj}} + N w$ with $w \in \mathcal{P}_w$. -/
theorem exists_mem_transformedPolyhedron_eq_recoverSolution
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) (y₀ : EuclideanSpace ℝ n)
    {z : EuclideanSpace ℝ n} (hz : z ∈ feasibleRegion A b C d) :
    ∃ w ∈ transformedPolyhedron A b C d N y₀, recoverSolution C d N y₀ w = z := by
  have hcons : (equalitySet C d).Nonempty := ⟨z, hz.2⟩
  have hproj_eq : C *ᵥ (equalityProj C d y₀).ofLp = d.ofLp :=
    mem_equalitySet_iff_mulVec.mp (equalityProj_mem_equalitySet hcons y₀)
  have hz_eq : C *ᵥ z.ofLp = d.ofLp := mem_equalitySet_iff_mulVec.mp hz.2
  have hker : C *ᵥ (z - equalityProj C d y₀).ofLp = 0 := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hz_eq, hproj_eq, sub_self]
  obtain ⟨w_raw, hw_raw⟩ := hN.ker_subset_range (z - equalityProj C d y₀).ofLp hker
  let w : EuclideanSpace ℝ m := WithLp.toLp 2 w_raw
  have hrec : recoverSolution C d N y₀ w = z := by
    apply WithLp.ofLp_injective 2
    change (equalityProj C d y₀).ofLp + N *ᵥ w_raw = z.ofLp
    rw [hw_raw]
    exact add_sub_cancel _ _
  refine ⟨w, ?_, hrec⟩
  exact (recoverSolution_mem_feasibleRegion_iff A b hN.mul_eq_zero hcons y₀ w).mp (hrec.symm ▸ hz)

/-- Whenever $\mathcal{F}$ is nonempty and $N$ is a nullspace basis of $C$, the transformed
polyhedron $\mathcal{P}_w$ is nonempty. -/
theorem transformedPolyhedron_nonempty_of_feasibleRegion_nonempty
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    (y₀ : EuclideanSpace ℝ n) :
    (transformedPolyhedron A b C d N y₀).Nonempty := by
  obtain ⟨z, hz⟩ := hF
  obtain ⟨w, hw, _⟩ := exists_mem_transformedPolyhedron_eq_recoverSolution hN y₀ hz
  exact ⟨w, hw⟩

omit [Fintype m] in
/-- Key Moore–Penrose nullspace annihilation identity: if $C N = 0$, then
$(C^\dagger)^\top N = 0$. -/
theorem pinv_transpose_mul_eq_zero_of_mul_eq_zero {C : Matrix q n ℝ} {N : Matrix n m ℝ}
    (hCN : C * N = 0) : C.pinvᵀ * N = 0 := by
  have hsymm : (C.pinv * C)ᵀ = C.pinv * C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (C.isHermitian_pinv_mul).eq
  calc C.pinvᵀ * N
      = (C.pinv * C * C.pinv)ᵀ * N := by rw [C.pinv_mul_self_mul_pinv]
    _ = (C.pinvᵀ * (C.pinv * C)ᵀ) * N := by rw [Matrix.transpose_mul]
    _ = C.pinvᵀ * (C.pinv * C) * N := by rw [hsymm]
    _ = C.pinvᵀ * C.pinv * (C * N) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hCN, Matrix.mul_zero]

/-- **Orthogonality between projection error and nullspace** (Appendix A.1.2, line 167):
whenever $C N = 0$, the projection error $e = y_0 - z_{\mathrm{proj}} \in \mathrm{row}(C)$ is
orthogonal to $N w \in \mathrm{null}(C)$ for every $w \in \mathbb{R}^m$:
$$\langle e, N w \rangle = 0.$$ -/
theorem inner_projError_mulVec_eq_zero {C : Matrix q n ℝ} (d : EuclideanSpace ℝ q)
    {N : Matrix n m ℝ} (hCN : C * N = 0) (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    ⟪projError C d y₀, WithLp.toLp 2 (N *ᵥ w.ofLp)⟫ = 0 := by
  rw [projError_eq_pinv_mulVec]
  set v : q → ℝ := C *ᵥ y₀.ofLp - d.ofLp
  have hdot : ⟪WithLp.toLp 2 (C.pinv *ᵥ v), WithLp.toLp 2 (N *ᵥ w.ofLp)⟫ =
      dotProduct v ((C.pinvᵀ * N) *ᵥ w.ofLp) := by
    calc ⟪WithLp.toLp 2 (C.pinv *ᵥ v), WithLp.toLp 2 (N *ᵥ w.ofLp)⟫
        = dotProduct (C.pinv *ᵥ v) (N *ᵥ w.ofLp) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = dotProduct (v ᵥ* C.pinvᵀ) (N *ᵥ w.ofLp) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v (C.pinvᵀ *ᵥ (N *ᵥ w.ofLp)) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct v ((C.pinvᵀ * N) *ᵥ w.ofLp) := by rw [Matrix.mulVec_mulVec]
  rw [hdot, pinv_transpose_mul_eq_zero_of_mul_eq_zero hCN, Matrix.zero_mulVec, dotProduct_zero]

/-- Difference expansion $y_0 - (z_{\mathrm{proj}} + N w) = e - N w$. -/
theorem sub_recoverSolution_eq_projError_sub (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q)
    (N : Matrix n m ℝ) (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    y₀ - recoverSolution C d N y₀ w = projError C d y₀ - WithLp.toLp 2 (N *ᵥ w.ofLp) := by
  rw [recoverSolution_def, projError_def, sub_add_eq_sub_sub]

/-- **Pythagorean orthogonal distance decomposition** (Appendix A.1.2, line 172):
whenever $C N = 0$, for every $w \in \mathbb{R}^m$,
$$\|y_0 - (z_{\mathrm{proj}} + N w)\|^2 = \|e\|^2 + \|N w\|^2.$$ -/
theorem norm_sub_recoverSolution_sq {C : Matrix q n ℝ} (d : EuclideanSpace ℝ q)
    {N : Matrix n m ℝ} (hCN : C * N = 0) (y₀ : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    ‖y₀ - recoverSolution C d N y₀ w‖ ^ 2 =
      ‖projError C d y₀‖ ^ 2 + ‖WithLp.toLp 2 (N *ᵥ w.ofLp)‖ ^ 2 := by
  rw [sub_recoverSolution_eq_projError_sub, norm_sub_sq_real,
    inner_projError_mulVec_eq_zero d hCN y₀ w, mul_zero, sub_zero]

end ConstraintSatisfactionAndOrthogonality

/-! ### Singular Values and Condition Number of the Nullspace Basis Matrix $N$ -/

section NullspaceConditionNumber

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Largest singular value $\sigma_{\max}(N) = \sigma_0(N)$ of $N \in \mathbb{R}^{n \times m}$. -/
noncomputable def maxSingularValue (N : Matrix n m ℝ) : ℝ := by
  classical
  exact (N.toEuclideanLin).singularValues 0

/-- Definitional expansion of `maxSingularValue`. -/
theorem maxSingularValue_def [DecidableEq m] (N : Matrix n m ℝ) :
    maxSingularValue N = (N.toEuclideanLin).singularValues 0 := by
  unfold maxSingularValue
  congr 1

/-- Smallest singular value $\sigma_{\min}(N) = \sigma_{|m|-1}(N)$ of
$N \in \mathbb{R}^{n \times m}$. -/
noncomputable def minSingularValue (N : Matrix n m ℝ) : ℝ := by
  classical
  exact (N.toEuclideanLin).singularValues (Fintype.card m - 1)

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def [DecidableEq m] (N : Matrix n m ℝ) :
    minSingularValue N = (N.toEuclideanLin).singularValues (Fintype.card m - 1) := by
  unfold minSingularValue
  congr 1

/-- The condition number $\kappa(N) = \sigma_{\max}(N) / \sigma_{\min}(N)$ of the nullspace basis
matrix $N \in \mathbb{R}^{n \times m}$ (Appendix A.1.2, line 158). -/
noncomputable def nullspaceCondNumber (N : Matrix n m ℝ) : ℝ :=
  maxSingularValue N / minSingularValue N

/-- Definitional expansion of `nullspaceCondNumber`. -/
theorem nullspaceCondNumber_def (N : Matrix n m ℝ) :
    nullspaceCondNumber N = maxSingularValue N / minSingularValue N := rfl

/-- Nonnegativity of $\sigma_{\max}(N)$. -/
theorem maxSingularValue_nonneg (N : Matrix n m ℝ) : 0 ≤ maxSingularValue N := by
  classical
  rw [maxSingularValue_def]
  exact (N.toEuclideanLin).singularValues_nonneg 0

/-- Nonnegativity of $\sigma_{\min}(N)$. -/
theorem minSingularValue_nonneg (N : Matrix n m ℝ) : 0 ≤ minSingularValue N := by
  classical
  rw [minSingularValue_def]
  exact (N.toEuclideanLin).singularValues_nonneg _

/-- Nonnegativity of the condition number $\kappa(N) \ge 0$. -/
theorem nullspaceCondNumber_nonneg (N : Matrix n m ℝ) : 0 ≤ nullspaceCondNumber N :=
  div_nonneg (maxSingularValue_nonneg N) (minSingularValue_nonneg N)

/-- Ordering $\sigma_{\min}(N) \le \sigma_{\max}(N)$. -/
theorem minSingularValue_le_maxSingularValue (N : Matrix n m ℝ) :
    minSingularValue N ≤ maxSingularValue N := by
  classical
  rw [minSingularValue_def, maxSingularValue_def]
  exact (N.toEuclideanLin).singularValues_antitone (Nat.zero_le _)

/-- Upper singular-value stretch bound $\|N w\| \le \sigma_{\max}(N) \|w\|$ for all
$w \in \mathbb{R}^m$ (Appendix A.1.2, lines 189–191). -/
theorem norm_mulVec_le_maxSingularValue_mul (N : Matrix n m ℝ) (w : EuclideanSpace ℝ m) :
    ‖WithLp.toLp 2 (N *ᵥ w.ofLp)‖ ≤ maxSingularValue N * ‖w‖ := by
  classical
  rw [maxSingularValue_def]
  have hmem : w ∈ (N.toEuclideanLin).rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} :=
    (OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦ False.elim (hi (Nat.zero_le _))
  exact (N.toEuclideanLin).norm_apply_le_singularValues_mul_norm hmem

/-- Lower singular-value stretch bound $\sigma_{\min}(N) \|w\| \le \|N w\|$ for all
$w \in \mathbb{R}^m$ (Appendix A.1.2, line 181). -/
theorem minSingularValue_mul_norm_le_norm_mulVec (N : Matrix n m ℝ)
    (w : EuclideanSpace ℝ m) :
    minSingularValue N * ‖w‖ ≤ ‖WithLp.toLp 2 (N *ᵥ w.ofLp)‖ := by
  classical
  rw [minSingularValue_def]
  have hmem : w ∈ (N.toEuclideanLin).rightSingularBasis.spanIndices
      {i | (i : ℕ) ≤ Fintype.card m - 1} := by
    refine (OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦ False.elim (hi ?_)
    change (i : ℕ) ≤ Fintype.card m - 1
    have hlt : (i : ℕ) < finrank ℝ (EuclideanSpace ℝ m) := i.isLt
    have hfin : finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
    omega
  exact (N.toEuclideanLin).singularValues_mul_norm_le_norm_apply hmem

/-- When $N$ has linearly independent columns (`Function.Injective N.mulVec`) and $m$ is nonempty,
$\sigma_{\min}(N) > 0$. -/
theorem minSingularValue_pos_of_mulVec_injective [Nonempty m] {N : Matrix n m ℝ}
    (hinj : Function.Injective N.mulVec) : 0 < minSingularValue N := by
  classical
  rw [minSingularValue_def]
  have hfin : finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  let idx : Fin (finrank ℝ (EuclideanSpace ℝ m)) := ⟨Fintype.card m - 1, by
    have hpos : 0 < Fintype.card m := Fintype.card_pos
    omega⟩
  have hne : (N.toEuclideanLin).singularValues (Fintype.card m - 1) ≠ 0 := by
    change (N.toEuclideanLin).singularValues idx ≠ 0
    rw [ne_eq, ← (N.toEuclideanLin).apply_rightSingularBasis_eq_zero_iff]
    intro h0
    have hv_ne : (N.toEuclideanLin).rightSingularBasis idx ≠ 0 :=
      (N.toEuclideanLin).rightSingularBasis.orthonormal.ne_zero idx
    apply hv_ne
    apply WithLp.ofLp_injective 2
    apply hinj
    simpa [Matrix.toLpLin_apply] using congrArg (WithLp.ofLp (p := 2)) h0
  exact lt_of_le_of_ne ((N.toEuclideanLin).singularValues_nonneg _) (Ne.symm hne)

/-- Singular-value inverse bound $\|w\| \le \frac{1}{\sigma_{\min}(N)} \|N w\|$ for full-column-rank
$N$ (Appendix A.1.2, line 181). -/
theorem norm_le_inv_minSingularValue_mul_norm_mulVec [Nonempty m] {N : Matrix n m ℝ}
    (hinj : Function.Injective N.mulVec) (w : EuclideanSpace ℝ m) :
    ‖w‖ ≤ (1 / minSingularValue N) * ‖WithLp.toLp 2 (N *ᵥ w.ofLp)‖ := by
  have hpos := minSingularValue_pos_of_mulVec_injective hinj
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hpos]
  exact minSingularValue_mul_norm_le_norm_mulVec N w

/-- For any matrix $N$ with orthonormal columns ($N^\top N = I_m$), $N$ preserves Euclidean norms:
$\|N w\| = \|w\|$ for all $w \in \mathbb{R}^m$. -/
theorem norm_mulVec_eq_of_transpose_mul_self [DecidableEq m] {N : Matrix n m ℝ}
    (hN : Nᵀ * N = 1) (w : EuclideanSpace ℝ m) :
    ‖WithLp.toLp 2 (N *ᵥ w.ofLp)‖ = ‖w‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin N 1 w
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hN,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_apply] using h

/-- For an SVD orthonormal nullspace basis ($N^\top N = I_m$) with nonempty $m$,
$\sigma_{\max}(N) = 1$ and $\sigma_{\min}(N) = 1$. -/
theorem maxSingularValue_and_minSingularValue_eq_one_of_transpose_mul_self
    [DecidableEq m] [Nonempty m] {N : Matrix n m ℝ} (hN : Nᵀ * N = 1) :
    maxSingularValue N = 1 ∧ minSingularValue N = 1 := by
  rw [maxSingularValue_def, minSingularValue_def]
  have hfin_eq : finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  have hpos : 0 < Fintype.card m := Fintype.card_pos
  have hfin : 0 < finrank ℝ (EuclideanSpace ℝ m) := by omega
  have hall (i : Fin (finrank ℝ (EuclideanSpace ℝ m))) :
      (N.toEuclideanLin).singularValues i = 1 := by
    rw [← (N.toEuclideanLin).norm_apply_rightSingularBasis i]
    change ‖WithLp.toLp 2 (N *ᵥ ((N.toEuclideanLin).rightSingularBasis i).ofLp)‖ = 1
    rw [norm_mulVec_eq_of_transpose_mul_self hN]
    exact (N.toEuclideanLin).rightSingularBasis.orthonormal.1 i
  exact ⟨hall ⟨0, hfin⟩, hall ⟨Fintype.card m - 1, by omega⟩⟩

/-- **Condition number of an SVD orthonormal nullspace basis** (Appendix A.1.2, line 209):
when $N^\top N = I_m$ and $m$ is nonempty, the condition number satisfies $\kappa(N) = 1$. -/
theorem nullspaceCondNumber_eq_one_of_transpose_mul_self [DecidableEq m] [Nonempty m]
    {N : Matrix n m ℝ} (hN : Nᵀ * N = 1) :
    nullspaceCondNumber N = 1 := by
  obtain ⟨hmax, hmin⟩ := maxSingularValue_and_minSingularValue_eq_one_of_transpose_mul_self hN
  rw [nullspaceCondNumber_def, hmax, hmin, div_one]

end NullspaceConditionNumber

/-! ### Section 4.3 & Appendix A.1.2: Theorem 2 (T-SKM-Net $L_2$ Projection Approximation) -/

section TSKML2Approximation

variable {p q n m : Type*} [Fintype q] [Fintype n] [Fintype m]

/-- Subproblem $L_2$ projection bound (Appendix A.1.2, lines 179–182): for any
$w^* \in \mathcal{P}_w$, the subproblem projection $w_{\mathrm{proj}} = P_{\mathcal{P}_w}(0)$
satisfies $\|w_{\mathrm{proj}}\| \le \|w^*\|$. -/
theorem norm_tskmSubspaceProj_le_of_mem_transformedPolyhedron
    (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) (N : Matrix n m ℝ)
    (y₀ : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ transformedPolyhedron A b C d N y₀) :
    ‖Metric.nearestPointProj (transformedPolyhedron A b C d N y₀) 0‖ ≤ ‖wStar‖ :=
  norm_nearestPointProj_zero_le_of_mem ⟨wStar, hwStar⟩
    (isClosed_polyhedron (transformedMatrix A N) (transformedRhs A b C d y₀)) hwStar

/-- Subproblem projection inverse singular-value bound (Appendix A.1.2, line 182):
$$\|w_{\mathrm{proj}}\| \le \frac{1}{\sigma_{\min}(N)} \|N w^*\|.$$ -/
theorem norm_tskmSubspaceProj_le_div_minSingularValue [Nonempty m]
    (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) {N : Matrix n m ℝ}
    (hinj : Function.Injective N.mulVec)
    (y₀ : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ transformedPolyhedron A b C d N y₀) :
    ‖Metric.nearestPointProj (transformedPolyhedron A b C d N y₀) 0‖ ≤
      (1 / minSingularValue N) * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ :=
  (norm_tskmSubspaceProj_le_of_mem_transformedPolyhedron A b C d N y₀ hwStar).trans
    (norm_le_inv_minSingularValue_mul_norm_mulVec hinj wStar)

variable [LinearOrder p]

/-- Pointwise nullspace iterate bound: for any $w^* \in \mathcal{P}_w$, nullspace basis $N$ of $C$,
and step size $0 \le \delta \le 2$,
$$\|N w_k(\omega)\| \le 2 \kappa(N) \|N w^*\|.$$ -/
theorem norm_mulVec_tskmSubspaceIter_le
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (y₀ : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ transformedPolyhedron A b C d N y₀)
    (ω : ℕ → Finset p) (k : ℕ) :
    ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ ω k).ofLp)‖ ≤
      2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
  by_cases hemp : IsEmpty m
  · have h0 (u : EuclideanSpace ℝ m) : u = 0 := Subsingleton.elim u 0
    rw [h0 (tskmSubspaceIter A b C d N δ y₀ ω k), h0 wStar]
    simp
  · have : Nonempty m := not_isEmpty_iff.mp hemp
    have hPw_ne : (transformedPolyhedron A b C d N y₀).Nonempty := ⟨wStar, hwStar⟩
    have hPw_cl : IsClosed (transformedPolyhedron A b C d N y₀) :=
      isClosed_polyhedron (transformedMatrix A N) (transformedRhs A b C d y₀)
    have hdist_wk : ‖tskmSubspaceIter A b C d N δ y₀ ω k‖ ≤
        2 * ‖Metric.nearestPointProj (transformedPolyhedron A b C d N y₀) 0‖ := by
      have h1 := dist_skmIter_le_two_mul_infDist hPw_ne hδ₀ hδ₂ 0 ω k
      have h2 := dist_nearestPointProj_eq_infDist_of_nonempty_isClosed hPw_ne hPw_cl 0
      rw [dist_zero_left] at h2
      rwa [dist_zero_right, ← tskmSubspaceIter_def, ← transformedPolyhedron_def, ← h2] at h1
    have hproj_le := norm_tskmSubspaceProj_le_div_minSingularValue A b C d hN.mulVec_injective
      y₀ hwStar
    calc ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ ω k).ofLp)‖
        ≤ maxSingularValue N * ‖tskmSubspaceIter A b C d N δ y₀ ω k‖ :=
          norm_mulVec_le_maxSingularValue_mul N _
      _ ≤ maxSingularValue N *
          (2 * ‖Metric.nearestPointProj (transformedPolyhedron A b C d N y₀) 0‖) :=
          mul_le_mul_of_nonneg_left hdist_wk (maxSingularValue_nonneg N)
      _ ≤ maxSingularValue N *
          (2 * ((1 / minSingularValue N) * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hproj_le zero_le_two) (maxSingularValue_nonneg N)
      _ = 2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
          rw [nullspaceCondNumber_def]
          ring

/-- **Expected nullspace iterate bound** (Appendix A.1.2, Equations 18–21): for any finite
probability distribution $P$ over sampling paths $\omega \in \Omega$,
$$\mathbb{E}_\omega[\|N w_k(\omega)\|] \le 2 \kappa(N) \|N w^*\|.$$ -/
theorem expected_norm_mulVec_tskmSubspaceIter_le {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (y₀ : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ transformedPolyhedron A b C d N y₀)
    (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ (sample ω) k).ofLp)‖ ≤
      2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
  calc ∑ ω, P ω * ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ (sample ω) k).ofLp)‖
      ≤ ∑ ω, P ω * (2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (norm_mulVec_tskmSubspaceIter_le hN hδ₀ hδ₂ y₀ hwStar (sample ω) k) (hP_nonneg ω)
    _ = (∑ ω, P ω) * (2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖) := by
        rw [← Finset.sum_mul]
    _ = 2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
        rw [hP_sum, one_mul]

/-- **Additive expected distance bound** (Appendix A.1.2, line 185 & line 197):
$$\mathbb{E}_\omega[d(z_k(\omega), y_0)] \le \|e\| + 2 \kappa(N) \|N w^*\|.$$ -/
theorem expected_dist_tskmIter_le_add_two_mul_cond {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (y₀ : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ transformedPolyhedron A b C d N y₀)
    (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ≤
      ‖projError C d y₀‖ +
        2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
  have htri (ω : Ω) : dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ≤
      ‖projError C d y₀‖ +
        ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ (sample ω) k).ofLp)‖ := by
    rw [dist_comm, dist_eq_norm, tskmIter_def, sub_recoverSolution_eq_projError_sub]
    exact norm_sub_le _ _
  calc ∑ ω, P ω * dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀
      ≤ ∑ ω, P ω * (‖projError C d y₀‖ +
          ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ (sample ω) k).ofLp)‖) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (htri ω) (hP_nonneg ω)
    _ = (∑ ω, P ω) * ‖projError C d y₀‖ +
          ∑ ω, P ω *
            ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ (sample ω) k).ofLp)‖ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ 1 * ‖projError C d y₀‖ +
          2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
        rw [hP_sum]
        exact add_le_add le_rfl
          (expected_norm_mulVec_tskmSubspaceIter_le P hP_nonneg hP_sum hN hδ₀ hδ₂ y₀ hwStar
            sample k)
    _ = ‖projError C d y₀‖ +
          2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ := by
        rw [one_mul]

/-- Two-term Cauchy–Schwarz inequality (Appendix A.1.2, Equations 23–25):
for any $a, b, \kappa \in \mathbb{R}$,
$$a + 2 \kappa b \le \sqrt{1 + 4 \kappa^2} \cdot \sqrt{a^2 + b^2}.$$ -/
theorem add_two_mul_le_sqrt_one_add_four_mul_sq (a b κ : ℝ) :
    a + 2 * κ * b ≤ Real.sqrt (1 + 4 * κ ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : 0 ≤ (2 * κ * a - b) ^ 2 := sq_nonneg (2 * κ * a - b)
  nlinarith

/-- Pointwise T-SKM-Net distance bound: for every sampling path $\omega$,
$$d(z_k(\omega), y_0) \le \sqrt{1 + 4 \kappa(N)^2} \cdot d(y_0, P(y_0)).$$ -/
theorem dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (y₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    dist (tskmIter A b C d N δ y₀ ω k) y₀ ≤
      Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
        dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
  let P_y₀ := Metric.nearestPointProj (feasibleRegion A b C d) y₀
  have hP_mem : P_y₀ ∈ feasibleRegion A b C d :=
    nearestPointProj_mem_of_nonempty_isClosed hF (isClosed_feasibleRegion A b C d) y₀
  obtain ⟨wStar, hwStar, hrec⟩ :=
    exists_mem_transformedPolyhedron_eq_recoverSolution hN y₀ hP_mem
  have hpyth : dist y₀ P_y₀ =
      Real.sqrt (‖projError C d y₀‖ ^ 2 + ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ ^ 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (y₀ - P_y₀)), ← hrec,
      norm_sub_recoverSolution_sq d hN.mul_eq_zero y₀ wStar]
  calc dist (tskmIter A b C d N δ y₀ ω k) y₀
      ≤ ‖projError C d y₀‖ +
          ‖WithLp.toLp 2 (N *ᵥ (tskmSubspaceIter A b C d N δ y₀ ω k).ofLp)‖ := by
        rw [dist_comm, dist_eq_norm, tskmIter_def, sub_recoverSolution_eq_projError_sub]
        exact norm_sub_le _ _
    _ ≤ ‖projError C d y₀‖ +
          2 * nullspaceCondNumber N * ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ :=
        add_le_add le_rfl (norm_mulVec_tskmSubspaceIter_le hN hδ₀ hδ₂ y₀ hwStar ω k)
    _ ≤ Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          Real.sqrt (‖projError C d y₀‖ ^ 2 + ‖WithLp.toLp 2 (N *ᵥ wStar.ofLp)‖ ^ 2) :=
        add_two_mul_le_sqrt_one_add_four_mul_sq _ _ _
    _ = Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) * dist y₀ P_y₀ := by
        rw [← hpyth]

/-- **Theorem 2: T-SKM-Net $L_2$ Projection Approximation** (`\label{thm:tskm-l2}`, Section 4.3,
Equation 6, and `\label{thm:appendix-tskm-l2}`, Appendix A.1.2, lines 154–207):
For a mixed linear constraint system $A z \le b,\; C z = d$ with nonempty feasible region
$\mathcal{F}$, nullspace basis matrix $N$ of $C$, and step size $0 < \delta < 2$, the T-SKM-Net
output $z_k$ after $k$ iterations satisfies
$$\mathbb{E}_\omega[d(z_k(\omega), y_0)] \le \sqrt{1 + 4 \kappa(N)^2} \cdot d(y_0, P(y_0))$$
where $P(y_0) = P_{\mathcal{F}}(y_0)$ is the $L_2$ projection of $y_0$ onto $\mathcal{F}$ and
$\kappa(N) = \sigma_{\max}(N) / \sigma_{\min}(N)$ is the condition number of $N$. -/
theorem tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (y₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ≤
      Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
        dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
  calc ∑ ω, P ω * dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀
      ≤ ∑ ω, P ω * (Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq hN hF hδ₀.le hδ₂.le y₀ (sample ω) k)
          (hP_nonneg ω)
    _ = (∑ ω, P ω) * (Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀)) := by
        rw [← Finset.sum_mul]
    _ = Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
        rw [hP_sum, one_mul]

/-- **Theorem 2 (SVD Orthonormal Nullspace Basis Specialization)** (`\label{thm:tskm-l2}`,
Section 4.3, line 321, and `\label{thm:appendix-tskm-l2}`, Appendix A.1.2, lines 158–160 &
209–210):
When $N$ is an SVD orthonormal nullspace basis of $C$ ($N^\top N = I_m$), $\kappa(N) = 1$ and
$$\mathbb{E}_\omega[d(z_k(\omega), y_0)] \le \sqrt{5} \cdot d(y_0, P(y_0)).$$ -/
theorem tskm_expected_dist_le_sqrt_five_of_orthonormal {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsOrthonormalNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (y₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ≤
      Real.sqrt 5 * dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
  classical
  by_cases hemp : IsEmpty m
  · have hmain := tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq P hP_nonneg hP_sum
      hN.toIsNullspaceBasis hF hδ₀ hδ₂ y₀ sample k
    have h0 : nullspaceCondNumber N = 0 := by
      have hcard : Fintype.card m = 0 := Fintype.card_eq_zero
      have hfin : finrank ℝ (EuclideanSpace ℝ m) = 0 := by rw [finrank_euclideanSpace, hcard]
      have hmax0 : maxSingularValue N = 0 := by
        rw [maxSingularValue_def]
        exact (N.toEuclideanLin).singularValues_of_finrank_le (by omega)
      rw [nullspaceCondNumber_def, hmax0, zero_div]
    have hle : Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) ≤ Real.sqrt 5 := by
      rw [h0]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact hmain.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  · have : Nonempty m := not_isEmpty_iff.mp hemp
    have hmain := tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq P hP_nonneg hP_sum
      hN.toIsNullspaceBasis hF hδ₀ hδ₂ y₀ sample k
    have hcond : nullspaceCondNumber N = 1 :=
      nullspaceCondNumber_eq_one_of_transpose_mul_self hN.transpose_mul_self
    have h5 : (1 : ℝ) + 4 * nullspaceCondNumber N ^ 2 = 5 := by
      rw [hcond]
      norm_num
    rwa [h5] at hmain

/-- **Theorem 2 (Measure-Theoretic Probability Space Formulation)** (`\label{thm:tskm-l2}` and
`\label{thm:appendix-tskm-l2}`): on any probability space $(\Omega, \mu)$,
$$\int \mathrm{dist}(z_k(\omega), y_0)\,d\mu(\omega) \le
  \sqrt{1 + 4 \kappa(N)^2} \cdot d(y_0, P(y_0)).$$ -/
theorem integral_dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (y₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ)
    (hint : Integrable (fun ω ↦ dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀) μ) :
    (∫ ω, dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ∂μ) ≤
      Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
        dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
  calc (∫ ω, dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ∂μ)
      ≤ ∫ _, Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) ∂μ :=
        integral_mono_ae hint (integrable_const _)
          (Filter.Eventually.of_forall fun ω ↦
            dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq hN hF hδ₀.le hδ₂.le y₀ (sample ω) k)
    _ = Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) *
          dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by simp

/-- **Theorem 2 (Measure-Theoretic SVD Orthonormal Specialization)** (`\label{thm:tskm-l2}` and
`\label{thm:appendix-tskm-l2}`): when $N^\top N = I_m$, on any probability space $(\Omega, \mu)$,
$$\int \mathrm{dist}(z_k(\omega), y_0)\,d\mu(\omega) \le \sqrt{5} \cdot d(y_0, P(y_0)).$$ -/
theorem integral_dist_tskmIter_le_sqrt_five_of_orthonormal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {N : Matrix n m ℝ}
    (hN : IsOrthonormalNullspaceBasis C N) (hF : (feasibleRegion A b C d).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (y₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ)
    (hint : Integrable (fun ω ↦ dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀) μ) :
    (∫ ω, dist (tskmIter A b C d N δ y₀ (sample ω) k) y₀ ∂μ) ≤
      Real.sqrt 5 * dist y₀ (Metric.nearestPointProj (feasibleRegion A b C d) y₀) := by
  classical
  have hmain := integral_dist_tskmIter_le_sqrt_one_add_four_mul_cond_sq μ hN.toIsNullspaceBasis
    hF hδ₀ hδ₂ y₀ sample k hint
  by_cases hemp : IsEmpty m
  · have h0 : nullspaceCondNumber N = 0 := by
      have hcard : Fintype.card m = 0 := Fintype.card_eq_zero
      have hfin : finrank ℝ (EuclideanSpace ℝ m) = 0 := by rw [finrank_euclideanSpace, hcard]
      have hmax0 : maxSingularValue N = 0 := by
        rw [maxSingularValue_def]
        exact (N.toEuclideanLin).singularValues_of_finrank_le (by omega)
      rw [nullspaceCondNumber_def, hmax0, zero_div]
    have hle : Real.sqrt (1 + 4 * nullspaceCondNumber N ^ 2) ≤ Real.sqrt 5 := by
      rw [h0]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact hmain.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  · have : Nonempty m := not_isEmpty_iff.mp hemp
    have hcond : nullspaceCondNumber N = 1 :=
      nullspaceCondNumber_eq_one_of_transpose_mul_self hN.transpose_mul_self
    have h5 : (1 : ℝ) + 4 * nullspaceCondNumber N ^ 2 = 5 := by
      rw [hcond]
      norm_num
    rwa [h5] at hmain

end TSKML2Approximation

end Papers.arxiv_2512_10461
