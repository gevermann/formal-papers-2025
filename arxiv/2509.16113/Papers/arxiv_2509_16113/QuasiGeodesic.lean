module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Tiep, Duong Thi Viet An, Nguyen
   Thi Ngoc Oanh, Nguyen Thanh Son, "A generalized canonical metric for optimization on the
   indefinite Stiefel manifold", arXiv:2509.16113, https://arxiv.org/abs/2509.16113, DOI:
   https://doi.org/10.1007/s10957-026-02947-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import PaperLib.Geometry.Riemannian.WeightedStiefelExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Quasi-Geodesics on the Indefinite Stiefel Manifold

Formalization of Section 4 of Dinh Van Tiep, Duong Thi Viet An,
Nguyen Thi Ngoc Oanh, and Nguyen Thanh Son, *A generalized canonical metric for optimization on
the indefinite Stiefel manifold* (`arXiv:2509.16113`).

Under the generalized canonical metric on $\mathrm{iSt}_{A, J}(k, n) = \{X \in
\mathbb{R}^{n \times k} \mid X^\top A X = J\}$, normal vectors take the form $X U$ with
$J U \in \mathrm{Sym}(k)$. Replacing the Riemannian acceleration by the Euclidean acceleration
$\ddot{Y}(t)$ leads to the quasi-geodesic initial value problem $\ddot{Y} + Y U = 0$, whose
explicit reduction and unique global solution $Y_\rho(t)$ are established here in Lean with
standard axioms.

## Main declarations

* Symplectic invariance (`lem:invariance_Exp`): `symplecticJBlock`, `invariance_exp`.
* Block generators and explicit curve (`\eqref{eq:Yrho}`, `\eqref{Yrho_dotExp}`,
  `\eqref{LHS_quasi_geo_ode}`): `quasiGeodesicS₀`, `quasiGeodesicS₀_def`, `quasiGeodesicV₀`,
  `quasiGeodesicV₀_def`, `quasiGeodesicPsi`, `quasiGeodesicCurve`, `quasiGeodesicVel`,
  `quasiGeodesicAcc`, `hasDerivAt_quasiGeodesicCurve`, `hasDerivAt_quasiGeodesicVel`,
  `contDiff_quasiGeodesicCurve`.
* ODE necessity & reduction (`\eqref{eq:deriv_eq_1}`, `\eqref{eq:deriv_eq_2}`,
  `\eqref{eq:quasigrho2}`, `\eqref{eq:quasigrho3}`): `deriv_gram_eq_zero_of_isIndefiniteStiefel`,
  `second_deriv_gram_eq_zero_of_isIndefiniteStiefel`, `normal_coeff_eq_of_quasiGeodesicODE`,
  `quasiGeodesicODE_of_normal_accel`, `gram_vel_isSkew_and_const_of_quasiGeodesicODE`,
  `hasDerivAt_vel_gram_of_quasiGeodesicODE`, `eq_exp_mul_exp_of_hasDerivAt_comm_skew`,
  `vel_gram_eq_of_quasiGeodesicODE`.
* Existence, global feasibility, and uniqueness (`prop:expl_sol`, `prop:global_feasible`):
  `isIndefiniteStiefel_quasiGeodesicCurve`, `quasiGeodesicCurve_ode`,
  `eq_quasiGeodesicCurve_of_ode`, `eq_quasiGeodesicCurve_of_ode_nonneg`.
* Generalized and orthogonal Stiefel specializations (`\eqref{eq:qgeo_genStiefel}`):
  `quasiGeodesicCurve_one_eq_stiefelExpCurve`, `isWeightedStiefel_quasiGeodesicCurve_one`,
  `isOrthonormalCols_quasiGeodesicCurve_one_one`.

## Source correspondence

* `JOTA_2026_iSt_Canon_Metric.tex`, Section 4
  (`\label{sec:quasigeo}`, lines 587–959).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2509_16113

/-! ### 1. Matrix calculus and exponential conjugation helpers -/

section MatrixHelpers

open scoped Matrix.Norms.Frobenius

private noncomputable def matrixMulCLM (l m p : Type*) [Fintype l] [Fintype m] [Fintype p] :
    Matrix l m ℝ →L[ℝ] Matrix m p ℝ →L[ℝ] Matrix l p ℝ :=
  (mulLinearMap ℝ (l := l) (m := m) (n := p) (A := ℝ)).mkContinuous₂ 1 fun X Y ↦ by
    rw [one_mul]; exact Matrix.frobenius_norm_mul X Y

private noncomputable def matrixTransposeCLM (m p : Type*) [Fintype m] [Fintype p] :
    Matrix m p ℝ →L[ℝ] Matrix p m ℝ :=
  (Matrix.transposeLinearEquiv m p ℝ ℝ).toLinearMap.mkContinuous 1 fun X ↦ by
    rw [one_mul]; exact (Matrix.frobenius_norm_transpose X).le

private lemma matrix_hasDerivWithinAt {m p : Type*} [Finite m] [Finite p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivWithinAt f f' s t := by
  cases nonempty_fintype m; cases nonempty_fintype p
  exact HasDerivAt.hasDerivWithinAt (F := Matrix m p ℝ) h

private lemma matrix_hasDerivAt_of_univ {m p : Type*} [Finite m] [Finite p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' Set.univ t) : HasDerivAt f f' t := by
  cases nonempty_fintype m; cases nonempty_fintype p
  exact (hasDerivWithinAt_univ (F := Matrix m p ℝ)).mp h

private lemma hasDerivWithinAt_matrix_mul {l m p : Type*} [Finite l] [Fintype m] [Finite p]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m p ℝ} {f' : Matrix l m ℝ} {g' : Matrix m p ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ f u * g u) (f' * g t + f t * g') s t := by
  cases nonempty_fintype l; cases nonempty_fintype p
  exact ((matrixMulCLM l m p).hasDerivWithinAt_of_bilinear hf hg).congr_deriv (add_comm _ _)

private lemma hasDerivAt_matrix_mul {l m p : Type*} [Finite l] [Fintype m] [Finite p]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m p ℝ} {f' : Matrix l m ℝ} {g' : Matrix m p ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ f u * g u) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype p
  exact ((matrixMulCLM l m p).hasDerivAt_of_bilinear
    (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivWithinAt_matrix_transpose {m p : Type*} [Finite m] [Finite p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u ↦ (f u)ᵀ) f'ᵀ s t := by
  cases nonempty_fintype m; cases nonempty_fintype p
  exact (matrixTransposeCLM m p).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivAt_matrix_transpose {m p : Type*} [Finite m] [Finite p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ (f u)ᵀ) f'ᵀ t := by
  cases nonempty_fintype m; cases nonempty_fintype p
  exact (matrixTransposeCLM m p).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivWithinAt_matrix_fromCols {m n₁ n₂ : Type*}
    [Finite m] [Finite n₁] [Finite n₂]
    {f : ℝ → Matrix m n₁ ℝ} {g : ℝ → Matrix m n₂ ℝ} {f' : Matrix m n₁ ℝ} {g' : Matrix m n₂ ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ Matrix.fromCols (f u) (g u)) (Matrix.fromCols f' g') s t := by
  cases nonempty_fintype m; cases nonempty_fintype n₁; cases nonempty_fintype n₂; classical
  have h1 := hasDerivWithinAt_matrix_mul hf
    (hasDerivWithinAt_const t s (Matrix.fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ)))
  have h2 := hasDerivWithinAt_matrix_mul hg
    (hasDerivWithinAt_const t s (Matrix.fromCols (0 : Matrix n₂ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)))
  refine ((h1.fun_add h2).congr (fun u _ ↦ ?_) ?_).congr_deriv ?_
  · ext i (j | j) <;> simp [Matrix.mul_fromCols]
  · ext i (j | j) <;> simp [Matrix.mul_fromCols]
  · ext i (j | j) <;> simp [Matrix.mul_fromCols]

private lemma eq_at_zero_of_hasDerivWithinAt_zero {m p : Type*} [Finite m] [Finite p]
    {s : Set ℝ} (hs : Convex ℝ s) (hsU : UniqueDiffOn ℝ s)
    (h0 : (0 : ℝ) ∈ s) {f : ℝ → Matrix m p ℝ} (hf : ∀ u ∈ s, HasDerivWithinAt f 0 s u)
    {t : ℝ} (ht : t ∈ s) : f t = f 0 := by
  cases nonempty_fintype m; cases nonempty_fintype p
  refine hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (E := ℝ) (G := Matrix m p ℝ)
    (fun u hu ↦ (hf u hu).differentiableWithinAt) (fun u hu ↦ ?_) ht h0
  refine Eq.trans ?_ (ContinuousLinearMap.toSpanSingleton_zero ℝ)
  exact (hf u hu).hasFDerivWithinAt.fderivWithin (hsU u hu)

private lemma contDiff_matrix_mul {E l m p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype l] [Fintype m] [Fintype p] {n : WithTop ℕ∞}
    {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ f x * g x) :=
  (matrixMulCLM l m p).isBoundedBilinearMap.contDiff.comp₂ hf hg

private lemma contDiff_matrix_fromCols {E m n₁ n₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n₁] [Fintype n₂] {n : WithTop ℕ∞}
    {f : E → Matrix m n₁ ℝ} {g : E → Matrix m n₂ ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ Matrix.fromCols (f x) (g x)) := by
  classical
  have heq : (fun x ↦ Matrix.fromCols (f x) (g x)) =
      fun x ↦ f x * Matrix.fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ) +
        g x * Matrix.fromCols (0 : Matrix n₂ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) := by
    ext x i (j | j) <;> simp [Matrix.mul_fromCols]
  rw [heq]
  exact (contDiff_matrix_mul hf contDiff_const).add (contDiff_matrix_mul hg contDiff_const)

private lemma contDiff_matrix_fromBlocks {E m₁ m₂ n₁ n₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] {n : WithTop ℕ∞}
    {b₁₁ : E → Matrix m₁ n₁ ℝ} {b₁₂ : E → Matrix m₁ n₂ ℝ}
    {b₂₁ : E → Matrix m₂ n₁ ℝ} {b₂₂ : E → Matrix m₂ n₂ ℝ}
    (h₁₁ : ContDiff ℝ n b₁₁) (h₁₂ : ContDiff ℝ n b₁₂)
    (h₂₁ : ContDiff ℝ n b₂₁) (h₂₂ : ContDiff ℝ n b₂₂) :
    ContDiff ℝ n (fun x ↦ Matrix.fromBlocks (b₁₁ x) (b₁₂ x) (b₂₁ x) (b₂₂ x)) := by
  classical
  have heq : (fun x ↦ Matrix.fromBlocks (b₁₁ x) (b₁₂ x) (b₂₁ x) (b₂₂ x)) =
      fun x ↦ Matrix.fromRows (1 : Matrix m₁ m₁ ℝ) (0 : Matrix m₂ m₁ ℝ) * b₁₁ x *
          Matrix.fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ) +
        Matrix.fromRows (1 : Matrix m₁ m₁ ℝ) (0 : Matrix m₂ m₁ ℝ) * b₁₂ x *
          Matrix.fromCols (0 : Matrix n₂ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) +
        Matrix.fromRows (0 : Matrix m₁ m₂ ℝ) (1 : Matrix m₂ m₂ ℝ) * b₂₁ x *
          Matrix.fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ) +
        Matrix.fromRows (0 : Matrix m₁ m₂ ℝ) (1 : Matrix m₂ m₂ ℝ) * b₂₂ x *
          Matrix.fromCols (0 : Matrix n₂ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) := by
    ext x (i | i) (j | j) <;> simp [Matrix.fromRows_mul, Matrix.mul_fromCols]
  rw [heq]
  exact (((contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₁₁) contDiff_const).add
      (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₁₂) contDiff_const)).add
    (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₂₁) contDiff_const)).add
    (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₂₂) contDiff_const)

private lemma transpose_exp_neg_smul_mul {k : ℕ} {J S : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hS : Sᵀ = -S) (t : ℝ) :
    (NormedSpace.exp (-(t • (J * S))))ᵀ = NormedSpace.exp (t • (S * J)) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
    Matrix.transpose_mul, hJ.eq, hS, Matrix.neg_mul, smul_neg, neg_neg]

private lemma transpose_exp_neg_smul_eq_conj {k : ℕ} {J S : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hS : Sᵀ = -S) (t : ℝ) :
    (NormedSpace.exp (-(t • (J * S))))ᵀ = J * NormedSpace.exp (t • (J * S)) * J := by
  have hJunit : IsUnit J := ⟨⟨J, J, hJ2, hJ2⟩, rfl⟩
  have hJinv : J⁻¹ = J := Matrix.inv_eq_right_inv hJ2
  have hconj := Matrix.exp_conj J (t • (J * S)) hJunit
  rw [hJinv, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hJ2, Matrix.one_mul] at hconj
  exact (transpose_exp_neg_smul_mul hJ hS t).trans hconj

end MatrixHelpers

/-! ### 2. Symplectic block invariance of the matrix exponential -/

section SymplecticInvariance

/-- The $2k \times 2k$ block skew-symmetric matrix
$\begin{bmatrix} 0 & J \\ -J & 0 \end{bmatrix}$ appearing in the exponential invariance lemma. -/
def symplecticJBlock {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 J (-J) 0

/-- Definitional expansion of `symplecticJBlock`. -/
theorem symplecticJBlock_def {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) :
    symplecticJBlock J = Matrix.fromBlocks 0 J (-J) 0 := rfl

/-- **Symplectic invariance of the block matrix exponential.** For symmetric involutory
$J \in \mathbb{R}^{k \times k}$, skew-symmetric $\Theta$, and symmetric $\Gamma$,
$\exp(t \Lambda)^\top \begin{bmatrix} 0 & J \\ -J & 0 \end{bmatrix} \exp(t \Lambda) =
\begin{bmatrix} 0 & J \\ -J & 0 \end{bmatrix}$ for all $t \in \mathbb{R}$, where
$\Lambda = \begin{bmatrix} J \Theta & J \Gamma \\ I_k & J \Theta \end{bmatrix}$. -/
theorem invariance_exp {k : ℕ} {J Θ Γ : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hΘ : Θᵀ = -Θ) (hΓ : Γ.IsSymm) (t : ℝ) :
    (NormedSpace.exp (t • Matrix.fromBlocks (J * Θ) (J * Γ) 1 (J * Θ)))ᵀ *
        symplecticJBlock J *
        NormedSpace.exp (t • Matrix.fromBlocks (J * Θ) (J * Γ) 1 (J * Θ)) =
      symplecticJBlock J := by
  open scoped Matrix.Norms.Frobenius in
  let Λ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (J * Θ) (J * Γ) 1 (J * Θ)
  have hΛt : Λᵀ = Matrix.fromBlocks (-Θ * J) 1 (Γ * J) (-Θ * J) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_one, hJ.eq, hΘ, hΓ.eq, Matrix.neg_mul]
  have hskew : Λᵀ * symplecticJBlock J + symplecticJBlock J * Λ = 0 := by
    rw [hΛt, symplecticJBlock_def]
    change Matrix.fromBlocks (-Θ * J) 1 (Γ * J) (-Θ * J) * Matrix.fromBlocks 0 J (-J) 0 +
      Matrix.fromBlocks 0 J (-J) 0 * Matrix.fromBlocks (J * Θ) (J * Γ) 1 (J * Θ) = 0
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      ← Matrix.fromBlocks_zero]
    congr 1
    · simp
    · rw [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_assoc (-Θ) J J,
        ← Matrix.mul_assoc J J Θ, hJ2, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
    · simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg]
      rw [Matrix.mul_assoc Θ J J, ← Matrix.mul_assoc J J Θ, hJ2, Matrix.mul_one,
        Matrix.one_mul, add_neg_cancel]
    · rw [Matrix.mul_zero, add_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc Γ J J,
        Matrix.neg_mul, ← Matrix.mul_assoc J J Γ, hJ2, Matrix.mul_one, Matrix.one_mul,
        add_neg_cancel]
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun r ↦ (NormedSpace.exp (r • Λ))ᵀ * symplecticJBlock J * NormedSpace.exp (r • Λ)) 0 u :=
    fun u ↦ by
      have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Λ u
      have hEt := hasDerivAt_matrix_transpose hE
      rw [Matrix.transpose_mul] at hEt
      have h1 := hasDerivAt_matrix_mul hEt (hasDerivAt_const u (symplecticJBlock J))
      refine (hasDerivAt_matrix_mul h1 hE).congr_deriv ?_
      rw [Matrix.mul_zero, add_zero]
      calc (NormedSpace.exp (u • Λ))ᵀ * Λᵀ * symplecticJBlock J * NormedSpace.exp (u • Λ) +
            (NormedSpace.exp (u • Λ))ᵀ * symplecticJBlock J * (Λ * NormedSpace.exp (u • Λ))
          = (NormedSpace.exp (u • Λ))ᵀ * (Λᵀ * symplecticJBlock J + symplecticJBlock J * Λ) *
              NormedSpace.exp (u • Λ) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hskew, Matrix.mul_zero, Matrix.zero_mul]
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] using is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0

end SymplecticInvariance

/-! ### 3. Block generators, quasi-geodesic curve, derivatives, and joint smoothness -/

section QuasiGeodesicDefs

/-- The initial skew-symmetric cross-Gram matrix $S_0 = X^\top A Z$. -/
def quasiGeodesicS₀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Xᵀ * A * Z

/-- Definitional expansion of `quasiGeodesicS₀`. -/
theorem quasiGeodesicS₀_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicS₀ A X Z = Xᵀ * A * Z := rfl

/-- Simplification lemma for `quasiGeodesicS₀`. -/
@[simp, grind =] theorem quasiGeodesicS₀_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicS₀ A X Z = Xᵀ * A * Z := rfl

/-- The initial symmetric velocity Gram matrix $V_0 = Z^\top A Z$. -/
def quasiGeodesicV₀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Zᵀ * A * Z

/-- Definitional expansion of `quasiGeodesicV₀`. -/
theorem quasiGeodesicV₀_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicV₀ A Z = Zᵀ * A * Z := rfl

/-- Simplification lemma for `quasiGeodesicV₀`. -/
@[simp, grind =] theorem quasiGeodesicV₀_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicV₀ A Z = Zᵀ * A * Z := rfl

/-- The $2k \times 2k$ block generator
$\Psi = \begin{bmatrix} J S_0 & -J V_0 \\ I_k & J S_0 \end{bmatrix}$ for the quasi-geodesic. -/
def quasiGeodesicPsi {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (J * (Xᵀ * A * Z)) (-(J * (Zᵀ * A * Z))) 1 (J * (Xᵀ * A * Z))

/-- Definitional expansion of `quasiGeodesicPsi`. -/
theorem quasiGeodesicPsi_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicPsi A J X Z =
      Matrix.fromBlocks (J * (Xᵀ * A * Z)) (-(J * (Zᵀ * A * Z))) 1 (J * (Xᵀ * A * Z)) := rfl

/-- The explicit quasi-geodesic curve
$Y_\rho(t) = [X \;\; Z] \exp(t \Psi) \begin{bmatrix} I_k \\ 0 \end{bmatrix}
\exp(-t J X^\top A Z)$. -/
noncomputable def quasiGeodesicCurve {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
    Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) 0 *
    NormedSpace.exp (-(t • (J * (Xᵀ * A * Z))))

/-- Definitional expansion of `quasiGeodesicCurve`. -/
theorem quasiGeodesicCurve_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicCurve A J X Z t =
      Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) 0 *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := rfl

/-- The explicit velocity curve
$\dot{Y}_\rho(t) = [X \;\; Z] \exp(t \Psi) \begin{bmatrix} 0 \\ I_k \end{bmatrix}
\exp(-t J X^\top A Z)$. -/
noncomputable def quasiGeodesicVel {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
    Matrix.fromRows 0 (1 : Matrix (Fin k) (Fin k) ℝ) *
    NormedSpace.exp (-(t • (J * (Xᵀ * A * Z))))

/-- Definitional expansion of `quasiGeodesicVel`. -/
theorem quasiGeodesicVel_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicVel A J X Z t =
      Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
        Matrix.fromRows 0 (1 : Matrix (Fin k) (Fin k) ℝ) *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := rfl

/-- The explicit acceleration curve
$\ddot{Y}_\rho(t) = [X \;\; Z] \exp(t \Psi) \begin{bmatrix} -J Z^\top A Z \\ 0 \end{bmatrix}
\exp(-t J X^\top A Z)$. -/
noncomputable def quasiGeodesicAcc {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
    Matrix.fromRows (-(J * (Zᵀ * A * Z))) 0 *
    NormedSpace.exp (-(t • (J * (Xᵀ * A * Z))))

/-- Definitional expansion of `quasiGeodesicAcc`. -/
theorem quasiGeodesicAcc_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicAcc A J X Z t =
      Matrix.fromCols X Z * NormedSpace.exp (t • quasiGeodesicPsi A J X Z) *
        Matrix.fromRows (-(J * (Zᵀ * A * Z))) 0 *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := rfl

/-- At $t = 0$, the quasi-geodesic curve passes through $X$. -/
@[simp] theorem quasiGeodesicCurve_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicCurve A J X Z 0 = X := by
  rw [quasiGeodesicCurve_def, zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero,
    NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
    Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- At $t = 0$, the quasi-geodesic velocity equals $Z$. -/
@[simp] theorem quasiGeodesicVel_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicVel A J X Z 0 = Z := by
  rw [quasiGeodesicVel_def, zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero,
    NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, Matrix.mul_one, zero_add]

/-- At $t = 0$, the quasi-geodesic acceleration equals $-X J (Z^\top A Z)$. -/
theorem quasiGeodesicAcc_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicAcc A J X Z 0 = -(X * J * (Zᵀ * A * Z)) := by
  rw [quasiGeodesicAcc_def, zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero,
    NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- First time derivative of `quasiGeodesicCurve`:
$\frac{d}{dt} Y_\rho(t) = \dot{Y}_\rho(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_quasiGeodesicCurve {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    HasDerivAt (quasiGeodesicCurve A J X Z) (quasiGeodesicVel A J X Z t) t := by
  let S₀ := Xᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  let R10 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ)
  let f : ℝ → Matrix (Fin n) (Fin k) ℝ := fun s ↦
    Matrix.fromCols X Z * NormedSpace.exp (s • Ψ) * R10
  let g : ℝ → Matrix (Fin k) (Fin k) ℝ := fun s ↦ NormedSpace.exp (-(s • (J * S₀)))
  have hf : HasDerivAt f (Matrix.fromCols X Z * (NormedSpace.exp (t • Ψ) * Ψ) * R10) t := by
    have hE := hasDerivAt_exp_smul_const (𝕂 := ℝ) Ψ t
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t (Matrix.fromCols X Z)) hE
    refine (hasDerivAt_matrix_mul h1 (hasDerivAt_const t R10)).congr_deriv ?_
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]; rfl
  have hg : HasDerivAt g ((-(J * S₀)) * g t) t := by
    have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(J * S₀)) t
    refine (hE.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      congrArg NormedSpace.exp (smul_neg u _).symm)).congr_deriv ?_
    rw [smul_neg]; rfl
  refine ((hasDerivAt_matrix_mul hf hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [quasiGeodesicVel_def]
  have h1 : Ψ * R10 = Matrix.fromRows (J * S₀) 1 := by
    change quasiGeodesicPsi A J X Z * Matrix.fromRows 1 0 = _
    rw [quasiGeodesicPsi_def, Matrix.fromBlocks_mul_fromRows]
    simp; rfl
  have h2 : R10 * (-(J * S₀)) = Matrix.fromRows (-(J * S₀)) 0 := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hsum : Matrix.fromRows (J * S₀) (1 : Matrix (Fin k) (Fin k) ℝ) +
      Matrix.fromRows (-(J * S₀)) 0 = Matrix.fromRows 0 1 := by
    ext (i | i) j <;> simp
  calc Matrix.fromCols X Z * (NormedSpace.exp (t • Ψ) * Ψ) * R10 * g t +
        f t * ((-(J * S₀)) * g t)
      = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (Ψ * R10) * g t +
          Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (R10 * (-(J * S₀))) * g t := by
        simp only [f, Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          (Matrix.fromRows (J * S₀) 1 + Matrix.fromRows (-(J * S₀)) 0) * g t := by
        rw [h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          Matrix.fromRows 0 (1 : Matrix (Fin k) (Fin k) ℝ) * g t := by rw [hsum]

/-- Initial velocity of `quasiGeodesicCurve`:
$\left.\frac{d}{dt}\right|_{t=0} Y_\rho(t) = Z$. -/
theorem hasDerivAt_quasiGeodesicCurve_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    HasDerivAt (quasiGeodesicCurve A J X Z) Z 0 := by
  simpa only [quasiGeodesicVel_zero] using hasDerivAt_quasiGeodesicCurve A J X Z 0

open scoped Matrix.Norms.Frobenius in
/-- Second time derivative of `quasiGeodesicCurve`:
$\frac{d}{dt} \dot{Y}_\rho(t) = \ddot{Y}_\rho(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_quasiGeodesicVel {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    HasDerivAt (quasiGeodesicVel A J X Z) (quasiGeodesicAcc A J X Z t) t := by
  let S₀ := Xᵀ * A * Z
  let V₀ := Zᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  let R01 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (0 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)
  let f : ℝ → Matrix (Fin n) (Fin k) ℝ := fun s ↦
    Matrix.fromCols X Z * NormedSpace.exp (s • Ψ) * R01
  let g : ℝ → Matrix (Fin k) (Fin k) ℝ := fun s ↦ NormedSpace.exp (-(s • (J * S₀)))
  have hf : HasDerivAt f (Matrix.fromCols X Z * (NormedSpace.exp (t • Ψ) * Ψ) * R01) t := by
    have hE := hasDerivAt_exp_smul_const (𝕂 := ℝ) Ψ t
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t (Matrix.fromCols X Z)) hE
    refine (hasDerivAt_matrix_mul h1 (hasDerivAt_const t R01)).congr_deriv ?_
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]; rfl
  have hg : HasDerivAt g ((-(J * S₀)) * g t) t := by
    have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(J * S₀)) t
    refine (hE.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      congrArg NormedSpace.exp (smul_neg u _).symm)).congr_deriv ?_
    rw [smul_neg]; rfl
  refine ((hasDerivAt_matrix_mul hf hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [quasiGeodesicAcc_def]
  have h1 : Ψ * R01 = Matrix.fromRows (-(J * V₀)) (J * S₀) := by
    change quasiGeodesicPsi A J X Z * Matrix.fromRows 0 1 = _
    rw [quasiGeodesicPsi_def, Matrix.fromBlocks_mul_fromRows]
    simp; rfl
  have h2 : R01 * (-(J * S₀)) = Matrix.fromRows 0 (-(J * S₀)) := by
    rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
  have hsum : Matrix.fromRows (-(J * V₀)) (J * S₀) + Matrix.fromRows 0 (-(J * S₀)) =
      Matrix.fromRows (-(J * V₀)) 0 := by
    ext (i | i) j <;> simp
  calc Matrix.fromCols X Z * (NormedSpace.exp (t • Ψ) * Ψ) * R01 * g t +
        f t * ((-(J * S₀)) * g t)
      = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (Ψ * R01) * g t +
          Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (R01 * (-(J * S₀))) * g t := by
        simp only [f, Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          (Matrix.fromRows (-(J * V₀)) (J * S₀) + Matrix.fromRows 0 (-(J * S₀))) * g t := by
        rw [h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          Matrix.fromRows (-(J * V₀)) 0 * g t := by rw [hsum]

open scoped Matrix.Norms.Frobenius in
/-- **Joint $C^\infty$ smoothness** of `quasiGeodesicCurve` as a function of $(X, Z, t)$. -/
theorem contDiff_quasiGeodesicCurve {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × ℝ ↦
      quasiGeodesicCurve A J p.1 p.2.1 p.2.2) := by
  have hX : ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × ℝ ↦ p.1) :=
    contDiff_fst
  have hZ : ContDiff ℝ ∞
      (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × ℝ ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞
      (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × ℝ ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hXt := (matrixTransposeCLM (Fin n) (Fin k)).contDiff.comp hX
  have hZt := (matrixTransposeCLM (Fin n) (Fin k)).contDiff.comp hZ
  have hS₀ := contDiff_matrix_mul (contDiff_matrix_mul hXt (contDiff_const (c := A))) hZ
  have hV₀ := contDiff_matrix_mul (contDiff_matrix_mul hZt (contDiff_const (c := A))) hZ
  have hJS₀ := contDiff_matrix_mul (contDiff_const (c := J)) hS₀
  have hJV₀ := (contDiff_matrix_mul (contDiff_const (c := J)) hV₀).neg
  have hPsi := contDiff_matrix_fromBlocks hJS₀ hJV₀
    (contDiff_const (c := (1 : Matrix (Fin k) (Fin k) ℝ))) hJS₀
  have hexpPsi := (NormedSpace.contDiff_exp ℝ).comp (ht.smul hPsi)
  have hexpS := (NormedSpace.contDiff_exp ℝ).comp (ht.smul hJS₀).neg
  have hcols := contDiff_matrix_fromCols hX hZ
  exact contDiff_matrix_mul
    (contDiff_matrix_mul (contDiff_matrix_mul hcols hexpPsi)
      (contDiff_const (c := Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) 0)))
    hexpS

end QuasiGeodesicDefs

/-! ### 4. ODE necessity, conservation laws, and reduction -/

section ODEReduction

section DomainReduction

open scoped Matrix.Norms.Frobenius

private lemma deriv_gram_eq_zero_within {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {Y Y' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {s : Set ℝ} (hsU : UniqueDiffOn ℝ s)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {t : ℝ} (ht : t ∈ s) :
    (Y' t)ᵀ * A * Y t + (Y t)ᵀ * A * Y' t = 0 := by
  have hgram : HasDerivWithinAt (fun u ↦ (Y u)ᵀ * A * Y u)
      ((Y' t)ᵀ * A * Y t + (Y t)ᵀ * A * Y' t) s t := by
    have h1 := hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_transpose (hY' t ht)) (hasDerivWithinAt_const t s A)
    refine (hasDerivWithinAt_matrix_mul h1 (hY' t ht)).congr_deriv ?_
    simp only [Matrix.mul_zero, add_zero]
  have hconst : HasDerivWithinAt (fun u ↦ (Y u)ᵀ * A * Y u) 0 s t :=
    (hasDerivWithinAt_const t s J).congr
      (fun u hu ↦ (IndefiniteStiefel.isIndefiniteStiefel_iff A J _).mp (hY u hu))
      ((IndefiniteStiefel.isIndefiniteStiefel_iff A J _).mp (hY t ht))
  exact (hsU t ht).eq_deriv _ hgram hconst

private lemma second_deriv_gram_eq_zero_within {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {s : Set ℝ} (hsU : UniqueDiffOn ℝ s)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY'' : ∀ t ∈ s, HasDerivWithinAt Y' (Y'' t) s t)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {t : ℝ} (ht : t ∈ s) :
    (Y'' t)ᵀ * A * Y t + 2 • ((Y' t)ᵀ * A * Y' t) + (Y t)ᵀ * A * Y'' t = 0 := by
  have hL : HasDerivWithinAt (fun u ↦ (Y' u)ᵀ * A * Y u)
      ((Y'' t)ᵀ * A * Y t + (Y' t)ᵀ * A * Y' t) s t := by
    have h1 := hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_transpose (hY'' t ht)) (hasDerivWithinAt_const t s A)
    refine (hasDerivWithinAt_matrix_mul h1 (hY' t ht)).congr_deriv ?_
    simp only [Matrix.mul_zero, add_zero]
  have hR : HasDerivWithinAt (fun u ↦ (Y u)ᵀ * A * Y' u)
      ((Y' t)ᵀ * A * Y' t + (Y t)ᵀ * A * Y'' t) s t := by
    have h1 := hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_transpose (hY' t ht)) (hasDerivWithinAt_const t s A)
    refine (hasDerivWithinAt_matrix_mul h1 (hY'' t ht)).congr_deriv ?_
    simp only [Matrix.mul_zero, add_zero]
  have hzero : HasDerivWithinAt (fun u ↦ (Y' u)ᵀ * A * Y u + (Y u)ᵀ * A * Y' u) 0 s t :=
    (hasDerivWithinAt_const t s (0 : Matrix (Fin k) (Fin k) ℝ)).congr
      (fun u hu ↦ deriv_gram_eq_zero_within hsU hY' hY hu)
      (deriv_gram_eq_zero_within hsU hY' hY ht)
  have heq := (hsU t ht).eq_deriv _ (hL.fun_add hR) hzero
  rw [← heq, two_smul]
  abel

private lemma normal_coeff_eq_within {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {U : ℝ → Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} (hsU : UniqueDiffOn ℝ s)
    (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY'' : ∀ t ∈ s, HasDerivWithinAt Y' (Y'' t) s t)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    (hJU : ∀ t ∈ s, (J * U t).IsSymm)
    (hODE : ∀ t ∈ s, Y'' t + Y t * U t = 0)
    {t : ℝ} (ht : t ∈ s) :
    U t = J * ((Y' t)ᵀ * A * Y' t) := by
  have h2 := second_deriv_gram_eq_zero_within hsU hY' hY'' hY ht
  have hY''_eq : Y'' t = -(Y t * U t) := eq_neg_of_add_eq_zero_left (hODE t ht)
  have hYtAY : (Y t)ᵀ * A * Y t = J :=
    (IndefiniteStiefel.isIndefiniteStiefel_iff A J (Y t)).mp (hY t ht)
  have hUtJ : (U t)ᵀ * J = J * U t := by
    calc (U t)ᵀ * J = (U t)ᵀ * Jᵀ := by rw [hJ.eq]
      _ = (J * U t)ᵀ := (Matrix.transpose_mul J (U t)).symm
      _ = J * U t := (hJU t ht).eq
  have h1 : (Y'' t)ᵀ * A * Y t = -(J * U t) := by
    calc (Y'' t)ᵀ * A * Y t = -((U t)ᵀ * ((Y t)ᵀ * A * Y t)) := by
          rw [hY''_eq, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul,
            Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -(J * U t) := by rw [hYtAY, hUtJ]
  have h3 : (Y t)ᵀ * A * Y'' t = -(J * U t) := by
    calc (Y t)ᵀ * A * Y'' t = -(((Y t)ᵀ * A * Y t) * U t) := by
          rw [hY''_eq, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -(J * U t) := by rw [hYtAY]
  rw [h1, h3, two_smul] at h2
  have hJU_eq : J * U t = (Y' t)ᵀ * A * Y' t := by
    ext i j
    have hij := congr_fun (congr_fun h2 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij
    linarith
  calc U t = (J * J) * U t := by rw [hJ2, Matrix.one_mul]
    _ = J * (J * U t) := Matrix.mul_assoc J J (U t)
    _ = J * ((Y' t)ᵀ * A * Y' t) := by rw [hJU_eq]

private lemma gram_vel_isSkew_and_const_within {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hsU : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hA : A.IsSymm) (hJ2 : J * J = 1)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY'' : ∀ t ∈ s, HasDerivWithinAt Y' (Y'' t) s t)
    (hODE : ∀ t ∈ s, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {t : ℝ} (ht : t ∈ s) :
    ((Y t)ᵀ * A * Y' t)ᵀ = -((Y t)ᵀ * A * Y' t) ∧
      (Y t)ᵀ * A * Y' t = (Y 0)ᵀ * A * Y' 0 := by
  have hskew : ((Y t)ᵀ * A * Y' t)ᵀ = -((Y t)ᵀ * A * Y' t) := by
    have h1 := deriv_gram_eq_zero_within hsU hY' hY ht
    calc ((Y t)ᵀ * A * Y' t)ᵀ = (Y' t)ᵀ * A * Y t := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
      _ = -((Y t)ᵀ * A * Y' t) := eq_neg_of_add_eq_zero_left h1
  have hSderiv : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ (Y r)ᵀ * A * Y' r) 0 s u := fun u hu ↦ by
    have h1 := hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_transpose (hY' u hu)) (hasDerivWithinAt_const u s A)
    refine (hasDerivWithinAt_matrix_mul h1 (hY'' u hu)).congr_deriv ?_
    have hY''_eq : Y'' u = -(Y u * J * ((Y' u)ᵀ * A * Y' u)) :=
      eq_neg_of_add_eq_zero_left (hODE u hu)
    have hYuAYu : (Y u)ᵀ * A * Y u = J :=
      (IndefiniteStiefel.isIndefiniteStiefel_iff A J (Y u)).mp (hY u hu)
    rw [Matrix.mul_zero, add_zero, hY''_eq]
    calc (Y' u)ᵀ * A * Y' u + (Y u)ᵀ * A * -(Y u * J * ((Y' u)ᵀ * A * Y' u))
        = (Y' u)ᵀ * A * Y' u - ((Y u)ᵀ * A * Y u * J) * ((Y' u)ᵀ * A * Y' u) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
      _ = (Y' u)ᵀ * A * Y' u - (J * J) * ((Y' u)ᵀ * A * Y' u) := by rw [hYuAYu]
      _ = 0 := by rw [hJ2, Matrix.one_mul, sub_self]
  exact ⟨hskew, eq_at_zero_of_hasDerivWithinAt_zero hs hsU h0 hSderiv ht⟩

private lemma hasDerivWithinAt_vel_gram_within {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hsU : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY'' : ∀ t ∈ s, HasDerivWithinAt Y' (Y'' t) s t)
    (hODE : ∀ t ∈ s, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {t : ℝ} (ht : t ∈ s) :
    let S₀ := (Y 0)ᵀ * A * Y' 0
    HasDerivWithinAt (fun r ↦ (Y' r)ᵀ * A * Y' r)
      (S₀ * J * ((Y' t)ᵀ * A * Y' t) - ((Y' t)ᵀ * A * Y' t) * J * S₀) s t := by
  intro S₀
  have h1 := hasDerivWithinAt_matrix_mul
    (hasDerivWithinAt_matrix_transpose (hY'' t ht)) (hasDerivWithinAt_const t s A)
  refine (hasDerivWithinAt_matrix_mul h1 (hY'' t ht)).congr_deriv ?_
  have hY''_eq : Y'' t = -(Y t * J * ((Y' t)ᵀ * A * Y' t)) :=
    eq_neg_of_add_eq_zero_left (hODE t ht)
  have hV_symm : ((Y' t)ᵀ * A * Y' t)ᵀ = (Y' t)ᵀ * A * Y' t := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have ⟨hSt_skew, hSt_const⟩ :=
    gram_vel_isSkew_and_const_within hs hsU h0 hA hJ2 hY' hY'' hODE hY ht
  have hY'tAYt : (Y' t)ᵀ * A * Y t = -S₀ := by
    calc (Y' t)ᵀ * A * Y t = ((Y t)ᵀ * A * Y' t)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
      _ = -((Y t)ᵀ * A * Y' t) := hSt_skew
      _ = -S₀ := by rw [hSt_const]
  rw [Matrix.mul_zero, add_zero, hY''_eq]
  calc (-(Y t * J * ((Y' t)ᵀ * A * Y' t)))ᵀ * A * Y' t +
        (Y' t)ᵀ * A * -(Y t * J * ((Y' t)ᵀ * A * Y' t))
      = -(((Y' t)ᵀ * A * Y' t)ᵀ * Jᵀ * ((Y t)ᵀ * A * Y' t)) -
          ((Y' t)ᵀ * A * Y t) * J * ((Y' t)ᵀ * A * Y' t) := by
        simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc, sub_eq_add_neg]
    _ = -(((Y' t)ᵀ * A * Y' t) * J * S₀) - (-S₀) * J * ((Y' t)ᵀ * A * Y' t) := by
        rw [hV_symm, hJ.eq, hSt_const, hY'tAYt]
    _ = S₀ * J * ((Y' t)ᵀ * A * Y' t) - ((Y' t)ᵀ * A * Y' t) * J * S₀ := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel

private lemma eq_exp_mul_exp_within {k : ℕ} {J S₀ : Matrix (Fin k) (Fin k) ℝ}
    {V : ℝ → Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hsU : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hS₀ : S₀ᵀ = -S₀)
    (hV : ∀ t ∈ s, HasDerivWithinAt V (S₀ * J * V t - V t * J * S₀) s t)
    {t : ℝ} (ht : t ∈ s) :
    V t = NormedSpace.exp (-(t • (S₀ᵀ * J))) * V 0 * NormedSpace.exp (-(t • (J * S₀))) := by
  let W : ℝ → Matrix (Fin k) (Fin k) ℝ := fun u ↦
    NormedSpace.exp (-(u • (S₀ * J))) * V u * NormedSpace.exp (u • (J * S₀))
  have hWderiv : ∀ u ∈ s, HasDerivWithinAt W 0 s u := fun u hu ↦ by
    have hL : HasDerivWithinAt (fun r ↦ NormedSpace.exp (-(r • (S₀ * J))))
        (NormedSpace.exp (-(u • (S₀ * J))) * (-(S₀ * J))) s u := by
      have hE := matrix_hasDerivWithinAt
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(S₀ * J)) u) (s := s)
      refine (hE.congr (fun r _ ↦ congrArg NormedSpace.exp (smul_neg r _).symm)
        (congrArg NormedSpace.exp (smul_neg u _).symm)).congr_deriv ?_
      rw [smul_neg]; rfl
    have hR := matrix_hasDerivWithinAt (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (J * S₀) u) (s := s)
    refine (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_mul hL (hV u hu)) hR).congr_deriv
      ?_
    calc (NormedSpace.exp (-(u • (S₀ * J))) * -(S₀ * J) * V u +
            NormedSpace.exp (-(u • (S₀ * J))) * (S₀ * J * V u - V u * J * S₀)) *
            NormedSpace.exp (u • (J * S₀)) +
          NormedSpace.exp (-(u • (S₀ * J))) * V u * ((J * S₀) * NormedSpace.exp (u • (J * S₀)))
        = NormedSpace.exp (-(u • (S₀ * J))) *
            (-(S₀ * J * V u) + (S₀ * J * V u - V u * J * S₀) + V u * J * S₀) *
            NormedSpace.exp (u • (J * S₀)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by
          have hzero : -(S₀ * J * V u) + (S₀ * J * V u - V u * J * S₀) + V u * J * S₀ = 0 := by
            abel
          rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  have hWt := eq_at_zero_of_hasDerivWithinAt_zero hs hsU h0 hWderiv ht
  simp only [W, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at hWt
  have hcL : NormedSpace.exp (t • (S₀ * J)) * NormedSpace.exp (-(t • (S₀ * J))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (S₀ * J))).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hcR : NormedSpace.exp (t • (J * S₀)) * NormedSpace.exp (-(t • (J * S₀))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (J * S₀))).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hS₀t : -(t • (S₀ᵀ * J)) = t • (S₀ * J) := by
    rw [hS₀, Matrix.neg_mul, smul_neg, neg_neg]
  rw [hS₀t]
  calc V t = (NormedSpace.exp (t • (S₀ * J)) * NormedSpace.exp (-(t • (S₀ * J)))) * V t *
          (NormedSpace.exp (t • (J * S₀)) * NormedSpace.exp (-(t • (J * S₀)))) := by
        rw [hcL, hcR, Matrix.one_mul, Matrix.mul_one]
    _ = NormedSpace.exp (t • (S₀ * J)) *
          (NormedSpace.exp (-(t • (S₀ * J))) * V t * NormedSpace.exp (t • (J * S₀))) *
          NormedSpace.exp (-(t • (J * S₀))) := by
        simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • (S₀ * J)) * V 0 * NormedSpace.exp (-(t • (J * S₀))) := by rw [hWt]

end DomainReduction

/-- **First-order Gram derivative identity.** Differentiating $Y(t)^\top A Y(t) = J$ yields
$\dot{Y}(t)^\top A Y(t) + Y(t)^\top A \dot{Y}(t) = 0$. -/
theorem deriv_gram_eq_zero_of_isIndefiniteStiefel {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {Y Y' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    (Y' t)ᵀ * A * Y t + (Y t)ᵀ * A * Y' t = 0 :=
  deriv_gram_eq_zero_within uniqueDiffOn_univ (fun u _ ↦ matrix_hasDerivWithinAt (hY' u))
    (fun u _ ↦ hY u) (Set.mem_univ t)

/-- Along any differentiable curve in $\mathrm{iSt}_{A, J}(k, n)$, the velocity $\dot{Y}(t)$ lies
in $T_{Y(t)} \mathrm{iSt}_{A, J}(k, n)$. -/
theorem vel_mem_tangentSpaceSubmodule_of_isIndefiniteStiefel {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {Y Y' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    Y' t ∈ IndefiniteStiefel.tangentSpaceSubmodule A (Y t) :=
  (IndefiniteStiefel.mem_tangentSpaceSubmodule_iff).2
    (deriv_gram_eq_zero_of_isIndefiniteStiefel hY' hY t)

/-- **Second-order Gram derivative identity.** Differentiating $Y(t)^\top A Y(t) = J$ twice
yields $\ddot{Y}(t)^\top A Y(t) + 2 \dot{Y}(t)^\top A \dot{Y}(t) + Y(t)^\top A \ddot{Y}(t) = 0$. -/
theorem second_deriv_gram_eq_zero_of_isIndefiniteStiefel {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    (Y'' t)ᵀ * A * Y t + 2 • ((Y' t)ᵀ * A * Y' t) + (Y t)ᵀ * A * Y'' t = 0 :=
  second_deriv_gram_eq_zero_within uniqueDiffOn_univ (fun u _ ↦ matrix_hasDerivWithinAt (hY' u))
    (fun u _ ↦ matrix_hasDerivWithinAt (hY'' u)) (fun u _ ↦ hY u) (Set.mem_univ t)

/-- **Normal multiplier identification.** Any curve in $\mathrm{iSt}_{A, J}(k, n)$ solving
$\ddot{Y}(t) + Y(t) U(t) = 0$ with $J U(t)$ symmetric necessarily satisfies
$U(t) = J \dot{Y}(t)^\top A \dot{Y}(t)$. -/
theorem normal_coeff_eq_of_quasiGeodesicODE {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {U : ℝ → Matrix (Fin k) (Fin k) ℝ} (hJU : ∀ t, (J * U t).IsSymm)
    (hODE : ∀ t, Y'' t + Y t * U t = 0) (t : ℝ) :
    U t = J * ((Y' t)ᵀ * A * Y' t) :=
  normal_coeff_eq_within uniqueDiffOn_univ hJ hJ2 (fun u _ ↦ matrix_hasDerivWithinAt (hY' u))
    (fun u _ ↦ matrix_hasDerivWithinAt (hY'' u)) (fun u _ ↦ hY u) (fun u _ ↦ hJU u)
    (fun u _ ↦ hODE u) (Set.mem_univ t)

/-- **Reduced quasi-geodesic ODE.** Substituting $U(t) = J \dot{Y}(t)^\top A \dot{Y}(t)$ turns
$\ddot{Y}(t) + Y(t) U(t) = 0$ into $\ddot{Y}(t) + Y(t) J (\dot{Y}(t)^\top A \dot{Y}(t)) = 0$. -/
theorem quasiGeodesicODE_of_normal_accel {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    {U : ℝ → Matrix (Fin k) (Fin k) ℝ} (hJU : ∀ t, (J * U t).IsSymm)
    (hODE : ∀ t, Y'' t + Y t * U t = 0) (t : ℝ) :
    Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0 := by
  have hU := normal_coeff_eq_of_quasiGeodesicODE hJ hJ2 hY' hY'' hY hJU hODE t
  simpa only [hU, Matrix.mul_assoc] using hODE t

/-- **Skew-symmetry and conservation of $S(t) = Y(t)^\top A \dot{Y}(t)$.** Along any solution of
the reduced quasi-geodesic ODE in $\mathrm{iSt}_{A, J}(k, n)$, $S(t)$ is skew-symmetric and
constant in $t$. -/
theorem gram_vel_isSkew_and_const_of_quasiGeodesicODE {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ2 : J * J = 1)
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hODE : ∀ t, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    ((Y t)ᵀ * A * Y' t)ᵀ = -((Y t)ᵀ * A * Y' t) ∧
      (Y t)ᵀ * A * Y' t = (Y 0)ᵀ * A * Y' 0 :=
  gram_vel_isSkew_and_const_within convex_univ uniqueDiffOn_univ (Set.mem_univ 0) hA hJ2
    (fun u _ ↦ matrix_hasDerivWithinAt (hY' u)) (fun u _ ↦ matrix_hasDerivWithinAt (hY'' u))
    (fun u _ ↦ hODE u) (fun u _ ↦ hY u) (Set.mem_univ t)

/-- **Differential equation for $V(t) = \dot{Y}(t)^\top A \dot{Y}(t)$.** Along any solution of the
reduced quasi-geodesic ODE in $\mathrm{iSt}_{A, J}(k, n)$, $V$ satisfies
$\dot{V}(t) = S_0 J V(t) - V(t) J S_0$ with $S_0 = Y(0)^\top A \dot{Y}(0)$. -/
theorem hasDerivAt_vel_gram_of_quasiGeodesicODE {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hODE : ∀ t, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    let S₀ := (Y 0)ᵀ * A * Y' 0
    HasDerivAt (fun r ↦ (Y' r)ᵀ * A * Y' r)
      (S₀ * J * ((Y' t)ᵀ * A * Y' t) - ((Y' t)ᵀ * A * Y' t) * J * S₀) t :=
  matrix_hasDerivAt_of_univ <|
    hasDerivWithinAt_vel_gram_within convex_univ uniqueDiffOn_univ (Set.mem_univ 0) hA hJ hJ2
      (fun u _ ↦ matrix_hasDerivWithinAt (hY' u)) (fun u _ ↦ matrix_hasDerivWithinAt (hY'' u))
      (fun u _ ↦ hODE u) (fun u _ ↦ hY u) (Set.mem_univ t)

/-- **Closed-form uniqueness for $\dot{V} = S_0 J V - V J S_0$.** For skew-symmetric $S_0$, any
solution $V$ satisfies $V(t) = \exp(-t S_0^\top J) V(0) \exp(-t J S_0)$ for all
$t \in \mathbb{R}$. -/
theorem eq_exp_mul_exp_of_hasDerivAt_comm_skew {k : ℕ}
    {J S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀ᵀ = -S₀)
    {V : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hV : ∀ t, HasDerivAt V (S₀ * J * V t - V t * J * S₀) t) (t : ℝ) :
    V t = NormedSpace.exp (-(t • (S₀ᵀ * J))) * V 0 * NormedSpace.exp (-(t • (J * S₀))) :=
  eq_exp_mul_exp_within convex_univ uniqueDiffOn_univ (Set.mem_univ 0) hS₀
    (fun u _ ↦ matrix_hasDerivWithinAt (hV u)) (Set.mem_univ t)

/-- **Explicit formula for $\dot{Y}(t)^\top A \dot{Y}(t)$ along a quasi-geodesic ODE solution.** -/
theorem vel_gram_eq_of_quasiGeodesicODE {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hODE : ∀ t, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t)) (t : ℝ) :
    let S₀ := (Y 0)ᵀ * A * Y' 0
    let V₀ := (Y' 0)ᵀ * A * Y' 0
    (Y' t)ᵀ * A * Y' t =
      NormedSpace.exp (-(t • (S₀ᵀ * J))) * V₀ * NormedSpace.exp (-(t • (J * S₀))) :=
  eq_exp_mul_exp_of_hasDerivAt_comm_skew
    (gram_vel_isSkew_and_const_of_quasiGeodesicODE hA hJ2 hY' hY'' hODE hY 0).1
    (hasDerivAt_vel_gram_of_quasiGeodesicODE hA hJ hJ2 hY' hY'' hODE hY) t

end ODEReduction

/-! ### 5. Explicit global solution, global feasibility, and uniqueness -/

section ExplicitSolution

private lemma tangent_cross_gram_skew {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) :
    (Xᵀ * A * Z)ᵀ = -(Xᵀ * A * Z) := by
  have hZ' : Zᵀ * A * X + Xᵀ * A * Z = 0 :=
    (IndefiniteStiefel.mem_tangentSpaceSubmodule_iff).mp hZ
  calc (Xᵀ * A * Z)ᵀ = Zᵀ * A * X := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
    _ = -(Xᵀ * A * Z) := eq_neg_of_add_eq_zero_left hZ'

private lemma conjugated_gram_block_eq {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ2 : J * J = 1) {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    (NormedSpace.exp (t • quasiGeodesicPsi A J X Z))ᵀ *
        ((Matrix.fromCols X Z)ᵀ * A * Matrix.fromCols X Z) *
        NormedSpace.exp (t • quasiGeodesicPsi A J X Z) =
      Matrix.fromBlocks J (Xᵀ * A * Z) (-(Xᵀ * A * Z)) (Zᵀ * A * Z) := by
  let S₀ := Xᵀ * A * Z
  let V₀ := Zᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  have hXeq : Xᵀ * A * X = J := (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX
  have hS₀_skew : S₀ᵀ = -S₀ := tangent_cross_gram_skew hA hZ
  have hV₀_symm : V₀.IsSymm := by
    simp only [V₀, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hGram : (Matrix.fromCols X Z)ᵀ * A * Matrix.fromCols X Z =
      Matrix.fromBlocks J S₀ (-S₀) V₀ := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    have hZX : Zᵀ * A * X = -S₀ := by
      rw [← hS₀_skew]
      simp only [S₀, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
    rw [hXeq, hZX]
  have hJΨ : symplecticJBlock J * Ψ = Matrix.fromBlocks J S₀ (-S₀) V₀ := by
    change symplecticJBlock J * quasiGeodesicPsi A J X Z = _
    rw [symplecticJBlock_def, quasiGeodesicPsi_def, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, hJ2, Matrix.one_mul]
    · rw [Matrix.zero_mul, add_zero, Matrix.neg_mul, ← Matrix.mul_assoc, hJ2, Matrix.one_mul]
    · rw [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
        hJ2, Matrix.one_mul]
  have hPsi_eq : Ψ = Matrix.fromBlocks (J * S₀) (J * (-V₀)) 1 (J * S₀) := by
    change quasiGeodesicPsi A J X Z = _
    rw [quasiGeodesicPsi_def, Matrix.mul_neg]
  have hJ_symm : J.IsSymm := by
    calc Jᵀ = (Xᵀ * A * X)ᵀ := by rw [hXeq]
      _ = Xᵀ * A * X := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
      _ = J := hXeq
  have hinv := invariance_exp hJ_symm hJ2 hS₀_skew hV₀_symm.neg t
  rw [← hPsi_eq] at hinv
  have hcomm : Commute Ψ (NormedSpace.exp (t • Ψ)) :=
    open scoped Matrix.Norms.Frobenius in ((Commute.refl Ψ).smul_right t).exp_right
  calc (NormedSpace.exp (t • Ψ))ᵀ * ((Matrix.fromCols X Z)ᵀ * A * Matrix.fromCols X Z) *
          NormedSpace.exp (t • Ψ)
      = (NormedSpace.exp (t • Ψ))ᵀ * (symplecticJBlock J * Ψ) * NormedSpace.exp (t • Ψ) := by
        rw [hGram, hJΨ]
    _ = ((NormedSpace.exp (t • Ψ))ᵀ * symplecticJBlock J * NormedSpace.exp (t • Ψ)) * Ψ := by
        simp only [Matrix.mul_assoc, hcomm.eq]
    _ = symplecticJBlock J * Ψ := by rw [hinv]
    _ = Matrix.fromBlocks J S₀ (-S₀) V₀ := hJΨ

/-- **Global feasibility on $\mathrm{iSt}_{A, J}(k, n)$.** For symmetric $A$, symmetric
involutory $J$, $X \in \mathrm{iSt}_{A, J}(k, n)$, and $Z \in T_X \mathrm{iSt}_{A, J}(k, n)$, the
quasi-geodesic curve satisfies $Y_\rho(t) \in \mathrm{iSt}_{A, J}(k, n)$ for all $t \in \mathbb{R}$
(in particular for all $t \ge 0$). -/
theorem isIndefiniteStiefel_quasiGeodesicCurve {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    IndefiniteStiefel.IsIndefiniteStiefel A J (quasiGeodesicCurve A J X Z t) := by
  let S₀ := Xᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  let R10 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ)
  have hS₀_skew : S₀ᵀ = -S₀ := tangent_cross_gram_skew hA hZ
  have hconj := transpose_exp_neg_smul_eq_conj hJ hJ2 hS₀_skew t
  have hmid := conjugated_gram_block_eq hA hJ2 hX hZ t
  have hR10 : R10ᵀ * Matrix.fromBlocks J S₀ (-S₀) (Zᵀ * A * Z) * R10 = J := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp
  have hcancel : NormedSpace.exp (t • (J * S₀)) * NormedSpace.exp (-(t • (J * S₀))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (J * S₀))).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  rw [IndefiniteStiefel.isIndefiniteStiefel_iff, quasiGeodesicCurve_def]
  calc (Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
          NormedSpace.exp (-(t • (J * S₀))))ᵀ * A *
        (Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
          NormedSpace.exp (-(t • (J * S₀))))
      = (NormedSpace.exp (-(t • (J * S₀))))ᵀ *
          (R10ᵀ * ((NormedSpace.exp (t • Ψ))ᵀ *
            ((Matrix.fromCols X Z)ᵀ * A * Matrix.fromCols X Z) *
            NormedSpace.exp (t • Ψ)) * R10) *
          NormedSpace.exp (-(t • (J * S₀))) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (NormedSpace.exp (-(t • (J * S₀))))ᵀ * J * NormedSpace.exp (-(t • (J * S₀))) := by
        rw [hmid, hR10]
    _ = (J * NormedSpace.exp (t • (J * S₀)) * J) * J * NormedSpace.exp (-(t • (J * S₀))) := by
        rw [hconj]
    _ = J * (NormedSpace.exp (t • (J * S₀)) * NormedSpace.exp (-(t • (J * S₀)))) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc J J, hJ2, Matrix.one_mul]
    _ = J := by rw [hcancel, Matrix.mul_one]

/-- Set-membership version of `isIndefiniteStiefel_quasiGeodesicCurve`. -/
theorem quasiGeodesicCurve_mem_indefiniteStiefelSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X ∈ IndefiniteStiefel.indefiniteStiefelSet A J)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    quasiGeodesicCurve A J X Z t ∈ IndefiniteStiefel.indefiniteStiefelSet A J :=
  isIndefiniteStiefel_quasiGeodesicCurve hA hJ hJ2 hX hZ t

/-- Velocity Gram identity along `quasiGeodesicCurve`:
$\dot{Y}_\rho(t)^\top A \dot{Y}_\rho(t) = \exp(-t S_0^\top J) V_0 \exp(-t J S_0)$. -/
theorem quasiGeodesicVel_gram_eq {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    (quasiGeodesicVel A J X Z t)ᵀ * A * quasiGeodesicVel A J X Z t =
      NormedSpace.exp (-(t • ((Xᵀ * A * Z)ᵀ * J))) * (Zᵀ * A * Z) *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
  let S₀ := Xᵀ * A * Z
  let V₀ := Zᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  let R01 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (0 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hmid := conjugated_gram_block_eq hA hJ2 hX hZ t
  have hR01 : R01ᵀ * Matrix.fromBlocks J S₀ (-S₀) V₀ * R01 = V₀ := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp [V₀]
  have htr : (NormedSpace.exp (-(t • (J * S₀))))ᵀ = NormedSpace.exp (-(t • (S₀ᵀ * J))) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_mul, hJ.eq]
  rw [quasiGeodesicVel_def]
  calc (Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R01 *
          NormedSpace.exp (-(t • (J * S₀))))ᵀ * A *
        (Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R01 *
          NormedSpace.exp (-(t • (J * S₀))))
      = (NormedSpace.exp (-(t • (J * S₀))))ᵀ *
          (R01ᵀ * ((NormedSpace.exp (t • Ψ))ᵀ *
            ((Matrix.fromCols X Z)ᵀ * A * Matrix.fromCols X Z) *
            NormedSpace.exp (t • Ψ)) * R01) *
          NormedSpace.exp (-(t • (J * S₀))) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (NormedSpace.exp (-(t • (J * S₀))))ᵀ * V₀ * NormedSpace.exp (-(t • (J * S₀))) := by
        rw [hmid, hR01]
    _ = NormedSpace.exp (-(t • (S₀ᵀ * J))) * V₀ * NormedSpace.exp (-(t • (J * S₀))) := by
        rw [htr]

/-- **Explicit global ODE solution.** The curve $Y_\rho(t)$ solves
$\ddot{Y}_\rho(t) + Y_\rho(t) J (\dot{Y}_\rho(t)^\top A \dot{Y}_\rho(t)) = 0$ for all
$t \in \mathbb{R}$. -/
theorem quasiGeodesicCurve_ode {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    quasiGeodesicAcc A J X Z t +
        quasiGeodesicCurve A J X Z t * J *
          ((quasiGeodesicVel A J X Z t)ᵀ * A * quasiGeodesicVel A J X Z t) = 0 := by
  let S₀ := Xᵀ * A * Z
  let V₀ := Zᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  let R10 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ)
  have hS₀_skew : S₀ᵀ = -S₀ := tangent_cross_gram_skew hA hZ
  have htr : (NormedSpace.exp (-(t • (J * S₀))))ᵀ = NormedSpace.exp (-(t • (S₀ᵀ * J))) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_mul, hJ.eq]
  have hconj : NormedSpace.exp (-(t • (S₀ᵀ * J))) = J * NormedSpace.exp (t • (J * S₀)) * J := by
    rw [← htr]
    exact transpose_exp_neg_smul_eq_conj hJ hJ2 hS₀_skew t
  have hcancel : NormedSpace.exp (-(t • (J * S₀))) * NormedSpace.exp (t • (J * S₀)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (J * S₀))).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  let R0' : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (J * V₀) (0 : Matrix (Fin k) (Fin k) ℝ)
  have hrhs : quasiGeodesicCurve A J X Z t * J *
      ((quasiGeodesicVel A J X Z t)ᵀ * A * quasiGeodesicVel A J X Z t) =
      Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R0' *
        NormedSpace.exp (-(t • (J * S₀))) := by
    rw [quasiGeodesicVel_gram_eq hA hJ hJ2 hX hZ t, quasiGeodesicCurve_def]
    calc Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
            NormedSpace.exp (-(t • (J * S₀))) * J *
            (NormedSpace.exp (-(t • (S₀ᵀ * J))) * V₀ * NormedSpace.exp (-(t • (J * S₀))))
        = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
            (NormedSpace.exp (-(t • (J * S₀))) * (J * J) * NormedSpace.exp (t • (J * S₀))) *
            (J * V₀) * NormedSpace.exp (-(t • (J * S₀))) := by
          rw [hconj]; simp only [Matrix.mul_assoc]
      _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (R10 * (J * V₀)) *
            NormedSpace.exp (-(t • (J * S₀))) := by
          rw [hJ2, Matrix.mul_one, hcancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R0' *
            NormedSpace.exp (-(t • (J * S₀))) := by
          change _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * Matrix.fromRows (J * V₀) 0 *
            NormedSpace.exp (-(t • (J * S₀)))
          rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [hrhs, quasiGeodesicAcc_def]
  have hsum : Matrix.fromRows (-(J * V₀)) (0 : Matrix (Fin k) (Fin k) ℝ) + R0' = 0 := by
    ext (i | i) j <;> simp [R0']
  calc Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          Matrix.fromRows (-(J * V₀)) (0 : Matrix (Fin k) (Fin k) ℝ) *
          NormedSpace.exp (-(t • (J * S₀))) +
        Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R0' *
          NormedSpace.exp (-(t • (J * S₀)))
      = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) *
          (Matrix.fromRows (-(J * V₀)) (0 : Matrix (Fin k) (Fin k) ℝ) + R0') *
          NormedSpace.exp (-(t • (J * S₀))) := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]

/-- The velocity $\dot{Y}_\rho(t)$ belongs to $T_{Y_\rho(t)} \mathrm{iSt}_{A, J}(k, n)$ for
every $t \in \mathbb{R}$. -/
theorem quasiGeodesicVel_mem_tangentSpaceSubmodule {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) (t : ℝ) :
    quasiGeodesicVel A J X Z t ∈
      IndefiniteStiefel.tangentSpaceSubmodule A (quasiGeodesicCurve A J X Z t) :=
  vel_mem_tangentSpaceSubmodule_of_isIndefiniteStiefel (hasDerivAt_quasiGeodesicCurve A J X Z)
    (isIndefiniteStiefel_quasiGeodesicCurve hA hJ hJ2 hX hZ) t

section Uniqueness

open scoped Matrix.Norms.Frobenius

private lemma eq_quasiGeodesicCurve_within {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hsU : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hY' : ∀ t ∈ s, HasDerivWithinAt Y (Y' t) s t)
    (hY'' : ∀ t ∈ s, HasDerivWithinAt Y' (Y'' t) s t)
    (hODE : ∀ t ∈ s, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t ∈ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    (hY0 : Y 0 = X) (hY'0 : Y' 0 = Z) {t : ℝ} (ht : t ∈ s) :
    Y t = quasiGeodesicCurve A J X Z t := by
  let S₀ := Xᵀ * A * Z
  let V₀ := Zᵀ * A * Z
  let Ψ := quasiGeodesicPsi A J X Z
  have hS₀_skew : S₀ᵀ = -S₀ := by
    have h0' := (gram_vel_isSkew_and_const_within hs hsU h0 hA hJ2 hY' hY'' hODE hY h0).1
    simpa only [S₀, hY0, hY'0] using h0'
  have hV : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ (Y' r)ᵀ * A * Y' r)
      (S₀ * J * ((Y' u)ᵀ * A * Y' u) - ((Y' u)ᵀ * A * Y' u) * J * S₀) s u := fun u hu ↦ by
    simpa only [S₀, hY0, hY'0] using
      hasDerivWithinAt_vel_gram_within hs hsU h0 hA hJ hJ2 hY' hY'' hODE hY hu
  have hV_eq : ∀ u ∈ s, (Y' u)ᵀ * A * Y' u =
      NormedSpace.exp (-(u • (S₀ᵀ * J))) * V₀ * NormedSpace.exp (-(u • (J * S₀))) := fun u hu ↦ by
    simpa only [V₀, hY'0] using eq_exp_mul_exp_within hs hsU h0 hS₀_skew hV hu
  let W : ℝ → Matrix (Fin n) (Fin k ⊕ Fin k) ℝ := fun u ↦
    Matrix.fromCols (Y u * NormedSpace.exp (u • (J * S₀)))
      (Y' u * NormedSpace.exp (u • (J * S₀)))
  have hW_deriv : ∀ u ∈ s, HasDerivWithinAt W (W u * Ψ) s u := fun u hu ↦ by
    have hE := matrix_hasDerivWithinAt (hasDerivAt_exp_smul_const (𝕂 := ℝ) (J * S₀) u) (s := s)
    have h1 : HasDerivWithinAt (fun r ↦ Y r * NormedSpace.exp (r • (J * S₀)))
        (Y' u * NormedSpace.exp (u • (J * S₀)) +
          Y u * NormedSpace.exp (u • (J * S₀)) * (J * S₀)) s u := by
      refine (hasDerivWithinAt_matrix_mul (hY' u hu) hE).congr_deriv ?_
      simp only [Matrix.mul_assoc]; rfl
    have hJV_eq : J * ((Y' u)ᵀ * A * Y' u) * NormedSpace.exp (u • (J * S₀)) =
        NormedSpace.exp (u • (J * S₀)) * (J * V₀) := by
      have hconj : J * NormedSpace.exp (-(u • (S₀ᵀ * J))) =
          NormedSpace.exp (u • (J * S₀)) * J := by
        have htr : (NormedSpace.exp (-(u • (J * S₀))))ᵀ = NormedSpace.exp (-(u • (S₀ᵀ * J))) := by
          rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
            Matrix.transpose_mul, hJ.eq]
        rw [← htr, transpose_exp_neg_smul_eq_conj hJ hJ2 hS₀_skew u]
        simp only [← Matrix.mul_assoc, hJ2, Matrix.one_mul]
      have hcancel : NormedSpace.exp (-(u • (J * S₀))) * NormedSpace.exp (u • (J * S₀)) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (u • (J * S₀))).neg_left,
          neg_add_cancel, NormedSpace.exp_zero]
      calc J * ((Y' u)ᵀ * A * Y' u) * NormedSpace.exp (u • (J * S₀))
          = (J * NormedSpace.exp (-(u • (S₀ᵀ * J)))) * V₀ *
              (NormedSpace.exp (-(u • (J * S₀))) * NormedSpace.exp (u • (J * S₀))) := by
            rw [hV_eq u hu]; simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (u • (J * S₀)) * (J * V₀) := by
            rw [hconj, hcancel, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : HasDerivWithinAt (fun r ↦ Y' r * NormedSpace.exp (r • (J * S₀)))
        (-(Y u * NormedSpace.exp (u • (J * S₀)) * (J * V₀)) +
          Y' u * NormedSpace.exp (u • (J * S₀)) * (J * S₀)) s u := by
      refine (hasDerivWithinAt_matrix_mul (hY'' u hu) hE).congr_deriv ?_
      have hY''_eq : Y'' u = -(Y u * J * ((Y' u)ᵀ * A * Y' u)) :=
        eq_neg_of_add_eq_zero_left (hODE u hu)
      rw [hY''_eq]
      calc -(Y u * J * ((Y' u)ᵀ * A * Y' u)) * NormedSpace.exp (u • (J * S₀)) +
            Y' u * (NormedSpace.exp (u • (J * S₀)) * (J * S₀))
          = -(Y u * (J * ((Y' u)ᵀ * A * Y' u) * NormedSpace.exp (u • (J * S₀)))) +
              Y' u * NormedSpace.exp (u • (J * S₀)) * (J * S₀) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Y u * NormedSpace.exp (u • (J * S₀)) * (J * V₀)) +
              Y' u * NormedSpace.exp (u • (J * S₀)) * (J * S₀) := by
            rw [hJV_eq]; simp only [Matrix.mul_assoc]
    refine (hasDerivWithinAt_matrix_fromCols h1 h2).congr_deriv ?_
    change _ = W u * quasiGeodesicPsi A J X Z
    rw [quasiGeodesicPsi_def, Matrix.fromCols_mul_fromBlocks]
    congr 1
    · rw [Matrix.mul_one, add_comm]
    · simp only [Matrix.mul_neg]; rfl
  let Q : ℝ → Matrix (Fin n) (Fin k ⊕ Fin k) ℝ := fun u ↦ W u * NormedSpace.exp (-(u • Ψ))
  have hQ_deriv : ∀ u ∈ s, HasDerivWithinAt Q 0 s u := fun u hu ↦ by
    have hE := matrix_hasDerivWithinAt (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Ψ) u) (s := s)
    have hE' : HasDerivWithinAt (fun r ↦ NormedSpace.exp (-(r • Ψ)))
        ((-Ψ) * NormedSpace.exp (-(u • Ψ))) s u := by
      refine (hE.congr (fun r _ ↦ congrArg NormedSpace.exp (smul_neg r _).symm)
        (congrArg NormedSpace.exp (smul_neg u _).symm)).congr_deriv ?_
      rw [smul_neg]; rfl
    refine (hasDerivWithinAt_matrix_mul (hW_deriv u hu) hE').congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hQt := eq_at_zero_of_hasDerivWithinAt_zero hs hsU h0 hQ_deriv ht
  have hQ0 : Q 0 = Matrix.fromCols X Z := by
    simp only [Q, W, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one, hY0, hY'0]
  have hWt : W t = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) := by
    have hcancel : NormedSpace.exp (-(t • Ψ)) * NormedSpace.exp (t • Ψ) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Ψ)).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    calc W t = W t * (NormedSpace.exp (-(t • Ψ)) * NormedSpace.exp (t • Ψ)) := by
          rw [hcancel, Matrix.mul_one]
      _ = Q t * NormedSpace.exp (t • Ψ) := by simp only [Q, Matrix.mul_assoc]
      _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) := by rw [hQt, hQ0]
  have hcancelS : NormedSpace.exp (t • (J * S₀)) * NormedSpace.exp (-(t • (J * S₀))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (J * S₀))).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  rw [quasiGeodesicCurve_def]
  calc Y t = (Y t * NormedSpace.exp (t • (J * S₀))) * NormedSpace.exp (-(t • (J * S₀))) := by
        rw [Matrix.mul_assoc, hcancelS, Matrix.mul_one]
    _ = W t * Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) 0 *
          NormedSpace.exp (-(t • (J * S₀))) := by
        simp only [W, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * Matrix.fromRows 1 0 *
          NormedSpace.exp (-(t • (J * S₀))) := by rw [hWt]

end Uniqueness

/-- **Global uniqueness of the quasi-geodesic.** Any curve $Y : \mathbb{R} \to
\mathrm{iSt}_{A, J}(k, n)$ solving the reduced quasi-geodesic ODE with $Y(0) = X$ and
$\dot{Y}(0) = Z$ coincides with $Y_\rho(t)$ for all $t \in \mathbb{R}$. -/
theorem eq_quasiGeodesicCurve_of_ode {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hODE : ∀ t, Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    (hY0 : Y 0 = X) (hY'0 : Y' 0 = Z) (t : ℝ) :
    Y t = quasiGeodesicCurve A J X Z t :=
  eq_quasiGeodesicCurve_within hA hJ hJ2 convex_univ uniqueDiffOn_univ (Set.mem_univ 0)
    (fun u _ ↦ matrix_hasDerivWithinAt (hY' u)) (fun u _ ↦ matrix_hasDerivWithinAt (hY'' u))
    (fun u _ ↦ hODE u) (fun u _ ↦ hY u) hY0 hY'0 (Set.mem_univ t)

/-- **Forward-time uniqueness of the quasi-geodesic.** Any curve defined on $[0, \infty)$ solving
the reduced quasi-geodesic ODE in $\mathrm{iSt}_{A, J}(k, n)$ with $Y(0) = X$ and
$\dot{Y}(0) = Z$ coincides with $Y_\rho(t)$ for all $t \ge 0$. -/
theorem eq_quasiGeodesicCurve_of_ode_nonneg {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hY' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt Y (Y' t) (Set.Ici 0) t)
    (hY'' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt Y' (Y'' t) (Set.Ici 0) t)
    (hODE : ∀ t ∈ Set.Ici (0 : ℝ), Y'' t + Y t * J * ((Y' t)ᵀ * A * Y' t) = 0)
    (hY : ∀ t ∈ Set.Ici (0 : ℝ), IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    (hY0 : Y 0 = X) (hY'0 : Y' 0 = Z) {t : ℝ} (ht : 0 ≤ t) :
    Y t = quasiGeodesicCurve A J X Z t :=
  eq_quasiGeodesicCurve_within hA hJ hJ2 (convex_Ici 0) (uniqueDiffOn_Ici 0) le_rfl
    hY' hY'' hODE hY hY0 hY'0 ht

/-- **Uniqueness for the unreduced quasi-geodesic IVP.** Any curve in
$\mathrm{iSt}_{A, J}(k, n)$ solving $\ddot{Y}(t) + Y(t) U(t) = 0$ with $J U(t)$ symmetric,
$Y(0) = X$, and $\dot{Y}(0) = Z$ equals `quasiGeodesicCurve A J X Z t` for all
$t \in \mathbb{R}$. -/
theorem eq_quasiGeodesicCurve_of_normal_ode {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    {Y Y' Y'' : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {U : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hY' : ∀ t, HasDerivAt Y (Y' t) t) (hY'' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hJU : ∀ t, (J * U t).IsSymm) (hODE : ∀ t, Y'' t + Y t * U t = 0)
    (hY : ∀ t, IndefiniteStiefel.IsIndefiniteStiefel A J (Y t))
    (hY0 : Y 0 = X) (hY'0 : Y' 0 = Z) (t : ℝ) :
    Y t = quasiGeodesicCurve A J X Z t :=
  eq_quasiGeodesicCurve_of_ode hA hJ hJ2 hY' hY''
    (quasiGeodesicODE_of_normal_accel hJ hJ2 hY' hY'' hY hJU hODE) hY hY0 hY'0 t

end ExplicitSolution

/-! ### 6. Generalized Stiefel and orthogonal Stiefel specializations -/

section Specializations

/-- At $J = I_k$, the quasi-geodesic block generator `quasiGeodesicPsi A 1 X Z` coincides with
`WeightedStiefel.stiefelExpBlock A X Z`. -/
theorem quasiGeodesicPsi_one_eq_stiefelExpBlock {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicPsi A (1 : Matrix (Fin k) (Fin k) ℝ) X Z =
      WeightedStiefel.stiefelExpBlock A X Z := by
  simp [quasiGeodesicPsi_def, WeightedStiefel.stiefelExpBlock_def]

/-- **Generalized Stiefel reduction.** At $J = I_k$, `quasiGeodesicCurve A 1 X Z t` reduces
identically to `WeightedStiefel.stiefelExpCurve A X Z t` for all $t \in \mathbb{R}$. -/
theorem quasiGeodesicCurve_one_eq_stiefelExpCurve {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicCurve A (1 : Matrix (Fin k) (Fin k) ℝ) X Z t =
      WeightedStiefel.stiefelExpCurve A X Z t := by
  simp [quasiGeodesicCurve_def, WeightedStiefel.stiefelExpCurve_def,
    quasiGeodesicPsi_one_eq_stiefelExpBlock]

/-- **Generalized Stiefel feasibility and initial conditions.** When $A$ is symmetric
positive-definite, $X \in \mathrm{St}_A(k, n)$, and $Z \in T_X \mathrm{St}_A(k, n)$, the curve
`quasiGeodesicCurve A 1 X Z` stays in $\mathrm{St}_A(k, n)$ for all $t \in \mathbb{R}$,
equals `WeightedStiefel.stiefelExpCurve A X Z`, starts at $X$, and has initial velocity $Z$. -/
theorem isWeightedStiefel_quasiGeodesicCurve_one {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X ∈ WeightedStiefel.WeightedStiefelSet (Fin k) A)
    (hZ : Z ∈ WeightedStiefel.weightedStiefelTangentSubmodule A X) (t : ℝ) :
    WeightedStiefel.IsWeightedStiefel A (quasiGeodesicCurve A 1 X Z t) ∧
      quasiGeodesicCurve A 1 X Z t = WeightedStiefel.stiefelExpCurve A X Z t ∧
      quasiGeodesicCurve A 1 X Z 0 = X ∧
      HasDerivAt (quasiGeodesicCurve A 1 X Z) Z 0 := by
  have hX' : IndefiniteStiefel.IsIndefiniteStiefel A (1 : Matrix (Fin k) (Fin k) ℝ) X :=
    (IndefiniteStiefel.isIndefiniteStiefel_one_iff_isWeightedStiefel A X).2 hX
  have hZ' : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X := by
    rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff, add_comm]
    exact (WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff A X Z).1 hZ
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hfeas := isIndefiniteStiefel_quasiGeodesicCurve hAsymm Matrix.isSymm_one
    (Matrix.one_mul 1) hX' hZ' t
  exact ⟨(IndefiniteStiefel.isIndefiniteStiefel_one_iff_isWeightedStiefel A _).1 hfeas,
    quasiGeodesicCurve_one_eq_stiefelExpCurve A X Z t,
    quasiGeodesicCurve_zero A 1 X Z,
    hasDerivAt_quasiGeodesicCurve_zero A 1 X Z⟩

/-- **Orthogonal Stiefel specialization.** When $A = I_n$ and $J = I_k$, for
$X \in \mathrm{St}(k, n)$ and $Z \in T_X \mathrm{St}(k, n)$, `quasiGeodesicCurve 1 1 X Z`
coincides with Edelman--Arias--Smith's geodesic `WeightedStiefel.stiefelExpCurve 1 X Z`,
stays in $\mathrm{St}(k, n)$ for all $t \in \mathbb{R}$, and solves
$\ddot{Y} + Y (\dot{Y}^\top \dot{Y}) = 0$. -/
theorem isOrthonormalCols_quasiGeodesicCurve_one_one {n k : ℕ}
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.IsOrthonormalCols) (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule 1 X) (t : ℝ) :
    (quasiGeodesicCurve (1 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin k) (Fin k) ℝ) X Z t).IsOrthonormalCols ∧
      quasiGeodesicCurve 1 1 X Z t = WeightedStiefel.stiefelExpCurve 1 X Z t ∧
      quasiGeodesicAcc 1 1 X Z t +
        quasiGeodesicCurve 1 1 X Z t *
          ((quasiGeodesicVel 1 1 X Z t)ᵀ * quasiGeodesicVel 1 1 X Z t) = 0 := by
  have hX' : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X :=
    (IndefiniteStiefel.isIndefiniteStiefel_one_one_iff_isOrthonormalCols X).2 hX
  have hfeas := isIndefiniteStiefel_quasiGeodesicCurve Matrix.isSymm_one Matrix.isSymm_one
    (Matrix.one_mul 1) hX' hZ t
  have hode := quasiGeodesicCurve_ode Matrix.isSymm_one Matrix.isSymm_one (Matrix.one_mul 1)
    hX' hZ t
  simp only [Matrix.mul_one] at hode
  exact ⟨(IndefiniteStiefel.isIndefiniteStiefel_one_one_iff_isOrthonormalCols _).1 hfeas,
    quasiGeodesicCurve_one_eq_stiefelExpCurve 1 X Z t, hode⟩

end Specializations

/-! ### 7. Non-degenerate indefinite witness on $\mathrm{iSt}_{A, J}(2, 3)$ -/

section Witnesses

/-- Non-degenerate witness on $\mathrm{iSt}_{A, J}(2, 3)$ with $A = \mathrm{diag}(1, -1, 1)$,
$J = \mathrm{diag}(1, -1)$, $S_0 \neq 0$, and $V_0 \neq 0$, exercising `invariance_exp`,
`isIndefiniteStiefel_quasiGeodesicCurve`, and `quasiGeodesicCurve_ode`. -/
theorem witnesses_quasiGeodesic_fin3_fin2 (t : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Z : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ i = 2 then 1 else 0
    quasiGeodesicS₀ A X Z ≠ 0 ∧ quasiGeodesicV₀ A Z ≠ 0 ∧
      (NormedSpace.exp (t • Matrix.fromBlocks (J * quasiGeodesicS₀ A X Z)
          (J * (-quasiGeodesicV₀ A Z)) 1 (J * quasiGeodesicS₀ A X Z)))ᵀ *
          symplecticJBlock J *
          NormedSpace.exp (t • Matrix.fromBlocks (J * quasiGeodesicS₀ A X Z)
            (J * (-quasiGeodesicV₀ A Z)) 1 (J * quasiGeodesicS₀ A X Z)) =
        symplecticJBlock J ∧
      IndefiniteStiefel.IsIndefiniteStiefel A J (quasiGeodesicCurve A J X Z t) ∧
      quasiGeodesicAcc A J X Z t +
        quasiGeodesicCurve A J X Z t * J *
          ((quasiGeodesicVel A J X Z t)ᵀ * A * quasiGeodesicVel A J X Z t) = 0 := by
  intro A J X Z
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hJ : J.IsSymm := Matrix.isSymm_diagonal _
  have hJ2 : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  have hX : IndefiniteStiefel.IsIndefiniteStiefel A J X := by
    rw [IndefiniteStiefel.isIndefiniteStiefel_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, J, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X := by
    rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Z, Matrix.mul_apply, Fin.sum_univ_three]
  have hS₀_skew : (quasiGeodesicS₀ A X Z)ᵀ = -quasiGeodesicS₀ A X Z :=
    tangent_cross_gram_skew hA hZ
  have hV₀_symm : (-quasiGeodesicV₀ A Z).IsSymm := by
    simp only [quasiGeodesicV₀_def, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  refine ⟨fun hS ↦ ?_, fun hV ↦ ?_, invariance_exp hJ hJ2 hS₀_skew hV₀_symm t,
    isIndefiniteStiefel_quasiGeodesicCurve hA hJ hJ2 hX hZ t,
    quasiGeodesicCurve_ode hA hJ hJ2 hX hZ t⟩
  · have h01 := congr_fun (congr_fun hS 0) 1
    simp [A, X, Z, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · have h11 := congr_fun (congr_fun hV 1) 1
    simp [A, Z, Matrix.mul_apply, Fin.sum_univ_three] at h11

end Witnesses

end Papers.arxiv_2509_16113
