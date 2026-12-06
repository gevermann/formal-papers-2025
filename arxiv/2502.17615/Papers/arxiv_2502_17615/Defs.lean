module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Problem Setup, Variational PCA Characterizations, and Sequential Deflation

This module formalizes the empirical covariance matrix, quadratic Rayleigh form, rank-one outer
products and Hotelling deflation operators, ordered spectral decompositions, variational
characterizations of the top-$1$ and top-$K$ eigenvector problems, power iteration, Hebb's rule,
and sequential deflation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.empiricalCov`: empirical covariance matrix
  $\mathbf{Y}^\top \mathbf{Y}$.
* `Papers.arxiv_2502_17615.rayleighForm`: quadratic form
  $\langle \mathbf{v}, \mathbf{S}\mathbf{v} \rangle$.
* `Papers.arxiv_2502_17615.outerProd`: rank-one outer product $\mathbf{v}\mathbf{v}^\top$.
* `Papers.arxiv_2502_17615.deflationTerm`: rank-one deflation term
  $\mathbf{v}\mathbf{v}^\top \mathbf{S} \mathbf{v}\mathbf{v}^\top$.
* `Papers.arxiv_2502_17615.orderedEigenvalue`, `orderedEigenvectorBasis`, `extEigenvalue`:
  nonincreasingly ordered eigenvalues and orthonormal eigenbasis of a real symmetric matrix.
* `Papers.arxiv_2502_17615.rayleighForm_le_top_and_eq`: variational characterization of the
  leading eigenvector on the unit sphere.
* `Papers.arxiv_2502_17615.topKTraceObjective`, `topKTraceObjective_le_sum`,
  `topKTraceObjective_specialOrthogonalGroup_le`: Ky Fan trace maximization for top-$K$ PCA.
* `Papers.arxiv_2502_17615.powIter`, `hebbRule`: power iteration and Hebb's rule iterates.
* `Papers.arxiv_2502_17615.idealDeflationMatrix`, `seqDeflationMatrix`, `seqDeflationVec`,
  `seqDeflationMatrix_eq_ideal_of_exact`: ideal and sequential Hotelling deflation.

## Source correspondence

* Section 2 (`main.tex`, lines 130–185, `arXiv:2502.17615v1`):
  Eq. (1) (lines 135–140), and mini-batch Hebb update (lines 181–183).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2502_17615

/-! ### Empirical covariance, Rayleigh quotient, and rank-one outer products -/

/-- Empirical covariance matrix $\mathbf{Y}^\top \mathbf{Y} \in \mathbb{R}^{d \times d}$ associated
with a data matrix $\mathbf{Y} \in \mathbb{R}^{n \times d}$. -/
def empiricalCov {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Yᵀ * Y

theorem empiricalCov_def {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    empiricalCov Y = Yᵀ * Y := by
  rfl

/-- Every empirical covariance matrix $\mathbf{Y}^\top \mathbf{Y}$ is positive semidefinite. -/
theorem posSemidef_empiricalCov {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    (empiricalCov Y).PosSemidef :=
  Matrix.posSemidef_transpose_mul_self Y

/-- Every empirical covariance matrix $\mathbf{Y}^\top \mathbf{Y}$ is real symmetric. -/
theorem isHermitian_empiricalCov {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    (empiricalCov Y).IsHermitian :=
  (posSemidef_empiricalCov Y).isHermitian

/-- Quadratic Rayleigh form $\langle \mathbf{v}, \mathbf{S}\mathbf{v} \rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rayleighForm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v, Matrix.toEuclideanLin S v⟫_ℝ

theorem rayleighForm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm S v = ⟪v, Matrix.toEuclideanLin S v⟫_ℝ := by
  rfl

@[simp]
theorem rayleighForm_zero_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    rayleighForm S 0 = 0 := by
  simp [rayleighForm]

@[simp]
theorem rayleighForm_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm (0 : Matrix (Fin d) (Fin d) ℝ) v = 0 := by
  simp [rayleighForm]

@[simp]
theorem rayleighForm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm S (-v) = rayleighForm S v := by
  simp [rayleighForm]

/-- Homogeneous quadratic scaling of `rayleighForm` under scalar multiplication. -/
theorem rayleighForm_smul_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm S (c • v) = c ^ 2 * rayleighForm S v := by
  rw [rayleighForm, map_smul, real_inner_smul_left, real_inner_smul_right, rayleighForm]
  ring

/-- Spectral expansion of `rayleighForm` in an orthonormal eigenbasis of `S`. -/
theorem rayleighForm_eq_sum_eigenbasis {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm S v = ∑ j : Fin d, lamStar j * ⟪uStar j, v⟫_ℝ ^ 2 := by
  have hv_eq : v = ∑ i : Fin d, ⟪uStar i, v⟫_ℝ • uStar i := (uStar.sum_repr' v).symm
  have hlin :
      Matrix.toEuclideanLin S v = ∑ j : Fin d, (lamStar j * ⟪uStar j, v⟫_ℝ) • uStar j := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hEigen j, smul_smul, mul_comm]
  rw [rayleighForm, hlin, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm v (uStar j)]
  ring

/-- Mini-batch Rayleigh identity $\mathbf{v}^\top (\mathbf{Y}^\top \mathbf{Y}) \mathbf{v} =
\|\mathbf{Y}\mathbf{v}\|_2^2$. -/
theorem rayleighForm_empiricalCov {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighForm (empiricalCov Y) v = ‖Matrix.toEuclideanLin Y v‖ ^ 2 := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) Y (1 : Matrix (Fin n) (Fin n) ℝ) v
  simp only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hone :
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.toEuclideanLin Y v) =
        Matrix.toEuclideanLin Y v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [rayleighForm, empiricalCov, ← h, hone, real_inner_self_eq_norm_sq]

/-- Rank-one outer-product matrix $\mathbf{v}\mathbf{v}^\top \in \mathbb{R}^{d \times d}$ of a
Euclidean vector $\mathbf{v}$. -/
def outerProd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

theorem outerProd_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerProd v = Matrix.vecMulVec v.ofLp v.ofLp := by
  rfl

@[simp]
theorem outerProd_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd v i j = v.ofLp i * v.ofLp j := by
  rfl

@[simp]
theorem outerProd_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerProd (-v) = outerProd v := by
  ext i j
  simp [outerProd]

/-- Every outer product $\mathbf{v}\mathbf{v}^\top$ is real symmetric (`IsHermitian`). -/
theorem isHermitian_outerProd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProd v).IsHermitian := by
  ext i j
  simp [outerProd, Matrix.vecMulVec_apply, mul_comm]

/-- Action of $\mathbf{v}\mathbf{v}^\top$ on `EuclideanSpace ℝ (Fin d)`:
$(\mathbf{v}\mathbf{v}^\top)\mathbf{x} = \langle \mathbf{v}, \mathbf{x} \rangle \mathbf{v}$. -/
@[simp]
theorem toEuclideanLin_outerProd_apply {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (outerProd v) x = ⟪v, x⟫_ℝ • v := by
  ext i
  have h1 : (Matrix.toEuclideanLin (outerProd v) x).ofLp i =
      ∑ j : Fin d, v.ofLp i * v.ofLp j * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, outerProd, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply]
  have h2 : (⟪v, x⟫_ℝ • v).ofLp i = ∑ j : Fin d, (x.ofLp j * v.ofLp j) * v.ofLp i := by
    simp [PiLp.inner_apply, Finset.sum_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rank-one Hotelling deflation term
$\bm{\Delta}(\mathbf{S}, \mathbf{v}) =
\mathbf{v}\mathbf{v}^\top \mathbf{S} \mathbf{v}\mathbf{v}^\top$. -/
noncomputable def deflationTerm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  outerProd v * S * outerProd v

theorem deflationTerm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflationTerm S v = outerProd v * S * outerProd v := by
  rfl

/-- Scalar-outer-product simplification
$\mathbf{v}\mathbf{v}^\top \mathbf{S} \mathbf{v}\mathbf{v}^\top =
(\mathbf{v}^\top \mathbf{S} \mathbf{v})\,\mathbf{v}\mathbf{v}^\top$. -/
theorem deflationTerm_eq_smul_outerProd {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflationTerm S v = rayleighForm S v • outerProd v := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  have hmul :
      Matrix.toEuclideanLin (outerProd v * S * outerProd v) x =
        Matrix.toEuclideanLin (outerProd v)
          (Matrix.toEuclideanLin S (Matrix.toEuclideanLin (outerProd v) x)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hrhs :
      Matrix.toEuclideanLin (rayleighForm S v • outerProd v) x =
        (rayleighForm S v * ⟪v, x⟫_ℝ) • v := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply, smul_smul]
  rw [deflationTerm, hmul, hrhs, toEuclideanLin_outerProd_apply,
    toEuclideanLin_outerProd_apply, map_smul, real_inner_smul_right, ← rayleighForm_def, mul_comm]

@[simp]
theorem deflationTerm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflationTerm S (-v) = deflationTerm S v := by
  simp [deflationTerm]

/-- Every rank-one deflation term is real symmetric (`IsHermitian`). -/
theorem isHermitian_deflationTerm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (deflationTerm S v).IsHermitian := by
  rw [deflationTerm_eq_smul_outerProd]
  ext i j
  simp [outerProd, Matrix.vecMulVec_apply, mul_comm]

@[simp]
theorem toEuclideanLin_deflationTerm_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (deflationTerm S v) x =
      (rayleighForm S v * ⟪v, x⟫_ℝ) • v := by
  rw [deflationTerm_eq_smul_outerProd, map_smul, LinearMap.smul_apply,
    toEuclideanLin_outerProd_apply, smul_smul]

/-! ### Ordered eigenvalues and variational PCA characterizations -/

/-- Nonincreasingly ordered eigenvalues $\lambda_1^\star \ge \dots \ge \lambda_d^\star$ of a real
symmetric matrix $\mathbf{S} \in \mathbb{R}^{d \times d}$, indexed by `Fin d`. -/
noncomputable def orderedEigenvalue {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : Fin d → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

theorem orderedEigenvalue_def {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    orderedEigenvalue hS =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) := by
  rfl

/-- The ordered eigenvalues of a real symmetric matrix are antitone. -/
theorem orderedEigenvalue_antitone {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : Antitone (orderedEigenvalue hS) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Orthonormal eigenbasis paired with `orderedEigenvalue`. -/
noncomputable def orderedEigenvectorBasis {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

/-- Each vector in `orderedEigenvectorBasis` is an eigenvector for `orderedEigenvalue`. -/
theorem toEuclideanLin_orderedEigenvectorBasis {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (j : Fin d) :
    Matrix.toEuclideanLin S (orderedEigenvectorBasis hS j) =
      orderedEigenvalue hS j • orderedEigenvectorBasis hS j :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).apply_eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) j

/-- Zero-extended eigenvalue sequence returning `lam ⟨i, hi⟩` for `i < d` and `0` for `i ≥ d`. -/
def extEigenvalue {d : ℕ} (lam : Fin d → ℝ) (i : ℕ) : ℝ :=
  if h : i < d then lam ⟨i, h⟩ else 0

theorem extEigenvalue_def {d : ℕ} (lam : Fin d → ℝ) (i : ℕ) :
    extEigenvalue lam i = if h : i < d then lam ⟨i, h⟩ else 0 := by
  rfl

@[simp]
theorem extEigenvalue_of_lt {d : ℕ} (lam : Fin d → ℝ) {i : ℕ} (hi : i < d) :
    extEigenvalue lam i = lam ⟨i, hi⟩ := by
  simp [extEigenvalue, hi]

/-- Evaluating `extEigenvalue` at a `Fin d` index recovers the original eigenvalue. -/
theorem extEigenvalue_coe {d : ℕ} (lam : Fin d → ℝ) (j : Fin d) :
    extEigenvalue lam j.1 = lam j := by
  simp

@[simp]
theorem extEigenvalue_of_ge {d : ℕ} (lam : Fin d → ℝ) {i : ℕ} (hi : d ≤ i) :
    extEigenvalue lam i = 0 := by
  have hnot : ¬ i < d := not_lt.mpr hi
  simp [extEigenvalue, hnot]

/-- Variational characterization of the leading eigenvector on the unit sphere:
$\mathbf{v}^\top \mathbf{S} \mathbf{v} \le \lambda_1^\star$ for all unit vectors $\mathbf{v}$,
with equality at $\mathbf{u}_1^\star$. -/
theorem rayleighForm_le_top_and_eq {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) :
    rayleighForm S (uStar ⟨0, hd⟩) = lamStar ⟨0, hd⟩ ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → rayleighForm S v ≤ lamStar ⟨0, hd⟩ := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [rayleighForm, hEigen, real_inner_smul_right, uStar.inner_eq_one, mul_one]
  · rw [rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen v]
    have hnorm : ∑ j : Fin d, ⟪uStar j, v⟫_ℝ ^ 2 = 1 := by
      have h := uStar.sum_sq_norm_inner_right v
      simpa only [Real.norm_eq_abs, sq_abs, hv, one_pow] using h
    calc
      ∑ j : Fin d, lamStar j * ⟪uStar j, v⟫_ℝ ^ 2
          ≤ ∑ j : Fin d, lamStar ⟨0, hd⟩ * ⟪uStar j, v⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hAnti (Fin.mk_le_mk.mpr (Nat.zero_le _))) (sq_nonneg _)
      _ = lamStar ⟨0, hd⟩ * ∑ j : Fin d, ⟪uStar j, v⟫_ℝ ^ 2 := (Finset.mul_sum ..).symm
      _ = lamStar ⟨0, hd⟩ := by rw [hnorm, mul_one]

/-- Top-$K$ trace objective $\langle \mathbf{S}\mathbf{V}, \mathbf{V} \rangle =
\sum_{k=1}^K \mathbf{v}_k^\top \mathbf{S} \mathbf{v}_k$ for a $K$-tuple of vectors. -/
noncomputable def topKTraceObjective {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, rayleighForm S (v k)

theorem topKTraceObjective_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    topKTraceObjective S v = ∑ k : Fin K, rayleighForm S (v k) := by
  rfl

/-- Ky Fan variational bound for top-$K$ eigenvectors: for any orthonormal $K$-tuple `v` in
`EuclideanSpace ℝ (Fin d)`, `topKTraceObjective S v` is at most the sum of the top $K$ eigenvalues,
with equality attained by the first $K$ eigenvectors. -/
theorem topKTraceObjective_le_sum {d K : ℕ} (hKd : K ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) :
    topKTraceObjective S (fun k : Fin K ↦ uStar (Fin.castLE hKd k)) =
        ∑ k : Fin K, lamStar (Fin.castLE hKd k) ∧
      ∀ v : Fin K → EuclideanSpace ℝ (Fin d), Orthonormal ℝ v →
        topKTraceObjective S v ≤ ∑ k : Fin K, lamStar (Fin.castLE hKd k) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · simp only [topKTraceObjective, rayleighForm, hEigen, real_inner_smul_right,
      uStar.inner_eq_one, mul_one]
  · rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp [topKTraceObjective]
    · let w : Fin d → ℝ := fun j ↦ ∑ k : Fin K, ⟪uStar j, v k⟫_ℝ ^ 2
      have hobj : topKTraceObjective S v = ∑ j : Fin d, lamStar j * w j := by
        simp only [topKTraceObjective, rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen, w,
          Finset.mul_sum]
        exact Finset.sum_comm
      have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hw_le_one : ∀ j, w j ≤ 1 := by
        intro j
        have hbes := hv.sum_inner_products_le (s := Finset.univ) (uStar j)
        have hnorm : ‖uStar j‖ = 1 := uStar.orthonormal.1 j
        rw [hnorm, one_pow] at hbes
        refine le_trans (le_of_eq ?_) hbes
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
      have hw_sum : ∑ j : Fin d, w j = (K : ℝ) := by
        simp only [w]
        rw [Finset.sum_comm]
        have h1 : ∀ k : Fin K, ∑ j : Fin d, ⟪uStar j, v k⟫_ℝ ^ 2 = 1 := by
          intro k
          have h := uStar.sum_sq_norm_inner_right (v k)
          simpa only [Real.norm_eq_abs, sq_abs, hv.1 k, one_pow] using h
        simp [h1]
      let μ : ℝ := lamStar ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hKpos Nat.one_pos) hKd⟩
      have hsplit : ∑ j : Fin d, (lamStar j - μ) * w j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < K), (lamStar j - μ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < K)
          (fun j ↦ (lamStar j - μ) * w j)]
        have htop : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < K), (lamStar j - μ) * w j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < K), (lamStar j - μ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjK : j.1 ≤ K - 1 := by
            have := (Finset.mem_filter.mp hj).2
            omega
          have hge : 0 ≤ lamStar j - μ := sub_nonneg.mpr (hAnti hjK)
          simpa using mul_le_mul_of_nonneg_left (hw_le_one j) hge
        have hbot : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < K),
            (lamStar j - μ) * w j ≤ 0 := by
          refine Finset.sum_nonpos fun j hj ↦ ?_
          have hjK : K - 1 ≤ j.1 := by
            have := (Finset.mem_filter.mp hj).2
            omega
          have hle : lamStar j - μ ≤ 0 := sub_nonpos.mpr (hAnti hjK)
          exact mul_nonpos_of_nonpos_of_nonneg hle (hw_nonneg j)
        linarith
      have hsum_top : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < K), (lamStar j - μ) =
          (∑ k : Fin K, lamStar (Fin.castLE hKd k)) - μ * (K : ℝ) := by
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < K), (lamStar j - μ) =
            ∑ k : Fin K, (lamStar (Fin.castLE hKd k) - μ) := by
          refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ ↦ ⟨Fin.castLE hKd k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, Finset.sum_sub_distrib]
        simp [mul_comm]
      have hlhs : ∑ j : Fin d, (lamStar j - μ) * w j =
          (∑ j : Fin d, lamStar j * w j) - μ * (K : ℝ) := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
      rw [hobj]
      linarith

/-- Column extraction map assigning to a matrix $Q \in \mathbb{R}^{d \times d}$ its first $K$
columns in `EuclideanSpace ℝ (Fin d)`. -/
def firstKCols {d K : ℕ} (hKd : K ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Fin K → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ WithLp.toLp 2 (fun i ↦ Q i (Fin.castLE hKd k))

/-- Every matrix $Q \in \mathrm{SO}(d)$ has orthonormal first $K$ columns, so its top-$K$ trace
objective is bounded above by $\sum_{k=1}^K \lambda_k^\star$. -/
theorem topKTraceObjective_specialOrthogonalGroup_le {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    topKTraceObjective S (firstKCols hKd Q) ≤ ∑ k : Fin K, lamStar (Fin.castLE hKd k) := by
  have horthQ : Qᵀ * Q = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
  have horth : Orthonormal ℝ (firstKCols hKd Q) := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hentry := congr_fun (congr_fun horthQ (Fin.castLE hKd k₁)) (Fin.castLE hKd k₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff,
      Fin.val_castLE] at hentry
    simpa [firstKCols, PiLp.inner_apply, mul_comm, Fin.ext_iff] using hentry
  exact (topKTraceObjective_le_sum hKd uStar lamStar hEigen hAnti).2 _ horth

/-! ### Power iteration and Hebb's rule -/

/-- Euclidean unit normalization $\mathbf{x} / \|\mathbf{x}\|_2$ (returning $0$ at
$\mathbf{x} = 0$). -/
noncomputable def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

theorem normalizeVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    normalizeVec x = ‖x‖⁻¹ • x := by
  rfl

@[simp]
theorem normalizeVec_zero {d : ℕ} : normalizeVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [normalizeVec]

/-- Normalizing any nonzero Euclidean vector produces a unit vector. -/
theorem norm_normalizeVec {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖normalizeVec x‖ = 1 := by
  rw [normalizeVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Power iteration iterates starting at $\mathbf{v}$ under matrix $\mathbf{S}$. -/
noncomputable def powIter {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v
  | t + 1 => normalizeVec (Matrix.toEuclideanLin S (powIter S v t))

@[simp]
theorem powIter_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : powIter S v 0 = v := by
  rfl

@[simp]
theorem powIter_succ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powIter S v (t + 1) = normalizeVec (Matrix.toEuclideanLin S (powIter S v t)) := by
  rfl

/-- Power iteration fixes any unit eigenvector associated with a strictly positive eigenvalue. -/
theorem powIter_eq_of_eigenvector {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hu : ‖u‖ = 1) (hμ : 0 < μ)
    (heig : Matrix.toEuclideanLin S u = μ • u) (T : ℕ) :
    powIter S u T = u := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [powIter_succ, ih, heig, normalizeVec, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_pos hμ, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-- Hebb's rule iterates starting at $\mathbf{v}$ with step size $\eta$ under $\mathbf{S}$. -/
noncomputable def hebbRule {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v
  | t + 1 =>
    let x := hebbRule S η v t
    normalizeVec (x + η • Matrix.toEuclideanLin S x)

@[simp]
theorem hebbRule_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : hebbRule S η v 0 = v := by
  rfl

@[simp]
theorem hebbRule_succ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    hebbRule S η v (t + 1) =
      normalizeVec (hebbRule S η v t + η • Matrix.toEuclideanLin S (hebbRule S η v t)) := by
  rfl

/-- Hebb's rule fixes any unit eigenvector whenever $1 + \eta \mu > 0$. -/
theorem hebbRule_eq_of_eigenvector {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {η μ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hμ : 0 < 1 + η * μ)
    (heig : Matrix.toEuclideanLin S u = μ • u) (T : ℕ) :
    hebbRule S η u T = u := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have hstep : u + η • Matrix.toEuclideanLin S u = (1 + η * μ) • u := by
      rw [heig, smul_smul, add_smul, one_smul]
    rw [hebbRule_succ, ih, hstep, normalizeVec, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_pos hμ, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-- Mini-batch Hebb update identity
$\mathbf{x} + \eta \mathbf{Y}^\top (\mathbf{Y}\mathbf{x}) =
\mathbf{x} + \eta (\mathbf{Y}^\top \mathbf{Y})\mathbf{x}$. -/
theorem stochastic_hebb_unnormalized_eq {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x + η • Matrix.toEuclideanLin (Yᵀ) (Matrix.toEuclideanLin Y x) =
      x + η • Matrix.toEuclideanLin (empiricalCov Y) x := by
  simp [empiricalCov, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-! ### Ideal and sequential Hotelling deflation -/

/-- Ground-truth $k$-th deflated matrix
$\mathbf{S}_k^\star = \mathbf{S} -
\sum_{j < k} \lambda_j^\star \mathbf{u}_j^\star \mathbf{u}_j^{\star\top}$. -/
def idealDeflationMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lamStar : Fin d → ℝ)
    (uStar : Fin d → EuclideanSpace ℝ (Fin d)) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  S - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k), lamStar j • outerProd (uStar j)

theorem idealDeflationMatrix_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lamStar : Fin d → ℝ)
    (uStar : Fin d → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    idealDeflationMatrix S lamStar uStar k =
      S - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k), lamStar j • outerProd (uStar j) := by
  rfl

@[simp]
theorem idealDeflationMatrix_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lamStar : Fin d → ℝ)
    (uStar : Fin d → EuclideanSpace ℝ (Fin d)) :
    idealDeflationMatrix S lamStar uStar 0 = S := by
  simp [idealDeflationMatrix]

/-- Sequential Hotelling deflation matrices $\mathbf{S}_0, \mathbf{S}_1, \dots$. -/
noncomputable def seqDeflationMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S
  | k + 1 =>
    let Sk := seqDeflationMatrix S top1 vInit k
    let vk := top1 Sk (vInit k)
    Sk - deflationTerm Sk vk

/-- Sequential Hotelling deflation eigenvector estimates
$\mathbf{v}_k = \mathrm{top1}(\mathbf{S}_k, \hat{\mathbf{v}}_k)$. -/
noncomputable def seqDeflationVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  top1 (seqDeflationMatrix S top1 vInit k) (vInit k)

@[simp]
theorem seqDeflationMatrix_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqDeflationMatrix S top1 vInit 0 = S := by
  rfl

@[simp]
theorem seqDeflationMatrix_succ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    seqDeflationMatrix S top1 vInit (k + 1) =
      seqDeflationMatrix S top1 vInit k -
        deflationTerm (seqDeflationMatrix S top1 vInit k) (seqDeflationVec S top1 vInit k) := by
  rfl

/-- Exact sequential deflation: if at every stage $j < k$ the local solver returns
$\pm \mathbf{u}_j^\star$, then $\mathbf{S}_k = \mathbf{S}_k^\star$. -/
theorem seqDeflationMatrix_eq_ideal_of_exact {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : ℕ → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k ≤ d)
    (hExact : ∀ j : Fin d, j.1 < k →
      seqDeflationVec S top1 vInit j.1 = uStar j ∨
        seqDeflationVec S top1 vInit j.1 = -uStar j) :
    seqDeflationMatrix S top1 vInit k = idealDeflationMatrix S lamStar uStar k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < d := Nat.lt_of_succ_le hk
    have ih' : seqDeflationMatrix S top1 vInit k = idealDeflationMatrix S lamStar uStar k :=
      ih (Nat.le_of_succ_le hk) fun j hj ↦ hExact j (Nat.lt_succ_of_lt hj)
    let j₀ : Fin d := ⟨k, hk_lt⟩
    have hv : outerProd (seqDeflationVec S top1 vInit k) = outerProd (uStar j₀) ∧
        rayleighForm (idealDeflationMatrix S lamStar uStar k)
          (seqDeflationVec S top1 vInit k) = lamStar j₀ := by
      have hray : rayleighForm (idealDeflationMatrix S lamStar uStar k) (uStar j₀) =
          lamStar j₀ := by
        rw [rayleighForm, idealDeflationMatrix, map_sub, LinearMap.sub_apply, hEigen j₀,
          map_sum, LinearMap.coe_sum, Finset.sum_apply, inner_sub_right, real_inner_smul_right,
          uStar.inner_eq_one, mul_one]
        have hzero : ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
            (Matrix.toEuclideanLin (lamStar i • outerProd (uStar i))) (uStar j₀) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i ≠ j₀ := fun h ↦ by
            have hlt := (Finset.mem_filter.mp hi).2
            subst h
            exact Nat.lt_irrefl k hlt
          rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply,
            uStar.inner_eq_zero hij, zero_smul, smul_zero]
        rw [hzero, inner_zero_right, sub_zero]
      rcases hExact j₀ (Nat.lt_succ_self k) with hpos | hneg
      · exact ⟨by rw [hpos], by rw [hpos, hray]⟩
      · exact ⟨by rw [hneg, outerProd_neg], by rw [hneg, rayleighForm_neg, hray]⟩
    rw [seqDeflationMatrix_succ, ih', deflationTerm_eq_smul_outerProd, hv.2, hv.1,
      idealDeflationMatrix, idealDeflationMatrix]
    have hfilter : Finset.univ.filter (fun j : Fin d ↦ j.1 < k + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin d ↦ j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
      omega
    have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin d ↦ j.1 < k) := by
      simp [j₀]
    rw [hfilter, Finset.sum_insert hnotmem, sub_sub, add_comm]

end Papers.arxiv_2502_17615
