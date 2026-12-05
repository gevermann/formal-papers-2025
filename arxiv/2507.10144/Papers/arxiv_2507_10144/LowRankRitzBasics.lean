module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.BlockKrylov
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh-Ritz Projections, Krylov Bases, and Matrix Norm Preliminaries

Foundational Rayleigh-Ritz definitions (`ritzGram`, `topRitzVectors`), orthonormal Krylov basis
extraction, orthogonal eigenbasis extension, and Frobenius / Euclidean operator-norm lemmas used
for deterministic low-rank Krylov approximation under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Rayleigh-Ritz projection and top-`k` Ritz vectors**:
  `ritzGram`, `ritzGram_def`, `ritzGram_apply`, `ritzGram_isHermitian`,
  `topRitzVectors`, `topRitzVectors_def`, `topRitzVectors_apply`,
  `topRitzVectors_transpose_mul_self`, `col_topRitzVectors_mem`,
  `topRitzVectors_transpose_mul_mul`, `norm_toEuclideanLin_col_topRitzVectors_sq`.
- **Krylov subspace basis and rank lower bound**:
  `exists_orthonormalBasis_blockKrylovSubspace`,
  `le_finrank_blockKrylovSubspace_of_directedProjectionGap_lt_one`.
- **Euclidean linear operator, eigenbasis extension, and Frobenius/operator norm helpers**:
  `inner_toLp_col`, `extend_eigenbasis`, `singularValues_sq_eq_eigenvalues₀`,
  `frobenius_norm_sq_sub_mul_transpose_of_orthonormal`,
  `frobenius_norm_sub_proj_le_of_range_transpose_le`.

## Source correspondence

- `arXiv_new.tex`, Section 3.2.3 (`\label{cor:lr}`, lines
  1134–1154, citing `[Meyer2023, Thm. 2]`): `ritzGram`, `topRitzVectors`,
  `topRitzVectors_transpose_mul_self`, `col_topRitzVectors_mem`,
  `topRitzVectors_transpose_mul_mul`, `norm_toEuclideanLin_col_topRitzVectors_sq`,
  `exists_orthonormalBasis_blockKrylovSubspace`,
  `le_finrank_blockKrylovSubspace_of_directedProjectionGap_lt_one`.
-/

public section

namespace Papers.arxiv_2507_10144

open scoped InnerProductSpace Matrix

/-! ### 1. Top-`k` Ritz vectors and orthonormal Krylov bases -/

section TopRitz

variable {N n b p k : ℕ}

/-- The Rayleigh-Ritz projected Gram matrix `Zᵀ * A * Z` of `A` on the subspace basis `Z`. -/
def ritzGram (A : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Zᵀ * A * Z

/-- Definitional expansion of `ritzGram`. -/
theorem ritzGram_def (A : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    ritzGram A Z = Zᵀ * A * Z := by rfl

/-- Entrywise expansion of `ritzGram`. -/
@[simp, grind =]
theorem ritzGram_apply (A : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    (i j : Fin p) : ritzGram A Z i j = (Zᵀ * A * Z) i j := by rfl

/-- Symmetry of `A` implies symmetry of `ritzGram A Z`. -/
theorem ritzGram_isHermitian {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) : (ritzGram A Z).IsHermitian := by
  simpa only [ritzGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul Z hA

/-- For any real matrix `A_hat`, the Gram matrix `A_hatᵀ * A_hat` is symmetric (`IsHermitian`). -/
theorem isHermitian_transpose_mul_self (A_hat : Matrix (Fin N) (Fin n) ℝ) :
    (A_hatᵀ * A_hat).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A_hat

private noncomputable def topRitzCoeffs (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) : Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun s (j : Fin k) ↦
    ((ritzGram_isHermitian hA Z).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) s
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) j))

/-- Top-`k` Ritz vectors `Z * W_k` extracted from the first `k` descending eigenvectors of
`ritzGram A Z`. -/
noncomputable def topRitzVectors (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) : Matrix (Fin n) (Fin k) ℝ :=
  Z * topRitzCoeffs A hA Z hkp

/-- Definitional expansion of `topRitzVectors`. -/
theorem topRitzVectors_def (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) :
    topRitzVectors A hA Z hkp =
      Z * Matrix.of fun s (j : Fin k) ↦
        ((ritzGram_isHermitian hA Z).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) s
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
            (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) j)) := by rfl

/-- Entrywise expansion of `topRitzVectors`. -/
@[simp, grind =]
theorem topRitzVectors_apply (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) (r : Fin n) (j : Fin k) :
    topRitzVectors A hA Z hkp r j =
      ∑ s : Fin p, Z r s *
        ((ritzGram_isHermitian hA Z).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) s
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
            (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) j)) := by
  rw [topRitzVectors_def, Matrix.mul_apply]; rfl

private lemma topRitzIdx_inj (hkp : k ≤ p) :
    Function.Injective (fun j : Fin k ↦
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) j)) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))).injective.comp
    (Fin.castLE_injective _)

/-- Orthonormality of the top-`k` Ritz vectors whenever `Z` has orthonormal columns. -/
theorem topRitzVectors_transpose_mul_self (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hZ : Zᵀ * Z = 1) (hkp : k ≤ p) :
    (topRitzVectors A hA Z hkp)ᵀ * topRitzVectors A hA Z hkp = 1 := by
  let hH := ritzGram_isHermitian hA Z; let W := topRitzCoeffs A hA Z hkp
  let U : Matrix (Fin p) (Fin p) ℝ := hH.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [show topRitzVectors A hA Z hkp = Z * W from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Zᵀ Z W, hZ, Matrix.one_mul]
  ext i j; change (Uᵀ * U) _ _ = (1 : Matrix (Fin k) (Fin k) ℝ) i j
  rw [hUtU, Matrix.one_apply, Matrix.one_apply, if_congr (topRitzIdx_inj hkp).eq_iff rfl rfl]

/-- Every top-`k` Ritz vector lies in the column space of `Z`. -/
theorem col_topRitzVectors_mem (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) (i : Fin k) :
    WithLp.toLp 2 ((topRitzVectors A hA Z hkp).col i) ∈ LinearMap.range Z.toEuclideanLin := by
  refine ⟨WithLp.toLp 2 ((topRitzCoeffs A hA Z hkp).col i), ?_⟩
  ext r; change (Z *ᵥ (topRitzCoeffs A hA Z hkp).col i) r = (topRitzVectors A hA Z hkp).col i r
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, topRitzVectors_apply, topRitzCoeffs,
    Matrix.of_apply]

/-- Diagonalization of `A` along the top-`k` Ritz vectors, matching the top `k` descending
eigenvalues of `ritzGram A Z`. -/
theorem topRitzVectors_transpose_mul_mul (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p) (hH : (ritzGram A Z).IsHermitian) :
    (topRitzVectors A hA Z hkp)ᵀ * A * topRitzVectors A hA Z hkp =
      Matrix.diagonal (fun i : Fin k ↦
        hH.eigenvalues₀ (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) i)) := by
  let hH0 := ritzGram_isHermitian hA Z; rw [show hH = hH0 from Subsingleton.elim _ _]
  let U : Matrix (Fin p) (Fin p) ℝ := hH0.eigenvectorUnitary; let W := topRitzCoeffs A hA Z hkp
  have hdiag : Uᵀ * ritzGram A Z * U = Matrix.diagonal hH0.eigenvalues := by
    have h0 := hH0.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    simpa only [U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h0
  rw [show topRitzVectors A hA Z hkp = Z * W from rfl,
    show (Z * W)ᵀ * A * (Z * W) = Wᵀ * ritzGram A Z * W by
      rw [Matrix.transpose_mul, ritzGram_def]; simp only [Matrix.mul_assoc]]
  ext i j; change (Uᵀ * ritzGram A Z * U) _ _ = _
  rw [hdiag, Matrix.diagonal_apply, Matrix.diagonal_apply,
    if_congr (topRitzIdx_inj hkp).eq_iff rfl rfl]
  split_ifs with hij
  · subst hij; exact hH0.eigenvalues_apply_equivOfCardEq _
  · rfl

/-- Composition compatibility of `Matrix.toEuclideanLin` with matrix multiplication. -/
theorem toEuclideanLin_mul_eq_comp {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

/-- Application of `(A * B).toEuclideanLin` as nested applications of `A.toEuclideanLin` and
`B.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  congrArg (fun f : EuclideanSpace ℝ γ →ₗ[ℝ] EuclideanSpace ℝ α ↦ f x)
    (toEuclideanLin_mul_eq_comp A B)

/-- The identity matrix acts as the identity map under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) : (1 : Matrix α α ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix α α ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]

/-- Action of `M.toEuclideanLin` on the standard basis vector `EuclideanSpace.single j 1`. -/
theorem toEuclideanLin_single_eq_toLp_col {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (j : β) :
    M.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (M.col j) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Quadratic form of `Mᵀ * M` equals the squared norm `‖M.toEuclideanLin x‖ ^ 2`. -/
theorem inner_transpose_mul_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
  rw [toEuclideanLin_mul_apply Mᵀ M, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- Squared norm of `A_hat` applied to column `a` of `B` equals `(Bᵀ * (A_hatᵀ * A_hat) * B) a a`.
-/
theorem norm_sq_toEuclideanLin_col {N n r : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (a : Fin r) :
    ‖A_hat.toEuclideanLin (WithLp.toLp 2 (B.col a))‖ ^ 2 = (Bᵀ * (A_hatᵀ * A_hat) * B) a a := by
  rw [← toEuclideanLin_single_eq_toLp_col, ← toEuclideanLin_mul_apply A_hat B,
    ← inner_transpose_mul_self (A_hat * B), Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc A_hatᵀ A_hat B, ← Matrix.mul_assoc Bᵀ,
    toEuclideanLin_single_eq_toLp_col, PiLp.inner_apply]
  simp [EuclideanSpace.single, Matrix.col_apply]

/-- Squared Euclidean norm of `A_hat` on the `i`-th top Ritz vector equals the `i`-th descending
eigenvalue of `ritzGram (A_hatᵀ * A_hat) Z`. -/
theorem norm_toEuclideanLin_col_topRitzVectors_sq (A_hat : Matrix (Fin N) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hkp : k ≤ p)
    (hH : (ritzGram (A_hatᵀ * A_hat) Z).IsHermitian) (i : Fin k) :
    ‖A_hat.toEuclideanLin (WithLp.toLp 2
      ((topRitzVectors (A_hatᵀ * A_hat)
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self A_hat) Z hkp).col i))‖ ^ 2 =
      hH.eigenvalues₀ (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) i) := by
  let hA : (A_hatᵀ * A_hat).IsHermitian := isHermitian_transpose_mul_self A_hat
  rw [norm_sq_toEuclideanLin_col A_hat (topRitzVectors (A_hatᵀ * A_hat) hA Z hkp) i,
    topRitzVectors_transpose_mul_mul (A_hatᵀ * A_hat) hA Z hkp hH, Matrix.diagonal_apply_eq]

/-- Euclidean inner product of column `a` of `M` with `u`. -/
theorem inner_toLp_col {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (a : Fin m)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (M.col a), u⟫_ℝ = ∑ r : Fin n, M r a * u.ofLp r := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [conj_trivial, mul_comm]

/-- A matrix `U` satisfying `Uᵀ * U = 1` induces an injective linear map `U.toEuclideanLin`. -/
theorem injective_toEuclideanLin_of_orth {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) : Function.Injective U.toEuclideanLin := fun _ _ hxy ↦ by
  have h := congrArg Uᵀ.toEuclideanLin hxy
  rwa [← toEuclideanLin_mul_apply Uᵀ U, ← toEuclideanLin_mul_apply Uᵀ U, hU,
    toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h

private lemma of_orthonormalBasis_transpose_mul_self {n m : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (b : OrthonormalBasis (Fin m) ℝ W) :
    let M : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
    Mᵀ * M = 1 := by
  intro M; ext j₁ j₂
  rw [show (Mᵀ * M) j₁ j₂ =
      ⟪(b j₁ : EuclideanSpace ℝ (Fin n)), (b j₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ from
    (inner_toLp_col M j₁ (b j₂)).symm]
  change ⟪b j₁, b j₂⟫_ℝ = _; rw [orthonormal_iff_ite.mp b.orthonormal]; simp [Matrix.one_apply]

/-- Any submodule `W ≤ EuclideanSpace ℝ (Fin n)` admits a matrix with `finrank W` orthonormal
columns spanning `W`. -/
theorem exists_orthonormalMatrix_range_eq (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ Z : Matrix (Fin n) (Fin (Module.finrank ℝ W)) ℝ,
      Zᵀ * Z = 1 ∧ LinearMap.range Z.toEuclideanLin = W := by
  let bW := stdOrthonormalBasis ℝ W
  let Z : Matrix (Fin n) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun i j ↦ (bW j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hZcol (j) :
      Z.toEuclideanLin (EuclideanSpace.single j 1) = (bW j : EuclideanSpace ℝ (Fin n)) :=
    toEuclideanLin_single_eq_toLp_col Z j ▸ (by ext i; rfl)
  refine ⟨Z, of_orthonormalBasis_transpose_mul_self bW, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [show x = ∑ j, x.ofLp j • EuclideanSpace.single j 1 from by
      ext j; simp [EuclideanSpace.single, Pi.single_apply], map_sum]
    exact Submodule.sum_mem W fun j _ ↦ by rw [map_smul, hZcol]; exact W.smul_mem _ (bW j).2
  · intro w hw; refine ⟨WithLp.toLp 2 fun j ↦ bW.repr ⟨w, hw⟩ j, ?_⟩
    rw [show WithLp.toLp 2 (fun j ↦ bW.repr ⟨w, hw⟩ j) =
      ∑ j, bW.repr ⟨w, hw⟩ j • EuclideanSpace.single j 1 from by
      ext j; simp [EuclideanSpace.single, Pi.single_apply], map_sum]
    simp_rw [map_smul, hZcol, ← SetLike.val_smul, ← Submodule.coe_sum]
    exact congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)

/-- Every block Krylov subspace admits a matrix `Z` with orthonormal columns spanning it. -/
theorem exists_orthonormalBasis_blockKrylovSubspace (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) :
    ∃ Z : Matrix (Fin n) (Fin (Module.finrank ℝ (blockKrylovSubspace A Ω ℓ))) ℝ,
      Zᵀ * Z = 1 ∧ LinearMap.range Z.toEuclideanLin = blockKrylovSubspace A Ω ℓ :=
  exists_orthonormalMatrix_range_eq (blockKrylovSubspace A Ω ℓ)

/-- If the directed projection gap from `range Q` (`Qᵀ * Q = 1`) to `K_d(A, Ω)` is strictly less
than `1` and `d ≤ ℓ`, then `dim K_ℓ(A, Ω) ≥ k`. -/
theorem le_finrank_blockKrylovSubspace_of_directedProjectionGap_lt_one {d ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin b) ℝ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (hdℓ : d ≤ ℓ)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace A Ω d) < 1) :
    k ≤ Module.finrank ℝ (blockKrylovSubspace A Ω ℓ) := by
  let U := LinearMap.range Q.toEuclideanLin; let Wd := blockKrylovSubspace A Ω d
  have hdimU : Module.finrank ℝ U = k := by
    simpa only [U, finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_orth hQ)
  have hdisj := Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one U Wd hgap
  have hTinj : Function.Injective (Wd.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun u hu ↦ Subtype.ext ((Submodule.disjoint_def.mp hdisj)
      _ u.2 ((Submodule.starProjection_apply_eq_zero_iff Wd).mp (congrArg Subtype.val hu)))
  exact (hdimU ▸ LinearMap.finrank_le_finrank_of_injective hTinj).trans
    (Submodule.finrank_mono (blockKrylovSubspace_mono A Ω hdℓ))

end TopRitz

/-! ### 2. Orthogonal Eigenbasis Extension and Operator/Frobenius Norm Helpers -/

section MatrixHelpers

/-- A matrix `Z` with `Zᵀ * Z = 1` acts isometrically via `Z.toEuclideanLin`. -/
theorem isometry_toEuclideanLin {n m : ℕ} {Z : Matrix (Fin n) (Fin m) ℝ}
    (hZ : Zᵀ * Z = 1) (x : EuclideanSpace ℝ (Fin m)) : ‖Z.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← inner_transpose_mul_self Z x, hZ, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_of_transpose_mul_self {n m : ℕ} {Z : Matrix (Fin n) (Fin m) ℝ}
    (hZ : Zᵀ * Z = 1) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪Z.toEuclideanLin x, Z.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply Zᵀ Z, hZ,
    toEuclideanLin_one_apply]

/-- Orthogonal projection onto `range Z.toEuclideanLin` equals `(Z * Zᵀ).toEuclideanLin` when
`Zᵀ * Z = 1`. -/
theorem starProjection_range_eq_mul_transpose {n m : ℕ} {Z : Matrix (Fin n) (Fin m) ℝ}
    (hZ : Zᵀ * Z = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range Z.toEuclideanLin).starProjection x = (Z * Zᵀ).toEuclideanLin x := by
  refine (LinearMap.range Z.toEuclideanLin).eq_starProjection_of_mem_of_inner_eq_zero
    ⟨Zᵀ.toEuclideanLin x, (toEuclideanLin_mul_apply Z Zᵀ x).symm⟩ ?_
  rintro _ ⟨c, rfl⟩
  rw [inner_sub_left, toEuclideanLin_mul_apply Z Zᵀ,
    inner_toEuclideanLin_of_transpose_mul_self hZ, ← Matrix.conjTranspose_eq_transpose_of_trivial Z,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, sub_self]

/-- If every column of `B` lies in `range Z.toEuclideanLin` and `Zᵀ * Z = 1`, then
`Z * (Zᵀ * B) = B`. -/
theorem mul_transpose_mul_eq_self_of_range {n p r : ℕ} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hZ : Zᵀ * Z = 1) {B : Matrix (Fin n) (Fin r) ℝ}
    (hB : ∀ a : Fin r, WithLp.toLp 2 (B.col a) ∈ LinearMap.range Z.toEuclideanLin) :
    Z * (Zᵀ * B) = B := by
  ext row a
  have hfix := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp row)
    (Submodule.starProjection_eq_self_iff.mpr (hB a))
  rw [starProjection_range_eq_mul_transpose hZ, show (Z * (Zᵀ * B)) row a = ((Z * Zᵀ) * B) row a
    from by simp only [Matrix.mul_assoc]] at *
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Matrix.mul_apply] using hfix

/-- Column concatenation `[Q, Qp]` has orthonormal columns when `Q` and `Qp` are mutually
orthogonal matrices with orthonormal columns. -/
theorem fromCols_transpose_mul_self_eq_one {n r s : ℕ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Qp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Qpᵀ * Qp = 1) (hQQp : Qᵀ * Qp = 0) :
    (Matrix.fromCols Q Qp)ᵀ * Matrix.fromCols Q Qp = 1 := by
  have hQpQ : Qpᵀ * Q = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hQ, hQQp, hQpQ, hQp]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- When `r + s = n`, mutually orthogonal orthonormal blocks `[Q, Qp]` satisfy
`[Q, Qp] * [Q, Qp]ᵀ = 1`. -/
theorem fromCols_mul_transpose_eq_one {n r s : ℕ} (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Qp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Qpᵀ * Qp = 1) (hQQp : Qᵀ * Qp = 0) :
    Matrix.fromCols Q Qp * (Matrix.fromCols Q Qp)ᵀ = 1 := by
  rw [Matrix.transpose_fromCols]
  refine (Matrix.fromCols_mul_fromRows_eq_one_comm
    ((finCongr hrs.symm).trans finSumFinEquiv.symm) Q Qp Qᵀ Qpᵀ).2 ?_
  rw [← Matrix.transpose_fromCols]; exact fromCols_transpose_mul_self_eq_one hQ hQp hQQp

/-- Euclidean `ℓ₂` operator norm of a real diagonal matrix equals the sup-norm of its diagonal. -/
theorem l2OpNorm_diagonal_real {m : ℕ} (d : Fin m → ℝ) :
    Matrix.l2OpNorm (Matrix.diagonal d) = ‖d‖ := by
  rw [Matrix.l2OpNorm_def]; open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_diagonal]

/-- Bound `Matrix.l2OpNorm M ≤ c` from a pointwise Euclidean bound `‖M.toEuclideanLin x‖ ≤ c * ‖x‖`.
-/
theorem l2OpNorm_le_of_forall_norm_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin x‖ ≤ c * ‖x‖) :
    Matrix.l2OpNorm M ≤ c :=
  Matrix.l2OpNorm_def M ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Pointwise Euclidean bound `‖M.toEuclideanLin x‖ ≤ Matrix.l2OpNorm M * ‖x‖`. -/
theorem norm_toEuclideanLin_le_l2OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin x‖ ≤ Matrix.l2OpNorm M * ‖x‖ :=
  Matrix.l2OpNorm_def M ▸ (Matrix.toEuclideanRectCLM M).le_opNorm x

/-- Submultiplicativity of `Matrix.l2OpNorm` with explicit upper bounds `ca` and `cb`. -/
theorem l2OpNorm_mul_le_mul {a b c : ℕ} {A : Matrix (Fin a) (Fin b) ℝ}
    {B : Matrix (Fin b) (Fin c) ℝ} {ca cb : ℝ}
    (hA : Matrix.l2OpNorm A ≤ ca) (hB : Matrix.l2OpNorm B ≤ cb) (hca : 0 ≤ ca) :
    Matrix.l2OpNorm (A * B) ≤ ca * cb :=
  (Matrix.l2OpNorm_mul_le A B).trans (mul_le_mul hA hB (Matrix.l2OpNorm_nonneg _) hca)

/-- `Matrix.l2OpNorm` is invariant under negation. -/
theorem l2OpNorm_neg_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.l2OpNorm (-M) = Matrix.l2OpNorm M := by
  simp only [Matrix.l2OpNorm_def, map_neg, norm_neg]

/-- Orthonormality and spectral diagonalization identities for `hM.eigenvectorUnitary`. -/
theorem herm_unitary_props {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    let U : Matrix (Fin p) (Fin p) ℝ := hM.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * M * U = Matrix.diagonal hM.eigenvalues := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · have h0 := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h0

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `M` equals the sum of squared Euclidean norms of its columns. -/
theorem frobenius_norm_sq_eq_sum_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ j : Fin n, ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ; let f := EuclideanSpace.basisFun (Fin m) ℝ
  have hF : ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) M.toEuclideanLin := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.basisFun_apply]

open scoped Matrix.Norms.Frobenius in
/-- Left-multiplication Frobenius-operator norm inequality `‖M * N‖_F ≤ ‖M‖_2 * ‖N‖_F`. -/
theorem frobenius_norm_mul_le_mul_l2OpNorm {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin p) ℝ) :
    ‖M * N‖ ≤ Matrix.l2OpNorm M * ‖N‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Matrix.l2OpNorm_nonneg M) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col (M * N), frobenius_norm_sq_eq_sum_col N, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [toEuclideanLin_mul_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2OpNorm M _) 2).trans_eq
    (by ring)

open scoped Matrix.Norms.Frobenius in
/-- Transpose invariance of the Frobenius norm. -/
theorem frobenius_norm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simp only [Matrix.frobenius_norm_def, Real.norm_eq_abs, Matrix.transpose_apply]
  rw [Finset.sum_comm]

open scoped Matrix.Norms.Frobenius in
/-- Right-multiplication Frobenius-operator norm inequality `‖M * N‖_F ≤ ‖M‖_F * ‖N‖_2`. -/
theorem frobenius_norm_mul_right_le {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin p) ℝ) :
    ‖M * N‖ ≤ ‖M‖ * Matrix.l2OpNorm N := by
  rw [← frobenius_norm_transpose (M * N), Matrix.transpose_mul]
  exact (frobenius_norm_mul_le_mul_l2OpNorm Nᵀ Mᵀ).trans_eq
    (by rw [Matrix.l2OpNorm_transpose, frobenius_norm_transpose, mul_comm])

/-- Squared singular values of `A_hat` equal the descending eigenvalues of `A_hatᵀ * A_hat`. -/
theorem singularValues_sq_eq_eigenvalues₀ {N n : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ)
    (i : Fin n) :
    (A_hat.toEuclideanLin.singularValues i) ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self A_hat).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self A_hat
  have hlin : (A_hatᵀ * A_hat).toEuclideanLin =
      LinearMap.adjoint A_hat.toEuclideanLin ∘ₗ A_hat.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A_hat,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_eq_comp]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hlin
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    A_hat.toEuclideanLin.isSymmetric_adjoint_comp_self finrank_euclideanSpace
  rw [A_hat.toEuclideanLin.sq_singularValues_of_lt
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) (i.2.trans_eq (Fintype.card_fin n).symm),
    ← hcongr]; rfl

/-- Given an orthonormal matrix `Q` spanning top-`k` singular vectors of `A_hat`, extend `Q` to an
orthogonal eigenbasis `E : Matrix (Fin n) (Fin n) ℝ` diagonalizing `A_hatᵀ * A_hat` with
singular values squared on the diagonal. -/
theorem extend_eigenbasis {N n k : ℕ} (hkn : k ≤ n)
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Qᵀ * Q = 1)
    (hAQ : (A_hatᵀ * A_hat) * Q =
      Q * Matrix.diagonal (fun i : Fin k ↦ (A_hat.toEuclideanLin.singularValues i) ^ 2)) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ,
      Eᵀ * E = 1 ∧ E * Eᵀ = 1 ∧ (∀ i : Fin k, E.col (Fin.castLE hkn i) = Q.col i) ∧
      Eᵀ * (A_hatᵀ * A_hat) * E =
        Matrix.diagonal (fun j : Fin n ↦ (A_hat.toEuclideanLin.singularValues j) ^ 2) := by
  let A := A_hatᵀ * A_hat; let lam : ℕ → ℝ := fun j ↦ (A_hat.toEuclideanLin.singularValues j) ^ 2
  have hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A_hat
  have hSym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let U := LinearMap.range Q.toEuclideanLin
  have hUp_inv : ∀ y ∈ Uᗮ, A.toEuclideanLin y ∈ Uᗮ := fun y hy _ ⟨c, hc⟩ ↦ by
    rw [← hc, ← hSym, ← toEuclideanLin_mul_apply A Q, show A * Q =
      Q * Matrix.diagonal fun i : Fin k ↦ lam i from hAQ, toEuclideanLin_mul_apply]
    exact hy _ ⟨_, rfl⟩
  have hdimUp : Module.finrank ℝ Uᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    have hdimU : Module.finrank ℝ U = k := by
      simpa only [U, finrank_euclideanSpace_fin] using
        LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_orth hQ)
    rw [hdimU, finrank_euclideanSpace_fin] at hsum; omega
  have hTperp := hSym.restrict_invariant hUp_inv
  let w := hTperp.eigenvectorBasis hdimUp; let μ := hTperp.eigenvalues hdimUp
  let Qp : Matrix (Fin n) (Fin (n - k)) ℝ :=
    Matrix.of fun i j ↦ (w j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hQp : Qpᵀ * Qp = 1 := of_orthonormalBasis_transpose_mul_self w
  have hQQp : Qᵀ * Qp = 0 := by
    ext i j
    rw [show (Qᵀ * Qp) i j = ⟪WithLp.toLp 2 (Q.col i), (w j : EuclideanSpace ℝ (Fin n))⟫_ℝ from by
      rw [inner_toLp_col]; simp [Matrix.mul_apply, Matrix.transpose_apply, Qp]]
    exact (w j).2 _ (toEuclideanLin_single_eq_toLp_col Q i ▸ ⟨EuclideanSpace.single i 1, rfl⟩)
  have hAQp : A * Qp = Qp * Matrix.diagonal μ := by
    ext r j
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp r) (by
      simpa [LinearMap.restrict_apply, w, μ] using congrArg
        (Subtype.val : Uᗮ → EuclideanSpace ℝ (Fin n)) (hTperp.apply_eigenvectorBasis hdimUp j) :
      A.toEuclideanLin (w j : EuclideanSpace ℝ (Fin n)) =
        μ j • (w j : EuclideanSpace ℝ (Fin n)))
    change ∑ s : Fin n, A r s * Qp s j = μ j * Qp r j at hr
    rw [Matrix.mul_diagonal, Matrix.mul_apply, hr, mul_comm]
  have hkn_add : k + (n - k) = n := Nat.add_sub_of_le hkn
  let e : Fin n ≃ Fin k ⊕ Fin (n - k) := (finCongr hkn_add.symm).trans finSumFinEquiv.symm
  let M_cols := Matrix.fromCols Q Qp
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j ↦ M_cols r (e j)
  have hEtE : Eᵀ * E = 1 := by
    ext a b; change (M_colsᵀ * M_cols) (e a) (e b) = (1 : Matrix (Fin n) (Fin n) ℝ) a b
    rw [fromCols_transpose_mul_self_eq_one hQ hQp hQQp, Matrix.one_apply, Matrix.one_apply,
      if_congr e.injective.eq_iff rfl rfl]
  have hM_Mt := fromCols_mul_transpose_eq_one hkn_add hQ hQp hQQp
  have hEEt : E * Eᵀ = 1 := by
    ext a b; change ∑ j : Fin n, M_cols a (e j) * M_cols b (e j) = _
    rw [e.sum_comp fun x ↦ M_cols a x * M_cols b x]; exact congrFun (congrFun hM_Mt a) b
  let ν : Fin n → ℝ := fun j ↦ match e j with | Sum.inl i => lam i | Sum.inr j' => μ j'
  have hQpQ : Qpᵀ * Q = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  have hMA : M_colsᵀ * A * M_cols =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin k ↦ lam i) 0 0 (Matrix.diagonal μ) := by
    rw [Matrix.mul_assoc, Matrix.mul_fromCols,
      show A * Q = Q * Matrix.diagonal fun i : Fin k ↦ lam i from hAQ, hAQp,
      Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc, hQ, hQp, hQQp, hQpQ, Matrix.one_mul, Matrix.zero_mul]
  have hEtAE : Eᵀ * A * E = Matrix.diagonal ν := by
    ext a b; change (M_colsᵀ * A * M_cols) (e a) (e b) = _
    rw [hMA, Matrix.fromBlocks_diagonal]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.diagonal_apply_eq, ν]
      cases e a <;> rfl
    · rw [Matrix.diagonal_apply_ne _ (e.injective.ne hab), Matrix.diagonal_apply_ne _ hab]
  have hle_μ : ∀ j : Fin (n - k), lam (k + j.1) ≤ μ j := by
    have hinter := Matrix.Interlaces.conjTranspose_mul_mul hA
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQp)
    have hQpA : Qpᴴ * A * Qp = Matrix.diagonal μ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, hAQp,
        ← Matrix.mul_assoc, hQp, Matrix.one_mul]
    have hD := Matrix.isHermitian_diagonal μ
    let wD := (EuclideanSpace.basisFun (Fin (n - k)) ℝ).reindex
      (finCongr (Fintype.card_fin (n - k))).symm
    have heigD : hD.eigenvalues₀ = fun i ↦ μ (Fin.cast (Fintype.card_fin (n - k)) i) :=
      LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace wD
        (fun _ _ hab ↦ hTperp.eigenvalues_antitone hdimUp hab) fun i ↦ by
        simp only [wD, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
          EuclideanSpace.basisFun_apply]
        ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    intro j; let i := (finCongr (Fintype.card_fin (n - k)).symm j).rev
    have hup := hinter.le_eigenvaluesInc i
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hQpA _ hD, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvaluesInc_def, heigD, Fin.rev_rev] at hup
    have hkjn : k + j.1 < n := by omega
    rw [show (Fin.castLE hinter.card_le i).rev =
      Fin.cast (Fintype.card_fin n).symm ⟨k + j.1, hkjn⟩ from Fin.ext (by
        simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast, i, finCongr_apply,
          Fintype.card_fin]; omega)] at hup
    exact (singularValues_sq_eq_eigenvalues₀ A_hat ⟨k + j.1, hkjn⟩).trans_le hup
  have htr_eq : A.trace = (∑ i : Fin k, lam i) + ∑ j : Fin (n - k), μ j := by
    calc A.trace = ((A * M_cols) * M_colsᵀ).trace := by rw [Matrix.mul_assoc, hM_Mt, Matrix.mul_one]
      _ = (M_colsᵀ * A * M_cols).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (∑ i : Fin k, lam i) + ∑ j : Fin (n - k), μ j := by
          simp [hMA, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have htr_A : A.trace = (∑ i : Fin k, lam i) + ∑ j : Fin (n - k), lam (k + j.1) := by
    rw [hA.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    let π := (finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
    have h1 : (∑ j : Fin n, hA.eigenvalues j) = ∑ j : Fin n, lam j := by
      rw [← π.sum_comp hA.eigenvalues]
      exact Finset.sum_congr rfl fun j _ ↦ (hA.eigenvalues_apply_equivOfCardEq _).trans
        (singularValues_sq_eq_eigenvalues₀ A_hat j).symm
    rw [h1, ← (finCongr hkn_add).sum_comp fun j : Fin n ↦ lam j.1, Fin.sum_univ_add]; congr 1
  have hμ_eq (j : Fin (n - k)) : μ j = lam (k + j) :=
    ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hle_μ a).mp (by linarith only [htr_eq, htr_A]) j
      (Finset.mem_univ _)).symm
  have he_inl (i : Fin k) : e.symm (Sum.inl i) = Fin.castLE hkn i := by ext; simp [e]
  refine ⟨E, hEtE, hEEt, fun i ↦ by
    ext r; simp [E, Matrix.col_apply, M_cols, Matrix.fromCols,
      (e.symm_apply_eq.mp (he_inl i)).symm], ?_⟩
  rw [hEtAE]; congr 1; funext j; dsimp only [ν]
  rcases hj : e j with i | j'
  · rw [(e.symm_apply_apply j ▸ congrArg e.symm hj ▸ he_inl i : j = Fin.castLE hkn i)]; rfl
  · have hj_val : j.1 = k + j'.1 := by
      have := congrArg (fun x : Fin n ↦ x.1) (e.symm_apply_apply j)
      simpa [hj, e] using this.symm
    change μ j' = lam j.1; rw [hj_val, hμ_eq j']

/-- Triangle inequality for subtraction in `Matrix.l2OpNorm`. -/
theorem l2OpNorm_sub_le {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.l2OpNorm (M₁ - M₂) ≤ Matrix.l2OpNorm M₁ + Matrix.l2OpNorm M₂ := by
  rw [Matrix.l2OpNorm_def, Matrix.l2OpNorm_def, Matrix.l2OpNorm_def, map_sub]; exact norm_sub_le _ _

/-- A matrix `U` with `Uᵀ * U = 1` has `Matrix.l2OpNorm U ≤ 1`. -/
theorem l2OpNorm_le_one_of_transpose_mul_self {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : Matrix.l2OpNorm U ≤ 1 :=
  Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hU)

/-- A matrix `U` with `Uᵀ * U = 1` has `Matrix.l2OpNorm Uᵀ ≤ 1`. -/
theorem l2OpNorm_transpose_le_one {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : Matrix.l2OpNorm Uᵀ ≤ 1 :=
  (Matrix.l2OpNorm_transpose U).symm ▸ l2OpNorm_le_one_of_transpose_mul_self hU

/-- Product of two contractions in `Matrix.l2OpNorm` is a contraction. -/
theorem l2OpNorm_mul_le_one {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hA : Matrix.l2OpNorm A ≤ 1) (hB : Matrix.l2OpNorm B ≤ 1) :
    Matrix.l2OpNorm (A * B) ≤ 1 :=
  (l2OpNorm_mul_le_mul hA hB zero_le_one).trans_eq (mul_one _)

open scoped Matrix.Norms.Frobenius in
/-- Left multiplication by an orthonormal-column matrix `B` preserves the Frobenius norm. -/
theorem frobenius_norm_orth_left_mul {m n p : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : Bᵀ * B = 1) (M : Matrix (Fin n) (Fin p) ℝ) : ‖B * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_col (B * M), frobenius_norm_sq_eq_sum_col M]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toEuclideanLin_mul_apply, isometry_toEuclideanLin hB]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean identity for the Frobenius norm of `B₁ * M₁ + B₂ * M₂` when `B₁, B₂` are mutually
orthogonal orthonormal matrices. -/
theorem frobenius_norm_orth_add_sq {m r s p : ℕ}
    {B₁ : Matrix (Fin m) (Fin r) ℝ} {B₂ : Matrix (Fin m) (Fin s) ℝ}
    (hB₁ : B₁ᵀ * B₁ = 1) (hB₂ : B₂ᵀ * B₂ = 1) (hB₁₂ : B₁ᵀ * B₂ = 0)
    (M₁ : Matrix (Fin r) (Fin p) ℝ) (M₂ : Matrix (Fin s) (Fin p) ℝ) :
    ‖B₁ * M₁ + B₂ * M₂‖ ^ 2 = ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col M₁,
    frobenius_norm_sq_eq_sum_col M₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have horth : ⟪B₁.toEuclideanLin (M₁.toEuclideanLin (EuclideanSpace.single j 1)),
      B₂.toEuclideanLin (M₂.toEuclideanLin (EuclideanSpace.single j 1))⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply B₂ᵀ B₁,
      show B₂ᵀ * B₁ = 0 by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hB₁₂,
      map_zero, LinearMap.zero_apply, inner_zero_left]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
    isometry_toEuclideanLin hB₁, isometry_toEuclideanLin hB₂]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius residual `‖A_hat - A_hat * B * Bᵀ‖_F ^ 2` equals `‖A_hat‖_F ^ 2` minus
`∑ a, ‖A_hat *ᵥ B.col a‖ ^ 2` when `Bᵀ * B = 1`. -/
theorem frobenius_norm_sq_sub_mul_transpose_of_orthonormal {N n r : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) {B : Matrix (Fin n) (Fin r) ℝ} (hB : Bᵀ * B = 1) :
    ‖A_hat - A_hat * B * Bᵀ‖ ^ 2 =
      ‖A_hat‖ ^ 2 - ∑ a : Fin r, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (B.col a))‖ ^ 2 := by
  rw [← frobenius_norm_transpose (A_hat - A_hat * B * Bᵀ), ← frobenius_norm_transpose A_hat]
  have htr : (A_hat - A_hat * B * Bᵀ)ᵀ = A_hatᵀ - (B * Bᵀ) * A_hatᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hAB : ‖(A_hat * B)ᵀ‖ ^ 2 =
      ∑ a : Fin r, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (B.col a))‖ ^ 2 := by
    rw [frobenius_norm_transpose, frobenius_norm_sq_eq_sum_col]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_single_eq_toLp_col]
  rw [htr, ← hAB, Matrix.transpose_mul, ← frobenius_norm_orth_left_mul hB (Bᵀ * A_hatᵀ),
    ← Matrix.mul_assoc B Bᵀ A_hatᵀ, frobenius_norm_sq_eq_sum_col,
    frobenius_norm_sq_eq_sum_col A_hatᵀ, frobenius_norm_sq_eq_sum_col ((B * Bᵀ) * A_hatᵀ),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set x := A_hatᵀ.toEuclideanLin (EuclideanSpace.single j 1)
  have hpyth :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection x (LinearMap.range B.toEuclideanLin)
  rw [Submodule.starProjection_orthogonal_val, starProjection_range_eq_mul_transpose hB] at hpyth
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply (B * Bᵀ) A_hatᵀ]
  linarith only [hpyth]

open scoped Matrix.Norms.Frobenius in
/-- Optimality of orthogonal row-space projection `A_hat * B * Bᵀ` in Frobenius norm over all
matrices `M` whose rows lie in `range B.toEuclideanLin`. -/
theorem frobenius_norm_sub_proj_le_of_range_transpose_le {N n r : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) {B : Matrix (Fin n) (Fin r) ℝ} (hB : Bᵀ * B = 1)
    {M : Matrix (Fin N) (Fin n) ℝ}
    (hM : ∀ j : Fin N, WithLp.toLp 2 (Mᵀ.col j) ∈ LinearMap.range B.toEuclideanLin) :
    ‖A_hat - A_hat * B * Bᵀ‖ ≤ ‖A_hat - M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobenius_norm_transpose (A_hat - A_hat * B * Bᵀ), ← frobenius_norm_transpose (A_hat - M),
    frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set x := A_hatᵀ.toEuclideanLin (EuclideanSpace.single j 1)
  set y := Mᵀ.toEuclideanLin (EuclideanSpace.single j 1)
  set P := LinearMap.range B.toEuclideanLin
  have hy : y ∈ P := by simpa only [y, toEuclideanLin_single_eq_toLp_col] using hM j
  have hproj : ((A_hat - A_hat * B * Bᵀ)ᵀ).toEuclideanLin (EuclideanSpace.single j 1) =
      x - P.starProjection x := by
    rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply B Bᵀ,
      ← starProjection_range_eq_mul_transpose hB]
  have hdiff : ((A_hat - M)ᵀ).toEuclideanLin (EuclideanSpace.single j 1) =
      (x - P.starProjection x) + (P.starProjection x - y) := by
    rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]; exact (sub_add_sub_cancel x _ y).symm
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.inner_left_of_mem_orthogonal
      (Submodule.sub_mem _ (P.starProjection_apply_mem x) hy)
      (P.sub_starProjection_mem_orthogonal x))
  rw [hproj, hdiff]; simp only [← sq] at hpyth
  linarith only [hpyth, sq_nonneg ‖P.starProjection x - y‖]

end MatrixHelpers

end Papers.arxiv_2507_10144
