module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.NumericalAnalysis.Approximation.AbsApprox
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2507_09165.MatrixNorms

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral PSD Projection, Matrix Filtering Bounds, and Bernstein Lower Bound

Formalization of orthogonal PSD cone projection, spectral decomposition formulas, rescaled matrix
polynomial filtering bounds, composite polynomial evaluation `compPolyList`, and Bernstein's
`Ω(1 / d)` uniform approximation lower bound for `frelu` from `arXiv:2507.09165`:
1. **PSD cone projection**: `psdConeProj`, agreement with `(ProperCone.psdCone n).proj` and
   `cfc frelu`, Higham's Frobenius argmin/uniqueness, and the `½ ‖Y - X‖_F²` variational form.
2. **Spectral formulas and matrix sign**: `Q * diagonal d * Qᵀ` formulas for `cfc`, `psdConeProj`,
   `cfc signPaper`, `X ^ m`, and `Polynomial.aeval X p`, plus the matrix-sign identity
   `(1 / 2) • (X * (1 + cfc signPaper X)) = psdConeProj X`.
3. **Rescaling, filtering, and composition**: spectral interval inclusion `M⁻¹ • X`, operator and
   Frobenius projection bounds, `compPolyList`, `compPolyList_isOdd`, and degree multiplicativity
   `ds.prod`.
4. **Bernstein lower bound**: `bestUniformError (-1) 1 d freluIcc = (1 / 2) * ... absIcc` and
   the `1 / (40 * ε) < m` degree lower bound for `2 * m + 1`.

## Main declarations

`Papers.arxiv_2507_09165.psdConeProj`, `Papers.arxiv_2507_09165.psdConeProj_argmin`,
`Papers.arxiv_2507_09165.psdConeProj_argmin_unique`,
`Papers.arxiv_2507_09165.half_frobNorm_sq_sub_psdConeProj_le`,
`Papers.arxiv_2507_09165.psdConeProj_eq_orthogonal_conj_diagonal`,
`Papers.arxiv_2507_09165.pow_eq_orthogonal_conj_diagonal`,
`Papers.arxiv_2507_09165.aeval_eq_orthogonal_conj_diagonal`,
`Papers.arxiv_2507_09165.psdConeProj_eq_half_mul_one_add_cfc_signPaper`,
`Papers.arxiv_2507_09165.spectrum_smul_inv_subset_Icc`,
`Papers.arxiv_2507_09165.l2OpNorm_rescaled_aeval_sub_psdConeProj_le`,
`Papers.arxiv_2507_09165.frobNorm_rescaled_aeval_sub_psdConeProj_le`,
`Papers.arxiv_2507_09165.compPolyList`, `Papers.arxiv_2507_09165.compPolyList_isOdd`,
`Papers.arxiv_2507_09165.compPolyList_mem_degreeLE`,
`Papers.arxiv_2507_09165.bestUniformError_freluIcc_eq_half_absIcc`,
`Papers.arxiv_2507_09165.lt_bestUniformError_freluIcc_two_mul`,
`Papers.arxiv_2507_09165.one_div_forty_mul_lt_of_forall_frelu_sub_le`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/intro-new.tex`: `\label{eq:intro:psdcone-proj}`, `\label{eq:X-spectral-decomposition}`,
  `\label{eq:intro:closed-form}`, `\label{eq:spectral-operator}`,
  `\label{eq:polynomial-filter-overview}`, `\label{eq:composite-polynomial-filter}`, and Bernstein
  `1/d` lower-bound discussion.
- `sections/related-works.tex`: `\label{eq:matrix-sign}`.
- `sections/method_new.tex`: spectral rescaling to `[-1, 1]` and total composite degree `∏ d_t`.
-/

public section

open scoped Polynomial Real Matrix

namespace Papers.arxiv_2507_09165

/-! ### 1. Orthogonal PSD Cone Projection and Higham's Variational Characterization -/

section PsdConeProj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal projection of a real square matrix onto the PSD cone, returning
`hX.posSemidefPart` when `X` is symmetric (`X.IsHermitian`) and `0` otherwise. -/
noncomputable def psdConeProj (X : Matrix n n ℝ) : Matrix n n ℝ :=
  if hX : X.IsHermitian then hX.posSemidefPart else 0

/-- Definitional unfolding of `psdConeProj`. -/
theorem psdConeProj_def (X : Matrix n n ℝ) :
    psdConeProj X = if hX : X.IsHermitian then hX.posSemidefPart else 0 := by rfl

/-- On symmetric (`IsHermitian`) matrices, `psdConeProj` agrees with
`Matrix.IsHermitian.posSemidefPart`. -/
theorem psdConeProj_of_isHermitian {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    psdConeProj X = hX.posSemidefPart := by rw [psdConeProj_def]; split_ifs; rfl

/-- Off symmetric matrices, `psdConeProj` evaluates to `0`. -/
theorem psdConeProj_of_not_isHermitian {X : Matrix n n ℝ} (hX : ¬ X.IsHermitian) :
    psdConeProj X = 0 := by rw [psdConeProj_def]; split_ifs; rfl

/-- `psdConeProj X` is always symmetric (`IsHermitian`). -/
theorem isHermitian_psdConeProj (X : Matrix n n ℝ) : (psdConeProj X).IsHermitian := by
  by_cases hX : X.IsHermitian
  · rw [psdConeProj_of_isHermitian hX]; exact hX.isHermitian_posSemidefPart
  · rw [psdConeProj_of_not_isHermitian hX]; exact Matrix.isHermitian_zero

/-- `psdConeProj X` is always positive semidefinite. -/
theorem posSemidef_psdConeProj (X : Matrix n n ℝ) : (psdConeProj X).PosSemidef := by
  by_cases hX : X.IsHermitian
  · rw [psdConeProj_of_isHermitian hX]; exact hX.posSemidef_posSemidefPart
  · rw [psdConeProj_of_not_isHermitian hX]; exact Matrix.PosSemidef.zero

/-- `psdConeProj 0 = 0`. -/
@[simp] theorem psdConeProj_zero : psdConeProj (0 : Matrix n n ℝ) = 0 := by
  rw [psdConeProj_of_isHermitian Matrix.isHermitian_zero,
    Matrix.IsHermitian.posSemidefPart_zero]

/-- `psdConeProj 1 = 1`. -/
@[simp] theorem psdConeProj_one : psdConeProj (1 : Matrix n n ℝ) = 1 := by
  rw [psdConeProj_of_isHermitian Matrix.isHermitian_one,
    Matrix.IsHermitian.posSemidefPart_one]

/-- Every positive semidefinite matrix is fixed by `psdConeProj`. -/
theorem psdConeProj_eq_self_of_posSemidef {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    psdConeProj X = X := by
  rw [psdConeProj_of_isHermitian hX.isHermitian,
    Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hX]

/-- `psdConeProj` is idempotent on all real square matrices. -/
@[simp] theorem psdConeProj_idempotent (X : Matrix n n ℝ) :
    psdConeProj (psdConeProj X) = psdConeProj X :=
  psdConeProj_eq_self_of_posSemidef (posSemidef_psdConeProj X)

/-- On symmetric matrices, `psdConeProj X` equals `cfc frelu X`. -/
theorem psdConeProj_eq_cfc_frelu {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    psdConeProj X = cfc frelu X := by
  rw [psdConeProj_of_isHermitian hX, hX.posSemidefPart_eq_cfc, frelu_def]

/-- Compatibility with the conic metric projection `(ProperCone.psdCone n).proj` on
`Matrix.SymmFrobenius n`. -/
theorem psdConeProj_eq_properConeProj (A : Matrix.SymmFrobenius n) :
    psdConeProj A.toMatrix = ((ProperCone.psdCone n).proj A).toMatrix := by
  open scoped MatrixOrder in
  rw [ProperCone.psdCone_proj_eq_posPart, Matrix.SymmFrobenius.posPart_def, map_smul, map_add,
    Matrix.SymmFrobenius.toMatrix_absSymm]
  have habs : CFC.sqrt (A.toMatrix * A.toMatrix) = CFC.abs A.toMatrix := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, A.isHermitian_toMatrix.eq]
  rw [habs, add_comm A.toMatrix, CFC.abs_add_self A.toMatrix A.isHermitian_toMatrix.isSelfAdjoint,
    psdConeProj_of_isHermitian A.isHermitian_toMatrix,
    A.isHermitian_toMatrix.posSemidefPart_eq_posPart]
  module

/-- **Higham's best PSD approximation**: `psdConeProj X` minimizes `frobNorm (X - Y)` over all
positive semidefinite matrices `Y`. -/
theorem psdConeProj_argmin {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.PosSemidef) :
    frobNorm (X - psdConeProj X) ≤ frobNorm (X - Y) := by
  open scoped Matrix.Norms.Frobenius in
  rw [psdConeProj_of_isHermitian hX, frobNorm_def, frobNorm_def]
  exact hX.frobenius_norm_sub_posSemidefPart_le hY

/-- **Uniqueness of the PSD projection**: among positive semidefinite matrices `Y`,
`frobNorm (X - Y) = frobNorm (X - psdConeProj X)` holds if and only if `Y = psdConeProj X`. -/
theorem psdConeProj_argmin_unique {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.PosSemidef) :
    frobNorm (X - Y) = frobNorm (X - psdConeProj X) ↔ Y = psdConeProj X := by
  open scoped Matrix.Norms.Frobenius in
  rw [psdConeProj_of_isHermitian hX, frobNorm_def, frobNorm_def]
  exact hX.frobenius_norm_sub_posSemidefPart_eq_iff hY

/-- Variational objective form: `psdConeProj X` minimizes `(1 / 2) * frobNorm (Y - X) ^ 2` over
`Y.PosSemidef`. -/
theorem half_frobNorm_sq_sub_psdConeProj_le {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) :
    (1 / 2 : ℝ) * frobNorm (psdConeProj X - X) ^ 2 ≤ (1 / 2 : ℝ) * frobNorm (Y - X) ^ 2 := by
  rw [frobNorm_sub_comm (psdConeProj X) X, frobNorm_sub_comm Y X]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (frobNorm_nonneg _) (psdConeProj_argmin hX hY) 2) (by positivity)

/-- Variational uniqueness in `½ ‖Y - X‖_F²`: equality holds over `Y.PosSemidef` if and only if
`Y = psdConeProj X`. -/
theorem half_frobNorm_sq_sub_psdConeProj_eq_iff {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) :
    (1 / 2 : ℝ) * frobNorm (Y - X) ^ 2 = (1 / 2 : ℝ) * frobNorm (psdConeProj X - X) ^ 2 ↔
      Y = psdConeProj X := by
  rw [frobNorm_sub_comm Y X, frobNorm_sub_comm (psdConeProj X) X,
    ← psdConeProj_argmin_unique hX hY]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hsq : frobNorm (X - Y) ^ 2 = frobNorm (X - psdConeProj X) ^ 2 := by linarith
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

/-- Positive homogeneity of `psdConeProj`: for `0 ≤ c`,
`psdConeProj (c • X) = c • psdConeProj X`. -/
theorem psdConeProj_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Matrix n n ℝ) :
    psdConeProj (c • X) = c • psdConeProj X := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · by_cases hX : X.IsHermitian
    · have hcX : (c • X).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.eq]
      rw [psdConeProj_of_isHermitian hX, psdConeProj_of_isHermitian hcX,
        hX.posSemidefPart_smul hc hcX]
    · have hcX : ¬ (c • X).IsHermitian := fun hsm ↦ hX <| by
        rw [← inv_smul_smul₀ hcpos.ne' X, Matrix.IsHermitian, Matrix.conjTranspose_smul,
          star_trivial, hsm.eq]
      rw [psdConeProj_of_not_isHermitian hX, psdConeProj_of_not_isHermitian hcX, smul_zero]

end PsdConeProj

/-! ### 2. Spectral Decomposition and Matrix Sign Identity -/

section SpectralDiagonalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix of the form `Q * Matrix.diagonal d * Qᵀ` over `ℝ` is symmetric (`IsHermitian`). -/
theorem isHermitian_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hX : X = Q * Matrix.diagonal d * Qᵀ) : X.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hX, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma toEuclideanLin_diagonal_basisFun (w : n → ℝ) (k : n) :
    Matrix.toEuclideanLin (Matrix.diagonal w) (EuclideanSpace.basisFun n ℝ k) =
      w k • EuclideanSpace.basisFun n ℝ k := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite,
    mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- **Spectral operator formula**: for `X = Q * Matrix.diagonal d * Qᵀ` with `Qᵀ * Q = 1` and any
scalar function `f : ℝ → ℝ`, `cfc f X = Q * Matrix.diagonal (fun i ↦ f (d i)) * Qᵀ`. -/
theorem cfc_eq_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hQ : Qᵀ * Q = 1) (hX : X = Q * Matrix.diagonal d * Qᵀ) (f : ℝ → ℝ) :
    cfc f X = Q * Matrix.diagonal (fun i ↦ f (d i)) * Qᵀ := by
  have hX_herm : X.IsHermitian := isHermitian_orthogonal_conj_diagonal hX
  have hD_herm : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hXQ : X * Q = Q * Matrix.diagonal d := by
    rw [hX, Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hinter := hX_herm.cfc_mul_eq_mul_cfc hD_herm hXQ f
  have hdiag : cfc f (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ f (d i)) := by
    refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun n ℝ).toBasis.ext fun k ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hD_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_diagonal_basisFun d k),
      toEuclideanLin_diagonal_basisFun (fun i ↦ f (d i)) k]
    rfl
  calc cfc f X = cfc f X * (Q * Qᵀ) := by rw [hQQ, Matrix.mul_one]
    _ = (cfc f X * Q) * Qᵀ := by rw [Matrix.mul_assoc]
    _ = Q * cfc f (Matrix.diagonal d) * Qᵀ := by rw [hinter]
    _ = Q * Matrix.diagonal (fun i ↦ f (d i)) * Qᵀ := by rw [hdiag]

/-- Closed-form spectral formula for the PSD cone projection:
`psdConeProj (Q * Matrix.diagonal d * Qᵀ) = Q * Matrix.diagonal (fun i ↦ frelu (d i)) * Qᵀ`. -/
theorem psdConeProj_eq_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hQ : Qᵀ * Q = 1) (hX : X = Q * Matrix.diagonal d * Qᵀ) :
    psdConeProj X = Q * Matrix.diagonal (fun i ↦ frelu (d i)) * Qᵀ := by
  rw [psdConeProj_eq_cfc_frelu (isHermitian_orthogonal_conj_diagonal hX),
    cfc_eq_orthogonal_conj_diagonal hQ hX frelu]

/-- Spectral formula for the paper matrix sign function:
`cfc signPaper (Q * Matrix.diagonal d * Qᵀ) = Q * Matrix.diagonal (fun i ↦ signPaper (d i)) * Qᵀ`.
-/
theorem cfc_signPaper_eq_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hQ : Qᵀ * Q = 1) (hX : X = Q * Matrix.diagonal d * Qᵀ) :
    cfc signPaper X = Q * Matrix.diagonal (fun i ↦ signPaper (d i)) * Qᵀ :=
  cfc_eq_orthogonal_conj_diagonal hQ hX signPaper

/-- Spectral power formula: for `X = Q * Matrix.diagonal d * Qᵀ` with `Qᵀ * Q = 1` and `m : ℕ`,
`X ^ m = Q * Matrix.diagonal (fun i ↦ d i ^ m) * Qᵀ`. -/
theorem pow_eq_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hQ : Qᵀ * Q = 1) (hX : X = Q * Matrix.diagonal d * Qᵀ) (m : ℕ) :
    X ^ m = Q * Matrix.diagonal (fun i ↦ d i ^ m) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  induction m with
  | zero =>
    have hdiag1 : Matrix.diagonal (fun _ : n ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    simpa only [pow_zero, hdiag1, Matrix.mul_one] using hQQ.symm
  | succ m ih =>
    rw [pow_succ, ih, hX]
    calc (Q * Matrix.diagonal (fun i ↦ d i ^ m) * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ)
        = Q * Matrix.diagonal (fun i ↦ d i ^ m) * (Qᵀ * Q) * Matrix.diagonal d * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ d i ^ m) * Matrix.diagonal d) * Qᵀ := by
            rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ d i ^ (m + 1)) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i ^ m * d i) =
              fun i ↦ d i ^ (m + 1) from funext fun i ↦ (pow_succ (d i) m).symm]

/-- Spectral polynomial evaluation formula:
`Polynomial.aeval (Q * Matrix.diagonal d * Qᵀ) p =
  Q * Matrix.diagonal (fun i ↦ p.eval (d i)) * Qᵀ`. -/
theorem aeval_eq_orthogonal_conj_diagonal {X Q : Matrix n n ℝ} {d : n → ℝ}
    (hQ : Qᵀ * Q = 1) (hX : X = Q * Matrix.diagonal d * Qᵀ) (p : ℝ[X]) :
    Polynomial.aeval X p = Q * Matrix.diagonal (fun i ↦ p.eval (d i)) * Qᵀ := by
  rw [← cfc_polynomial p X (isHermitian_orthogonal_conj_diagonal hX).isSelfAdjoint]
  exact cfc_eq_orthogonal_conj_diagonal hQ hX p.eval

/-- Matrix-sign identity for the PSD cone projection: for any symmetric matrix `X`,
`(1 / 2 : ℝ) • (X * (1 + cfc signPaper X)) = psdConeProj X`. -/
theorem psdConeProj_eq_half_mul_one_add_cfc_signPaper {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    (1 / 2 : ℝ) • (X * (1 + cfc signPaper X)) = psdConeProj X := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ X) := X.finite_real_spectrum.continuousOn g
  have h1 : (1 : Matrix n n ℝ) + cfc signPaper X = cfc (fun x : ℝ ↦ 1 + signPaper x) X := by
    rw [← cfc_const_one ℝ X hX.isSelfAdjoint,
      ← cfc_add X (fun _ ↦ (1 : ℝ)) signPaper (hcont _) (hcont _)]
  rw [h1, hX.mul_cfc, ← cfc_const_mul (1 / 2 : ℝ) _ X (hcont _), psdConeProj_eq_cfc_frelu hX]
  refine cfc_congr fun x _ ↦ ?_
  rw [frelu_eq_half_mul_one_add_signPaper x]; ring

/-- On symmetric matrices, `X * cfc signPaper X` coincides with `X * cfc Real.sign X`
(where `cfc Real.sign X` is the symmetric polar factor of `X`). -/
theorem mul_cfc_signPaper_eq_mul_polarFactor {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    X * cfc signPaper X = X * cfc Real.sign X := by
  rw [hX.mul_cfc, hX.mul_cfc]
  refine cfc_congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [signPaper_eq_sign_of_ne_zero hx]

/-- On invertible matrices, `cfc signPaper X` coincides with `cfc Real.sign X`
(the orthogonal polar factor on invertible symmetric matrices). -/
theorem cfc_signPaper_eq_polarFactor_of_isUnit {X : Matrix n n ℝ}
    (hunit : IsUnit X) : cfc signPaper X = cfc Real.sign X := by
  refine cfc_congr fun x hx ↦ signPaper_eq_sign_of_ne_zero fun h0 ↦ ?_
  subst h0; exact (spectrum.zero_notMem_iff ℝ).mpr hunit hx

end SpectralDiagonalization

/-! ### 3. Rescaling, Filtering Error Bounds, and Composite Polynomials -/

section RescalingAndErrorBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluating a real polynomial at a real symmetric matrix yields a symmetric matrix. -/
theorem isHermitian_aeval_of_isHermitian {X : Matrix n n ℝ} (hX : X.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval X p).IsHermitian := by
  rw [← cfc_polynomial p X hX.isSelfAdjoint]; exact cfc_predicate p.eval X

/-- Rescaling a symmetric matrix `X` with `l2OpNorm X ≤ M` by `M⁻¹` (`0 < M`) places its real
spectrum inside `Set.Icc (-1 : ℝ) 1`. -/
theorem spectrum_smul_inv_subset_Icc {X : Matrix n n ℝ} (hX : X.IsHermitian) {M : ℝ}
    (hM : 0 < M) (hXM : l2OpNorm X ≤ M) : spectrum ℝ (M⁻¹ • X) ⊆ Set.Icc (-1 : ℝ) 1 := by
  have hmX : (M⁻¹ • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.eq]
  intro μ hμ; rw [hmX.spectrum_real_eq_range_eigenvalues] at hμ; obtain ⟨i, rfl⟩ := hμ
  refine abs_le.mp ?_
  calc |hmX.eigenvalues i|
      = ‖hmX.eigenvalues i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖hmX.eigenvalues‖ := norm_le_pi_norm hmX.eigenvalues i
    _ = l2OpNorm (M⁻¹ • X) := (l2OpNorm_eq_norm_eigenvalues hmX).symm
    _ = M⁻¹ * l2OpNorm X := by rw [l2OpNorm_smul, abs_of_pos (inv_pos.mpr hM)]
    _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hXM (inv_nonneg.mpr hM.le)
    _ = 1 := inv_mul_cancel₀ hM.ne'

/-- Spectral `ℓ²` operator norm error bound between `Polynomial.aeval X p` and `cfc f X` from
uniform closeness on `spectrum ℝ X`. -/
theorem l2OpNorm_cfc_sub_aeval_le {X : Matrix n n ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ)
    (p : ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ μ ∈ spectrum ℝ X, |p.eval μ - f μ| ≤ δ) :
    l2OpNorm (Polynomial.aeval X p - cfc f X) ≤ δ := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ X) := X.finite_real_spectrum.continuousOn g
  have hsub : Polynomial.aeval X p - cfc f X = cfc (fun μ ↦ p.eval μ - f μ) X := by
    rw [← cfc_polynomial p X hX.isSelfAdjoint, cfc_sub p.eval f X (hcont _) (hcont _)]
  rw [hsub]; exact l2OpNorm_cfc_le hX hδ hp

/-- Spectral Frobenius norm error bound between `Polynomial.aeval X p` and `cfc f X` from uniform
closeness on `spectrum ℝ X`. -/
theorem frobNorm_cfc_sub_aeval_le {X : Matrix n n ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ)
    (p : ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ μ ∈ spectrum ℝ X, |p.eval μ - f μ| ≤ δ) :
    frobNorm (Polynomial.aeval X p - cfc f X) ≤ √(Fintype.card n : ℝ) * δ :=
  (frobNorm_le_sqrt_card_mul_l2OpNorm _).trans
    (mul_le_mul_of_nonneg_left (l2OpNorm_cfc_sub_aeval_le hX f p hδ hp) (Real.sqrt_nonneg _))

/-- Rescaled polynomial filtering error bound in `l2OpNorm` for `psdConeProj`. -/
theorem l2OpNorm_rescaled_aeval_sub_psdConeProj_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (p : ℝ[X]) {δ : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - frelu x| ≤ δ) :
    l2OpNorm (M • Polynomial.aeval (M⁻¹ • X) p - psdConeProj X) ≤ M * δ := by
  have hmX : (M⁻¹ • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.eq]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hp 0 (by norm_num))
  have hspec : ∀ μ ∈ spectrum ℝ (M⁻¹ • X), |p.eval μ - frelu μ| ≤ δ :=
    fun μ hμ ↦ hp μ (spectrum_smul_inv_subset_Icc hX hM hXM hμ)
  have hproj : M • cfc frelu (M⁻¹ • X) = psdConeProj X := by
    rw [← psdConeProj_eq_cfc_frelu hmX, ← psdConeProj_smul_of_nonneg hM.le, smul_inv_smul₀ hM.ne']
  calc l2OpNorm (M • Polynomial.aeval (M⁻¹ • X) p - psdConeProj X)
      = l2OpNorm (M • (Polynomial.aeval (M⁻¹ • X) p - cfc frelu (M⁻¹ • X))) := by
          rw [smul_sub, hproj]
    _ = M * l2OpNorm (Polynomial.aeval (M⁻¹ • X) p - cfc frelu (M⁻¹ • X)) := by
          rw [l2OpNorm_smul, abs_of_pos hM]
    _ ≤ M * δ :=
          mul_le_mul_of_nonneg_left (l2OpNorm_cfc_sub_aeval_le hmX frelu p hδ hspec) hM.le

/-- Rescaled polynomial filtering error bound in `frobNorm` for `psdConeProj`. -/
theorem frobNorm_rescaled_aeval_sub_psdConeProj_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (p : ℝ[X]) {δ : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - frelu x| ≤ δ) :
    frobNorm (M • Polynomial.aeval (M⁻¹ • X) p - psdConeProj X) ≤
      √(Fintype.card n : ℝ) * (M * δ) :=
  (frobNorm_le_sqrt_card_mul_l2OpNorm _).trans
    (mul_le_mul_of_nonneg_left
      (l2OpNorm_rescaled_aeval_sub_psdConeProj_le hX hM hXM p hp) (Real.sqrt_nonneg _))

end RescalingAndErrorBounds

section CompositePolynomials

/-- Composition `f_T ∘ ⋯ ∘ f_1` of a list of univariate real polynomials `fs = [f_1, ..., f_T]`,
defaulting to `Polynomial.X` on the empty list. -/
noncomputable def compPolyList (fs : List ℝ[X]) : ℝ[X] :=
  fs.foldl (fun acc f ↦ f.comp acc) Polynomial.X

/-- Definitional unfolding of `compPolyList`. -/
theorem compPolyList_def (fs : List ℝ[X]) :
    compPolyList fs = fs.foldl (fun acc f ↦ f.comp acc) Polynomial.X := by rfl

/-- The empty composite polynomial is `Polynomial.X`. -/
@[simp] theorem compPolyList_nil : compPolyList [] = Polynomial.X := by rfl

/-- A singleton composite polynomial simplifies to its sole component. -/
@[simp] theorem compPolyList_singleton (f : ℝ[X]) : compPolyList [f] = f := by
  simp [compPolyList_def]

/-- Appending a polynomial `f` to `fs` composes `f` on the outside of `compPolyList fs`. -/
@[simp] theorem compPolyList_concat (fs : List ℝ[X]) (f : ℝ[X]) :
    compPolyList (fs ++ [f]) = f.comp (compPolyList fs) := by
  rw [compPolyList_def, compPolyList_def, List.foldl_append]; rfl

private lemma foldl_comp_append (fs gs : List ℝ[X]) (acc : ℝ[X]) :
    (fs ++ gs).foldl (fun a f ↦ f.comp a) acc =
      (gs.foldl (fun a f ↦ f.comp a) Polynomial.X).comp (fs.foldl (fun a f ↦ f.comp a) acc) := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [← List.append_assoc, List.foldl_append, ih, List.foldl_append]; simp [Polynomial.comp_assoc]

/-- Concatenating two polynomial lists composes their composite polynomials. -/
theorem compPolyList_append (fs gs : List ℝ[X]) :
    compPolyList (fs ++ gs) = (compPolyList gs).comp (compPolyList fs) :=
  foldl_comp_append fs gs Polynomial.X

private lemma foldl_comp_eval (fs : List ℝ[X]) (acc : ℝ[X]) (x : ℝ) :
    (fs.foldl (fun a f ↦ f.comp a) acc).eval x = fs.foldl (fun y f ↦ f.eval y) (acc.eval x) := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih => simp only [List.foldl_cons]; rw [ih (f.comp acc), Polynomial.eval_comp]

/-- Scalar evaluation of `compPolyList` via sequential polynomial evaluation. -/
theorem compPolyList_eval (fs : List ℝ[X]) (x : ℝ) :
    (compPolyList fs).eval x = fs.foldl (fun y f ↦ f.eval y) x := by
  simpa only [compPolyList_def, Polynomial.eval_X] using foldl_comp_eval fs Polynomial.X x

private lemma foldl_comp_aeval {A : Type*} [Semiring A] [Algebra ℝ A] (X : A)
    (fs : List ℝ[X]) (acc : ℝ[X]) :
    Polynomial.aeval X (fs.foldl (fun a f ↦ f.comp a) acc) =
      fs.foldl (fun Y f ↦ Polynomial.aeval Y f) (Polynomial.aeval X acc) := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih => simp only [List.foldl_cons]; rw [ih (f.comp acc), Polynomial.aeval_comp]

/-- Algebra (including matrix) evaluation of `compPolyList` via sequential evaluation
`fs.foldl (fun Y f ↦ Polynomial.aeval Y f) X`. -/
theorem aeval_compPolyList {A : Type*} [Semiring A] [Algebra ℝ A] (X : A) (fs : List ℝ[X]) :
    Polynomial.aeval X (compPolyList fs) = fs.foldl (fun Y f ↦ Polynomial.aeval Y f) X := by
  simpa only [compPolyList_def, Polynomial.aeval_X] using foldl_comp_aeval X fs Polynomial.X

/-- Composing a list of odd polynomials (`Polynomial.IsOdd`) via `compPolyList` yields an odd
polynomial. -/
theorem compPolyList_isOdd {fs : List ℝ[X]} (hfs : ∀ f ∈ fs, f.IsOdd) :
    (compPolyList fs).IsOdd := by
  induction fs using List.reverseRecOn with
  | nil => simpa only [compPolyList_nil] using Polynomial.isOdd_X
  | append_singleton fs f ih =>
    rw [compPolyList_concat]
    exact (hfs f (List.mem_append_right _ (List.mem_singleton.mpr rfl))).comp_isOdd
      (ih fun g hg ↦ hfs g (List.mem_append_left _ hg))

private lemma pow_mem_degreeLE {g : ℝ[X]} {e : ℕ} (hg : g ∈ Polynomial.degreeLE ℝ (e : ℕ))
    (i : ℕ) : g ^ i ∈ Polynomial.degreeLE ℝ (i * e : ℕ) := by
  induction i with
  | zero => rw [pow_zero, zero_mul, Polynomial.mem_degreeLE]; exact Polynomial.degree_one_le
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul, Polynomial.mem_degreeLE]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa only [Nat.cast_add] using add_le_add
      (Polynomial.mem_degreeLE.mp ih) (Polynomial.mem_degreeLE.mp hg)

private lemma comp_mem_degreeLE {f g : ℝ[X]} {d e : ℕ}
    (hf : f ∈ Polynomial.degreeLE ℝ (d : ℕ)) (hg : g ∈ Polynomial.degreeLE ℝ (e : ℕ)) :
    f.comp g ∈ Polynomial.degreeLE ℝ (d * e : ℕ) := by
  rw [Polynomial.comp_eq_aeval, f.as_sum_support_C_mul_X_pow, map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hid : i ≤ d := by
    by_contra hlt
    exact (Polynomial.mem_support_iff.mp hi) <| Polynomial.coeff_eq_zero_of_degree_lt <|
      (Polynomial.mem_degreeLE.mp hf).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_not_ge hlt))
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ _ <| Polynomial.degreeLE_mono
    (Nat.cast_le.mpr (Nat.mul_le_mul_right e hid)) (pow_mem_degreeLE hg i)

private lemma foldl_comp_mem_degreeLE {acc : ℝ[X]} {e : ℕ}
    (hacc : acc ∈ Polynomial.degreeLE ℝ (e : ℕ)) {fs : List ℝ[X]} {ds : List ℕ}
    (h : List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ)) fs ds) :
    fs.foldl (fun a f ↦ f.comp a) acc ∈ Polynomial.degreeLE ℝ (e * ds.prod : ℕ) := by
  induction h generalizing acc e with
  | nil => simpa only [List.foldl_nil, List.prod_nil, mul_one] using hacc
  | @cons f d fs ds hfd _ ih =>
    simp only [List.foldl_cons, List.prod_cons]
    have hcomp : f.comp acc ∈ Polynomial.degreeLE ℝ (e * d : ℕ) := by
      rw [mul_comm e d]; exact comp_mem_degreeLE hfd hacc
    simpa only [mul_assoc] using ih hcomp

/-- Degree bound for composite polynomials in `List.Forall₂` form: if each component `f_t` lies in
`Polynomial.degreeLE ℝ (d_t : ℕ)`, then `compPolyList fs ∈ Polynomial.degreeLE ℝ (ds.prod : ℕ)`. -/
theorem compPolyList_mem_degreeLE {fs : List ℝ[X]} {ds : List ℕ}
    (h : List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ)) fs ds) :
    compPolyList fs ∈ Polynomial.degreeLE ℝ (ds.prod : ℕ) := by
  have hX : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ (1 : ℕ) :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le
  simpa only [compPolyList_def, one_mul] using foldl_comp_mem_degreeLE hX h

/-- Indexed degree bound for composite polynomials: if `fs.length = ds.length` and
`fs[i] ∈ Polynomial.degreeLE ℝ (ds[i] : ℕ)` for every `i`, then
`compPolyList fs ∈ Polynomial.degreeLE ℝ (ds.prod : ℕ)`. -/
theorem compPolyList_mem_degreeLE_of_length {fs : List ℝ[X]} {ds : List ℕ}
    (hfs : fs.length = ds.length)
    (hdeg : ∀ i : Fin fs.length,
      fs[i] ∈ Polynomial.degreeLE ℝ ((ds[i]'(hfs ▸ i.isLt) : ℕ))) :
    compPolyList fs ∈ Polynomial.degreeLE ℝ (ds.prod : ℕ) :=
  compPolyList_mem_degreeLE (List.forall₂_iff_get.mpr ⟨hfs, fun i hi _ ↦ hdeg ⟨i, hi⟩⟩)

end CompositePolynomials

/-! ### 4. Bernstein `Ω(1 / d)` Lower Bound for `freluIcc` -/

section BernsteinLowerBound

private lemma frelu_sub_half_X_add_eq (p q : ℝ[X]) (x : ℝ)
    (hpq : p = Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + q)) :
    frelu x - p.eval x = (1 / 2 : ℝ) * (|x| - q.eval x) := by
  rw [hpq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    frelu_eq_add_abs_div_two]; ring

private lemma abs_sub_two_smul_sub_X_eq (p q : ℝ[X]) (x : ℝ)
    (hq : q = Polynomial.C (2 : ℝ) * p - Polynomial.X) :
    |x| - q.eval x = 2 * (frelu x - p.eval x) := by
  rw [hq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    frelu_eq_add_abs_div_two]; ring

/-- For every degree `1 ≤ d`, the best uniform polynomial approximation error of `frelu` on
`[-1, 1]` is exactly half that of `x ↦ |x|`. -/
theorem bestUniformError_freluIcc_eq_half_absIcc {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.bestUniformError (-1) 1 d freluIcc =
      (1 / 2 : ℝ) * Polynomial.bestUniformError (-1) 1 d ContinuousMap.absIcc := by
  have hX_mem : Polynomial.X ∈ Polynomial.degreeLE ℝ d :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_le.trans (Nat.cast_le.mpr hd))
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, hq_err⟩ :=
      Polynomial.exists_bestUniformApproximant (-1) 1 d ContinuousMap.absIcc
    let p : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + q)
    have hp : p ∈ Polynomial.degreeLE ℝ d := by
      simpa only [p, Polynomial.C_mul'] using Submodule.smul_mem _ _ (add_mem hX_mem hq)
    refine (Polynomial.bestUniformError_le_of_mem_degreeLE freluIcc hp).trans ?_
    refine (ContinuousMap.norm_le _
      (mul_nonneg (by positivity) (Polynomial.bestUniformError_nonneg (-1) 1 d _))).mpr fun x ↦ ?_
    have hval : (freluIcc - p.toContinuousMapOn (Set.Icc (-1) 1)) x =
        (1 / 2 : ℝ) * (ContinuousMap.absIcc - q.toContinuousMapOn (Set.Icc (-1) 1)) x := by
      simp only [ContinuousMap.sub_apply, freluIcc_apply, ContinuousMap.absIcc_apply,
        Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
      exact frelu_sub_half_X_add_eq p q x.1 rfl
    rw [hval, norm_mul, Real.norm_of_nonneg (by positivity), ← hq_err]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ x) (by positivity)
  · obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 d freluIcc
    let q : ℝ[X] := Polynomial.C (2 : ℝ) * p - Polynomial.X
    have hq : q ∈ Polynomial.degreeLE ℝ d := by
      simpa only [q, Polynomial.C_mul'] using sub_mem (Submodule.smul_mem _ _ hp) hX_mem
    have hle : Polynomial.bestUniformError (-1) 1 d ContinuousMap.absIcc ≤
        2 * Polynomial.bestUniformError (-1) 1 d freluIcc := by
      refine (Polynomial.bestUniformError_le_of_mem_degreeLE ContinuousMap.absIcc hq).trans ?_
      refine (ContinuousMap.norm_le _
        (mul_nonneg (by positivity) (Polynomial.bestUniformError_nonneg (-1) 1 d _))).mpr
        fun x ↦ ?_
      have hval : (ContinuousMap.absIcc - q.toContinuousMapOn (Set.Icc (-1) 1)) x =
          2 * (freluIcc - p.toContinuousMapOn (Set.Icc (-1) 1)) x := by
        simp only [ContinuousMap.sub_apply, freluIcc_apply, ContinuousMap.absIcc_apply,
          Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
        exact abs_sub_two_smul_sub_X_eq p q x.1 rfl
      rw [hval, norm_mul, Real.norm_of_nonneg (by positivity), ← hp_err]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ x) (by positivity)
    linarith

/-- Bernstein's quantitative `Ω(1 / m)` lower bound for `freluIcc` at degree `2 * m` (`1 ≤ m`). -/
theorem lt_bestUniformError_freluIcc_two_mul {m : ℕ} (hm : 1 ≤ m) :
    1 / (8 * (1 + √2) * (2 * (m : ℝ) - 1)) <
      Polynomial.bestUniformError (-1) 1 (2 * m) freluIcc := by
  rw [bestUniformError_freluIcc_eq_half_absIcc (by omega)]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have hsqrt_pos : (0 : ℝ) < 1 + √2 := by positivity
  have halg : 1 / (8 * (1 + √2) * (2 * (m : ℝ) - 1)) =
      (1 / 2 : ℝ) * (1 / (4 * (1 + √2) * (2 * (m : ℝ) - 1))) := by
    field_simp [hm_pos.ne', hsqrt_pos.ne']; ring
  rw [halg]
  exact mul_lt_mul_of_pos_left (Polynomial.lt_bestUniformError_absIcc_two_mul hm) (by positivity)

/-- Even-parity degree reduction for `freluIcc` when `1 ≤ m`:
`E_{2m+1}(frelu; [-1, 1]) = E_{2m}(frelu; [-1, 1])`. -/
theorem bestUniformError_freluIcc_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.bestUniformError (-1) 1 (2 * m + 1) freluIcc =
      Polynomial.bestUniformError (-1) 1 (2 * m) freluIcc := by
  rw [bestUniformError_freluIcc_eq_half_absIcc (by omega),
    bestUniformError_freluIcc_eq_half_absIcc (by omega),
    Polynomial.bestUniformError_absIcc_two_mul_add_one m]

/-- Pointwise degree-complexity lower bound for approximating `frelu` on `[-1, 1]`:
if `0 < ε < 1 / 4`, `p ∈ Polynomial.degreeLE ℝ (2 * m + 1)`, and
`|frelu x - p.eval x| ≤ ε` on `[-1, 1]`, then `1 / (40 * ε) < m`. -/
theorem one_div_forty_mul_lt_of_forall_frelu_sub_le {m : ℕ} {ε : ℝ} {p : ℝ[X]}
    (hε0 : 0 < ε) (hε : ε < 1 / 4) (hp : p ∈ Polynomial.degreeLE ℝ (2 * m + 1))
    (herr : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |frelu x - p.eval x| ≤ ε) :
    1 / (40 * ε) < (m : ℝ) := by
  let q : ℝ[X] := Polynomial.C (2 : ℝ) * p - Polynomial.X
  have hX_mem : Polynomial.X ∈ Polynomial.degreeLE ℝ (2 * m + 1 : ℕ) :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_X_le.trans (by exact_mod_cast Nat.le_add_left 1 (2 * m)))
  have hq : q ∈ Polynomial.degreeLE ℝ (2 * m + 1) := by
    simpa only [q, Polynomial.C_mul'] using sub_mem (Submodule.smul_mem _ _ hp) hX_mem
  have hq_err : Polynomial.bestUniformError (-1) 1 (2 * m) ContinuousMap.absIcc ≤ 2 * ε := by
    rw [← Polynomial.bestUniformError_absIcc_two_mul_add_one m]
    refine (Polynomial.bestUniformError_le_of_mem_degreeLE ContinuousMap.absIcc hq).trans ?_
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.absIcc_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs]
    rw [abs_sub_two_smul_sub_X_eq p q x.1 rfl, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (herr x.1 x.2) (by positivity)
  have hlt := Polynomial.one_div_twenty_mul_lt_of_bestUniformError_absIcc_le
    (by linarith) (by linarith) hq_err
  simpa only [show (20 : ℝ) * (2 * ε) = 40 * ε by ring] using hlt

end BernsteinLowerBound

end Papers.arxiv_2507_09165
