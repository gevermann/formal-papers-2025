module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Hanke and Otmar Scherzer,
   "Addendum on data driven regularization by projection", arXiv:2508.07709 (v1),
   https://arxiv.org/abs/2508.07709. Original paper copyright (c) 2025 Martin Hanke and
   Otmar Scherzer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_07709.Appendix
public import Papers.arxiv_2508_07709.EmpiricalMethods

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bayesian Framework and Method III

Formalization of Section 3 (`A Bayesian framework`, `HanSch25.tex:435-635`) of Martin Hanke and
Otmar Scherzer, *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`),
over arbitrary (possibly infinite-dimensional) complete real Hilbert spaces `X` and `Y`:

1. **Centered sample SVD and covariance eigenstructure**: for a compact SVD
   `S : CompactSVD (centeredSample x)` (`X_n - X°_n = U_n Λ Ξ*` of rank `p'`),
   `synthesisCLM (centeredSample x) = synthesisCLM x - synthesisCLM (fun _ ↦ sampleMean x)`,
   the columns `u_k = S.leftVec k` are orthonormal eigenvectors of `Γ_n = sampleCovariance x` with
   positive eigenvalues `λ_k = σ_k^2 / n` (`σ_k = √(n λ_k)`), `Γ_n` vanishes on
   `(colSpan S.leftVec)ᗮ`, and `S.rightVec k` is orthogonal to `𝟏 ∈ ℝ^n`.
2. **Discrete Cameron–Martin space `(E_n, ⟪·, ·⟫_{E_n})` and isometry `J`**:
   `cameronMartinInner x u v = ⟪u, Γ_n^\dagger v⟫_X` agrees on `E_n = centeredSubspace x` with
   `(sampleCovariance x).cameronMartinInner` from `OperatorCameronMartin`, has quadratic form
   `‖u‖_{E_n}^2 = n ‖Λ⁻¹ U_n^* u‖_2^2`, and is identified isometrically with `ℝ^{p'}` via
   `J : E_n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p')`, `u ↦ √n • Λ⁻¹ U_n^* u`.
3. **Centered empirical operator `K_n`, operator `L_n`, and Method III (`x_n^{III}`)**:
   `centeredEmpiricalOp x yData` approximates `K P_{E_n}` (equaling `K P_{E_n}` for exact data),
   `L_n = (Y_n - Y°_n) Ξ = Z_n Λ = K_n U_n Λ = √n K_n J⁻¹`, Method III estimator
   `x_n^{III} = x°_n + U_n Λ L_n^\dagger (y - y°_n)`, its minimal-`E_n`-norm dual
   least-squares characterizations, SVD-choice independence, and canonical SVD-free `methodIII`.
4. **Tikhonov / MAP estimation (eq. (19)) and `n α` scaling repair**:
   general prior Cameron–Martin Tikhonov estimator `priorTikhonovMAP`
   (`existsUnique_priorTikhonovMAP`), empirical specialization `tikhonovMAP`
   (`existsUnique_tikhonovMAP`), the normal-equation equivalence
   `CompactSVD.tikhonov_minimizer_of_normalEq`, the empirical normal-equation estimator
   `CompactSVD.centeredTikhonovMAP` with `n α` scaling (coinciding with `tikhonovMAP` on exact
   data via `CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact`), the `n`-rescaled
   characterization `CompactSVD.tikhonov_unscaled_isMin`, the compact `ℓ^2` operator
   `invAddOneL2CLM`, and the counterexample `exists_unscaled_tikhonov_not_minimizer`.

## Main declarations

* `Papers.arxiv_2508_07709.synthesisCLM_centeredSample_eq_sub`,
  `Papers.arxiv_2508_07709.synthesisCLM_centeredSample_allOnes`,
  `Papers.arxiv_2508_07709.CompactSVD.inner_rightVec_allOnes_eq_zero`,
  `Papers.arxiv_2508_07709.CompactSVD.covarianceEigenval`,
  `Papers.arxiv_2508_07709.CompactSVD.sampleCovariance_leftVec`,
  `Papers.arxiv_2508_07709.CompactSVD.sampleCovariance_apply_of_mem_orthogonal`,
  `Papers.arxiv_2508_07709.CompactSVD.singularVal_eq_sqrt_mul_covarianceEigenval`.
* `Papers.arxiv_2508_07709.cameronMartinInner_eq_operatorCameronMartinInner`,
  `Papers.arxiv_2508_07709.CompactSVD.cameronMartinEquiv`,
  `Papers.arxiv_2508_07709.CompactSVD.norm_sq_cameronMartinEquiv`,
  `Papers.arxiv_2508_07709.cameronMartinENormSq_sub_sampleMean_of_not_mem`.
* `Papers.arxiv_2508_07709.centeredEmpiricalOp_eq_comp_starProjection_of_exact`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII`,
  `Papers.arxiv_2508_07709.CompactSVD.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares`,
  `Papers.arxiv_2508_07709.CompactSVD.existsUnique_minNorm_bayesLeastSquares`,
  `Papers.arxiv_2508_07709.CompactSVD.eq_methodIII_iff_minNorm_leastSquares_affine`,
  `Papers.arxiv_2508_07709.CompactSVD.existsUnique_methodIII_affine`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_indep`,
  `Papers.arxiv_2508_07709.methodIII`, `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq`,
  `Papers.arxiv_2508_07709.priorTikhonovMAP`, `Papers.arxiv_2508_07709.priorTikhonovMAP_isMin`,
  `Papers.arxiv_2508_07709.existsUnique_priorTikhonovMAP`,
  `Papers.arxiv_2508_07709.tikhonovMAP`, `Papers.arxiv_2508_07709.tikhonovMAP_isMin`,
  `Papers.arxiv_2508_07709.existsUnique_tikhonovMAP`,
  `Papers.arxiv_2508_07709.CompactSVD.tikhonov_minimizer_of_normalEq`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_eq`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_mem_empiricalAffineSubspace`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_isMin`,
  `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact`,
  `Papers.arxiv_2508_07709.CompactSVD.tikhonov_unscaled_isMin`.
* `Papers.arxiv_2508_07709.invAddOneL2CLM`, `Papers.arxiv_2508_07709.invAddOneL2CLM_apply`,
  `Papers.arxiv_2508_07709.injective_invAddOneL2CLM`,
  `Papers.arxiv_2508_07709.not_isClosed_range_invAddOneL2CLM`,
  `Papers.arxiv_2508_07709.exists_unscaled_tikhonov_not_minimizer`.

## Source correspondence (`HanSch25.tex`, `arXiv:2508.07709v1`, Section 3)

* Centered SVD `X_n - X°_n = U_n Λ Ξ*`, `λ_k = σ_k^2 / n`, and `Ξ^* 𝟏 = 0` (lines 541–561):
  `synthesisCLM_centeredSample_eq_sub`, `CompactSVD.sampleCovariance_leftVec`,
  `CompactSVD.covarianceEigenval`, `CompactSVD.singularVal_eq_sqrt_mul_covarianceEigenval`,
  `CompactSVD.inner_rightVec_allOnes_eq_zero`.
* Eq. (23) (lines 568–581): `cameronMartinInner_eq_operatorCameronMartinInner`,
  `CompactSVD.cameronMartinEquiv`, `CompactSVD.norm_sq_cameronMartinEquiv`.
* Eqs. (18)–(19), (22), (24)–(25) (lines 444–460, 522–533, 587–628):
  `priorTikhonovMAP`, `existsUnique_priorTikhonovMAP`,
  `CompactSVD.centeredAvoidInversionOp`,
  `CompactSVD.centeredAvoidInversionOp_eq_minimizerZ_comp_diagCLM`,
  `CompactSVD.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp`,
  `CompactSVD.centeredAvoidInversionOp_apply_eq_smul_cameronMartinEquiv_symm`,
  `CompactSVD.methodIII`, `CompactSVD.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares`,
  `CompactSVD.existsUnique_minNorm_bayesLeastSquares`, `CompactSVD.methodIII_indep`, `methodIII`,
  `tikhonovMAP`, `existsUnique_tikhonovMAP`, `CompactSVD.tikhonov_minimizer_of_normalEq`,
  `CompactSVD.centeredTikhonovMAP`, `CompactSVD.centeredTikhonovMAP_isMin`,
  `CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact`,
  `CompactSVD.tikhonov_unscaled_isMin`, `exists_unscaled_tikhonov_not_minimizer`.

## Formalization notes

In `HanSch25.tex:625-627` (eqs. (19) and (25), `arXiv:2508.07709v1`), the text
states that replacing `L_n^\dagger` by `(L_n^* L_n + α I)^{-1} L_n^*` in eq. (25)
computes the MAP estimate (19). Under the isometric parameterization
`x - x°_n = J^{-1} ξ = n^{-1/2} U_n Λ ξ` and `K_n(x - x°_n) = n^{-1/2} L_n ξ`, we have
`‖K_n(x - x°_n) - (y - y°_n)‖^2 + α ‖x - x°_n‖_{E_n}^2 =`
`n^{-1} (‖L_n ξ - √n (y - y°_n)‖^2 + (n α) ‖ξ‖^2)`.
Accordingly, the unscaled formula `(L_n^* L_n + α I)^{-1} L_n^*` minimizes the `n`-rescaled
objective `n ‖K_n(x - x°_n) - (y - y°_n)‖^2 + α ‖x - x°_n‖_{E_n}^2`
(`CompactSVD.tikhonov_unscaled_isMin`) and fails to minimize the MAP objective when `n ≥ 2` and
`L_n^*(y - y°_n) ≠ 0` (`exists_unscaled_tikhonov_not_minimizer`), whereas scaling `α` to `n α`
in `(L_n^* L_n + (n α) I)^{-1} L_n^*` yields the exact MAP minimizer
(`CompactSVD.centeredTikhonovMAP_isMin`).
-/

public section

open HilbertQuasimatrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Centered Sample SVD, Covariance Eigenstructure, and All-Ones Orthogonality -/

section CenteredSVDAndCovariance

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Decomposition
`synthesisCLM (centeredSample x) = synthesisCLM x - synthesisCLM (fun _ ↦ x°_n)`. -/
theorem synthesisCLM_centeredSample_eq_sub {n : ℕ} (x : Fin n → X) :
    synthesisCLM (centeredSample x) = synthesisCLM x - synthesisCLM (fun _ ↦ sampleMean x) := by
  ext ξ
  simp only [synthesisCLM_apply, sub_apply, centeredSample_apply, smul_sub, Finset.sum_sub_distrib]

/-- Applying `synthesisCLM (centeredSample x)` to the all-ones vector gives `0` because the
centered sample vectors sum to zero. -/
theorem synthesisCLM_centeredSample_allOnes {n : ℕ} (x : Fin n → X) :
    synthesisCLM (centeredSample x) (allOnesEuclidean n) = 0 := by
  rw [synthesisCLM_apply]
  simp only [allOnesEuclidean_apply, one_smul]
  exact sum_centeredSample_eq_zero x

/-- When `sampleMean x = 0`, the singular values of `canonicalCompactSVD (centeredSample x)`
coincide with those of `canonicalCompactSVD x`. -/
theorem canonicalCompactSVD_centeredSample_singularVal_eq_of_sampleMean_eq_zero
    {n : ℕ} {x : Fin n → X} (h0 : sampleMean x = 0)
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    (canonicalCompactSVD (centeredSample x)).singularVal k =
      (canonicalCompactSVD x).singularVal
        (k.cast (by rw [centeredSample_eq_self_of_sampleMean_eq_zero h0])) := by
  have hc : centeredSample x = x := centeredSample_eq_self_of_sampleMean_eq_zero h0
  let P : (Fin n → X) → Prop := fun z ↦
    ∀ (h : Module.finrank ℝ (colSpan z) = Module.finrank ℝ (colSpan x))
      (i : Fin (Module.finrank ℝ (colSpan z))),
      (canonicalCompactSVD z).singularVal i = (canonicalCompactSVD x).singularVal (i.cast h)
  have hPx : P x := fun _ _ ↦ rfl
  exact (hc ▸ hPx) _ k

/-- `sampleCovariance x` vanishes on `(colSpan S.leftVec)ᗮ`. -/
theorem CompactSVD.sampleCovariance_apply_of_mem_orthogonal {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {u : X} (hu : u ∈ (colSpan S.leftVec)ᗮ) :
    sampleCovariance x u = 0 := by
  have hzero : ∀ k : Fin n, ⟪centeredSample x k, u⟫_ℝ = 0 := fun k ↦
    ((colSpan S.leftVec).mem_orthogonal u).mp hu (centeredSample x k)
      ((SetLike.ext_iff.mp S.colSpan_leftVec _).mpr (mem_colSpan_self (centeredSample x) k))
  rw [sampleCovariance_apply]
  simp only [hzero, zero_smul, Finset.sum_const_zero, smul_zero]

end CenteredSVDAndCovariance

section CompleteCovarianceSVD

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Every right singular vector `ξ_k` in a compact SVD of `centeredSample x` is orthogonal to the
all-ones vector `𝟏 ∈ ℝ^n`. -/
theorem CompactSVD.inner_rightVec_allOnes_eq_zero {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    ⟪S.rightVec k, allOnesEuclidean n⟫_ℝ = 0 := by
  have h0 : (S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint) (allOnesEuclidean n) = 0 := by
    rw [← S.decomp_clm]
    exact synthesisCLM_centeredSample_allOnes x
  have hradj : S.rightCLM.adjoint (allOnesEuclidean n) = 0 := by
    have hcomp :
        (S.invDiagCLM ∘L S.leftCLM.adjoint ∘L S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint)
          (allOnesEuclidean n) = 0 := by
      change S.invDiagCLM (S.leftCLM.adjoint
        ((S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint) (allOnesEuclidean n))) = 0
      rw [h0, map_zero, map_zero]
    rwa [S.adjoint_leftCLM_comp_leftCLM_comp, S.invDiagCLM_comp_diagCLM_comp] at hcomp
  simpa [CompactSVD.adjoint_rightCLM, analysisCLM_apply] using congrArg (fun ξ ↦ ξ k) hradj

/-- Positive eigenvalue `λ_k = σ_k^2 / n` of `sampleCovariance x` associated with the `k`-th
singular value `σ_k = S.singularVal k` of `centeredSample x`. -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.covarianceEigenval {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) : ℝ :=
  (S.singularVal k) ^ 2 / (n : ℝ)

omit [CompleteSpace X] in
theorem CompactSVD.covarianceEigenval_def {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    S.covarianceEigenval k = (S.singularVal k) ^ 2 / (n : ℝ) := by rfl

omit [CompleteSpace X] in
theorem CompactSVD.covarianceEigenval_pos {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    0 < S.covarianceEigenval k := by
  rw [covarianceEigenval_def]
  exact div_pos (sq_pos_of_pos (S.singularVal_pos k)) (Nat.cast_pos.mpr (by omega))

omit [CompleteSpace X] in
/-- Relation `σ_k = √(n λ_k)` between the singular values `σ_k` of `X_n - X°_n` and the positive
eigenvalues `λ_k` of `Γ_n`. -/
theorem CompactSVD.singularVal_eq_sqrt_mul_covarianceEigenval {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    S.singularVal k = Real.sqrt ((n : ℝ) * S.covarianceEigenval k) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [covarianceEigenval_def, mul_div_cancel₀ _ hn_ne, Real.sqrt_sq (S.singularVal_pos k).le]

/-- Compact-SVD factorization of the sample covariance operator:
`Γ_n = n⁻¹ • (U_n ∘L Λ ∘L Λ ∘L U_n^*)`. -/
theorem CompactSVD.sampleCovariance_eq_svd {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) :
    sampleCovariance x =
      (n : ℝ)⁻¹ • (S.leftCLM ∘L S.diagCLM ∘L S.diagCLM ∘L S.leftCLM.adjoint) := by
  rw [sampleCovariance_eq_smul_synthesisCLM_comp_analysisCLM, ← adjoint_synthesisCLM,
    S.adjoint_synthesisCLM_eq, S.decomp_clm]
  simp [ContinuousLinearMap.comp_assoc]

/-- Each left singular vector `u_k = S.leftVec k` of `X_n - X°_n` is an eigenvector of
`sampleCovariance x` with eigenvalue `λ_k = σ_k^2 / n`. -/
theorem CompactSVD.sampleCovariance_leftVec {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x))
    (k : Fin (Module.finrank ℝ (colSpan (centeredSample x)))) :
    sampleCovariance x (S.leftVec k) = S.covarianceEigenval k • S.leftVec k := by
  rw [S.sampleCovariance_eq_svd, smul_apply, ← S.leftCLM_single_one k]
  have hadj : S.leftCLM.adjoint (S.leftCLM (EuclideanSpace.single k 1)) =
      EuclideanSpace.single k 1 :=
    DFunLike.congr_fun S.adjoint_leftCLM_comp_leftCLM (EuclideanSpace.single k 1)
  have hdiag : S.diagCLM (S.diagCLM (EuclideanSpace.single k 1)) =
      ((S.singularVal k) ^ 2) • EuclideanSpace.single k 1 := by
    ext i; by_cases hik : i = k <;> simp [hik, sq]
  change (n : ℝ)⁻¹ • S.leftCLM (S.diagCLM (S.diagCLM (S.leftCLM.adjoint
    (S.leftCLM (EuclideanSpace.single k 1))))) = _
  rw [hadj, hdiag, map_smul, smul_smul, CompactSVD.covarianceEigenval_def, div_eq_inv_mul]

/-- Compact-SVD representation of the Moore–Penrose generalized inverse of `sampleCovariance x`
for `1 ≤ n`: `Γ_n^\dagger = n • (U_n ∘L Λ⁻¹ ∘L Λ⁻¹ ∘L U_n^*)`. -/
theorem CompactSVD.moorePenrose_sampleCovariance {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) :
    (sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x) =
      (n : ℝ) • (S.leftCLM ∘L S.invDiagCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M := sampleCovariance x
  let N := (n : ℝ) • (S.leftCLM ∘L S.invDiagCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint)
  have hM : M = (n : ℝ)⁻¹ • (S.leftCLM ∘L S.diagCLM ∘L S.diagCLM ∘L S.leftCLM.adjoint) :=
    S.sampleCovariance_eq_svd
  have hMN : M ∘L N = rangeProj (centeredSample x) := by
    rw [hM]; ext u
    simp [N, ContinuousLinearMap.comp_assoc, S.leftCLM_comp_adjoint_leftCLM, smul_smul,
      mul_inv_cancel₀ hn_ne]
  have hNM : N ∘L M = rangeProj (centeredSample x) := by
    rw [hM]; ext u
    simp [N, ContinuousLinearMap.comp_assoc, S.leftCLM_comp_adjoint_leftCLM, smul_smul,
      inv_mul_cancel₀ hn_ne]
  have hMNM : M ∘L N ∘L M = M := by
    rw [hM]; ext u
    simp [N, ContinuousLinearMap.comp_assoc, smul_smul, inv_mul_cancel₀ hn_ne]
  have hNMN : N ∘L M ∘L N = N := by
    rw [hM]; ext u
    simp [N, ContinuousLinearMap.comp_assoc, smul_smul, mul_inv_cancel₀ hn_ne]
  exact ((M.eq_moorePenrose_iff_isMoorePenroseInverse
    (isClosed_range_sampleCovariance x) N).mp
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hMNM
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hNMN
      isSymmetric_comp := by
        change ((M ∘L N : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [hMN]; exact isSymmetric_rangeProj (centeredSample x)
      isSymmetric_comp' := by
        change ((N ∘L M : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [hNM]; exact isSymmetric_rangeProj (centeredSample x) }).symm

end CompleteCovarianceSVD

/-! ### 2. Discrete Cameron–Martin Space `(E_n, ⟪·, ·⟫_{E_n})` and Isometry `J` -/

section CameronMartinSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Agreement (`1 ≤ n`) between the discrete Cameron–Martin inner product `cameronMartinInner x`
on `centeredSubspace x` and the operator-induced `(sampleCovariance x).cameronMartinInner` from
`OperatorCameronMartin`. -/
theorem cameronMartinInner_eq_operatorCameronMartinInner {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (u v : centeredSubspace x) :
    cameronMartinInner x u.1 v.1 =
      (sampleCovariance x).cameronMartinInner (isPositive_sampleCovariance x)
        ⟨u.1, (SetLike.ext_iff.mp (centeredSubspace_eq_cameronMartinSpace hn) u.1).mp u.2⟩
        ⟨v.1, (SetLike.ext_iff.mp (centeredSubspace_eq_cameronMartinSpace hn) v.1).mp v.2⟩ := by
  rw [cameronMartinInner_def,
    ContinuousLinearMap.cameronMartinInner_eq_inner_moorePenrose
      (sampleCovariance x) (isPositive_sampleCovariance x) (isClosed_range_sampleCovariance x)]

/-- Compact-SVD formula `⟪u, Γ_n^\dagger v⟫_X = n ⟪Λ⁻¹ U_n^* u, Λ⁻¹ U_n^* v⟫` for `1 ≤ n`. -/
theorem CompactSVD.cameronMartinInner_eq_svd {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (u v : X) :
    cameronMartinInner x u v =
      (n : ℝ) * ⟪S.invDiagCLM (S.leftCLM.adjoint u), S.invDiagCLM (S.leftCLM.adjoint v)⟫_ℝ := by
  rw [cameronMartinInner_def, S.moorePenrose_sampleCovariance hn, smul_apply,
    real_inner_smul_right]
  congr 1
  change ⟪u, S.leftCLM (S.invDiagCLM (S.invDiagCLM (S.leftCLM.adjoint v)))⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
    S.adjoint_invDiagCLM]

/-- Compact-SVD quadratic form `‖u‖_{E_n}^2 = n ‖Λ⁻¹ U_n^* u‖_2^2` for `1 ≤ n`. -/
theorem CompactSVD.cameronMartinNormSq_eq_svd {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (u : X) :
    cameronMartinNormSq x u = (n : ℝ) * ‖S.invDiagCLM (S.leftCLM.adjoint u)‖ ^ 2 := by
  rw [cameronMartinNormSq_def, S.cameronMartinInner_eq_svd hn, real_inner_self_eq_norm_sq]

theorem cameronMartinNormSq_nonneg {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) (u : X) :
    0 ≤ cameronMartinNormSq x u := by
  rw [CompactSVD.cameronMartinNormSq_eq_svd hn (canonicalCompactSVD (centeredSample x)) u]
  positivity

/-- Positive definiteness of `cameronMartinNormSq x` on `E_n = centeredSubspace x` for `1 ≤ n`:
`‖u‖_{E_n}^2 = 0` iff `u = 0`. -/
theorem cameronMartinNormSq_eq_zero_iff_of_mem {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    {u : X} (hu : u ∈ centeredSubspace x) :
    cameronMartinNormSq x u = 0 ↔ u = 0 := by
  let S := canonicalCompactSVD (centeredSample x)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [CompactSVD.cameronMartinNormSq_eq_svd hn S u, mul_eq_zero, or_iff_right hn_ne,
    sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hadj : S.leftCLM.adjoint u = 0 := by
    simpa [← ContinuousLinearMap.comp_apply] using congrArg S.diagCLM h0
  have hmem : u ∈ colSpan (centeredSample x) := by rwa [← centeredSubspace_def]
  rw [← S.leftCLM_adjoint_leftCLM_of_mem hmem, hadj, map_zero]

/-- Coordinate linear equivalence `J : E_n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p')`,
`u ↦ √n • Λ⁻¹ U_n^* u`, identifying `(E_n, ⟪·, ·⟫_{E_n})` isometrically with `ℝ^{p'}` (`1 ≤ n`). -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.cameronMartinEquiv {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) :
    centeredSubspace x ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x)))) where
  toFun u := Real.sqrt n • S.invDiagCLM (S.leftCLM.adjoint u.1)
  map_add' u v := by simp [smul_add]
  map_smul' c u := by ext k; simp [mul_left_comm]
  invFun ξ :=
    ⟨(Real.sqrt n)⁻¹ • S.leftCLM (S.diagCLM ξ), by
      have hmem : (Real.sqrt n)⁻¹ • S.leftCLM (S.diagCLM ξ) ∈ colSpan S.leftVec := by
        rw [← range_synthesisCLM, ← S.leftCLM_def]
        exact Submodule.smul_mem _ _ ⟨S.diagCLM ξ, rfl⟩
      rw [centeredSubspace_def]
      exact (SetLike.ext_iff.mp S.colSpan_leftVec _).mp hmem⟩
  left_inv u := by
    have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    ext
    have h1 : S.leftCLM (S.diagCLM (Real.sqrt n • S.invDiagCLM (S.leftCLM.adjoint u.1))) =
        Real.sqrt n • S.leftCLM (S.leftCLM.adjoint u.1) := by
      rw [map_smul, map_smul]; congr 1
      change (S.leftCLM ∘L (S.diagCLM ∘L S.invDiagCLM)) (S.leftCLM.adjoint u.1) = _
      rw [S.diagCLM_comp_invDiagCLM, ContinuousLinearMap.comp_id]
    have hmem : u.1 ∈ colSpan (centeredSample x) := by rw [← centeredSubspace_def]; exact u.2
    change (Real.sqrt n)⁻¹ •
      S.leftCLM (S.diagCLM (Real.sqrt n • S.invDiagCLM (S.leftCLM.adjoint u.1))) = u.1
    rw [h1, inv_smul_smul₀ hsqrt, S.leftCLM_adjoint_leftCLM_of_mem hmem]
  right_inv ξ := by
    have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have h1 : S.invDiagCLM (S.leftCLM.adjoint ((Real.sqrt n)⁻¹ • S.leftCLM (S.diagCLM ξ))) =
        (Real.sqrt n)⁻¹ • ξ := by
      rw [map_smul, map_smul]; congr 1
      change (S.invDiagCLM ∘L (S.leftCLM.adjoint ∘L (S.leftCLM ∘L S.diagCLM))) ξ = _
      rw [S.adjoint_leftCLM_comp_leftCLM_comp, S.invDiagCLM_comp_diagCLM,
        ContinuousLinearMap.id_apply]
    change Real.sqrt n •
      S.invDiagCLM (S.leftCLM.adjoint ((Real.sqrt n)⁻¹ • S.leftCLM (S.diagCLM ξ))) = ξ
    rw [h1, smul_inv_smul₀ hsqrt]

theorem CompactSVD.cameronMartinEquiv_apply {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (u : centeredSubspace x) :
    S.cameronMartinEquiv hn u = Real.sqrt n • S.invDiagCLM (S.leftCLM.adjoint u.1) := by rfl

@[simp]
theorem CompactSVD.coe_cameronMartinEquiv_symm_apply {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x))
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) :
    ((S.cameronMartinEquiv hn).symm ξ : X) = (Real.sqrt n)⁻¹ • S.leftCLM (S.diagCLM ξ) := by rfl

/-- `J = S.cameronMartinEquiv hn` preserves the Cameron–Martin inner product:
`⟪J u, J v⟫_ℝ = cameronMartinInner x u.1 v.1`. -/
theorem CompactSVD.inner_cameronMartinEquiv {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (u v : centeredSubspace x) :
    ⟪S.cameronMartinEquiv hn u, S.cameronMartinEquiv hn v⟫_ℝ = cameronMartinInner x u.1 v.1 := by
  rw [cameronMartinEquiv_apply, cameronMartinEquiv_apply, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
    S.cameronMartinInner_eq_svd hn]

/-- `J = S.cameronMartinEquiv hn` is an isometry from `(E_n, ‖·‖_{E_n})` onto `ℝ^{p'}`:
`‖J u‖^2 = cameronMartinNormSq x u.1`. -/
theorem CompactSVD.norm_sq_cameronMartinEquiv {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (u : centeredSubspace x) :
    ‖S.cameronMartinEquiv hn u‖ ^ 2 = cameronMartinNormSq x u.1 := by
  rw [← real_inner_self_eq_norm_sq, S.inner_cameronMartinEquiv hn, cameronMartinNormSq_def]

/-- Every point `u ∉ empiricalAffineSubspace x` (`x°_n + E_n`) has infinite extended
Cameron–Martin norm (`‖u - x°_n‖_{E_n}^2 = ⊤`). -/
theorem cameronMartinENormSq_sub_sampleMean_of_not_mem {n : ℕ} {x : Fin n → X} {u : X}
    (hu : u ∉ empiricalAffineSubspace x) :
    cameronMartinENormSq x (u - sampleMean x) = ⊤ :=
  cameronMartinENormSq_of_not_mem ((mem_empiricalAffineSubspace_iff x u).not.mp hu)

end CameronMartinSpace

/-! ### 3. Centered Empirical Operator `K_n`, Operator `L_n`, and Method III (`x_n^{III}`) -/

section CenteredEmpiricalAndMethodIII

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- Compact-SVD representation `K_n = Z_n U_n^*` for any compact SVD `S` of `centeredSample x`. -/
theorem CompactSVD.centeredEmpiricalOp_eq_svd {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    centeredEmpiricalOp x yData = S.minimizerZ (centeredSample yData) ∘L S.leftCLM.adjoint := by
  rw [centeredEmpiricalOp_def, ← S.empiricalOpSVD_eq_empiricalOp, empiricalOpSVD_def]

omit [CompleteSpace Y] in
/-- `centeredEmpiricalOp x yData` vanishes on `(centeredSubspace x)ᗮ`. -/
theorem centeredEmpiricalOp_apply_of_mem_orthogonal {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    {u : X} (hu : u ∈ (centeredSubspace x)ᗮ) : centeredEmpiricalOp x yData u = 0 := by
  rw [centeredEmpiricalOp_def]
  rw [centeredSubspace_def] at hu
  exact empiricalOp_apply_of_mem_orthogonal (centeredSample x) (centeredSample yData) hu

omit [CompleteSpace Y] in
/-- Exact-data identity on the Cameron–Martin subspace: when `y_k = K x_k` for all `k`,
`centeredEmpiricalOp x yData = K ∘L P_{E_n}`. -/
theorem centeredEmpiricalOp_eq_comp_starProjection_of_exact {n : ℕ} {x : Fin n → X}
    {yData : Fin n → Y} {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k)) :
    centeredEmpiricalOp x yData = K ∘L (centeredSubspace x).starProjection := by
  have hc : ∀ k, centeredSample yData k = K (centeredSample x k) := fun k ↦
    congrFun (show centeredSample yData = K ∘ centeredSample x by
      rw [show yData = K ∘ x from funext hexact, ← map_centeredSample K x]) k
  rw [centeredEmpiricalOp_def, empiricalOp_eq_comp_rangeProj_of_exact hc, rangeProj_def]
  ext u
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun w hw ↦ ?_
  · rw [← centeredSubspace_def]
    exact Submodule.starProjection_apply_mem _ u
  · rw [← centeredSubspace_def] at hw
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero u w hw

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Operator `L_n = [y_1 - y°_n, ..., y_n - y°_n] Ξ` avoiding inversion of `Λ`. -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.centeredAvoidInversionOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x)))) →L[ℝ] Y :=
  synthesisCLM (centeredSample yData) ∘L S.rightCLM

omit [CompleteSpace X] [CompleteSpace Y] in
theorem CompactSVD.centeredAvoidInversionOp_def {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    S.centeredAvoidInversionOp yData = synthesisCLM (centeredSample yData) ∘L S.rightCLM := by rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Identity `L_n = Z_n Λ`. -/
theorem CompactSVD.centeredAvoidInversionOp_eq_minimizerZ_comp_diagCLM {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    S.centeredAvoidInversionOp yData = S.minimizerZ (centeredSample yData) ∘L S.diagCLM := by
  rw [centeredAvoidInversionOp_def, S.minimizerZ_comp_diagCLM]

omit [CompleteSpace Y] in
/-- Identity `L_n = K_n U_n Λ`. -/
theorem CompactSVD.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    S.centeredAvoidInversionOp yData = centeredEmpiricalOp x yData ∘L S.leftCLM ∘L S.diagCLM := by
  rw [S.centeredAvoidInversionOp_eq_minimizerZ_comp_diagCLM, S.centeredEmpiricalOp_eq_svd,
    ContinuousLinearMap.comp_assoc, S.adjoint_leftCLM_comp_leftCLM_comp]

omit [CompleteSpace Y] in
/-- Cameron–Martin representation `L_n ξ = √n • K_n (J⁻¹ ξ)` (`1 ≤ n`). -/
theorem CompactSVD.centeredAvoidInversionOp_apply_eq_smul_cameronMartinEquiv_symm
    {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) (S : CompactSVD (centeredSample x))
    (yData : Fin n → Y)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) :
    S.centeredAvoidInversionOp yData ξ =
      Real.sqrt n • centeredEmpiricalOp x yData ((S.cameronMartinEquiv hn).symm ξ : X) := by
  have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, S.coe_cameronMartinEquiv_symm_apply, map_smul,
    smul_inv_smul₀ hsqrt]

omit [CompleteSpace Y] in
/-- The range of `L_n` coincides with the range of `K_n = centeredEmpiricalOp x yData`. -/
theorem CompactSVD.range_centeredAvoidInversionOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    (S.centeredAvoidInversionOp yData).range = (centeredEmpiricalOp x yData).range := by
  refine le_antisymm ?_ ?_
  · rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨u, rfl⟩
    refine ⟨S.invDiagCLM (S.leftCLM.adjoint u), ?_⟩
    rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp]
    change centeredEmpiricalOp x yData
      ((S.leftCLM ∘L (S.diagCLM ∘L S.invDiagCLM)) (S.leftCLM.adjoint u)) = _
    rw [S.diagCLM_comp_invDiagCLM, ContinuousLinearMap.comp_id]
    change centeredEmpiricalOp x yData ((S.leftCLM ∘L S.leftCLM.adjoint) u) = _
    rw [S.leftCLM_comp_adjoint_leftCLM, centeredEmpiricalOp_def]
    exact congrArg (fun F : X →L[ℝ] Y ↦ F u)
      (empiricalOp_comp_rangeProj (centeredSample x) (centeredSample yData))

omit [CompleteSpace Y] in
/-- The range of `L_n` is finite-dimensional. -/
instance CompactSVD.finiteDimensional_range_centeredAvoidInversionOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    FiniteDimensional ℝ (S.centeredAvoidInversionOp yData).range := by
  rw [S.range_centeredAvoidInversionOp]
  exact finiteDimensional_range_centeredEmpiricalOp x yData

omit [CompleteSpace Y] in
/-- The range of `L_n` is closed in `Y`. -/
theorem CompactSVD.isClosed_range_centeredAvoidInversionOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    IsClosed ((S.centeredAvoidInversionOp yData).range : Set Y) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Projecting `y - y°_n` onto `Y_n = centeredSubspace yData` does not change `L_n^\dagger`:
`L_n^\dagger (P_{Y_n} (y - y°_n)) = L_n^\dagger (y - y°_n)`. -/
theorem CompactSVD.moorePenrose_centeredAvoidInversionOp_starProjection {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    (S.centeredAvoidInversionOp yData).moorePenrose
        (S.isClosed_range_centeredAvoidInversionOp yData)
        ((centeredSubspace yData).starProjection (y - sampleMean yData)) =
      (S.centeredAvoidInversionOp yData).moorePenrose
        (S.isClosed_range_centeredAvoidInversionOp yData) (y - sampleMean yData) := by
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  have horth : (y - sampleMean yData) -
      (centeredSubspace yData).starProjection (y - sampleMean yData) ∈ L.rangeᗮ :=
    Submodule.orthogonal_le
      (by rw [S.range_centeredAvoidInversionOp]; exact range_centeredEmpiricalOp_le x yData)
      (((centeredSubspace yData).mem_orthogonal _).mpr fun z hz ↦ by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero (y - sampleMean yData) z hz)
  have hzero := L.moorePenrose_apply_of_mem_orthogonal_range hL horth
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- Method III (Bayesian dual least-squares projection in the discrete Cameron–Martin space):
`x_n^{III} = x°_n + U_n Λ L_n^\dagger (y - y°_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.methodIII {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) : X :=
  sampleMean x +
    S.leftCLM (S.diagCLM ((S.centeredAvoidInversionOp yData).moorePenrose
      (S.isClosed_range_centeredAvoidInversionOp yData) (y - sampleMean yData)))

theorem CompactSVD.methodIII_def {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S.methodIII yData y =
      sampleMean x +
        S.leftCLM (S.diagCLM ((S.centeredAvoidInversionOp yData).moorePenrose
          (S.isClosed_range_centeredAvoidInversionOp yData) (y - sampleMean yData))) := by rfl

/-- The displacement `x_n^{III} - x°_n` belongs to the Cameron–Martin subspace `E_n`. -/
theorem CompactSVD.methodIII_sub_sampleMean_mem_centeredSubspace {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S.methodIII yData y - sampleMean x ∈ centeredSubspace x := by
  have hmem0 :
      S.leftCLM (S.diagCLM ((S.centeredAvoidInversionOp yData).moorePenrose
        (S.isClosed_range_centeredAvoidInversionOp yData) (y - sampleMean yData))) ∈
      colSpan S.leftVec := by
    rw [← range_synthesisCLM, ← S.leftCLM_def]
    exact ⟨_, rfl⟩
  rw [methodIII_def, add_sub_cancel_left, centeredSubspace_def]
  exact (SetLike.ext_iff.mp S.colSpan_leftVec _).mp hmem0

/-- `x_n^{III}` always lies in the empirical affine subspace `x°_n + E_n`. -/
theorem CompactSVD.methodIII_mem_empiricalAffineSubspace {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S.methodIII yData y ∈ empiricalAffineSubspace x := by
  rw [mem_empiricalAffineSubspace_iff]
  exact S.methodIII_sub_sampleMean_mem_centeredSubspace yData y

/-- Coordinate formula `x_n^{III} - x°_n = J⁻¹ (L_n^\dagger (√n w_n))` with
`w_n = P_{Y_n}(y - y°_n)` (`1 ≤ n`). -/
theorem CompactSVD.methodIII_sub_sampleMean_eq_cameronMartinEquiv_symm {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S.methodIII yData y - sampleMean x =
      ((S.cameronMartinEquiv hn).symm
        ((S.centeredAvoidInversionOp yData).moorePenrose
          (S.isClosed_range_centeredAvoidInversionOp yData)
          (Real.sqrt n • (centeredSubspace yData).starProjection (y - sampleMean yData))) : X) := by
  have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [methodIII_def, add_sub_cancel_left, S.coe_cameronMartinEquiv_symm_apply, map_smul,
    S.moorePenrose_centeredAvoidInversionOp_starProjection, map_smul, map_smul,
    inv_smul_smul₀ hsqrt]

/-- Variational characterization of Method III (`1 ≤ n`): a vector `u ∈ centeredSubspace x` equals
`x_n^{III} - x°_n` if and only if it minimizes `‖P_{Y_n} K_n u - w_n‖` (`w_n = P_{Y_n}(y - y°_n)`)
over `centeredSubspace x` with minimal Cameron–Martin norm `cameronMartinNormSq x u`. -/
theorem CompactSVD.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y)
    (u : centeredSubspace x) :
    (u : X) = S.methodIII yData y - sampleMean x ↔
      (∀ z : centeredSubspace x,
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u.1) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖) ∧
      ∀ u' : centeredSubspace x,
        (∀ z : centeredSubspace x,
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u'.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x u.1 ≤ cameronMartinNormSq x u'.1 := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let J := S.cameronMartinEquiv hn
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  let wn : Y := (centeredSubspace yData).starProjection (y - sampleMean yData)
  have hres (v : centeredSubspace x) :
      ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData v.1) - wn‖ =
        (Real.sqrt n)⁻¹ * ‖L (J v) - Real.sqrt n • wn‖ := by
    have hproj : (centeredSubspace yData).starProjection (centeredEmpiricalOp x yData v.1) =
        centeredEmpiricalOp x yData v.1 :=
      Submodule.starProjection_eq_self_iff.mpr (range_centeredEmpiricalOp_le x yData ⟨v.1, rfl⟩)
    have hLv : L (J v) = Real.sqrt n • centeredEmpiricalOp x yData v.1 := by
      have hsymm : ((J.symm (J v)) : X) = v.1 := congrArg Subtype.val (J.symm_apply_apply v)
      simpa [L, J, hsymm] using
        S.centeredAvoidInversionOp_apply_eq_smul_cameronMartinEquiv_symm hn yData (J v)
    rw [hproj, hLv, ← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
      inv_mul_cancel_left₀ hsqrt_pos.ne']
  have hls_iff (v : centeredSubspace x) :
      (∀ z : centeredSubspace x,
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData v.1) - wn‖ ≤
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) - wn‖) ↔
      (∀ ξ, ‖L (J v) - Real.sqrt n • wn‖ ≤ ‖L ξ - Real.sqrt n • wn‖) := by
    simp only [hres]
    refine ⟨fun h ξ ↦ ?_,
      fun h z ↦ mul_le_mul_of_nonneg_left (h (J z)) (inv_nonneg.mpr hsqrt_pos.le)⟩
    have hz := h (J.symm ξ)
    rw [J.apply_symm_apply] at hz
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hsqrt_pos)).mp hz
  have hnorm_iff (v v' : centeredSubspace x) :
      cameronMartinNormSq x v.1 ≤ cameronMartinNormSq x v'.1 ↔ ‖J v‖ ≤ ‖J v'‖ := by
    rw [← S.norm_sq_cameronMartinEquiv hn v, ← S.norm_sq_cameronMartinEquiv hn v']
    exact ⟨fun h ↦ le_of_sq_le_sq h (norm_nonneg _), fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  have htarget : (u : X) = S.methodIII yData y - sampleMean x ↔
      J u = L.moorePenrose hL (Real.sqrt n • wn) := by
    rw [S.methodIII_sub_sampleMean_eq_cameronMartinEquiv_symm hn]
    exact Subtype.ext_iff.symm.trans J.eq_symm_apply
  rw [htarget, hls_iff u]
  simp only [hnorm_iff]
  refine ⟨fun h ↦ h ▸ ⟨L.moorePenrose_isLeastSquares hL _,
    fun u' hu' ↦ L.norm_moorePenrose_le_of_isLeastSquares hL ((hls_iff u').mp hu')⟩, ?_⟩
  rintro ⟨hu_ls, hu_min⟩
  have hcand := (hls_iff (J.symm (L.moorePenrose hL (Real.sqrt n • wn)))).mpr
    (by rw [J.apply_symm_apply]; exact L.moorePenrose_isLeastSquares hL _)
  have hnorm_le := hu_min _ hcand
  rw [J.apply_symm_apply] at hnorm_le
  exact L.eq_moorePenrose_of_isLeastSquares_of_norm_le hL hu_ls hnorm_le

/-- Unique existence (`1 ≤ n`) of the minimal-Cameron–Martin-norm least-squares displacement
`u ∈ centeredSubspace x` minimizing `‖P_{Y_n} K_n u - P_{Y_n}(y - y°_n)‖`, realized by
`u = S.methodIII yData y - sampleMean x`. -/
theorem CompactSVD.existsUnique_minNorm_bayesLeastSquares {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    ∃! u : centeredSubspace x,
      (∀ z : centeredSubspace x,
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u.1) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖) ∧
      ∀ u' : centeredSubspace x,
        (∀ z : centeredSubspace x,
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u'.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x u.1 ≤ cameronMartinNormSq x u'.1 := by
  refine ⟨⟨S.methodIII yData y - sampleMean x,
      S.methodIII_sub_sampleMean_mem_centeredSubspace yData y⟩,
    (S.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData y _).mp rfl,
    fun u hu ↦ Subtype.ext
      ((S.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData y u).mpr hu)⟩

/-- Affine variational characterization of Method III (`1 ≤ n`): a point
`x' ∈ empiricalAffineSubspace x` (`x°_n + E_n`) equals `S.methodIII yData y` if and only if it
minimizes `‖P_{Y_n} K_n (z - x°_n) - P_{Y_n}(y - y°_n)‖` over `z ∈ empiricalAffineSubspace x`
with minimal Cameron–Martin norm `cameronMartinNormSq x (z - x°_n)`. -/
theorem CompactSVD.eq_methodIII_iff_minNorm_leastSquares_affine {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y)
    {x' : X} (hx' : x' ∈ empiricalAffineSubspace x) :
    x' = S.methodIII yData y ↔
      (∀ z ∈ empiricalAffineSubspace x,
        ‖(centeredSubspace yData).starProjection
            (centeredEmpiricalOp x yData (x' - sampleMean x)) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection
            (centeredEmpiricalOp x yData (z - sampleMean x)) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖) ∧
      ∀ x'' ∈ empiricalAffineSubspace x,
        (∀ z ∈ empiricalAffineSubspace x,
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (x'' - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (z - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x (x' - sampleMean x) ≤
          cameronMartinNormSq x (x'' - sampleMean x) := by
  let u : centeredSubspace x := ⟨x' - sampleMean x, (mem_empiricalAffineSubspace_iff x x').mp hx'⟩
  have hAff (P : X → Prop) :
      (∀ z ∈ empiricalAffineSubspace x, P (z - sampleMean x)) ↔
        ∀ v : centeredSubspace x, P v.1 := by
    refine ⟨fun h v ↦ ?_, fun h z hz ↦ h ⟨z - sampleMean x,
      (mem_empiricalAffineSubspace_iff x z).mp hz⟩⟩
    have hv : sampleMean x + v.1 ∈ empiricalAffineSubspace x := by
      rw [mem_empiricalAffineSubspace_iff, add_sub_cancel_left]; exact v.2
    simpa only [add_sub_cancel_left] using h (sampleMean x + v.1) hv
  have hMinAff :
      (∀ x'' ∈ empiricalAffineSubspace x,
        (∀ z ∈ empiricalAffineSubspace x,
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (x'' - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (z - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x (x' - sampleMean x) ≤
          cameronMartinNormSq x (x'' - sampleMean x)) ↔
      ∀ u' : centeredSubspace x,
        (∀ z : centeredSubspace x,
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u'.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x u.1 ≤ cameronMartinNormSq x u'.1 := by
    rw [hAff fun w ↦ (∀ z ∈ empiricalAffineSubspace x,
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData w) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection
            (centeredEmpiricalOp x yData (z - sampleMean x)) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
      cameronMartinNormSq x u.1 ≤ cameronMartinNormSq x w]
    exact forall_congr' fun u' ↦ imp_congr_left (hAff fun w ↦
      ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u'.1) -
        (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
      ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData w) -
        (centeredSubspace yData).starProjection (y - sampleMean yData)‖)
  have hFst := hAff fun w ↦
    ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData u.1) -
      (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
    ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData w) -
      (centeredSubspace yData).starProjection (y - sampleMean yData)‖
  rw [show (∀ z ∈ empiricalAffineSubspace x, _) ↔ ∀ z : centeredSubspace x, _ from hFst,
    hMinAff, ← S.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData y u]
  exact sub_left_inj.symm

/-- Unique existence (`1 ≤ n`) of the Method III solution in `empiricalAffineSubspace x`: there
exists a unique `x' ∈ empiricalAffineSubspace x` minimizing
`‖P_{Y_n} K_n (z - x°_n) - P_{Y_n}(y - y°_n)‖` over `z ∈ empiricalAffineSubspace x` with
minimal Cameron–Martin norm `cameronMartinNormSq x (z - x°_n)`, namely `S.methodIII yData y`. -/
theorem CompactSVD.existsUnique_methodIII_affine {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    ∃! x' : X, x' ∈ empiricalAffineSubspace x ∧
      (∀ z ∈ empiricalAffineSubspace x,
        ‖(centeredSubspace yData).starProjection
            (centeredEmpiricalOp x yData (x' - sampleMean x)) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection
            (centeredEmpiricalOp x yData (z - sampleMean x)) -
          (centeredSubspace yData).starProjection (y - sampleMean yData)‖) ∧
      ∀ x'' ∈ empiricalAffineSubspace x,
        (∀ z ∈ empiricalAffineSubspace x,
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (x'' - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖ ≤
          ‖(centeredSubspace yData).starProjection
              (centeredEmpiricalOp x yData (z - sampleMean x)) -
            (centeredSubspace yData).starProjection (y - sampleMean yData)‖) →
        cameronMartinNormSq x (x' - sampleMean x) ≤
          cameronMartinNormSq x (x'' - sampleMean x) :=
  ⟨S.methodIII yData y,
    ⟨S.methodIII_mem_empiricalAffineSubspace yData y,
      (S.eq_methodIII_iff_minNorm_leastSquares_affine hn yData y
        (S.methodIII_mem_empiricalAffineSubspace yData y)).mp rfl⟩,
    fun _ ⟨hx', hmin⟩ ↦
      (S.eq_methodIII_iff_minNorm_leastSquares_affine hn yData y hx').mpr hmin⟩

/-- SVD-choice independence (`1 ≤ n`): any two compact SVDs `S₁, S₂` of `centeredSample x` produce
the exact same Method III estimator `S₁.methodIII yData y = S₂.methodIII yData y`. -/
theorem CompactSVD.methodIII_indep {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S₁ S₂ : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S₁.methodIII yData y = S₂.methodIII yData y := by
  let u₁ : centeredSubspace x :=
    ⟨S₁.methodIII yData y - sampleMean x, S₁.methodIII_sub_sampleMean_mem_centeredSubspace yData y⟩
  have h₁ := (S₁.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData y u₁).mp rfl
  have h₂ := (S₂.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData y u₁).mpr h₁
  exact sub_left_inj.mp h₂

/-- Canonical SVD-free Method III estimator `x_n^{III}` defined via
`canonicalCompactSVD (centeredSample x)`. -/
@[nolint defsWithUnderscore]
noncomputable def methodIII {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) : X :=
  CompactSVD.methodIII (canonicalCompactSVD (centeredSample x)) yData y

theorem methodIII_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) :
    methodIII x yData y =
      CompactSVD.methodIII (canonicalCompactSVD (centeredSample x)) yData y := by rfl

/-- For `1 ≤ n`, `S.methodIII yData y` agrees with the canonical SVD-free `methodIII x yData y`
for every compact SVD `S` of `centeredSample x`. -/
theorem CompactSVD.methodIII_eq {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) :
    S.methodIII yData y = Papers.arxiv_2508_07709.methodIII x yData y := by
  rw [methodIII_def]
  exact S.methodIII_indep hn (canonicalCompactSVD (centeredSample x)) yData y

/-! ### 4. Tikhonov / MAP Estimation (eq. (19), `HanSch25.tex:443-460, 625-628`) -/

/-- General prior Cameron–Martin Tikhonov / MAP estimator for `x ~ N(x₀, Γ)` (eq. (19),
`HanSch25.tex:456-458`): `x^{MAP} = x₀ + u*` where `u* ∈ Γ.cameronMartinSpace` is the unique
global minimizer of `u ↦ ‖K (x₀ + u) - y‖^2 + α * ‖u‖_{E}^2`. -/
@[nolint defsWithUnderscore]
noncomputable def priorTikhonovMAP (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) : X :=
  x₀ + (ContinuousLinearMap.cameronMartinTikhonovShift K Γ hΓ x₀ y hα : X)

theorem priorTikhonovMAP_def (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) :
    priorTikhonovMAP K Γ hΓ x₀ y hα =
      x₀ + (ContinuousLinearMap.cameronMartinTikhonovShift K Γ hΓ x₀ y hα : X) := by rfl

/-- `priorTikhonovMAP K Γ hΓ x₀ y hα - x₀` lies in `Γ.cameronMartinSpace`. -/
theorem priorTikhonovMAP_sub_mem (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) :
    priorTikhonovMAP K Γ hΓ x₀ y hα - x₀ ∈ Γ.cameronMartinSpace := by
  rw [priorTikhonovMAP_def, add_sub_cancel_left]
  exact (ContinuousLinearMap.cameronMartinTikhonovShift K Γ hΓ x₀ y hα).2

/-- Global optimality of `priorTikhonovMAP` for eq. (19) over `x₀ + Γ.cameronMartinSpace`. -/
theorem priorTikhonovMAP_isMin (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) (v : Γ.cameronMartinSpace) :
    ‖K (priorTikhonovMAP K Γ hΓ x₀ y hα) - y‖ ^ 2 +
        α * Γ.cameronMartinNormSq hΓ
          ⟨priorTikhonovMAP K Γ hΓ x₀ y hα - x₀,
            priorTikhonovMAP_sub_mem K Γ hΓ x₀ y hα⟩ ≤
      ‖K (x₀ + v.1) - y‖ ^ 2 + α * Γ.cameronMartinNormSq hΓ v := by
  have hsub : (⟨priorTikhonovMAP K Γ hΓ x₀ y hα - x₀,
      priorTikhonovMAP_sub_mem K Γ hΓ x₀ y hα⟩ : Γ.cameronMartinSpace) =
      ContinuousLinearMap.cameronMartinTikhonovShift K Γ hΓ x₀ y hα := by
    ext; simp [priorTikhonovMAP_def]
  rw [hsub, priorTikhonovMAP_def]
  exact ContinuousLinearMap.cameronMartinTikhonovShift_isMin K Γ hΓ x₀ y hα v

/-- Unique existence of the general Cameron–Martin Tikhonov / MAP minimizer (eq. (19),
`HanSch25.tex:456-458`) on `x₀ + Γ.cameronMartinSpace`. -/
theorem existsUnique_priorTikhonovMAP (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) :
    ∃! u : Γ.cameronMartinSpace,
      ∀ v : Γ.cameronMartinSpace,
        ‖K (x₀ + u.1) - y‖ ^ 2 + α * Γ.cameronMartinNormSq hΓ u ≤
          ‖K (x₀ + v.1) - y‖ ^ 2 + α * Γ.cameronMartinNormSq hΓ v :=
  ContinuousLinearMap.existsUnique_cameronMartin_tikhonov_minimizer K Γ hΓ x₀ y hα

/-- Exact Tikhonov / MAP estimator on the empirical affine subspace `x°_n + E_n`:
`x_n^{MAP} = x°_n + u*` where `u* ∈ E_n` is the unique global minimizer of
`u ↦ ‖K (x°_n + u) - y‖^2 + α * cameronMartinNormSq x u`. -/
@[nolint defsWithUnderscore]
noncomputable def tikhonovMAP {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y)
    {α : ℝ} (hα : 0 < α) : X :=
  sampleMean x +
    (ContinuousLinearMap.cameronMartinTikhonovShift K (sampleCovariance x)
      (isPositive_sampleCovariance x) (sampleMean x) y hα : X)

theorem tikhonovMAP_def {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y)
    {α : ℝ} (hα : 0 < α) :
    tikhonovMAP K x y hα =
      sampleMean x +
        (ContinuousLinearMap.cameronMartinTikhonovShift K (sampleCovariance x)
          (isPositive_sampleCovariance x) (sampleMean x) y hα : X) := by rfl

/-- Empirical specialization identity: `tikhonovMAP K x y hα` is `priorTikhonovMAP`
instantiated at `x₀ = sampleMean x` and `Γ = sampleCovariance x`. -/
theorem tikhonovMAP_eq_priorTikhonovMAP {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y)
    {α : ℝ} (hα : 0 < α) :
    tikhonovMAP K x y hα =
      priorTikhonovMAP K (sampleCovariance x) (isPositive_sampleCovariance x)
        (sampleMean x) y hα := by rfl

/-- `tikhonovMAP K x y hα` belongs to `empiricalAffineSubspace x` (`x°_n + E_n`) for `1 ≤ n`. -/
theorem tikhonovMAP_mem_empiricalAffineSubspace {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (K : X →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 < α) :
    tikhonovMAP K x y hα ∈ empiricalAffineSubspace x := by
  rw [mem_empiricalAffineSubspace_iff, tikhonovMAP_def, add_sub_cancel_left,
    centeredSubspace_eq_cameronMartinSpace hn]
  exact (ContinuousLinearMap.cameronMartinTikhonovShift K (sampleCovariance x)
    (isPositive_sampleCovariance x) (sampleMean x) y hα).2

private lemma cameronMartinNormSq_sampleCovariance_eq {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (v : (sampleCovariance x).cameronMartinSpace) :
    cameronMartinNormSq x v.1 =
      (sampleCovariance x).cameronMartinNormSq (isPositive_sampleCovariance x) v := by
  have hsub : centeredSubspace x = (sampleCovariance x).cameronMartinSpace :=
    centeredSubspace_eq_cameronMartinSpace hn
  rw [cameronMartinNormSq_def, ContinuousLinearMap.cameronMartinNormSq_def]
  exact cameronMartinInner_eq_operatorCameronMartinInner hn
    ⟨v.1, (SetLike.ext_iff.mp hsub _).mpr v.2⟩ ⟨v.1, (SetLike.ext_iff.mp hsub _).mpr v.2⟩

/-- Global optimality of `tikhonovMAP` for eq. (19): for `1 ≤ n` and `0 < α`,
`x_n^{MAP} = tikhonovMAP K x y hα` minimizes
`‖K z - y‖^2 + α ‖z - x°_n‖_{E_n}^2` over all `z ∈ empiricalAffineSubspace x`. -/
theorem tikhonovMAP_isMin {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (K : X →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 < α)
    {z : X} (hz : z ∈ empiricalAffineSubspace x) :
    ‖K (tikhonovMAP K x y hα) - y‖ ^ 2 +
        α * cameronMartinNormSq x (tikhonovMAP K x y hα - sampleMean x) ≤
      ‖K z - y‖ ^ 2 + α * cameronMartinNormSq x (z - sampleMean x) := by
  have hsub : centeredSubspace x = (sampleCovariance x).cameronMartinSpace :=
    centeredSubspace_eq_cameronMartinSpace hn
  let uStar := ContinuousLinearMap.cameronMartinTikhonovShift K (sampleCovariance x)
    (isPositive_sampleCovariance x) (sampleMean x) y hα
  let v : (sampleCovariance x).cameronMartinSpace :=
    ⟨z - sampleMean x, (SetLike.ext_iff.mp hsub _).mp ((mem_empiricalAffineSubspace_iff x z).mp hz)⟩
  have hmin := ContinuousLinearMap.cameronMartinTikhonovShift_isMin K (sampleCovariance x)
    (isPositive_sampleCovariance x) (sampleMean x) y hα v
  have hz_eq : sampleMean x + v.1 = z := add_sub_cancel (sampleMean x) z
  rw [tikhonovMAP_def, add_sub_cancel_left, cameronMartinNormSq_sampleCovariance_eq hn uStar]
  simpa only [v, hz_eq, cameronMartinNormSq_sampleCovariance_eq hn v] using hmin

/-- Unique existence of the Tikhonov / MAP minimizer (eq. (19)) on
`empiricalAffineSubspace x` (`1 ≤ n`, `0 < α`). -/
theorem existsUnique_tikhonovMAP {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (K : X →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 < α) :
    ∃! x' : X, x' ∈ empiricalAffineSubspace x ∧
      ∀ z ∈ empiricalAffineSubspace x,
        ‖K x' - y‖ ^ 2 + α * cameronMartinNormSq x (x' - sampleMean x) ≤
          ‖K z - y‖ ^ 2 + α * cameronMartinNormSq x (z - sampleMean x) := by
  refine ⟨tikhonovMAP K x y hα,
    ⟨tikhonovMAP_mem_empiricalAffineSubspace hn K y hα,
      fun _ hz ↦ tikhonovMAP_isMin hn K y hα hz⟩, ?_⟩
  intro x' ⟨hx', hmin⟩
  have hsub : centeredSubspace x = (sampleCovariance x).cameronMartinSpace :=
    centeredSubspace_eq_cameronMartinSpace hn
  let u' : (sampleCovariance x).cameronMartinSpace :=
    ⟨x' - sampleMean x,
      (SetLike.ext_iff.mp hsub _).mp ((mem_empiricalAffineSubspace_iff x x').mp hx')⟩
  have hu' :
      ∀ v : (sampleCovariance x).cameronMartinSpace,
        ‖K (sampleMean x + u'.1) - y‖ ^ 2 +
            α * (sampleCovariance x).cameronMartinNormSq (isPositive_sampleCovariance x) u' ≤
          ‖K (sampleMean x + v.1) - y‖ ^ 2 +
            α * (sampleCovariance x).cameronMartinNormSq (isPositive_sampleCovariance x) v := by
    intro v
    have hv_aff : sampleMean x + v.1 ∈ empiricalAffineSubspace x := by
      rw [mem_empiricalAffineSubspace_iff, add_sub_cancel_left, hsub]; exact v.2
    have hx'_eq : sampleMean x + u'.1 = x' := add_sub_cancel (sampleMean x) x'
    rw [hx'_eq, ← cameronMartinNormSq_sampleCovariance_eq hn u',
      ← cameronMartinNormSq_sampleCovariance_eq hn v]
    simpa only [add_sub_cancel_left] using hmin (sampleMean x + v.1) hv_aff
  have heq_u := ContinuousLinearMap.eq_cameronMartinTikhonovShift_of_isMin K (sampleCovariance x)
    (isPositive_sampleCovariance x) (sampleMean x) y hα hu'
  exact sub_eq_iff_eq_add'.mp (congrArg Subtype.val heq_u)

/-- Tikhonov / MAP normal-equation optimality (`1 ≤ n`, `0 < α`): if
`ξ_α : EuclideanSpace ℝ (Fin p')` solves `(L_n^* L_n + (n α) I) ξ_α = L_n^* (√n (y - y°_n))`,
then `x_α = x°_n + J⁻¹ ξ_α` minimizes `‖K_n(x' - x°_n) - (y - y°_n)‖^2 + α ‖x' - x°_n‖_{E_n}^2`
over all `x' ∈ empiricalAffineSubspace x`. -/
theorem CompactSVD.tikhonov_minimizer_of_normalEq {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ} (hα : 0 < α)
    {ξα : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))}
    (hnormal :
      (S.centeredAvoidInversionOp yData).adjoint (S.centeredAvoidInversionOp yData ξα) +
        ((n : ℝ) * α) • ξα =
      (S.centeredAvoidInversionOp yData).adjoint (Real.sqrt n • (y - sampleMean yData)))
    {x' : X} (hx' : x' ∈ empiricalAffineSubspace x) :
    ‖centeredEmpiricalOp x yData
        (((S.cameronMartinEquiv hn).symm ξα : X)) - (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x ((S.cameronMartinEquiv hn).symm ξα : X) ≤
    ‖centeredEmpiricalOp x yData (x' - sampleMean x) - (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x (x' - sampleMean x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let J := S.cameronMartinEquiv hn
  let L := S.centeredAvoidInversionOp yData
  let u' : centeredSubspace x := ⟨x' - sampleMean x, (mem_empiricalAffineSubspace_iff x x').mp hx'⟩
  let η : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x)))) := J u' - ξα
  have hu'_eq : x' - sampleMean x = (J.symm (ξα + η) : X) := by
    have hsum : ξα + η = J u' := add_sub_cancel ξα (J u')
    rw [hsum]
    exact (congrArg Subtype.val (J.symm_apply_apply u')).symm
  have hobj (ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) :
      ‖centeredEmpiricalOp x yData (J.symm ζ : X) - (y - sampleMean yData)‖ ^ 2 +
        α * cameronMartinNormSq x (J.symm ζ : X) =
      (n : ℝ)⁻¹ * (‖L ζ - Real.sqrt n • (y - sampleMean yData)‖ ^ 2 +
        ((n : ℝ) * α) * ‖ζ‖ ^ 2) := by
    have hLζ : L ζ = Real.sqrt n • centeredEmpiricalOp x yData (J.symm ζ : X) :=
      S.centeredAvoidInversionOp_apply_eq_smul_cameronMartinEquiv_symm hn yData ζ
    have hnormζ : cameronMartinNormSq x (J.symm ζ : X) = ‖ζ‖ ^ 2 := by
      rw [← S.norm_sq_cameronMartinEquiv hn (J.symm ζ), J.apply_symm_apply]
    have hres :
        ‖L ζ - Real.sqrt n • (y - sampleMean yData)‖ ^ 2 =
          (n : ℝ) * ‖centeredEmpiricalOp x yData (J.symm ζ : X) - (y - sampleMean yData)‖ ^ 2 := by
      rw [hLζ, ← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
        Real.sq_sqrt hn_pos.le]
    rw [hnormζ, hres]
    field_simp [hn_ne]
  rw [hu'_eq, hobj ξα, hobj (ξα + η)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  have hexp1 : ‖L (ξα + η) - Real.sqrt n • (y - sampleMean yData)‖ ^ 2 =
      ‖L ξα - Real.sqrt n • (y - sampleMean yData)‖ ^ 2 +
        2 * ⟪L ξα - Real.sqrt n • (y - sampleMean yData), L η⟫_ℝ + ‖L η‖ ^ 2 := by
    rw [show L (ξα + η) - Real.sqrt n • (y - sampleMean yData) =
        (L ξα - Real.sqrt n • (y - sampleMean yData)) + L η by rw [map_add]; abel,
      norm_add_sq_real]
  have hexp2' : ((n : ℝ) * α) * ‖ξα + η‖ ^ 2 =
      ((n : ℝ) * α) * ‖ξα‖ ^ 2 + 2 * (((n : ℝ) * α) * ⟪ξα, η⟫_ℝ) +
        ((n : ℝ) * α) * ‖η‖ ^ 2 := by
    rw [norm_add_sq_real ξα η]; ring
  have hcross :
      ⟪L ξα - Real.sqrt n • (y - sampleMean yData), L η⟫_ℝ + ((n : ℝ) * α) * ⟪ξα, η⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← real_inner_smul_left, ← inner_add_left,
      map_sub, sub_add_eq_add_sub, hnormal, sub_self, inner_zero_left]
  have hnonneg : 0 ≤ ‖L η‖ ^ 2 + ((n : ℝ) * α) * ‖η‖ ^ 2 := by positivity
  linarith

/-- Empirical Tikhonov / MAP estimator (eqs. (19) and (25) with `n α` scaling):
`x_n^{MAP} = x°_n + J⁻¹ (L_n^* L_n + (n α) I)⁻¹ L_n^* (√n (y - y°_n))`. -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.centeredTikhonovMAP {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ}
    (hα : 0 < α) : X :=
  let L := S.centeredAvoidInversionOp yData
  let h_nα : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα
  sampleMean x +
    ((S.cameronMartinEquiv hn).symm
      ((L.tikhonovNormalEquiv h_nα).symm
        (L.adjoint (Real.sqrt n • (y - sampleMean yData)))) : X)

theorem CompactSVD.centeredTikhonovMAP_def {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ}
    (hα : 0 < α) :
    S.centeredTikhonovMAP hn yData y hα =
      sampleMean x +
        ((S.cameronMartinEquiv hn).symm
          (((S.centeredAvoidInversionOp yData).tikhonovNormalEquiv
            (mul_pos (Nat.cast_pos.mpr hn) hα)).symm
            ((S.centeredAvoidInversionOp yData).adjoint
              (Real.sqrt n • (y - sampleMean yData)))) : X) := by rfl

/-- Simplified SVD representation of `CompactSVD.centeredTikhonovMAP` (`1 ≤ n`, `0 < α`):
`x_n^{MAP} = x°_n + U_n Λ (L_n^* L_n + (n α) I)⁻¹ L_n^* (y - y°_n)`. -/
theorem CompactSVD.centeredTikhonovMAP_eq {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ}
    (hα : 0 < α) :
    S.centeredTikhonovMAP hn yData y hα =
      sampleMean x +
        S.leftCLM (S.diagCLM
          (((S.centeredAvoidInversionOp yData).tikhonovNormalEquiv
            (mul_pos (Nat.cast_pos.mpr hn) hα)).symm
            ((S.centeredAvoidInversionOp yData).adjoint (y - sampleMean yData)))) := by
  have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [CompactSVD.centeredTikhonovMAP_def, S.coe_cameronMartinEquiv_symm_apply, map_smul, map_smul,
    map_smul, map_smul, inv_smul_smul₀ hsqrt]

/-- `S.centeredTikhonovMAP hn yData y hα` always belongs to `empiricalAffineSubspace x`. -/
theorem CompactSVD.centeredTikhonovMAP_mem_empiricalAffineSubspace {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y)
    {α : ℝ} (hα : 0 < α) :
    S.centeredTikhonovMAP hn yData y hα ∈ empiricalAffineSubspace x := by
  rw [mem_empiricalAffineSubspace_iff, CompactSVD.centeredTikhonovMAP_def, add_sub_cancel_left]
  exact ((S.cameronMartinEquiv hn).symm _).2

/-- Global optimality of `CompactSVD.centeredTikhonovMAP` (`1 ≤ n`, `0 < α`):
`S.centeredTikhonovMAP hn yData y hα` minimizes
`‖K_n (x' - x°_n) - (y - y°_n)‖^2 + α ‖x' - x°_n‖_{E_n}^2` over all
`x' ∈ empiricalAffineSubspace x`. -/
theorem CompactSVD.centeredTikhonovMAP_isMin {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ}
    (hα : 0 < α) {x' : X} (hx' : x' ∈ empiricalAffineSubspace x) :
    ‖centeredEmpiricalOp x yData (S.centeredTikhonovMAP hn yData y hα - sampleMean x) -
        (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x (S.centeredTikhonovMAP hn yData y hα - sampleMean x) ≤
    ‖centeredEmpiricalOp x yData (x' - sampleMean x) - (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x (x' - sampleMean x) := by
  let L := S.centeredAvoidInversionOp yData
  have h_nα : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα
  let ξα := (L.tikhonovNormalEquiv h_nα).symm
    (L.adjoint (Real.sqrt n • (y - sampleMean yData)))
  have hnormal : L.adjoint (L ξα) + ((n : ℝ) * α) • ξα =
      L.adjoint (Real.sqrt n • (y - sampleMean yData)) := by
    have hnormOp : L.tikhonovNormalOp ((n : ℝ) * α) ξα =
        L.adjoint (L ξα) + ((n : ℝ) * α) • ξα := L.tikhonovNormalOp_apply ((n : ℝ) * α) ξα
    rw [← hnormOp]
    exact L.tikhonovNormalOp_tikhonovNormalEquiv_symm h_nα _
  have hsub : S.centeredTikhonovMAP hn yData y hα - sampleMean x =
      ((S.cameronMartinEquiv hn).symm ξα : X) := by
    rw [CompactSVD.centeredTikhonovMAP_def, add_sub_cancel_left]
  rw [hsub]
  exact S.tikhonov_minimizer_of_normalEq hn yData y hα hnormal hx'

/-- Exact-data coincidence (`1 ≤ n`, `0 < α`): when training data are exact (`y_k = K x_k`),
`CompactSVD.centeredTikhonovMAP` agrees with the exact MAP minimizer `tikhonovMAP K x y hα`. -/
theorem CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n)
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y} {K : X →L[ℝ] Y}
    (hexact : ∀ k, yData k = K (x k)) (y : Y) {α : ℝ} (hα : 0 < α) :
    S.centeredTikhonovMAP hn yData y hα = tikhonovMAP K x y hα := by
  have huniq := existsUnique_tikhonovMAP (x := x) hn K y hα
  have hyMean : sampleMean yData = K (sampleMean x) := by
    have hyfun : yData = K ∘ x := funext hexact
    rw [hyfun, ← map_sampleMean K x]
  have hres (z : X) (hz : z ∈ empiricalAffineSubspace x) :
      centeredEmpiricalOp x yData (z - sampleMean x) - (y - sampleMean yData) = K z - y := by
    rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact hexact, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr ((mem_empiricalAffineSubspace_iff x z).mp hz),
      hyMean, map_sub]
    abel
  have hcMin : ∀ z ∈ empiricalAffineSubspace x,
      ‖K (S.centeredTikhonovMAP hn yData y hα) - y‖ ^ 2 +
          α * cameronMartinNormSq x (S.centeredTikhonovMAP hn yData y hα - sampleMean x) ≤
        ‖K z - y‖ ^ 2 + α * cameronMartinNormSq x (z - sampleMean x) := by
    intro z hz
    rw [← hres _ (S.centeredTikhonovMAP_mem_empiricalAffineSubspace hn yData y hα), ← hres z hz]
    exact S.centeredTikhonovMAP_isMin hn yData y hα hz
  exact huniq.unique ⟨S.centeredTikhonovMAP_mem_empiricalAffineSubspace hn yData y hα, hcMin⟩
    ⟨tikhonovMAP_mem_empiricalAffineSubspace hn K y hα, fun _ hz ↦ tikhonovMAP_isMin hn K y hα hz⟩

/-- Variational characterization of the unscaled Tikhonov normal-equation estimator (`0 < α`):
replacing `L_n^\dagger` by `(L_n^* L_n + α I)^{-1} L_n^*` without scaling `α` by `n` minimizes the
`n`-rescaled functional
`n ‖K_n (x' - x°_n) - (y - y°_n)‖^2 + α ‖x' - x°_n‖_{E_n}^2` over
`x' ∈ empiricalAffineSubspace x`. -/
theorem CompactSVD.tikhonov_unscaled_isMin {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) (y : Y) {α : ℝ}
    (hα : 0 < α) {x' : X} (hx' : x' ∈ empiricalAffineSubspace x) :
    let L := S.centeredAvoidInversionOp yData
    let xUnscaled :=
      sampleMean x +
        S.leftCLM (S.diagCLM
          ((L.tikhonovNormalEquiv hα).symm (L.adjoint (y - sampleMean yData))))
    (n : ℝ) * ‖centeredEmpiricalOp x yData (xUnscaled - sampleMean x) -
        (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x (xUnscaled - sampleMean x) ≤
    (n : ℝ) * ‖centeredEmpiricalOp x yData (x' - sampleMean x) -
        (y - sampleMean yData)‖ ^ 2 +
      α * cameronMartinNormSq x (x' - sampleMean x) := by
  extract_lets L xUnscaled
  by_cases hn : 1 ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let α' : ℝ := α / (n : ℝ)
    have hα' : 0 < α' := div_pos hα hn_pos
    have hnα' : (n : ℝ) * α' = α := mul_div_cancel₀ α hn_pos.ne'
    have hlam : ∀ {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂),
        l₁ = l₂ → L.tikhonovNormalEquiv hl₁ = L.tikhonovNormalEquiv hl₂ := by
      rintro l₁ l₂ hl₁ hl₂ rfl; rfl
    have hx_eq : CompactSVD.centeredTikhonovMAP hn S yData y hα' = xUnscaled := by
      rw [CompactSVD.centeredTikhonovMAP_eq hn S yData y hα',
        hlam (mul_pos hn_pos hα') hα hnα']
    have hmin := CompactSVD.centeredTikhonovMAP_isMin hn S yData y hα' hx'
    rw [hx_eq] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin hn_pos.le
    simpa only [mul_add, ← mul_assoc, hnα'] using hmul
  · obtain rfl : n = 0 := by omega
    have hcov0 : sampleCovariance x = 0 := by ext v; simp [sampleCovariance_apply]
    have hcm0 : ∀ u : X, cameronMartinNormSq x u = 0 := fun u ↦ by
      rw [cameronMartinNormSq_def, cameronMartinInner_def]
      have hmem := (sampleCovariance x).moorePenrose_apply_mem_ker_orthogonal
        (isClosed_range_sampleCovariance x) u
      have hker : (sampleCovariance x).ker = ⊤ := by
        rw [eq_top_iff]; intro v _
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hcov0, zero_apply]
      rw [hker, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      rw [hmem, inner_zero_right]
    simp [hcm0]

end CenteredEmpiricalAndMethodIII

/-! ### 5. Infinite-Dimensional Counterexample for Unscaled Tikhonov MAP (`n ≥ 2`) -/

section ScalingCounterexample

private lemma sq_norm_invAddOne_mul_le (z : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    ‖((m : ℝ) + 1)⁻¹ * z m‖ ^ 2 ≤ ‖z m‖ ^ 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hinv_nonneg : 0 ≤ ((m : ℝ) + 1)⁻¹ := by positivity
  have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  rw [norm_mul, Real.norm_of_nonneg hinv_nonneg, mul_pow]
  calc
    ((m : ℝ) + 1)⁻¹ ^ 2 * ‖z m‖ ^ 2
      ≤ 1 ^ 2 * ‖z m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hinv_nonneg hinv_le 2) (sq_nonneg _)
    _ = ‖z m‖ ^ 2 := by ring

private lemma memℓp_invAddOne_mul (z : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * z m) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (sq_norm_invAddOne_mul_le z)
    (by simpa only [h2, Real.rpow_two] using z.2.summable (by norm_num))

/-- Compact diagonal operator `z ↦ ((m + 1)⁻¹ z_m)_{m ≥ 0}` on `ℓ^2(ℕ, ℝ)`, which is
injective with non-closed range and operator norm at most `1`. -/
@[nolint defsWithUnderscore]
noncomputable def invAddOneL2CLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨fun m ↦ ((m : ℝ) + 1)⁻¹ * z m, memℓp_invAddOne_mul z⟩
      map_add' := fun z₁ z₂ ↦ by
        ext m; change ((m : ℝ) + 1)⁻¹ * (z₁ + z₂) m =
          ((m : ℝ) + 1)⁻¹ * z₁ m + ((m : ℝ) + 1)⁻¹ * z₂ m
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c z ↦ by
        ext m; change ((m : ℝ) + 1)⁻¹ * (c • z) m = c * (((m : ℝ) + 1)⁻¹ * z m)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1
    fun z ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (⟨fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * z m, memℓp_invAddOne_mul z⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
      have h3 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z
      simp only [h2, Real.rpow_two] at h1 h3
      have hsq :
          ‖(⟨fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * z m, memℓp_invAddOne_mul z⟩ :
              lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [h1, h3]
        exact Summable.tsum_le_tsum (sq_norm_invAddOne_mul_le z)
          (by simpa only [h2, Real.rpow_two] using (memℓp_invAddOne_mul z).summable (by norm_num))
          (by simpa only [h2, Real.rpow_two] using z.2.summable (by norm_num))
      rw [one_mul]; exact le_of_sq_le_sq hsq (norm_nonneg z)

@[simp, grind =]
theorem invAddOneL2CLM_apply (z : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    invAddOneL2CLM z m = ((m : ℝ) + 1)⁻¹ * z m := by rfl

/-- The operator norm of `invAddOneL2CLM` is at most `1`. -/
theorem norm_invAddOneL2CLM_le : ‖invAddOneL2CLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `invAddOneL2CLM` is injective on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem injective_invAddOneL2CLM : Function.Injective invAddOneL2CLM := fun z₁ z₂ hEq ↦ by
  ext m
  have hm : ((m : ℝ) + 1)⁻¹ * z₁ m = ((m : ℝ) + 1)⁻¹ * z₂ m := by
    have hzm := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f m) hEq
    change invAddOneL2CLM z₁ m = invAddOneL2CLM z₂ m at hzm
    rwa [invAddOneL2CLM_apply, invAddOneL2CLM_apply] at hzm
  exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hm

/-- The range of `invAddOneL2CLM` is not closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_isClosed_range_invAddOneL2CLM :
    ¬ IsClosed (invAddOneL2CLM.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hClosed
  have hw_mem : Memℓp (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) 2 := by
    refine memℓp_gen ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [h2, Real.rpow_two]
    have hsum : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide))
    refine hsum.congr fun m ↦ ?_
    push_cast; rw [Real.norm_of_nonneg (by positivity), one_div, inv_pow]
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun m ↦ ((m : ℝ) + 1)⁻¹, hw_mem⟩
  have htend := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) w).tendsto_sum_nat
  have hterm : ∀ m : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (w m) =
      invAddOneL2CLM (lp.single 2 m (1 : ℝ)) := fun m ↦ by
    ext i; by_cases him : i = m <;> simp [him, w]
  have hmem_clos : w ∈ closure (invAddOneL2CLM.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N ↦
      ⟨∑ m ∈ Finset.range N, lp.single 2 m (1 : ℝ), ?_⟩)
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ (hterm m).symm
  rw [hClosed.closure_eq] at hmem_clos
  obtain ⟨z, hz⟩ := hmem_clos
  have hz_one : ∀ m : ℕ, z m = 1 := fun m ↦ by
    have hm : ((m : ℝ) + 1)⁻¹ * z m = ((m : ℝ) + 1)⁻¹ := by
      have hzm := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f m) hz
      change invAddOneL2CLM z m = w m at hzm
      rwa [invAddOneL2CLM_apply] at hzm
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) (hm.trans (mul_one _).symm)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum_z := z.2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [h2, Real.rpow_two, hz_one, norm_one, one_pow] at hsum_z
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hsum_z)

private lemma CompactSVD.sampleMean_add_leftCLM_diagCLM_mem_empiricalAffineSubspace
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n : ℕ} {x : Fin n → X} (S : CompactSVD (centeredSample x))
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) :
    sampleMean x + S.leftCLM (S.diagCLM ξ) ∈ empiricalAffineSubspace x := by
  rw [mem_empiricalAffineSubspace_iff, add_sub_cancel_left, centeredSubspace_def]
  refine (SetLike.ext_iff.mp S.colSpan_leftVec _).mp ?_
  rw [← range_synthesisCLM, ← S.leftCLM_def]
  exact ⟨S.diagCLM ξ, rfl⟩

private noncomputable def l2SingleZero : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)

private lemma norm_l2SingleZero : ‖l2SingleZero‖ = 1 := by
  rw [l2SingleZero, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) 0 (1 : ℝ), norm_one]

private lemma inner_l2SingleZero : ⟪l2SingleZero, l2SingleZero⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_l2SingleZero, one_pow]

private lemma invAddOneL2CLM_l2SingleZero : invAddOneL2CLM l2SingleZero = l2SingleZero := by
  ext m; rcases m with _ | m <;> simp [l2SingleZero]

private lemma sampleMean_pair_l2SingleZero : sampleMean ![l2SingleZero, -l2SingleZero] = 0 := by
  rw [sampleMean_def, Fin.sum_univ_two]; simp

private lemma mem_centeredSubspace_pair_l2SingleZero :
    l2SingleZero ∈ centeredSubspace ![l2SingleZero, -l2SingleZero] := by
  have hmem := mem_centeredSubspace_centeredSample ![l2SingleZero, -l2SingleZero] 0
  have h0 : centeredSample ![l2SingleZero, -l2SingleZero] 0 = l2SingleZero := by
    simp [centeredSample_apply, sampleMean_pair_l2SingleZero]
  rwa [h0] at hmem

private lemma mem_empiricalAffineSubspace_pair_iff (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    u ∈ empiricalAffineSubspace ![l2SingleZero, -l2SingleZero] ↔ ∃ t : ℝ, u = t • l2SingleZero := by
  rw [mem_empiricalAffineSubspace_iff, sampleMean_pair_l2SingleZero, sub_zero,
    centeredSubspace_eq_span]
  refine ⟨fun hu ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ (by
    rw [← centeredSubspace_eq_span]
    exact Submodule.smul_mem _ t mem_centeredSubspace_pair_l2SingleZero)⟩
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    fin_cases k
    · exact ⟨1, by simp [centeredSample_apply, sampleMean_pair_l2SingleZero]⟩
    · exact ⟨-1, by simp [centeredSample_apply, sampleMean_pair_l2SingleZero]⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ta, rfl⟩ := ha; obtain ⟨tb, rfl⟩ := hb; exact ⟨ta + tb, by rw [add_smul]⟩
  | smul c a _ ha => obtain ⟨ta, rfl⟩ := ha; exact ⟨c * ta, by rw [smul_smul]⟩

private lemma sampleCovariance_pair_smul (t : ℝ) :
    sampleCovariance ![l2SingleZero, -l2SingleZero] (t • l2SingleZero) = t • l2SingleZero := by
  rw [sampleCovariance_apply, Fin.sum_univ_two]
  have hc0 : centeredSample ![l2SingleZero, -l2SingleZero] 0 = l2SingleZero := by
    simp [centeredSample_apply, sampleMean_pair_l2SingleZero]
  have hc1 : centeredSample ![l2SingleZero, -l2SingleZero] 1 = -l2SingleZero := by
    simp [centeredSample_apply, sampleMean_pair_l2SingleZero]
  rw [hc0, hc1, inner_neg_left, inner_smul_right, inner_l2SingleZero, mul_one, smul_neg,
    neg_smul, neg_neg, ← two_smul ℝ (t • l2SingleZero), smul_smul]
  norm_num

private lemma cameronMartinNormSq_pair_smul (t : ℝ) :
    cameronMartinNormSq ![l2SingleZero, -l2SingleZero] (t • l2SingleZero) = t ^ 2 := by
  let x : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![l2SingleZero, -l2SingleZero]
  change cameronMartinNormSq x (t • l2SingleZero) = t ^ 2
  rw [cameronMartinNormSq_def, cameronMartinInner_def]
  have hsc : sampleCovariance x (t • l2SingleZero) = t • l2SingleZero :=
    sampleCovariance_pair_smul t
  have hker_orth : t • l2SingleZero ∈ (sampleCovariance x).kerᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    calc
      ⟪w, t • l2SingleZero⟫_ℝ = ⟪w, sampleCovariance x (t • l2SingleZero)⟫_ℝ := by rw [hsc]
      _ = ⟪sampleCovariance x w, t • l2SingleZero⟫_ℝ :=
        (isSymmetric_sampleCovariance x w (t • l2SingleZero)).symm
      _ = 0 := by rw [hw, inner_zero_left]
  have hmp : (sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x)
      (t • l2SingleZero) = t • l2SingleZero := by
    have h1 := congrArg (fun F : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
      F (t • l2SingleZero)) ((sampleCovariance x).moorePenrose_comp_eq_starProjection_ker_orthogonal
      (isClosed_range_sampleCovariance x))
    rw [ContinuousLinearMap.comp_apply, hsc, Submodule.starProjection_eq_self_iff.mpr hker_orth]
      at h1
    exact h1
  rw [hmp, real_inner_smul_left, real_inner_smul_right, inner_l2SingleZero]; ring

/-- Concrete infinite-dimensional counterexample (eqs. (19) and (25),
`HanSch25.tex:625-627`): for `X = Y = lp (fun _ : ℕ ↦ ℝ) 2`, `K = invAddOneL2CLM`, `n = 2`,
exact data `y_k = K x_k`, and `α = 1`, the unscaled estimator
`x°_n + U_n Λ (L_n^* L_n + α I)^{-1} L_n^* (y - y°_n)` fails to minimize both the true MAP
objective `‖K x' - y‖^2 + α ‖x' - x°_n‖_{E_n}^2` and the empirical MAP objective
`‖K_n (x' - x°_n) - (y - y°_n)‖^2 + α ‖x' - x°_n‖_{E_n}^2`. -/
theorem exists_unscaled_tikhonov_not_minimizer :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (K : X →L[ℝ] Y) (n : ℕ) (_ : 1 ≤ n) (x : Fin n → X) (yData : Fin n → Y)
      (δ : ℝ) (S : CompactSVD (centeredSample x)) (y : Y) (α : ℝ) (hα : 0 < α)
      (xStar : X),
      Function.Injective K ∧
      ¬ IsClosed (K.range : Set Y) ∧
      0 < δ ∧
      (∀ k, ‖yData k - K (x k)‖ ≤ δ) ∧
      xStar ∈ empiricalAffineSubspace x ∧
      let L := S.centeredAvoidInversionOp yData
      let xUnscaled :=
        sampleMean x +
          S.leftCLM (S.diagCLM
            ((L.tikhonovNormalEquiv hα).symm (L.adjoint (y - sampleMean yData))))
      ‖K xStar - y‖ ^ 2 + α * cameronMartinNormSq x (xStar - sampleMean x) <
        ‖K xUnscaled - y‖ ^ 2 + α * cameronMartinNormSq x (xUnscaled - sampleMean x) ∧
      ‖centeredEmpiricalOp x yData (xStar - sampleMean x) - (y - sampleMean yData)‖ ^ 2 +
          α * cameronMartinNormSq x (xStar - sampleMean x) <
        ‖centeredEmpiricalOp x yData (xUnscaled - sampleMean x) - (y - sampleMean yData)‖ ^ 2 +
          α * cameronMartinNormSq x (xUnscaled - sampleMean x) := by
  let x : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![l2SingleZero, -l2SingleZero]
  let yData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![l2SingleZero, -l2SingleZero]
  let S : CompactSVD (centeredSample x) := canonicalCompactSVD (centeredSample x)
  have hexact : ∀ k : Fin 2, yData k = invAddOneL2CLM (x k) := fun k ↦ by
    fin_cases k
    · simp [x, yData, invAddOneL2CLM_l2SingleZero]
    · simp [x, yData, map_neg, invAddOneL2CLM_l2SingleZero]
  have hK_smul : ∀ t : ℝ, invAddOneL2CLM (t • l2SingleZero) = t • l2SingleZero := fun t ↦ by
    rw [map_smul, invAddOneL2CLM_l2SingleZero]
  have hKn_smul : ∀ t : ℝ, centeredEmpiricalOp x yData (t • l2SingleZero) = t • l2SingleZero :=
    fun t ↦ by
      rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact hexact,
        ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr
          (Submodule.smul_mem _ t mem_centeredSubspace_pair_l2SingleZero), hK_smul]
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    invAddOneL2CLM, 2, (by decide : 1 ≤ 2), x, yData, 1, S, l2SingleZero, 1,
    (by norm_num : (0 : ℝ) < 1), (1 / 2 : ℝ) • l2SingleZero,
    injective_invAddOneL2CLM, not_isClosed_range_invAddOneL2CLM, (by norm_num : (0 : ℝ) < 1),
    fun k ↦ by rw [hexact k, sub_self, norm_zero]; norm_num,
    (mem_empiricalAffineSubspace_pair_iff ((1 / 2 : ℝ) • l2SingleZero)).mpr ⟨1 / 2, rfl⟩, ?_⟩
  extract_lets L xUnscaled
  obtain ⟨t₀, ht₀⟩ := (mem_empiricalAffineSubspace_pair_iff xUnscaled).mp
    (S.sampleMean_add_leftCLM_diagCLM_mem_empiricalAffineSubspace _)
  have hmin_unscaled := S.tikhonov_unscaled_isMin yData l2SingleZero (by norm_num : (0 : ℝ) < 1)
    ((mem_empiricalAffineSubspace_pair_iff ((2 / 3 : ℝ) • l2SingleZero)).mpr ⟨2 / 3, rfl⟩)
  change (2 : ℝ) * ‖centeredEmpiricalOp x yData (xUnscaled - sampleMean x) -
        (l2SingleZero - sampleMean yData)‖ ^ 2 +
      1 * cameronMartinNormSq x (xUnscaled - sampleMean x) ≤
    (2 : ℝ) * ‖centeredEmpiricalOp x yData ((2 / 3 : ℝ) • l2SingleZero - sampleMean x) -
        (l2SingleZero - sampleMean yData)‖ ^ 2 +
      1 * cameronMartinNormSq x ((2 / 3 : ℝ) • l2SingleZero - sampleMean x) at hmin_unscaled
  rw [ht₀, sampleMean_pair_l2SingleZero] at hmin_unscaled
  simp only [sub_zero] at hmin_unscaled
  rw [hKn_smul t₀, hKn_smul (2 / 3),
    cameronMartinNormSq_pair_smul t₀, cameronMartinNormSq_pair_smul (2 / 3)] at hmin_unscaled
  have hnorm_sub : ∀ t : ℝ, ‖t • l2SingleZero - l2SingleZero‖ ^ 2 = (t - 1) ^ 2 := fun t ↦ by
    have hsub : t • l2SingleZero - l2SingleZero = (t - 1) • l2SingleZero := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, norm_l2SingleZero, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sub t₀, hnorm_sub (2 / 3)] at hmin_unscaled
  have ht₀_sq : (t₀ - 2 / 3) ^ 2 ≤ 0 := by linarith
  have hxUnscaled_eq : xUnscaled = (2 / 3 : ℝ) • l2SingleZero := by
    rw [ht₀, show t₀ = 2 / 3 by nlinarith]
  change ‖invAddOneL2CLM ((1 / 2 : ℝ) • l2SingleZero) - l2SingleZero‖ ^ 2 +
        1 * cameronMartinNormSq x ((1 / 2 : ℝ) • l2SingleZero - sampleMean x) <
      ‖invAddOneL2CLM xUnscaled - l2SingleZero‖ ^ 2 +
        1 * cameronMartinNormSq x (xUnscaled - sampleMean x) ∧
    ‖centeredEmpiricalOp x yData ((1 / 2 : ℝ) • l2SingleZero - sampleMean x) -
        (l2SingleZero - sampleMean yData)‖ ^ 2 +
      1 * cameronMartinNormSq x ((1 / 2 : ℝ) • l2SingleZero - sampleMean x) <
    ‖centeredEmpiricalOp x yData (xUnscaled - sampleMean x) -
        (l2SingleZero - sampleMean yData)‖ ^ 2 +
      1 * cameronMartinNormSq x (xUnscaled - sampleMean x)
  rw [hxUnscaled_eq, sampleMean_pair_l2SingleZero]
  simp only [sub_zero]
  rw [hK_smul (1 / 2), hK_smul (2 / 3), hKn_smul (1 / 2), hKn_smul (2 / 3),
    cameronMartinNormSq_pair_smul (1 / 2), cameronMartinNormSq_pair_smul (2 / 3),
    hnorm_sub (1 / 2), hnorm_sub (2 / 3)]
  norm_num

end ScalingCounterexample

end Papers.arxiv_2508_07709
