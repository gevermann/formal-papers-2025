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

public import Papers.arxiv_2508_07709.Bayesian

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Moore–Penrose Representation and Basic Error Estimate for Method III

This module formalizes Section 4 (`A basic error estimate`, `HanSch25.tex:638-793`) — together with
the Section 1 exact-data comparison (eq. (2), `HanSch25.tex:225-229`) — of Martin Hanke and Otmar
Scherzer, *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`), over
arbitrary (possibly infinite-dimensional) complete real Hilbert spaces `X` and `Y`:

1. **Moore–Penrose representation of `K_n` (Lemma 4.1, `HanSch25.tex:682-687`)**: for
   `A = U_n Λ L_n^\dagger`, the identities `K_n A = P_{R(K_n)}`, `A K_n A = A`, and
   `K_n A K_n = K_n` hold unconditionally, and when `K_n|_{E_n}` is injective we also have
   `A K_n = P_{E_n}` and hence `K_n^\dagger = U_n Λ L_n^\dagger` and
   `x_n^{III} = x°_n + K_n^\dagger (y - y°_n)`.
2. **Comparison of Method I and Method III (Fig. 2 and eq. (2))**: when `x°_n = 0`
   and `y°_n = 0`, `E_n = X_n` and `centeredEmpiricalOp x yData = empiricalOp x yData`; Method III
   coincides with Method I whenever `K_n|_{X_n}` is injective, whereas in the non-injective case
   they select minimum-norm solutions in the Cameron–Martin norm and the ambient `X`-norm,
   respectively (`exists_zeroMean_methodI_ne_methodIII_finTwo`). For exact data `y_k = K x_k` and
   injective `K|_{X_n}`, coincidence holds iff `x°_n ∈ E_n` (`CompactSVD.methodIII_eq_methodI_*`),
   failing when `x°_n ∉ E_n` (`exists_exact_injective_methodI_ne_methodIII`).
3. **Sufficient conditions for injectivity of `K_n|_{E_n}`**: satisfied when training data are
   exact and `K` is injective on `E_n`, or when `dim(span{y_1 - y°_n, ..., y_n - y°_n}) = n - 1`.
4. **Error decomposition and norm bound for Method III (Proposition 4.2, `HanSch25.tex:748-763`)**:
   exact operator norm `‖K_n^\dagger‖ = 1 / μ_n` (`norm_moorePenrose_centeredEmpiricalOp_eq`),
   error term `d_n = K_n^\dagger r_n` (`methodIIIErrorTerm`), decomposition
   `x_n^{III} - x^\dagger = (I - P_{E_n})(x°_n - x^\dagger) + d_n`, bound
   `‖d_n‖_X ≤ μ_n⁻¹ (‖(K - K_n)(x°_n - x^\dagger)‖_Y + ‖y°_n - K x°_n‖_Y)` under
   `1 ≤ dim E_n` (`CompactSVD.proposition_error_estimate`), and non-degenerate joint-hypothesis
   witness `exists_proposition_error_estimate_witness`.

## Main declarations

* `Papers.arxiv_2508_07709.CompactSVD.moorePenrose_centeredEmpiricalOp`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_sampleMean_add_moorePenrose`.
* `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_sampleMean_eq_zero_of_injOn`,
  `Papers.arxiv_2508_07709.exists_zeroMean_methodI_ne_methodIII_finTwo`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injective_of_sampleMean_mem`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero`,
  and `Papers.arxiv_2508_07709.exists_exact_injective_methodI_ne_methodIII`.
* `Papers.arxiv_2508_07709.injOn_centeredEmpiricalOp_of_exact_of_injOn`,
  `Papers.arxiv_2508_07709.injOn_centeredEmpiricalOp_of_finrank_centeredSubspace_eq_sub_one`.
* `Papers.arxiv_2508_07709.smallestCenteredSingularVal`,
  `Papers.arxiv_2508_07709.norm_moorePenrose_centeredEmpiricalOp_eq`,
  `Papers.arxiv_2508_07709.methodIIIErrorTerm`,
  `Papers.arxiv_2508_07709.methodIIIErrorTerm_eq_zero_of_finrank_eq_zero`,
  `Papers.arxiv_2508_07709.CompactSVD.methodIII_sub_exact_eq_add_residual`,
  `Papers.arxiv_2508_07709.norm_methodIII_error_term_le`,
  `Papers.arxiv_2508_07709.CompactSVD.proposition_error_estimate`,
  `Papers.arxiv_2508_07709.CompactSVD.exists_proposition_error_estimate`,
  `Papers.arxiv_2508_07709.exists_proposition_error_estimate_witness`.

## Source correspondence

`HanSch25.tex` (`arXiv:2508.07709v1`, Section 1 eq. (2), Section 4 `HanSch25.tex:638-793`):

* Exact-data comparison of Methods I and III (eq. (2), lines 225–229):
  `CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem`,
  `CompactSVD.methodIII_eq_methodI_of_exact_of_injective_of_sampleMean_mem`,
  `CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero`,
  `exists_exact_injective_methodI_ne_methodIII`.
* Zero-mean comparison of Methods I and III and Fig. 2 (lines 641–662):
  `centeredEmpiricalOp_eq_empiricalOp_of_sampleMean_eq_zero`,
  `CompactSVD.methodIII_eq_methodI_of_sampleMean_eq_zero_of_injOn`,
  `exists_zeroMean_methodI_ne_methodIII_finTwo`.
* Lemma 4.1 and eq. (26) (lines 682–725):
  `CompactSVD.centeredEmpiricalOp_comp_moorePenroseCandidate`,
  `CompactSVD.moorePenroseCandidate_comp_centeredEmpiricalOp_comp_self`,
  `CompactSVD.centeredEmpiricalOp_comp_moorePenroseCandidate_comp_self`,
  `CompactSVD.moorePenroseCandidate_comp_centeredEmpiricalOp`,
  `CompactSVD.moorePenrose_centeredEmpiricalOp`,
  `CompactSVD.methodIII_eq_sampleMean_add_moorePenrose`.
* Sufficient injectivity conditions (lines 739–744):
  `injOn_centeredEmpiricalOp_of_exact_of_injOn`,
  `injOn_centeredEmpiricalOp_of_finrank_centeredSubspace_eq_sub_one`.
* Proposition 4.2 and eqs. (27)–(29) (lines 748–788):
  `smallestCenteredSingularVal`, `norm_moorePenrose_centeredEmpiricalOp_eq`,
  `methodIIIErrorTerm`, `methodIIIErrorTerm_eq_zero_of_finrank_eq_zero`,
  `CompactSVD.methodIII_sub_exact_eq_add_residual`,
  `norm_methodIII_error_term_le`, `CompactSVD.proposition_error_estimate`,
  `CompactSVD.exists_proposition_error_estimate`, `exists_proposition_error_estimate_witness`.

## Formalization notes

In `HanSch25.tex:225-229` (eq. (2), `arXiv:2508.07709v1`), Section 1 states that if the
training data are exact (`K x_k = y_k`) and `K` is injective, then Method III reduces to Method I.
When `x°_n ∉ E_n` (i.e., `p' = p - 1`), Method I minimizes over the linear subspace `X_n` whereas
Method III minimizes over the proper affine hyperplane `x°_n + E_n ⊂neq X_n`, so the two
estimators can differ even when `K` is injective with exact data
(`exists_exact_injective_methodI_ne_methodIII`). Adding the hypothesis `x°_n ∈ E_n` (satisfied in
particular when `x°_n = 0`, as assumed in Section 4) restores exact coincidence under injectivity
of `K|_{X_n}` (`CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem`,
`CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero`).
-/

public section

open HilbertQuasimatrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Moore–Penrose Generalized Inverse of `K_n` (Lemma 4.1) -/

section MoorePenroseLemma

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Candidate Moore–Penrose inverse `A = U_n Λ L_n^\dagger : Y →L[ℝ] X` for
`K_n = centeredEmpiricalOp x yData`. -/
@[nolint defsWithUnderscore]
noncomputable def CompactSVD.moorePenroseCandidate {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) : Y →L[ℝ] X :=
  S.leftCLM ∘L S.diagCLM ∘L
    (S.centeredAvoidInversionOp yData).moorePenrose
      (S.isClosed_range_centeredAvoidInversionOp yData)

theorem CompactSVD.moorePenroseCandidate_def {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    S.moorePenroseCandidate yData =
      S.leftCLM ∘L S.diagCLM ∘L
        (S.centeredAvoidInversionOp yData).moorePenrose
          (S.isClosed_range_centeredAvoidInversionOp yData) := by rfl

private lemma isSymmetric_submoduleStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    (U.starProjection : H →ₗ[ℝ] H).IsSymmetric := by
  intro u v
  have hu : u - U.starProjection u ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hv : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h1 : ⟪U.starProjection u, v - U.starProjection v⟫_ℝ = 0 :=
    (U.mem_orthogonal (v - U.starProjection v)).mp hv _ (U.starProjection_apply_mem u)
  have h2 : ⟪u - U.starProjection u, U.starProjection v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (U.mem_orthogonal (u - U.starProjection u)).mp hu _ (U.starProjection_apply_mem v)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

/-- First Penrose identity (unconditional): `K_n A = L_n L_n^\dagger = P_{R(K_n)}`. -/
theorem CompactSVD.centeredEmpiricalOp_comp_moorePenroseCandidate {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    centeredEmpiricalOp x yData ∘L S.moorePenroseCandidate yData =
      (centeredEmpiricalOp x yData).range.starProjection := by
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  have : CompleteSpace L.range := hL.completeSpace_coe
  have hKnL : centeredEmpiricalOp x yData ∘L (S.leftCLM ∘L S.diagCLM) = L := by
    dsimp only [L]
    rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp]
  have hrange : (centeredEmpiricalOp x yData).range = L.range :=
    (S.range_centeredAvoidInversionOp yData).symm
  calc
    centeredEmpiricalOp x yData ∘L S.moorePenroseCandidate yData
      = (centeredEmpiricalOp x yData ∘L (S.leftCLM ∘L S.diagCLM)) ∘L L.moorePenrose hL := by
          simp [moorePenroseCandidate_def, ContinuousLinearMap.comp_assoc, L]
    _ = L ∘L L.moorePenrose hL := by rw [hKnL]
    _ = L.range.starProjection := L.comp_moorePenrose_eq_starProjection_range hL
    _ = (centeredEmpiricalOp x yData).range.starProjection := by
          ext u
          refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun w hw ↦ ?_
          · rw [← hrange]
            exact Submodule.starProjection_apply_mem _ u
          · rw [← hrange] at hw
            rw [real_inner_comm]
            exact Submodule.starProjection_inner_eq_zero u w hw

/-- Second Penrose identity (unconditional): `A K_n A = A`. -/
theorem CompactSVD.moorePenroseCandidate_comp_centeredEmpiricalOp_comp_self {n : ℕ}
    {x : Fin n → X} (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    S.moorePenroseCandidate yData ∘L centeredEmpiricalOp x yData ∘L
        S.moorePenroseCandidate yData =
      S.moorePenroseCandidate yData := by
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  have hKnL : centeredEmpiricalOp x yData ∘L (S.leftCLM ∘L S.diagCLM) = L := by
    dsimp only [L]
    rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp]
  have hLMP :
      L.moorePenrose hL ∘L L ∘L L.moorePenrose hL = L.moorePenrose hL := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    exact DFunLike.congr_fun (L.isMoorePenroseInverse_moorePenrose hL).comp_comp_self' y
  calc
    S.moorePenroseCandidate yData ∘L centeredEmpiricalOp x yData ∘L
        S.moorePenroseCandidate yData
      = (S.leftCLM ∘L S.diagCLM) ∘L
          (L.moorePenrose hL ∘L (centeredEmpiricalOp x yData ∘L (S.leftCLM ∘L S.diagCLM)) ∘L
            L.moorePenrose hL) := by
          simp [moorePenroseCandidate_def, ContinuousLinearMap.comp_assoc, L]
    _ = (S.leftCLM ∘L S.diagCLM) ∘L (L.moorePenrose hL ∘L L ∘L L.moorePenrose hL) := by
          rw [hKnL]
    _ = (S.leftCLM ∘L S.diagCLM) ∘L L.moorePenrose hL := by rw [hLMP]
    _ = S.moorePenroseCandidate yData := rfl

/-- Third Penrose identity (unconditional): `K_n A K_n = K_n`. -/
theorem CompactSVD.centeredEmpiricalOp_comp_moorePenroseCandidate_comp_self {n : ℕ}
    {x : Fin n → X} (S : CompactSVD (centeredSample x)) (yData : Fin n → Y) :
    centeredEmpiricalOp x yData ∘L S.moorePenroseCandidate yData ∘L
        centeredEmpiricalOp x yData =
      centeredEmpiricalOp x yData := by
  have h1 :
      (centeredEmpiricalOp x yData ∘L S.moorePenroseCandidate yData) ∘L
        centeredEmpiricalOp x yData =
      (centeredEmpiricalOp x yData).range.starProjection ∘L centeredEmpiricalOp x yData := by
    rw [S.centeredEmpiricalOp_comp_moorePenroseCandidate]
  rw [← ContinuousLinearMap.comp_assoc, h1]
  ext u
  exact Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩

omit [CompleteSpace Y] in
/-- If `K_n` is injective on `E_n = centeredSubspace x`, then `L_n = K_n U_n Λ` is injective. -/
theorem CompactSVD.injective_centeredAvoidInversionOp_of_injOn {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    Function.Injective (S.centeredAvoidInversionOp yData) := by
  intro ξ₁ ξ₂ hEq
  rw [S.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply] at hEq
  have hmem (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) :
      S.leftCLM (S.diagCLM ξ) ∈ centeredSubspace x := by
    have hmem0 : S.leftCLM (S.diagCLM ξ) ∈ colSpan S.leftVec := by
      rw [← range_synthesisCLM]
      exact ⟨S.diagCLM ξ, by rw [← S.leftCLM_def]; rfl⟩
    rw [centeredSubspace_def]
    exact (SetLike.ext_iff.mp S.colSpan_leftVec _).mp hmem0
  have h1 : S.leftCLM (S.diagCLM ξ₁) = S.leftCLM (S.diagCLM ξ₂) :=
    hinj (hmem ξ₁) (hmem ξ₂) hEq
  have h2 : S.diagCLM ξ₁ = S.diagCLM ξ₂ := S.isometry_leftCLM.injective h1
  simpa [← ContinuousLinearMap.comp_apply] using congrArg S.invDiagCLM h2

/-- When `K_n|_{E_n}` is injective, `L_n^\dagger L_n = id` on `ℝ^{p'}`. -/
theorem CompactSVD.moorePenrose_centeredAvoidInversionOp_comp_self {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    (S.centeredAvoidInversionOp yData).moorePenrose
        (S.isClosed_range_centeredAvoidInversionOp yData) ∘L
      S.centeredAvoidInversionOp yData =
        ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x))))) := by
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  have hker :
      LinearMap.ker
          (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x)))) →ₗ[ℝ] Y) =
        ⊥ :=
    LinearMap.ker_eq_bot.mpr (S.injective_centeredAvoidInversionOp_of_injOn hinj)
  have hker_orth :
      (LinearMap.ker
          (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan (centeredSample x)))) →ₗ[ℝ] Y))ᗮ =
        ⊤ := by
    rw [hker, Submodule.bot_orthogonal_eq_top]
  have hcomp := L.moorePenrose_comp_eq_starProjection_ker_orthogonal hL
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  dsimp only [L] at hcomp
  rw [DFunLike.congr_fun hcomp ξ, ContinuousLinearMap.id_apply]
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  rw [hker_orth]
  trivial

/-- Fourth Penrose identity (under injectivity of `K_n|_{E_n}`): `A K_n = P_{E_n}`. -/
theorem CompactSVD.moorePenroseCandidate_comp_centeredEmpiricalOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    S.moorePenroseCandidate yData ∘L centeredEmpiricalOp x yData =
      (centeredSubspace x).starProjection := by
  let L := S.centeredAvoidInversionOp yData
  have hL : IsClosed (L.range : Set Y) := S.isClosed_range_centeredAvoidInversionOp yData
  have hKn : centeredEmpiricalOp x yData = L ∘L S.invDiagCLM ∘L S.leftCLM.adjoint := by
    dsimp only [L]
    rw [S.centeredEmpiricalOp_eq_svd, S.centeredAvoidInversionOp_eq_minimizerZ_comp_diagCLM,
      ContinuousLinearMap.comp_assoc, S.diagCLM_comp_invDiagCLM_comp]
  calc
    S.moorePenroseCandidate yData ∘L centeredEmpiricalOp x yData
      = (S.leftCLM ∘L S.diagCLM) ∘L (L.moorePenrose hL ∘L L) ∘L
          (S.invDiagCLM ∘L S.leftCLM.adjoint) := by
          rw [moorePenroseCandidate_def, hKn]
          rfl
    _ = (S.leftCLM ∘L S.diagCLM) ∘L (S.invDiagCLM ∘L S.leftCLM.adjoint) := by
          rw [S.moorePenrose_centeredAvoidInversionOp_comp_self hinj, ContinuousLinearMap.id_comp]
    _ = S.leftCLM ∘L S.leftCLM.adjoint := by
          simp [ContinuousLinearMap.comp_assoc]
    _ = (centeredSubspace x).starProjection := by
          ext u
          have hproj : (S.leftCLM ∘L S.leftCLM.adjoint) u = rangeProj (centeredSample x) u := by
            rw [S.leftCLM_comp_adjoint_leftCLM]
          rw [hproj, rangeProj_def]
          refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun w hw ↦ ?_
          · rw [← centeredSubspace_def]
            exact Submodule.starProjection_apply_mem _ u
          · rw [← centeredSubspace_def] at hw
            rw [real_inner_comm]
            exact Submodule.starProjection_inner_eq_zero u w hw

/-- **Lemma 4.1 (`HanSch25.tex:682-687`)**: if `K_n|_{E_n}` is injective, then the
Moore–Penrose generalized inverse of `K_n = centeredEmpiricalOp x yData` is
`K_n^\dagger = U_n Λ L_n^\dagger`. -/
theorem CompactSVD.moorePenrose_centeredEmpiricalOp {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData) =
      S.leftCLM ∘L S.diagCLM ∘L
        (S.centeredAvoidInversionOp yData).moorePenrose
          (S.isClosed_range_centeredAvoidInversionOp yData) := by
  let Kₙ := centeredEmpiricalOp x yData
  let A := S.moorePenroseCandidate yData
  have h1 : Kₙ ∘L A ∘L Kₙ = Kₙ := S.centeredEmpiricalOp_comp_moorePenroseCandidate_comp_self yData
  have h2 : A ∘L Kₙ ∘L A = A := S.moorePenroseCandidate_comp_centeredEmpiricalOp_comp_self yData
  have h3 : Kₙ ∘L A = Kₙ.range.starProjection :=
    S.centeredEmpiricalOp_comp_moorePenroseCandidate yData
  have h4 : A ∘L Kₙ = (centeredSubspace x).starProjection :=
    S.moorePenroseCandidate_comp_centeredEmpiricalOp hinj
  have hMP : LinearMap.IsMoorePenroseInverse (Kₙ : X →ₗ[ℝ] Y) (A : Y →ₗ[ℝ] X) :=
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h1
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h2
      isSymmetric_comp := by
        change ((Kₙ ∘L A : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y).IsSymmetric
        rw [h3]
        exact isSymmetric_submoduleStarProjection Kₙ.range
      isSymmetric_comp' := by
        change ((A ∘L Kₙ : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [h4]
        exact isSymmetric_submoduleStarProjection (centeredSubspace x) }
  exact ((Kₙ.eq_moorePenrose_iff_isMoorePenroseInverse
    (isClosed_range_centeredEmpiricalOp x yData) A).mp hMP).symm

/-- When `K_n|_{E_n}` is injective, `x_n^{III} = x°_n + K_n^\dagger (y - y°_n)`. -/
theorem CompactSVD.methodIII_eq_sampleMean_add_moorePenrose {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) (y : Y) :
    S.methodIII yData y =
      sampleMean x +
        (centeredEmpiricalOp x yData).moorePenrose
          (isClosed_range_centeredEmpiricalOp x yData) (y - sampleMean yData) := by
  rw [methodIII_def, S.moorePenrose_centeredEmpiricalOp hinj]
  rfl

end MoorePenroseLemma

/-! ### 2. Zero-Mean Comparison of Method I and Method III (Fig. 2) -/

section ZeroMeanComparison

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- When `sampleMean x = 0` and `sampleMean yData = 0`, `centeredEmpiricalOp x yData` coincides
with `empiricalOp x yData`. -/
theorem centeredEmpiricalOp_eq_empiricalOp_of_sampleMean_eq_zero {n : ℕ} {x : Fin n → X}
    {yData : Fin n → Y} (hx0 : sampleMean x = 0) (hy0 : sampleMean yData = 0) :
    centeredEmpiricalOp x yData = empiricalOp x yData := by
  rw [centeredEmpiricalOp_def, centeredSample_eq_self_of_sampleMean_eq_zero hx0,
    centeredSample_eq_self_of_sampleMean_eq_zero hy0]

/-- When `sampleMean x = 0`, `sampleMean yData = 0`, and `K_n|_{X_n}` is injective, Method III
coincides with Method I (`x_n^{III} = x_n^I`). -/
theorem CompactSVD.methodIII_eq_methodI_of_sampleMean_eq_zero_of_injOn {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hx0 : sampleMean x = 0) (hy0 : sampleMean yData = 0)
    (hinj : Set.InjOn (empiricalOp x yData) (colSpan x)) (y : Y) :
    S.methodIII yData y = methodI x yData y := by
  have hE : centeredSubspace x = colSpan x := centeredSubspace_eq_colSpan_of_sampleMean_eq_zero hx0
  have hK : centeredEmpiricalOp x yData = empiricalOp x yData :=
    centeredEmpiricalOp_eq_empiricalOp_of_sampleMean_eq_zero hx0 hy0
  have hinj' : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x) := by
    rwa [hE, hK]
  rw [S.methodIII_eq_sampleMean_add_moorePenrose hinj' y, hx0, hy0, zero_add, sub_zero,
    methodI_def]
  have hMP :
      (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData) =
        (empiricalOp x yData).moorePenrose (isClosed_range_empiricalOp x yData) :=
    ((empiricalOp x yData).eq_moorePenrose_iff_isMoorePenroseInverse
      (isClosed_range_empiricalOp x yData)
      ((centeredEmpiricalOp x yData).moorePenrose
        (isClosed_range_centeredEmpiricalOp x yData))).mp
      (hK ▸ (centeredEmpiricalOp x yData).isMoorePenroseInverse_moorePenrose
        (isClosed_range_centeredEmpiricalOp x yData))
  rw [hMP]

/-- Concrete two-dimensional witness (Fig. 2, `HanSch25.tex:641-662`) showing that when `x°_n = 0`,
`y°_n = 0`, and `K_n|_{X_n}` fails to be injective, Method I (minimum `X`-norm) and Method III
(minimum Cameron–Martin norm) produce distinct reconstructions. -/
theorem exists_zeroMean_methodI_ne_methodIII_finTwo :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (yData : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (S : CompactSVD (centeredSample x)) (y : EuclideanSpace ℝ (Fin 2)),
      sampleMean x = 0 ∧
      sampleMean yData = 0 ∧
      centeredSubspace x = ⊤ ∧
      methodI x yData y ≠ S.methodIII yData y := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    match k with
    | 0 => (2 : ℝ) • e0
    | 1 => -((2 : ℝ) • e0)
    | 2 => e1
    | 3 => -e1
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (u 0 + u 1) • e0
        map_add' := fun u v ↦ by simp [add_add_add_comm, add_smul]
        map_smul' := fun c u ↦ by simp [mul_add, smul_smul] }
  let yData : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun k ↦ K (x k)
  let S : CompactSVD (centeredSample x) := canonicalCompactSVD (centeredSample x)
  have hx0 : sampleMean x = 0 := by
    ext i
    fin_cases i <;>
      simp [sampleMean_def, Fin.sum_univ_four, x, e0, e1]
  have hy0 : sampleMean yData = 0 := by
    have hyfun : yData = K ∘ x := rfl
    rw [hyfun, ← map_sampleMean K x, hx0, map_zero]
  have hcolX : colSpan x = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u = u 0 • e0 + u 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1]
    have he0 : e0 ∈ colSpan x := by
      have hx0_mem : x 0 ∈ colSpan x := mem_colSpan_self x 0
      simpa [x, smul_smul] using Submodule.smul_mem (colSpan x) ((2 : ℝ)⁻¹) hx0_mem
    have he1 : e1 ∈ colSpan x := mem_colSpan_self x 2
    rw [hu]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  have hE : centeredSubspace x = ⊤ := by
    rw [centeredSubspace_eq_colSpan_of_sampleMean_eq_zero hx0, hcolX]
  have hprojTop : (centeredSubspace x).starProjection =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    exact Submodule.starProjection_eq_self_iff.mpr (hE ▸ Submodule.mem_top)
  have hKn : centeredEmpiricalOp x yData = K := by
    rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact (K := K) (fun _ ↦ rfl), hprojTop,
      ContinuousLinearMap.comp_id]
  have hKn1 : empiricalOp x yData = K := by
    rw [← centeredEmpiricalOp_eq_empiricalOp_of_sampleMean_eq_zero hx0 hy0, hKn]
  have hGam : sampleCovariance x =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ (2 : ℝ) • (u 0 • e0) + ((2 : ℝ)⁻¹) • (u 1 • e1)
          map_add' := fun u v ↦ by
            ext i
            fin_cases i <;> simp [e0, e1] <;> ring
          map_smul' := fun c u ↦ by
            ext i
            fin_cases i <;> simp [e0, e1] <;> ring } := by
    ext u i
    rw [sampleCovariance_apply, centeredSample_eq_self_of_sampleMean_eq_zero hx0]
    fin_cases i <;>
      simp [Fin.sum_univ_four, x, e0, e1, PiLp.inner_apply] <;>
      norm_num <;>
      ring
  have hcm (u : EuclideanSpace ℝ (Fin 2)) :
      cameronMartinNormSq x u = (2 : ℝ)⁻¹ * (u 0) ^ 2 + 2 * (u 1) ^ 2 := by
    have hGam_inj : Function.Injective (sampleCovariance x) := by
      intro u v hEq
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hEq
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hEq
      simp [hGam, e0, e1] at h0 h1
      ext i
      fin_cases i <;> simp [h0, h1]
    let v : EuclideanSpace ℝ (Fin 2) := ((2 : ℝ)⁻¹ * u 0) • e0 + ((2 : ℝ) * u 1) • e1
    have hv : sampleCovariance x v = u := by
      ext i
      fin_cases i <;> simp [hGam, v, e0, e1]
    have hmp : (sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x) u = v := by
      rw [← hv]
      have h1 : sampleCovariance x
          ((sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x)
            (sampleCovariance x v)) = sampleCovariance x v :=
        DFunLike.congr_fun
          ((sampleCovariance x).isMoorePenroseInverse_moorePenrose
            (isClosed_range_sampleCovariance x)).comp_comp_self v
      exact hGam_inj h1
    rw [cameronMartinNormSq_def, cameronMartinInner_def, hmp]
    simp [v, e0, e1, PiLp.inner_apply]
    ring
  refine ⟨x, yData, S, e0, hx0, hy0, hE, fun hEq ↦ ?_⟩
  have hn : 1 ≤ 4 := by decide
  let uI := methodI x yData e0
  let uIII := S.methodIII yData e0
  let uIII_sub : centeredSubspace x := ⟨uIII, hE ▸ Submodule.mem_top⟩
  have huIII_sub : (uIII_sub : EuclideanSpace ℝ (Fin 2)) = uIII - sampleMean x := by
    dsimp [uIII_sub]
    rw [hx0, sub_zero]
  have hvar := (S.eq_methodIII_sub_sampleMean_iff_minNorm_leastSquares hn yData e0 uIII_sub).mp
    huIII_sub
  let cand : centeredSubspace x :=
    ⟨((4 / 5 : ℝ) • e0 + (1 / 5 : ℝ) • e1), hE ▸ Submodule.mem_top⟩
  have hcand_ls :
      ∀ z : centeredSubspace x,
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData cand.1) -
          (centeredSubspace yData).starProjection (e0 - sampleMean yData)‖ ≤
        ‖(centeredSubspace yData).starProjection (centeredEmpiricalOp x yData z.1) -
          (centeredSubspace yData).starProjection (e0 - sampleMean yData)‖ := by
    intro z
    have hKcand : centeredEmpiricalOp x yData cand.1 = e0 := by
      rw [hKn]
      ext i
      change (cand.1 0 + cand.1 1) * e0 i = e0 i
      fin_cases i <;> simp [cand, e0, e1]; norm_num
    rw [hKcand, hy0, sub_zero, sub_self, norm_zero]
    exact norm_nonneg _
  have hcm_le : cameronMartinNormSq x uIII ≤ cameronMartinNormSq x cand.1 :=
    hvar.2 cand hcand_ls
  have huI_ls :
      ∀ z : EuclideanSpace ℝ (Fin 2),
        ‖empiricalOp x yData uI - e0‖ ≤ ‖empiricalOp x yData z - e0‖ :=
    methodI_isLeastSquares x yData e0
  have hKuI : K uI = e0 := by
    have h1 := huI_ls cand.1
    have hKcand1 : K cand.1 = e0 := by
      ext i
      change (cand.1 0 + cand.1 1) * e0 i = e0 i
      fin_cases i <;> simp [cand, e0, e1]; norm_num
    rw [hKn1, hKcand1, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  have hsum_uI : uI 0 + uI 1 = 1 := by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hKuI
    change (uI 0 + uI 1) * e0 0 = e0 0 at h0
    simpa [e0] using h0
  have huI0 : uI 0 = 1 - uI 1 := by linarith
  have huIII_eq_uI : uIII = uI := hEq.symm
  rw [huIII_eq_uI] at hcm_le
  rw [hcm uI, hcm cand.1] at hcm_le
  have hcand0 : cand.1 0 = 4 / 5 := by simp [cand, e0, e1]
  have hcand1 : cand.1 1 = 1 / 5 := by simp [cand, e0, e1]
  rw [hcand0, hcand1, huI0] at hcm_le
  have hid :
      (2 : ℝ)⁻¹ * (1 - uI.ofLp 1) ^ 2 + 2 * (uI.ofLp 1) ^ 2 =
        (2 : ℝ)⁻¹ * (4 / 5) ^ 2 + 2 * (1 / 5) ^ 2 + (5 / 2) * (uI.ofLp 1 - 1 / 5) ^ 2 := by
    ring
  have hsq5 : 0 ≤ (5 / 2 : ℝ) * (uI.ofLp 1 - 1 / 5) ^ 2 := by positivity
  have huI_one_fifth : uI.ofLp 1 = 1 / 5 := by
    have hle0 : (5 / 2 : ℝ) * (uI.ofLp 1 - 1 / 5) ^ 2 ≤ 0 := by linarith
    have heq0 : (uI.ofLp 1 - 1 / 5) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp heq0]
  let zHalf : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have hKzHalf : empiricalOp x yData zHalf = e0 := by
    rw [hKn1]
    ext i
    change (zHalf 0 + zHalf 1) * e0 i = e0 i
    fin_cases i <;> simp [zHalf, e0, e1]; norm_num
  have huI_norm_le : ‖uI‖ ≤ ‖zHalf‖ := by
    dsimp only [uI]
    rw [methodI_def]
    refine (empiricalOp x yData).norm_moorePenrose_le_of_isLeastSquares
      (isClosed_range_empiricalOp x yData) (y := e0) (x := zHalf) fun z ↦ ?_
    rw [hKzHalf, sub_self, norm_zero]
    exact norm_nonneg _
  have huI_sq_le : ‖uI‖ ^ 2 ≤ ‖zHalf‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) huI_norm_le 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    at huI_sq_le
  simp only [Real.norm_eq_abs, sq_abs, huI0, huI_one_fifth] at huI_sq_le
  have hz0 : zHalf.ofLp 0 = 1 / 2 := by simp [zHalf, e0, e1]
  have hz1 : zHalf.ofLp 1 = 1 / 2 := by simp [zHalf, e0, e1]
  rw [hz0, hz1] at huI_sq_le
  norm_num at huI_sq_le

/-- Section 1 exact-data comparison (eq. (2), `HanSch25.tex:225-229`): when training
pairs are exact (`y_k = K x_k`), `K|_{X_n}` is injective, and `x°_n ∈ E_n = centeredSubspace x`,
Method III coincides with Method I (`S.methodIII yData y = methodI x yData y`). -/
theorem CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem
    {n : ℕ} {x : Fin n → X} (S : CompactSVD (centeredSample x))
    {yData : Fin n → Y} {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k))
    (hinj : Set.InjOn K (colSpan x)) (hmean : sampleMean x ∈ centeredSubspace x) (y : Y) :
    S.methodIII yData y = methodI x yData y := by
  have hE : centeredSubspace x = colSpan x := (centeredSubspace_eq_colSpan_iff x).mpr hmean
  have hproj : (centeredSubspace x).starProjection = rangeProj x := by
    rw [rangeProj_def]
    ext u
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun w hw ↦ ?_
    · exact (SetLike.ext_iff.mp hE _).mpr (Submodule.starProjection_apply_mem _ u)
    · rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero u w ((SetLike.ext_iff.mp hE w).mp hw)
  have hK : centeredEmpiricalOp x yData = empiricalOp x yData := by
    rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact hexact,
      empiricalOp_eq_comp_rangeProj_of_exact hexact, hproj]
  have hinj' : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x) := by
    rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact hexact]
    intro u hu v hv hEq
    have hu' : (centeredSubspace x).starProjection u = u :=
      Submodule.starProjection_eq_self_iff.mpr hu
    have hv' : (centeredSubspace x).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    simp only [ContinuousLinearMap.comp_apply, hu', hv'] at hEq
    exact hinj (hE ▸ hu) (hE ▸ hv) hEq
  have hyMean : sampleMean yData = K (sampleMean x) := by
    have hyfun : yData = K ∘ x := funext hexact
    rw [hyfun, ← map_sampleMean K x]
  have hMP :
      (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData) =
        (empiricalOp x yData).moorePenrose (isClosed_range_empiricalOp x yData) :=
    ((empiricalOp x yData).eq_moorePenrose_iff_isMoorePenroseInverse
      (isClosed_range_empiricalOp x yData)
      ((centeredEmpiricalOp x yData).moorePenrose
        (isClosed_range_centeredEmpiricalOp x yData))).mp
      (hK ▸ (centeredEmpiricalOp x yData).isMoorePenroseInverse_moorePenrose
        (isClosed_range_centeredEmpiricalOp x yData))
  have hmean_rec : methodI x yData (K (sampleMean x)) = sampleMean x :=
    methodI_eq_of_exact hexact rfl (sampleMean_mem_colSpan x) hinj
  rw [S.methodIII_eq_sampleMean_add_moorePenrose hinj' y, hMP, hyMean, map_sub,
    ← methodI_def, ← methodI_def, hmean_rec]
  abel

/-- Section 1 exact-data comparison (eq. (2), `HanSch25.tex:225-229`) for globally injective `K`:
when `y_k = K x_k`, `K` is injective, and `x°_n ∈ E_n = centeredSubspace x`, Method III coincides
with Method I. -/
theorem CompactSVD.methodIII_eq_methodI_of_exact_of_injective_of_sampleMean_mem
    {n : ℕ} {x : Fin n → X} (S : CompactSVD (centeredSample x))
    {yData : Fin n → Y} {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k))
    (hinj : Function.Injective K) (hmean : sampleMean x ∈ centeredSubspace x) (y : Y) :
    S.methodIII yData y = methodI x yData y :=
  S.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem hexact hinj.injOn hmean y

/-- Section 1 exact-data comparison specialized to zero sample mean (`x°_n = 0`): when training
pairs are exact (`y_k = K x_k`), `K|_{X_n}` is injective, and `x°_n = 0`, Method III coincides
with Method I. -/
theorem CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero
    {n : ℕ} {x : Fin n → X} (S : CompactSVD (centeredSample x))
    {yData : Fin n → Y} {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k))
    (hinj : Set.InjOn K (colSpan x)) (h0 : sampleMean x = 0) (y : Y) :
    S.methodIII yData y = methodI x yData y :=
  S.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem hexact hinj
    (h0 ▸ Submodule.zero_mem _) y

end ZeroMeanComparison

section L2WitnessHelpers

private noncomputable def l2BasisVec (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 m (1 : ℝ)

private lemma invAddOneL2CLM_l2BasisVec_zero :
    invAddOneL2CLM (l2BasisVec 0) = l2BasisVec 0 := by
  ext m
  rw [invAddOneL2CLM_apply]
  rcases m with _ | m <;> simp [l2BasisVec]

private lemma invAddOneL2CLM_l2BasisVec_one :
    invAddOneL2CLM (l2BasisVec 1) = (1 / 2 : ℝ) • l2BasisVec 1 := by
  ext m
  rw [invAddOneL2CLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m = 1
  · subst hm; simp [l2BasisVec]; norm_num
  · simp [l2BasisVec, hm]

private noncomputable def xPair : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
  ![l2BasisVec 0, l2BasisVec 1]

private lemma sampleMean_xPair :
    sampleMean xPair = (1 / 2 : ℝ) • (l2BasisVec 0 + l2BasisVec 1) := by
  rw [sampleMean_def, Fin.sum_univ_two]
  ext m
  simp [xPair, lp.coeFn_smul, one_div]

private lemma centeredSample_xPair_zero :
    centeredSample xPair 0 = (1 / 2 : ℝ) • (l2BasisVec 0 - l2BasisVec 1) := by
  rw [centeredSample_apply, sampleMean_xPair]
  ext m
  simp only [xPair, Matrix.cons_val_zero, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma centeredSample_xPair_one :
    centeredSample xPair 1 = -(1 / 2 : ℝ) • (l2BasisVec 0 - l2BasisVec 1) := by
  rw [centeredSample_apply, sampleMean_xPair]
  ext m
  simp only [xPair, Matrix.cons_val_one, Matrix.cons_val_zero, lp.coeFn_sub, lp.coeFn_smul,
    lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma centeredSubspace_xPair_eq_span :
    centeredSubspace xPair = Submodule.span ℝ {l2BasisVec 0 - l2BasisVec 1} := by
  refine le_antisymm ?_ ?_
  · rw [centeredSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · rw [Fin.zero_eta, centeredSample_xPair_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Fin.mk_one, centeredSample_xPair_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    have h0 : l2BasisVec 0 - l2BasisVec 1 = (2 : ℝ) • centeredSample xPair 0 := by
      rw [centeredSample_xPair_zero, smul_smul]
      norm_num
    rw [h0]
    exact Submodule.smul_mem _ _ (mem_centeredSubspace_centeredSample xPair 0)

private lemma add_coords_eq_zero_of_mem_centeredSubspace_xPair
    {u : lp (fun _ : ℕ ↦ ℝ) 2} (hu : u ∈ centeredSubspace xPair) :
    u 0 + u 1 = 0 := by
  rw [centeredSubspace_xPair_eq_span, Submodule.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, l2BasisVec,
    lp.coeFn_single]
  norm_num

private lemma add_mem_orthogonal_centeredSubspace_xPair :
    l2BasisVec 0 + l2BasisVec 1 ∈ (centeredSubspace xPair)ᗮ := by
  rw [centeredSubspace_xPair_eq_span, Submodule.mem_orthogonal]
  intro w hw
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [inner_smul_left, inner_sub_left, inner_add_right, inner_add_right]
  simp only [l2BasisVec, lp.inner_single_left]
  simp

/-- Infinite-dimensional separation witness for Section 1 (eq. (2),
`HanSch25.tex:225-229`): even when `K` is globally injective with non-closed range and the
training pairs are exact (`y_k = K x_k`), Method I and Method III can differ when `x°_n ∉ E_n`
(here `0 ∈ X_n \ (x°_n + E_n)` gives `x_n^I(0) = 0 ≠ x_n^{III}(0)`). -/
theorem exists_exact_injective_methodI_ne_methodIII :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (K : X →L[ℝ] Y) (n : ℕ) (_ : 1 ≤ n) (x : Fin n → X) (yData : Fin n → Y)
      (S : CompactSVD (centeredSample x)) (y : Y),
      Function.Injective K ∧
      ¬ IsClosed (K.range : Set Y) ∧
      (∀ k, yData k = K (x k)) ∧
      methodI x yData y ≠ S.methodIII yData y := by
  let yData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    ![invAddOneL2CLM (l2BasisVec 0), invAddOneL2CLM (l2BasisVec 1)]
  let S : CompactSVD (centeredSample xPair) := canonicalCompactSVD (centeredSample xPair)
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    invAddOneL2CLM, 2, (by decide : 1 ≤ 2), xPair, yData, S, 0,
    injective_invAddOneL2CLM, not_isClosed_range_invAddOneL2CLM, ?_, ?_⟩
  · intro k
    fin_cases k <;> rfl
  · intro hEq
    have hI0 : methodI xPair yData 0 = 0 := by
      rw [methodI_def, map_zero]
    have hmem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ empiricalAffineSubspace xPair := by
      rw [← hI0, hEq]
      exact S.methodIII_mem_empiricalAffineSubspace yData 0
    rw [mem_empiricalAffineSubspace_iff, zero_sub, Submodule.neg_mem_iff] at hmem
    have hsum0 := add_coords_eq_zero_of_mem_centeredSubspace_xPair hmem
    rw [sampleMean_xPair] at hsum0
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      l2BasisVec, lp.coeFn_single] at hsum0
    norm_num at hsum0

end L2WitnessHelpers

/-! ### 3. Sufficient Conditions for Injectivity of `K_n|_{E_n}` -/

section SufficientInjectivity

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- Sufficient condition (a): if training pairs are exact (`y_k = K x_k`) and `K` is injective on
`E_n = centeredSubspace x`, then `K_n = centeredEmpiricalOp x yData` is injective on `E_n`. -/
theorem injOn_centeredEmpiricalOp_of_exact_of_injOn {n : ℕ} {x : Fin n → X}
    {yData : Fin n → Y} {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k))
    (hinj : Set.InjOn K (centeredSubspace x)) :
    Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x) := by
  rw [centeredEmpiricalOp_eq_comp_starProjection_of_exact hexact]
  intro u hu v hv hEq
  have hu' : (centeredSubspace x).starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr hu
  have hv' : (centeredSubspace x).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr hv
  simp only [ContinuousLinearMap.comp_apply, hu', hv'] at hEq
  exact hinj hu hv hEq

omit [CompleteSpace Y] in
/-- Sufficient condition (b): if `1 ≤ n` and `dim(span{y_1 - y°_n, ..., y_n - y°_n}) = n - 1`,
then `K_n = centeredEmpiricalOp x yData` is injective on `E_n = centeredSubspace x`. -/
theorem injOn_centeredEmpiricalOp_of_finrank_centeredSubspace_eq_sub_one {n : ℕ}
    {x : Fin n → X} {yData : Fin n → Y} (hn : 1 ≤ n)
    (hrank : Module.finrank ℝ (centeredSubspace yData) = n - 1) :
    Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x) := by
  let S := canonicalCompactSVD (centeredSample x)
  let Ysyn := synthesisCLM (centeredSample yData)
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y)) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y)
    have hrng : Module.finrank ℝ (LinearMap.range (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y)) =
        n - 1 := by
      rw [← colSpan_eq_range_synthesisCLM, ← centeredSubspace_def]
      exact hrank
    rw [finrank_euclideanSpace_fin, hrng] at hsum
    omega
  have hones_mem :
      allOnesEuclidean n ∈ LinearMap.ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact synthesisCLM_centeredSample_allOnes yData
  have hones_ne : allOnesEuclidean n ≠ 0 := by
    intro h0
    have hk := congrArg (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ ⟨0, hn⟩) h0
    simp at hk
  have hker_eq :
      LinearMap.ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y) =
        Submodule.span ℝ {allOnesEuclidean n} := by
    have hle :
        Submodule.span ℝ {allOnesEuclidean n} ≤
          LinearMap.ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hones_mem
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hones_ne, hker_dim])).symm
  have hL_inj :
      Function.Injective
        (Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp S yData) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hmem_ker : S.rightCLM ξ ∈ LinearMap.ker (Ysyn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      rw [Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp_def] at hξ
      exact hξ
    rw [hker_eq, Submodule.mem_span_singleton] at hmem_ker
    obtain ⟨c, hc⟩ := hmem_ker
    have horth : ⟪S.rightCLM ξ, allOnesEuclidean n⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, S.adjoint_rightCLM]
      have h0 : analysisCLM S.rightVec (allOnesEuclidean n) = 0 := by
        ext k
        rw [analysisCLM_apply, PiLp.zero_apply]
        exact Papers.arxiv_2508_07709.CompactSVD.inner_rightVec_allOnes_eq_zero S k
      rw [h0, inner_zero_right]
    rw [← hc, real_inner_smul_left, mul_eq_zero] at horth
    rcases horth with rfl | h0
    · rw [zero_smul] at hc
      exact S.isometry_rightCLM.injective (hc.symm.trans (map_zero S.rightCLM).symm)
    · exact absurd h0 (inner_self_ne_zero.mpr hones_ne)
  intro u hu v hv hEq
  have hu' : S.leftCLM (S.leftCLM.adjoint u) = u := by
    refine S.leftCLM_adjoint_leftCLM_of_mem ?_
    rwa [← centeredSubspace_def]
  have hv' : S.leftCLM (S.leftCLM.adjoint v) = v := by
    refine S.leftCLM_adjoint_leftCLM_of_mem ?_
    rwa [← centeredSubspace_def]
  have hL_eq :
      Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp S yData
          (S.invDiagCLM (S.leftCLM.adjoint u)) =
        Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp S yData
          (S.invDiagCLM (S.leftCLM.adjoint v)) := by
    rw [Papers.arxiv_2508_07709.CompactSVD.centeredAvoidInversionOp_eq_centeredEmpiricalOp_comp]
    change centeredEmpiricalOp x yData
      ((S.leftCLM ∘L (S.diagCLM ∘L S.invDiagCLM)) (S.leftCLM.adjoint u)) =
      centeredEmpiricalOp x yData
        ((S.leftCLM ∘L (S.diagCLM ∘L S.invDiagCLM)) (S.leftCLM.adjoint v))
    rw [S.diagCLM_comp_invDiagCLM, ContinuousLinearMap.comp_id, hu', hv']
    exact hEq
  have hinv_eq : S.invDiagCLM (S.leftCLM.adjoint u) = S.invDiagCLM (S.leftCLM.adjoint v) :=
    hL_inj hL_eq
  have hadj_eq : S.leftCLM.adjoint u = S.leftCLM.adjoint v := by
    simpa [← ContinuousLinearMap.comp_apply] using congrArg S.diagCLM hinv_eq
  rw [← hu', ← hv', hadj_eq]

end SufficientInjectivity

/-! ### 4. Basic Error Estimate (Proposition 4.2, `HanSch25.tex:748-788`) -/

section BasicErrorEstimate

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Corestriction of `K_n = centeredEmpiricalOp x yData` from `E_n = centeredSubspace x` onto
its finite-dimensional range `(centeredEmpiricalOp x yData).range`. -/
@[nolint defsWithUnderscore]
noncomputable def centeredEmpiricalOpOnSubspace {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    centeredSubspace x →ₗ[ℝ] (centeredEmpiricalOp x yData).range :=
  ((centeredEmpiricalOp x yData).comp (centeredSubspace x).subtypeL).toLinearMap.codRestrict
    (centeredEmpiricalOp x yData).range fun u ↦ ⟨u.1, rfl⟩

omit [CompleteSpace Y] in
theorem centeredEmpiricalOpOnSubspace_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    centeredEmpiricalOpOnSubspace x yData =
      ((centeredEmpiricalOp x yData).comp (centeredSubspace x).subtypeL).toLinearMap.codRestrict
        (centeredEmpiricalOp x yData).range fun u ↦ ⟨u.1, rfl⟩ := by rfl

omit [CompleteSpace Y] in
@[simp, grind =]
theorem coe_centeredEmpiricalOpOnSubspace_apply {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    (u : centeredSubspace x) :
    (centeredEmpiricalOpOnSubspace x yData u : Y) = centeredEmpiricalOp x yData u.1 := by rfl

omit [CompleteSpace Y] in
/-- Smallest singular value `μ_n` of `K_n|_{E_n}` when `1 ≤ dim(E_n)` (and `0` when `E_n = ⊥`). -/
@[nolint defsWithUnderscore]
noncomputable def smallestCenteredSingularVal {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) : ℝ :=
  have : CompleteSpace (centeredEmpiricalOp x yData).range := FiniteDimensional.completeSpace ℝ _
  if 1 ≤ Module.finrank ℝ (centeredSubspace x) then
    (centeredEmpiricalOpOnSubspace x yData).singularValues
      (Module.finrank ℝ (centeredSubspace x) - 1)
  else 0

omit [CompleteSpace Y] in
theorem smallestCenteredSingularVal_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    smallestCenteredSingularVal x yData =
      have : CompleteSpace (centeredEmpiricalOp x yData).range :=
        FiniteDimensional.completeSpace ℝ _
      if 1 ≤ Module.finrank ℝ (centeredSubspace x) then
        (centeredEmpiricalOpOnSubspace x yData).singularValues
          (Module.finrank ℝ (centeredSubspace x) - 1)
      else 0 := by rfl

omit [CompleteSpace Y] in
/-- When `1 ≤ dim(E_n)` and `K_n|_{E_n}` is injective, `μ_n = smallestCenteredSingularVal x yData`
is strictly positive. -/
theorem smallestCenteredSingularVal_pos {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    (hp : 1 ≤ Module.finrank ℝ (centeredSubspace x))
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    0 < smallestCenteredSingularVal x yData := by
  have : CompleteSpace (centeredEmpiricalOp x yData).range := FiniteDimensional.completeSpace ℝ _
  simp only [smallestCenteredSingularVal_def, hp, ↓reduceIte]
  let A := centeredEmpiricalOpOnSubspace x yData
  have hA_inj : Function.Injective A := fun u v hEq ↦
    Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val hEq))
  have hA_rank : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ (centeredSubspace x) :=
    LinearMap.finrank_range_of_inj hA_inj
  rw [A.singularValues_pos_iff_lt_finrank_range, hA_rank]
  omega

omit [CompleteSpace Y] in
/-- Lower singular-value bound `μ_n ‖u‖ ≤ ‖K_n u‖` for every `u ∈ E_n = centeredSubspace x`. -/
theorem smallestCenteredSingularVal_mul_norm_le {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    {u : X} (hu : u ∈ centeredSubspace x) :
    smallestCenteredSingularVal x yData * ‖u‖ ≤ ‖centeredEmpiricalOp x yData u‖ := by
  have : CompleteSpace (centeredEmpiricalOp x yData).range := FiniteDimensional.completeSpace ℝ _
  by_cases hp : 1 ≤ Module.finrank ℝ (centeredSubspace x)
  · simp only [smallestCenteredSingularVal_def, hp, ↓reduceIte]
    let A := centeredEmpiricalOpOnSubspace x yData
    let uSub : centeredSubspace x := ⟨u, hu⟩
    have hA_apply : ‖centeredEmpiricalOp x yData u‖ = ‖A uSub‖ := by
      change ‖centeredEmpiricalOp x yData uSub.1‖ = ‖(A uSub : Y)‖
      rw [coe_centeredEmpiricalOpOnSubspace_apply]
    have hu_norm : ‖u‖ = ‖uSub‖ := rfl
    rw [hA_apply, hu_norm]
    have hsq : (A.singularValues (Module.finrank ℝ (centeredSubspace x) - 1) * ‖uSub‖) ^ 2 ≤
        ‖A uSub‖ ^ 2 := by
      have hparseval_u :
          ‖uSub‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ (centeredSubspace x)),
            ‖⟪A.rightSingularBasis i, uSub⟫_ℝ‖ ^ 2 := by
        rw [← A.rightSingularBasis.sum_sq_norm_inner_left uSub]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
      have hparseval_Au :
          ‖A uSub‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ (centeredSubspace x)),
            (A.singularValues i) ^ 2 * ‖⟪A.rightSingularBasis i, uSub⟫_ℝ‖ ^ 2 := by
        rw [A.apply_eq_sum_singularValues_smul uSub]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        let f : Fin (Module.finrank ℝ (centeredSubspace x)) →
            (centeredEmpiricalOp x yData).range := fun i ↦
          A.singularValues i • ⟪A.rightSingularBasis i, uSub⟫_ℝ • A.leftSingularVector i
        have horth' : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
          intro i j hij
          dsimp only [f]
          rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            A.inner_leftSingularVector]
          simp [hij]
        have hsum_sq : ‖∑ i ∈ Finset.univ, f i‖ ^ 2 = ∑ i ∈ Finset.univ, ‖f i‖ ^ 2 := by
          induction (Finset.univ : Finset (Fin (Module.finrank ℝ (centeredSubspace x)))) using
              Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
            have horth_s : ⟪f a, ∑ i ∈ s, f i⟫_ℝ = 0 := by
              rw [inner_sum]
              exact Finset.sum_eq_zero fun i hi ↦ horth' a i (ne_of_mem_of_not_mem hi ha).symm
            rw [horth_s]
            ring
        rw [hsum_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f]
        by_cases hs : A.singularValues i = 0
        · simp [hs]
        · have hlv_sq : ‖A.leftSingularVector i‖ ^ 2 = 1 := by
            have h1 := A.inner_leftSingularVector i i
            rw [real_inner_self_eq_norm_sq] at h1
            simpa [hs] using h1
          have hlv : ‖A.leftSingularVector i‖ = 1 := by
            nlinarith [norm_nonneg (A.leftSingularVector i)]
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (A.singularValues_nonneg i), hlv,
            mul_one, mul_pow]
      rw [mul_pow, hparseval_u, Finset.mul_sum, hparseval_Au]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i : (i : ℕ) ≤ Module.finrank ℝ (centeredSubspace x) - 1 := by omega
      have hsv_le : A.singularValues (Module.finrank ℝ (centeredSubspace x) - 1) ≤
          A.singularValues i := A.singularValues_antitone hle_i
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (A.singularValues_nonneg _) hsv_le 2) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · simp only [smallestCenteredSingularVal_def, hp, ↓reduceIte, zero_mul]
    exact norm_nonneg _

/-- Operator norm bound `‖K_n^\dagger‖ ≤ 1 / μ` whenever `μ ‖u‖ ≤ ‖K_n u‖` on `E_n`
(`0 < μ`). -/
theorem norm_moorePenrose_centeredEmpiricalOp_le_of_mul_norm_le {n : ℕ} {x : Fin n → X}
    {yData : Fin n → Y} {μ : ℝ} (hμ : 0 < μ)
    (hbound : ∀ u ∈ centeredSubspace x, μ * ‖u‖ ≤ ‖centeredEmpiricalOp x yData u‖) :
    ‖(centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)‖ ≤
      1 / μ := by
  let Kₙ := centeredEmpiricalOp x yData
  have hKₙ : IsClosed (Kₙ.range : Set Y) := isClosed_range_centeredEmpiricalOp x yData
  have : CompleteSpace Kₙ.range := hKₙ.completeSpace_coe
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  let u : X := Kₙ.moorePenrose hKₙ y
  have hu_mem : u ∈ centeredSubspace x := by
    have hker_orth : u ∈ Kₙ.kerᗮ := Kₙ.moorePenrose_apply_mem_ker_orthogonal hKₙ y
    have hle : (centeredSubspace x)ᗮ ≤ Kₙ.ker := by
      intro z hz
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact centeredEmpiricalOp_apply_of_mem_orthogonal x yData hz
    have hclosed : IsClosed (centeredSubspace x : Set X) :=
      Submodule.isClosed_of_finiteDimensional _
    have : CompleteSpace (centeredSubspace x) := hclosed.completeSpace_coe
    simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hle hker_orth
  have hKu : Kₙ u = Kₙ.range.starProjection y := Kₙ.apply_moorePenrose_eq_starProjection hKₙ y
  have hproj_le : ‖Kₙ.range.starProjection y‖ ≤ ‖y‖ := Kₙ.range.norm_starProjection_apply_le y
  have hmul : μ * ‖u‖ ≤ ‖y‖ := by
    calc
      μ * ‖u‖ ≤ ‖Kₙ u‖ := hbound u hu_mem
      _ = ‖Kₙ.range.starProjection y‖ := by rw [hKu]
      _ ≤ ‖y‖ := hproj_le
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' hμ).mpr hmul

/-- Exact operator norm `‖K_n^\dagger‖ = 1 / μ_n` when `1 ≤ dim(E_n)` and `K_n|_{E_n}` is
injective, where `μ_n = smallestCenteredSingularVal x yData` is the smallest singular value of
`K_n|_{E_n}`. -/
theorem norm_moorePenrose_centeredEmpiricalOp_eq {n : ℕ} {x : Fin n → X}
    {yData : Fin n → Y} (hp : 1 ≤ Module.finrank ℝ (centeredSubspace x))
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x)) :
    ‖(centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)‖ =
      1 / smallestCenteredSingularVal x yData := by
  let Kₙ := centeredEmpiricalOp x yData
  have hKₙ : IsClosed (Kₙ.range : Set Y) := isClosed_range_centeredEmpiricalOp x yData
  have hμ : 0 < smallestCenteredSingularVal x yData := smallestCenteredSingularVal_pos hp hinj
  refine le_antisymm
    (norm_moorePenrose_centeredEmpiricalOp_le_of_mul_norm_le hμ
      (fun u hu ↦ smallestCenteredSingularVal_mul_norm_le x yData hu)) ?_
  have : CompleteSpace Kₙ.range := hKₙ.completeSpace_coe
  let A := centeredEmpiricalOpOnSubspace x yData
  let idx : Fin (Module.finrank ℝ (centeredSubspace x)) :=
    ⟨Module.finrank ℝ (centeredSubspace x) - 1, by omega⟩
  let vSub : centeredSubspace x := A.rightSingularBasis idx
  let v : X := vSub.1
  have hv_norm : ‖v‖ = 1 := by
    change ‖vSub‖ = 1
    exact A.rightSingularBasis.norm_eq_one idx
  have hKv_norm : ‖Kₙ v‖ = smallestCenteredSingularVal x yData := by
    have h1 : ‖Kₙ v‖ = ‖A vSub‖ := by
      change ‖Kₙ vSub.1‖ = ‖(A vSub : Y)‖
      rw [coe_centeredEmpiricalOpOnSubspace_apply]
    rw [h1, A.norm_apply_rightSingularBasis idx]
    simp only [smallestCenteredSingularVal_def, hp, ↓reduceIte, idx, A]
  have hv_ker_orth : v ∈ Kₙ.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    have hw_orth : w - (centeredSubspace x).starProjection w ∈ (centeredSubspace x)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal w
    have hK_orth : Kₙ (w - (centeredSubspace x).starProjection w) = 0 :=
      centeredEmpiricalOp_apply_of_mem_orthogonal x yData hw_orth
    have hK_proj : Kₙ ((centeredSubspace x).starProjection w) = 0 := by
      have hsub :
          Kₙ ((centeredSubspace x).starProjection w) =
            Kₙ w - Kₙ (w - (centeredSubspace x).starProjection w) := by
        rw [map_sub, sub_sub_cancel]
      rw [hsub, hw, hK_orth, sub_zero]
    have hproj_zero : (centeredSubspace x).starProjection w = 0 :=
      hinj (Submodule.starProjection_apply_mem _ w) (Submodule.zero_mem _)
        (hK_proj.trans (map_zero Kₙ).symm)
    have hw_mem_orth : w ∈ (centeredSubspace x)ᗮ := by
      simpa [hproj_zero] using hw_orth
    rw [real_inner_comm]
    exact ((centeredSubspace x).mem_orthogonal w).mp hw_mem_orth v vSub.2
  have hmp_v : Kₙ.moorePenrose hKₙ (Kₙ v) = v := by
    calc
      Kₙ.moorePenrose hKₙ (Kₙ v) = (Kₙ.moorePenrose hKₙ ∘L Kₙ) v := rfl
      _ = Kₙ.kerᗮ.starProjection v := by
            rw [Kₙ.moorePenrose_comp_eq_starProjection_ker_orthogonal hKₙ]
      _ = v := Submodule.starProjection_eq_self_iff.mpr hv_ker_orth
  have hmul : 1 ≤ ‖Kₙ.moorePenrose hKₙ‖ * smallestCenteredSingularVal x yData := by
    calc
      1 = ‖v‖ := hv_norm.symm
      _ = ‖Kₙ.moorePenrose hKₙ (Kₙ v)‖ := by rw [hmp_v]
      _ ≤ ‖Kₙ.moorePenrose hKₙ‖ * ‖Kₙ v‖ := (Kₙ.moorePenrose hKₙ).le_opNorm (Kₙ v)
      _ = ‖Kₙ.moorePenrose hKₙ‖ * smallestCenteredSingularVal x yData := by rw [hKv_norm]
  exact (div_le_iff₀ hμ).mpr hmul

/-- Residual error term `d_n = K_n^\dagger r_n` (eq. (29), `HanSch25.tex:782-784`) with
`r_n = (K - K_n)(x^\dagger - x°_n) + (K x°_n - y°_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def methodIIIErrorTerm {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X)
    (yData : Fin n → Y) (xDagger : X) : X :=
  (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)
    ((K - centeredEmpiricalOp x yData) (xDagger - sampleMean x) +
      (K (sampleMean x) - sampleMean yData))

theorem methodIIIErrorTerm_def {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X)
    (yData : Fin n → Y) (xDagger : X) :
    methodIIIErrorTerm K x yData xDagger =
      (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)
        ((K - centeredEmpiricalOp x yData) (xDagger - sampleMean x) +
          (K (sampleMean x) - sampleMean yData)) := by rfl

/-- In the degenerate rank-zero case `dim(E_n) = 0`, `K_n = 0` and hence `d_n = 0`. -/
theorem methodIIIErrorTerm_eq_zero_of_finrank_eq_zero {n : ℕ} (K : X →L[ℝ] Y) {x : Fin n → X}
    (yData : Fin n → Y) (xDagger : X) (h0 : Module.finrank ℝ (centeredSubspace x) = 0) :
    methodIIIErrorTerm K x yData xDagger = 0 := by
  let Kₙ := centeredEmpiricalOp x yData
  have hKₙ : IsClosed (Kₙ.range : Set Y) := isClosed_range_centeredEmpiricalOp x yData
  have hbot : centeredSubspace x = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hK0 : Kₙ = 0 := by
    ext u
    exact centeredEmpiricalOp_apply_of_mem_orthogonal x yData
      (by rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial)
  have hmp0 : Kₙ.moorePenrose hKₙ = 0 := by
    have hMP : LinearMap.IsMoorePenroseInverse (Kₙ : X →ₗ[ℝ] Y) ((0 : Y →L[ℝ] X) : Y →ₗ[ℝ] X) :=
      { comp_comp_self := by simp [hK0]
        comp_comp_self' := by simp
        isSymmetric_comp := by simp [hK0]
        isSymmetric_comp' := by simp }
    exact ((Kₙ.eq_moorePenrose_iff_isMoorePenroseInverse hKₙ 0).mp hMP).symm
  rw [methodIIIErrorTerm_def]
  change Kₙ.moorePenrose hKₙ _ = 0
  rw [hmp0, zero_apply]

/-- Exact error identity (eqs. (27)–(28), `HanSch25.tex:753-775`): for `y = K x^\dagger`
and `K_n|_{E_n}` injective,
`x_n^{III} - x^\dagger = (I - P_{E_n})(x°_n - x^\dagger) + K_n^\dagger r_n` with
`r_n = (K - K_n)(x^\dagger - x°_n) + (K x°_n - y°_n)`. -/
theorem CompactSVD.methodIII_sub_exact_eq_add_residual {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x))
    (K : X →L[ℝ] Y) (xDagger : X) :
    S.methodIII yData (K xDagger) - xDagger =
      (ContinuousLinearMap.id ℝ X - (centeredSubspace x).starProjection)
          (sampleMean x - xDagger) +
        (centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)
          ((K - centeredEmpiricalOp x yData) (xDagger - sampleMean x) +
            (K (sampleMean x) - sampleMean yData)) := by
  let Kₙ := centeredEmpiricalOp x yData
  have hKₙ : IsClosed (Kₙ.range : Set Y) := isClosed_range_centeredEmpiricalOp x yData
  let rₙ : Y := (K - Kₙ) (xDagger - sampleMean x) + (K (sampleMean x) - sampleMean yData)
  have hy_split : K xDagger - sampleMean yData = Kₙ (xDagger - sampleMean x) + rₙ := by
    simp [rₙ]
    abel
  have hmp_Kₙ : Kₙ.moorePenrose hKₙ ∘L Kₙ = (centeredSubspace x).starProjection := by
    rw [S.moorePenrose_centeredEmpiricalOp hinj]
    exact S.moorePenroseCandidate_comp_centeredEmpiricalOp hinj
  have hproj :
      Kₙ.moorePenrose hKₙ (Kₙ (xDagger - sampleMean x)) =
        (centeredSubspace x).starProjection (xDagger - sampleMean x) :=
    DFunLike.congr_fun hmp_Kₙ (xDagger - sampleMean x)
  rw [S.methodIII_eq_sampleMean_add_moorePenrose hinj (K xDagger), hy_split, map_add, hproj]
  have hsub :
      (centeredSubspace x).starProjection (xDagger - sampleMean x) =
        -((centeredSubspace x).starProjection (sampleMean x - xDagger)) := by
    rw [← map_neg, neg_sub]
  rw [hsub, sub_apply, ContinuousLinearMap.id_apply]
  abel

/-- Norm bound on the error term `d_n = K_n^\dagger r_n` for any positive lower bound `μ_n` on
`K_n|_{E_n}`. -/
theorem norm_methodIII_error_term_le {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    (K : X →L[ℝ] Y) (xDagger : X) {μ : ℝ} (hμ : 0 < μ)
    (hbound : ∀ u ∈ centeredSubspace x, μ * ‖u‖ ≤ ‖centeredEmpiricalOp x yData u‖) :
    ‖(centeredEmpiricalOp x yData).moorePenrose (isClosed_range_centeredEmpiricalOp x yData)
        ((K - centeredEmpiricalOp x yData) (xDagger - sampleMean x) +
          (K (sampleMean x) - sampleMean yData))‖ ≤
      (1 / μ) *
        (‖(K - centeredEmpiricalOp x yData) (sampleMean x - xDagger)‖ +
          ‖sampleMean yData - K (sampleMean x)‖) := by
  let Kₙ := centeredEmpiricalOp x yData
  have hKₙ : IsClosed (Kₙ.range : Set Y) := isClosed_range_centeredEmpiricalOp x yData
  let rₙ : Y := (K - Kₙ) (xDagger - sampleMean x) + (K (sampleMean x) - sampleMean yData)
  have hr_norm :
      ‖rₙ‖ ≤ ‖(K - Kₙ) (sampleMean x - xDagger)‖ + ‖sampleMean yData - K (sampleMean x)‖ := by
    have h1 : ‖(K - Kₙ) (xDagger - sampleMean x)‖ = ‖(K - Kₙ) (sampleMean x - xDagger)‖ := by
      rw [← norm_neg, ← map_neg, neg_sub]
    have h2 : ‖K (sampleMean x) - sampleMean yData‖ = ‖sampleMean yData - K (sampleMean x)‖ :=
      norm_sub_rev _ _
    calc
      ‖rₙ‖ ≤ ‖(K - Kₙ) (xDagger - sampleMean x)‖ + ‖K (sampleMean x) - sampleMean yData‖ :=
        norm_add_le _ _
      _ = ‖(K - Kₙ) (sampleMean x - xDagger)‖ + ‖sampleMean yData - K (sampleMean x)‖ := by
        rw [h1, h2]
  have hop_norm : ‖Kₙ.moorePenrose hKₙ‖ ≤ 1 / μ :=
    norm_moorePenrose_centeredEmpiricalOp_le_of_mul_norm_le hμ hbound
  calc
    ‖Kₙ.moorePenrose hKₙ rₙ‖ ≤ ‖Kₙ.moorePenrose hKₙ‖ * ‖rₙ‖ :=
      (Kₙ.moorePenrose hKₙ).le_opNorm rₙ
    _ ≤ (1 / μ) *
          (‖(K - Kₙ) (sampleMean x - xDagger)‖ + ‖sampleMean yData - K (sampleMean x)‖) :=
      mul_le_mul hop_norm hr_norm (norm_nonneg _) (by positivity)

/-- **Proposition 4.2 (`HanSch25.tex:748-763`)**: if `y = K x^\dagger`, `1 ≤ dim E_n`,
`K_n|_{E_n}` is injective, and `μ_n = smallestCenteredSingularVal x yData > 0` is the smallest
singular value of `K_n|_{E_n}`, then `x_n^{III} - x^\dagger = (I - P_{E_n})(x°_n - x^\dagger) + d_n`
for `d_n = methodIIIErrorTerm K x yData xDagger`, with
`‖d_n‖_X ≤ μ_n⁻¹ (‖(K - K_n)(x°_n - x^\dagger)‖_Y + ‖y°_n - K x°_n‖_Y)`. -/
theorem CompactSVD.proposition_error_estimate {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hp : 1 ≤ Module.finrank ℝ (centeredSubspace x))
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x))
    (K : X →L[ℝ] Y) (xDagger : X) :
    S.methodIII yData (K xDagger) - xDagger =
      (ContinuousLinearMap.id ℝ X - (centeredSubspace x).starProjection)
          (sampleMean x - xDagger) +
        methodIIIErrorTerm K x yData xDagger ∧
      ‖methodIIIErrorTerm K x yData xDagger‖ ≤
        (1 / smallestCenteredSingularVal x yData) *
          (‖(K - centeredEmpiricalOp x yData) (sampleMean x - xDagger)‖ +
            ‖sampleMean yData - K (sampleMean x)‖) := by
  rw [methodIIIErrorTerm_def]
  exact ⟨S.methodIII_sub_exact_eq_add_residual hinj K xDagger,
    norm_methodIII_error_term_le K xDagger (smallestCenteredSingularVal_pos hp hinj)
      (fun u hu ↦ smallestCenteredSingularVal_mul_norm_le x yData hu)⟩

/-- Existential corollary of `CompactSVD.proposition_error_estimate`. -/
theorem CompactSVD.exists_proposition_error_estimate {n : ℕ} {x : Fin n → X}
    (S : CompactSVD (centeredSample x)) {yData : Fin n → Y}
    (hp : 1 ≤ Module.finrank ℝ (centeredSubspace x))
    (hinj : Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x))
    (K : X →L[ℝ] Y) (xDagger : X) :
    ∃ dₙ : X,
      S.methodIII yData (K xDagger) - xDagger =
        (ContinuousLinearMap.id ℝ X - (centeredSubspace x).starProjection)
          (sampleMean x - xDagger) + dₙ ∧
      ‖dₙ‖ ≤ (1 / smallestCenteredSingularVal x yData) *
        (‖(K - centeredEmpiricalOp x yData) (sampleMean x - xDagger)‖ +
          ‖sampleMean yData - K (sampleMean x)‖) :=
  ⟨methodIIIErrorTerm K x yData xDagger, S.proposition_error_estimate hp hinj K xDagger⟩

/-- Non-degenerate joint-hypothesis witness for `CompactSVD.proposition_error_estimate` in
`lp (fun _ : ℕ ↦ ℝ) 2` with `K = invAddOneL2CLM`, `n = 2`, noisy training data, non-vanishing
projection bias `(I - P_{E_2})(x°_2 - x^\dagger) ≠ 0`, and non-vanishing error term `d_2 ≠ 0`. -/
theorem exists_proposition_error_estimate_witness :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (K : X →L[ℝ] Y) (n : ℕ) (_ : 1 ≤ n) (x : Fin n → X) (yData : Fin n → Y)
      (S : CompactSVD (centeredSample x)) (xDagger : X),
      Function.Injective K ∧
      ¬ IsClosed (K.range : Set Y) ∧
      1 ≤ Module.finrank ℝ (centeredSubspace x) ∧
      Set.InjOn (centeredEmpiricalOp x yData) (centeredSubspace x) ∧
      0 < smallestCenteredSingularVal x yData ∧
      (ContinuousLinearMap.id ℝ X - (centeredSubspace x).starProjection)
        (sampleMean x - xDagger) ≠ 0 ∧
      methodIIIErrorTerm K x yData xDagger ≠ 0 ∧
      S.methodIII yData (K xDagger) - xDagger =
        (ContinuousLinearMap.id ℝ X - (centeredSubspace x).starProjection)
            (sampleMean x - xDagger) +
          methodIIIErrorTerm K x yData xDagger ∧
      ‖methodIIIErrorTerm K x yData xDagger‖ ≤
        (1 / smallestCenteredSingularVal x yData) *
          (‖(K - centeredEmpiricalOp x yData) (sampleMean x - xDagger)‖ +
            ‖sampleMean yData - K (sampleMean x)‖) := by
  let yData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    ![invAddOneL2CLM (l2BasisVec 0) + l2BasisVec 1, invAddOneL2CLM (l2BasisVec 1)]
  let S : CompactSVD (centeredSample xPair) := canonicalCompactSVD (centeredSample xPair)
  let xDagger : lp (fun _ : ℕ ↦ ℝ) 2 := l2BasisVec 0 + l2BasisVec 1
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := l2BasisVec 0 + (1 / 2 : ℝ) • l2BasisVec 1
  have hy0 : yData 0 = l2BasisVec 0 + l2BasisVec 1 := by
    simp only [yData, Matrix.cons_val_zero, invAddOneL2CLM_l2BasisVec_zero]
  have hy1 : yData 1 = (1 / 2 : ℝ) • l2BasisVec 1 := by
    simp only [yData, Matrix.cons_val_one, Matrix.cons_val_zero, invAddOneL2CLM_l2BasisVec_one]
  have hyMean : sampleMean yData = (1 / 2 : ℝ) • l2BasisVec 0 + (3 / 4 : ℝ) • l2BasisVec 1 := by
    rw [sampleMean_def, Fin.sum_univ_two, hy0, hy1]
    ext m
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcy0 : centeredSample yData 0 = (1 / 2 : ℝ) • w := by
    rw [centeredSample_apply, hy0, hyMean]
    ext m
    simp only [w, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcy1 : centeredSample yData 1 = -(1 / 2 : ℝ) • w := by
    rw [centeredSample_apply, hy1, hyMean]
    ext m
    simp only [w, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) hw0
    simp only [w, l2BasisVec, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
      lp.coeFn_zero, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero] at h0
    norm_num at h0
  have hspan_y : centeredSubspace yData = Submodule.span ℝ {w} := by
    refine le_antisymm ?_ ?_
    · rw [centeredSubspace_eq_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · rw [Fin.zero_eta, hcy0]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Fin.mk_one, hcy1]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hw_eq : w = (2 : ℝ) • centeredSample yData 0 := by
        rw [hcy0, smul_smul]
        norm_num
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (mem_centeredSubspace_centeredSample yData 0)
  have hrank_y : Module.finrank ℝ (centeredSubspace yData) = 2 - 1 := by
    rw [hspan_y, finrank_span_singleton hw_ne]
  have hx0_sub_ne : l2BasisVec 0 - l2BasisVec 1 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) h0
    simp only [l2BasisVec, lp.coeFn_sub, lp.coeFn_single, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1), lp.coeFn_zero, Pi.zero_apply, sub_zero]
      at hcoord
    norm_num at hcoord
  have hp : 1 ≤ Module.finrank ℝ (centeredSubspace xPair) := by
    rw [centeredSubspace_xPair_eq_span, finrank_span_singleton hx0_sub_ne]
  have hinj : Set.InjOn (centeredEmpiricalOp xPair yData) (centeredSubspace xPair) :=
    injOn_centeredEmpiricalOp_of_finrank_centeredSubspace_eq_sub_one (by decide : 1 ≤ 2) hrank_y
  have hμ : 0 < smallestCenteredSingularVal xPair yData :=
    smallestCenteredSingularVal_pos hp hinj
  have hbias_ne :
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
          (centeredSubspace xPair).starProjection)
        (sampleMean xPair - xDagger) ≠ 0 := by
    intro h0
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
    have hmem : sampleMean xPair - xDagger ∈ centeredSubspace xPair := by
      rw [h0]
      exact Submodule.starProjection_apply_mem _ _
    have hsum0 := add_coords_eq_zero_of_mem_centeredSubspace_xPair hmem
    rw [sampleMean_xPair] at hsum0
    simp only [xDagger, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, l2BasisVec, lp.coeFn_single] at hsum0
    norm_num at hsum0
  have hd_ne : methodIIIErrorTerm invAddOneL2CLM xPair yData xDagger ≠ 0 := by
    intro hd0
    let Kₙ := centeredEmpiricalOp xPair yData
    have hKₙ : IsClosed (Kₙ.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
      isClosed_range_centeredEmpiricalOp xPair yData
    let rₙ : lp (fun _ : ℕ ↦ ℝ) 2 :=
      (invAddOneL2CLM - Kₙ) (xDagger - sampleMean xPair) +
        (invAddOneL2CLM (sampleMean xPair) - sampleMean yData)
    have hr_orth : rₙ ∈ Kₙ.rangeᗮ := by
      have hproj0 : Kₙ.range.starProjection rₙ = 0 := by
        rw [← Kₙ.apply_moorePenrose_eq_starProjection hKₙ rₙ]
        change Kₙ (methodIIIErrorTerm invAddOneL2CLM xPair yData xDagger) = 0
        rw [hd0, map_zero]
      simpa [hproj0] using Kₙ.range.sub_starProjection_mem_orthogonal rₙ
    have hc0_ne : centeredSample xPair 0 ≠ 0 := by
      intro hc0
      rw [centeredSample_xPair_zero] at hc0
      have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) hc0
      simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        l2BasisVec, lp.coeFn_single, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1), sub_zero, mul_one, lp.coeFn_zero,
        Pi.zero_apply] at hcoord
      norm_num at hcoord
    have hKc_ne : Kₙ (centeredSample xPair 0) ≠ 0 := by
      intro h0
      exact hc0_ne (hinj (mem_centeredSubspace_centeredSample xPair 0) (Submodule.zero_mem _)
        (h0.trans (map_zero Kₙ).symm))
    have hKc_mem : Kₙ (centeredSample xPair 0) ∈ Submodule.span ℝ {w} := by
      rw [← hspan_y]
      exact range_centeredEmpiricalOp_le xPair yData ⟨centeredSample xPair 0, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hKc_mem
    have hc_ne : c ≠ 0 := by
      rintro rfl
      exact hKc_ne (by simpa using hc.symm)
    have hw_range : w ∈ Kₙ.range := by
      refine ⟨c⁻¹ • centeredSample xPair 0, ?_⟩
      change Kₙ (c⁻¹ • centeredSample xPair 0) = w
      rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hinner0 : ⟪w, rₙ⟫_ℝ = 0 := (Kₙ.range.mem_orthogonal rₙ).mp hr_orth w hw_range
    have hx_orth : xDagger - sampleMean xPair ∈ (centeredSubspace xPair)ᗮ := by
      have hdiff : xDagger - sampleMean xPair = (1 / 2 : ℝ) • (l2BasisVec 0 + l2BasisVec 1) := by
        rw [sampleMean_xPair]
        ext m
        simp only [xDagger, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdiff]
      exact Submodule.smul_mem _ _ add_mem_orthogonal_centeredSubspace_xPair
    have hKn_zero : Kₙ (xDagger - sampleMean xPair) = 0 :=
      centeredEmpiricalOp_apply_of_mem_orthogonal xPair yData hx_orth
    have hr_eq : rₙ = (1 / 2 : ℝ) • l2BasisVec 0 - (1 / 4 : ℝ) • l2BasisVec 1 := by
      have hr1 : rₙ = invAddOneL2CLM xDagger - sampleMean yData := by
        dsimp only [rₙ]
        rw [sub_apply, hKn_zero, sub_zero, map_sub]
        abel
      rw [hr1, map_add, invAddOneL2CLM_l2BasisVec_zero, invAddOneL2CLM_l2BasisVec_one, hyMean]
      ext m
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hr_eq] at hinner0
    have hinner_val : ⟪w, (1 / 2 : ℝ) • l2BasisVec 0 - (1 / 4 : ℝ) • l2BasisVec 1⟫_ℝ = 3 / 8 := by
      simp only [w, inner_sub_right, inner_add_left, inner_smul_left, inner_smul_right,
        l2BasisVec, lp.inner_single_left]
      simp
      norm_num
    linarith
  obtain ⟨hdec, hbound⟩ := S.proposition_error_estimate hp hinj invAddOneL2CLM xDagger
  exact ⟨lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    invAddOneL2CLM, 2, (by decide : 1 ≤ 2), xPair, yData, S, xDagger,
    injective_invAddOneL2CLM, not_isClosed_range_invAddOneL2CLM, hp, hinj, hμ, hbias_ne,
    hd_ne, hdec, hbound⟩

end BasicErrorEstimate

end Papers.arxiv_2508_07709
