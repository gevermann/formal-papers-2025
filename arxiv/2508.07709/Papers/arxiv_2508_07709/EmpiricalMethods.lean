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

public import Papers.arxiv_2508_07709.Setting

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras

/-!
# Empirical Operator, Noisy Error Bounds, Method I, and Method II

Formalization of Sections 2.3–2.4 (lines 333–432) of Martin Hanke and
Otmar Scherzer, *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`), over
arbitrary (possibly infinite-dimensional) complete real Hilbert spaces `X` and `Y`:

1. **Compact-SVD Moore–Penrose recalls & empirical operator `K_n`**:
   `X_n^\dagger = Ξ Λ⁻¹ U_n^*`, `(X_n X_n^*)^\dagger = U_n Λ⁻² U_n^*`,
   `X_n^\dagger = X_n^* (X_n X_n^*)^\dagger`, `CompactSVD.empiricalOpSVD`, SVD-choice
   independence, normal-equation representation `K_n = Y_n X_n^* (X_n X_n^*)^\dagger`, vanishing on
   `(colSpan x)ᗮ`, `K_n P_{X_n} = K_n`, and exact-data identity `K_n = K P_{X_n}`.
2. **Noisy Hilbert–Schmidt & singular-vector bounds**:
   `‖(K_n - K) U_n Λ‖_{HS} ≤ 2 Φ(K U_n) ≤ 2 √n δ` and `‖(K_n - K) u_k‖ ≤ 2 (√n δ) / σ_k`.
3. **Regularization by projection (Method I & Method II)**:
   `methodIExact` and `methodI` (range membership, minimum-norm least-squares characterizations,
   exact-data coincidence, exact recovery on `X_n`, noisy splitting); `methodII` (minimum-norm
   least-squares characterization, unique existence) with `methodIIFiniteDim` and `methodIIDataSpan`
   (`Y_n = colSpan yData`) specializations.

## Source correspondence (`HanSch25.tex`, `arXiv:2508.07709v1`, Section 2)

* Eqs. `(10)`, `(11)`, `(12)` (lines 334–353):
  `CompactSVD.empiricalOpSVD`, `CompactSVD.empiricalOpSVD_eq_empiricalOp`,
  `empiricalOp_eq_comp_adjoint_moorePenrose`, `empiricalOp_apply_of_mem_orthogonal`,
  `empiricalOp_comp_rangeProj`, `empiricalOp_eq_comp_rangeProj_of_exact`.
* Eqs. `(13)` and `(14)` (lines 365–378):
  `CompactSVD.hilbertSchmidtNorm_empiricalOp_sub_comp_le_two_phiFunctional`,
  `CompactSVD.hilbertSchmidtNorm_empiricalOp_sub_comp_le_of_noisy`,
  `CompactSVD.norm_empiricalOp_sub_leftVec_le_of_noisy`.
* Eq. `(16)` (lines 396–407): `methodIExact`, `methodIExact_mem_colSpan`,
  `methodIExact_isLeastSquares`, `eq_methodIExact_iff_minNorm_leastSquares`, `methodI`,
  `methodI_mem_colSpan`, `methodI_isLeastSquares`, `eq_methodI_iff_minNorm_leastSquares`,
  `methodI_eq_methodIExact_of_exact`, `methodIExact_eq_of_mem_colSpan`, `methodI_eq_of_exact`,
  `methodI_eq_add_of_exact`.
* Eq. `(17)` (lines 418–426): `methodII`, `methodII_isLeastSquares`,
  `norm_methodII_le_of_isLeastSquares`, `eq_methodII_iff_minNorm_leastSquares`,
  `existsUnique_minNorm_dualLeastSquares`, `methodIIFiniteDim`,
  `eq_methodIIFiniteDim_iff_minNorm_leastSquares`, `methodIIDataSpan`,
  `eq_methodIIDataSpan_iff_minNorm_leastSquares`.
-/

public section

open HilbertQuasimatrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Synthesis Moore–Penrose Recalls and Empirical Operator `K_n` -/

section SynthesisMoorePenrose

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The frame operator `X_n X_n^*` has finite-dimensional, hence closed, range in `X`. -/
theorem isClosed_range_synthesisCLM_comp_adjoint {n : ℕ} (x : Fin n → X) :
    IsClosed ((synthesisCLM x ∘L (synthesisCLM x).adjoint).range : Set X) :=
  HilbertQuasimatrix.isClosed_range_synthesisCLM_comp_adjoint x

/-- For every compact SVD `X_n = U_n Λ Ξ*`, `X_n^\dagger = Ξ Λ⁻¹ U_n^*`. -/
theorem CompactSVD.moorePenrose_synthesisCLM {n : ℕ} {x : Fin n → X} (S : CompactSVD x) :
    (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x) =
      S.rightCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint :=
  HilbertQuasimatrix.CompactSVD.moorePenrose_synthesisCLM S

/-- Compact-SVD formula `(X_n X_n^*)^\dagger = U_n Λ⁻² U_n^*`. -/
theorem CompactSVD.moorePenrose_synthesisCLM_comp_adjoint {n : ℕ} {x : Fin n → X}
    (S : CompactSVD x) :
    (synthesisCLM x ∘L (synthesisCLM x).adjoint).moorePenrose
        (isClosed_range_synthesisCLM_comp_adjoint x) =
      S.leftCLM ∘L S.invDiagCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint :=
  HilbertQuasimatrix.CompactSVD.moorePenrose_synthesisCLM_comp_adjoint S

/-- Normal-equation identity `X_n^\dagger = X_n^* (X_n X_n^*)^\dagger`. -/
theorem moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose {n : ℕ} (x : Fin n → X) :
    (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x) =
      (synthesisCLM x).adjoint ∘L
        (synthesisCLM x ∘L (synthesisCLM x).adjoint).moorePenrose
          (isClosed_range_synthesisCLM_comp_adjoint x) :=
  HilbertQuasimatrix.moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose x

end SynthesisMoorePenrose

section EmpiricalOperatorDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma starProjection_congr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  ext u
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((SetLike.ext_iff.mp h _).mpr (Submodule.starProjection_apply_mem V u)) fun w hw ↦ ?_
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero u w ((SetLike.ext_iff.mp h w).mp hw)

namespace CompactSVD

/-- Compact-SVD empirical operator `K_n = Z_n U_n^* = Y_n Ξ Λ⁻¹ U_n^*`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalOpSVD {n : ℕ} {x : Fin n → X} (S : CompactSVD x)
    (yData : Fin n → Y) : X →L[ℝ] Y :=
  S.minimizerZ yData ∘L S.leftCLM.adjoint

theorem empiricalOpSVD_def {n : ℕ} {x : Fin n → X} (S : CompactSVD x) (yData : Fin n → Y) :
    S.empiricalOpSVD yData = S.minimizerZ yData ∘L S.leftCLM.adjoint := by rfl

theorem empiricalOpSVD_eq_comp {n : ℕ} {x : Fin n → X} (S : CompactSVD x) (yData : Fin n → Y) :
    S.empiricalOpSVD yData =
      synthesisCLM yData ∘L S.rightCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint := by
  rw [empiricalOpSVD_def, minimizerZ_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]

/-- SVD-choice independence: for every compact SVD `S` of `x`, `S.empiricalOpSVD yData` coincides
with `empiricalOp x yData = Y_n X_n^\dagger`. -/
theorem empiricalOpSVD_eq_empiricalOp {n : ℕ} {x : Fin n → X} (S : CompactSVD x)
    (yData : Fin n → Y) : S.empiricalOpSVD yData = empiricalOp x yData := by
  rw [empiricalOp_def, CompactSVD.moorePenrose_synthesisCLM S, S.empiricalOpSVD_eq_comp]

end CompactSVD

/-- Normal-equation representation `K_n = Y_n X_n^* (X_n X_n^*)^\dagger`. -/
theorem empiricalOp_eq_comp_adjoint_moorePenrose {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    empiricalOp x yData =
      synthesisCLM yData ∘L (synthesisCLM x).adjoint ∘L
        (synthesisCLM x ∘L (synthesisCLM x).adjoint).moorePenrose
          (isClosed_range_synthesisCLM_comp_adjoint x) := by
  rw [empiricalOp_def, moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose]

/-- The empirical operator `K_n` vanishes on `(colSpan x)ᗮ`. -/
theorem empiricalOp_apply_of_mem_orthogonal {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    {u : X} (hu : u ∈ (colSpan x)ᗮ) : empiricalOp x yData u = 0 := by
  rw [empiricalOp_def, ContinuousLinearMap.comp_apply]
  have hu' : u ∈ (synthesisCLM x).rangeᗮ := by rwa [range_synthesisCLM]
  rw [(synthesisCLM x).moorePenrose_apply_of_mem_orthogonal_range
    (isClosed_range_synthesisCLM x) hu', map_zero]

/-- Right-composing `empiricalOp x yData` with `P_{X_n}` leaves `empiricalOp x yData` unchanged. -/
@[simp]
theorem empiricalOp_comp_rangeProj {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    empiricalOp x yData ∘L rangeProj x = empiricalOp x yData := by
  let S : CompactSVD x := canonicalCompactSVD x
  rw [← S.empiricalOpSVD_eq_empiricalOp, S.empiricalOpSVD_def, ← S.leftCLM_comp_adjoint_leftCLM,
    ContinuousLinearMap.comp_assoc, S.adjoint_leftCLM_comp_leftCLM_comp]

/-- Exact-data identity: when `y_k = K x_k` for all `k`, `empiricalOp x yData = K P_{X_n}`. -/
theorem empiricalOp_eq_comp_rangeProj_of_exact {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k)) :
    empiricalOp x yData = K ∘L rangeProj x := by
  have hy : yData = K ∘ x := funext hexact
  rw [empiricalOp_def, hy, synthesisCLM_comp, ContinuousLinearMap.comp_assoc]
  congr 1
  have : CompleteSpace (synthesisCLM x).range := (isClosed_range_synthesisCLM x).completeSpace_coe
  rw [(synthesisCLM x).comp_moorePenrose_eq_starProjection_range
    (isClosed_range_synthesisCLM x), rangeProj_def]
  exact starProjection_congr_eq (range_synthesisCLM x)

end EmpiricalOperatorDefs

/-! ### 2. Noisy Hilbert–Schmidt and Singular-Vector Bounds -/

section EmpiricalOperatorNoisyBounds

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma hilbertSchmidtEnergy_euclidean_ne_top {m : ℕ} {ι : Type*}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] Y) (b : HilbertBasis ι ℝ (EuclideanSpace ℝ (Fin m))) :
    T.hilbertSchmidtEnergy b ≠ ⊤ := by
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toHilbertBasis
  rw [T.hilbertSchmidtEnergy_indep b e, ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.pow_lt_top eNorm_lt_top).ne

namespace CompactSVD

/-- Hilbert–Schmidt perturbation bound `‖(K_n - K) U_n Λ‖_{HS} ≤ 2 Φ(K U_n)`. -/
theorem hilbertSchmidtNorm_empiricalOp_sub_comp_le_two_phiFunctional {n : ℕ} {x : Fin n → X}
    (S : CompactSVD x) (yData : Fin n → Y) (K : X →L[ℝ] Y) :
    ((empiricalOp x yData - K) ∘L S.leftCLM ∘L S.diagCLM).hilbertSchmidtNorm ≤
      2 * S.phiFunctional yData (K ∘L S.leftCLM) := by
  have hKn : empiricalOp x yData ∘L S.leftCLM = S.minimizerZ yData := by
    rw [← S.empiricalOpSVD_eq_empiricalOp, S.empiricalOpSVD_def, ContinuousLinearMap.comp_assoc,
      S.adjoint_leftCLM_comp_leftCLM, ContinuousLinearMap.comp_id]
  have hsplit :
      (empiricalOp x yData - K) ∘L S.leftCLM ∘L S.diagCLM =
        (S.minimizerZ yData ∘L S.diagCLM - synthesisCLM yData ∘L S.rightCLM) +
          (synthesisCLM yData ∘L S.rightCLM - (K ∘L S.leftCLM) ∘L S.diagCLM) := by
    rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.sub_comp, hKn,
      ContinuousLinearMap.sub_comp]
    abel
  let e := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ (colSpan x))) ℝ).toHilbertBasis
  let A := S.minimizerZ yData ∘L S.diagCLM - synthesisCLM yData ∘L S.rightCLM
  let B := synthesisCLM yData ∘L S.rightCLM - (K ∘L S.leftCLM) ∘L S.diagCLM
  have htri : (A + B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + B.hilbertSchmidtNorm :=
    ContinuousLinearMap.hilbertSchmidtNorm_add_le A B e
      (hilbertSchmidtEnergy_euclidean_ne_top A e)
  have hA : A.hilbertSchmidtNorm ≤ S.phiFunctional yData (S.minimizerZ yData) := by
    have hA0 : A = 0 := by simp [A, S.minimizerZ_comp_diagCLM]
    rw [hA0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    exact S.phiFunctional_nonneg yData (S.minimizerZ yData)
  have hB := S.hilbertSchmidtNorm_synthesisCLM_comp_rightCLM_sub_le_phiFunctional yData
    (K ∘L S.leftCLM)
  have hmin := S.phiFunctional_minimizerZ_le yData (K ∘L S.leftCLM)
  rw [hsplit]; linarith

/-- Noisy Hilbert–Schmidt error bound `‖(K_n - K) U_n Λ‖_{HS} ≤ 2 √n δ` under
`‖y_k - K x_k‖ ≤ δ` (`0 ≤ δ`). -/
theorem hilbertSchmidtNorm_empiricalOp_sub_comp_le_of_noisy {n : ℕ} {x : Fin n → X}
    (S : CompactSVD x) {yData : Fin n → Y} {K : X →L[ℝ] Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnoisy : ∀ k, ‖yData k - K (x k)‖ ≤ δ) :
    ((empiricalOp x yData - K) ∘L S.leftCLM ∘L S.diagCLM).hilbertSchmidtNorm ≤
      2 * Real.sqrt n * δ :=
  (S.hilbertSchmidtNorm_empiricalOp_sub_comp_le_two_phiFunctional yData K).trans <|
    (S.two_phiFunctional_comp_leftCLM yData K).trans_le
      (two_hilbertSchmidtNorm_residual_le_of_noisy hδ hnoisy)

/-- Singular-vector error bound: under `‖y_k - K x_k‖ ≤ δ` (`0 ≤ δ`), every left singular vector
`u_k` with positive singular value `σ_k` satisfies `‖(K_n - K) u_k‖ ≤ 2 (√n δ) / σ_k`. -/
theorem norm_empiricalOp_sub_leftVec_le_of_noisy {n : ℕ} {x : Fin n → X} (S : CompactSVD x)
    {yData : Fin n → Y} {K : X →L[ℝ] Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnoisy : ∀ k, ‖yData k - K (x k)‖ ≤ δ) (k : Fin (Module.finrank ℝ (colSpan x))) :
    ‖(empiricalOp x yData - K) (S.leftVec k)‖ ≤ 2 * (Real.sqrt n * δ) / S.singularVal k := by
  let M := (empiricalOp x yData - K) ∘L S.leftCLM ∘L S.diagCLM
  let ek : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) := EuclideanSpace.single k 1
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  have hMek : M ek = S.singularVal k • (empiricalOp x yData - K) (S.leftVec k) := by
    have hdiag : S.diagCLM ek = S.singularVal k • ek := by
      ext i; by_cases hik : i = k <;> simp [ek, hik]
    change (empiricalOp x yData - K) (S.leftCLM (S.diagCLM ek)) = _
    rw [hdiag, map_smul, map_smul, S.leftCLM_single_one]
  have hσ : 0 < S.singularVal k := S.singularVal_pos k
  let e := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ (colSpan x))) ℝ).toHilbertBasis
  have hop_le_hs : ‖M‖ ≤ M.hilbertSchmidtNorm :=
    M.norm_le_hilbertSchmidtNorm e (hilbertSchmidtEnergy_euclidean_ne_top M e)
  have hhs_le : M.hilbertSchmidtNorm ≤ 2 * (Real.sqrt n * δ) := by
    linarith [S.hilbertSchmidtNorm_empiricalOp_sub_comp_le_of_noisy hδ hnoisy]
  have hmul :
      ‖(empiricalOp x yData - K) (S.leftVec k)‖ * S.singularVal k ≤ 2 * (Real.sqrt n * δ) := by
    calc
      ‖(empiricalOp x yData - K) (S.leftVec k)‖ * S.singularVal k
        = ‖S.singularVal k‖ * ‖(empiricalOp x yData - K) (S.leftVec k)‖ := by
            rw [mul_comm, Real.norm_of_nonneg hσ.le]
      _ = ‖M ek‖ := by rw [hMek, norm_smul]
      _ ≤ ‖M‖ * ‖ek‖ := M.le_opNorm ek
      _ = ‖M‖ := by rw [hek_norm, mul_one]
      _ ≤ M.hilbertSchmidtNorm := hop_le_hs
      _ ≤ 2 * (Real.sqrt n * δ) := hhs_le
  exact (le_div_iff₀ hσ).mpr hmul

end CompactSVD

end EmpiricalOperatorNoisyBounds

/-! ### 3. Regularization by Projection: Method I and Method II -/

section ProjectionRangeClosed

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The range of `K ∘L P_{X_n}` is finite-dimensional because `X_n = colSpan x` is
finite-dimensional. -/
instance finiteDimensional_range_comp_rangeProj {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) :
    FiniteDimensional ℝ (K ∘L rangeProj x).range := by
  have hle : (K ∘L rangeProj x).range ≤ (colSpan x).map (K : X →ₗ[ℝ] Y) := by
    rintro _ ⟨u, rfl⟩; exact ⟨rangeProj x u, Submodule.starProjection_apply_mem _ _, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- The range of `K ∘L P_{X_n}` is closed in `Y`. -/
theorem isClosed_range_comp_rangeProj {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) :
    IsClosed ((K ∘L rangeProj x).range : Set Y) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Whenever `Yn : Submodule ℝ Y` is finite-dimensional, `P_{Y_n} ∘L K` has closed range in `Y`. -/
theorem isClosed_range_starProjection_comp_of_finiteDimensional (K : X →L[ℝ] Y)
    (Yn : Submodule ℝ Y) [FiniteDimensional ℝ Yn] :
    IsClosed ((Yn.starProjection ∘L K).range : Set Y) := by
  have : CompleteSpace Yn := FiniteDimensional.completeSpace ℝ Yn
  have hle : (Yn.starProjection ∘L K).range ≤ Yn := by
    rintro _ ⟨u, rfl⟩; exact Submodule.starProjection_apply_mem Yn (K u)
  have : FiniteDimensional ℝ (Yn.starProjection ∘L K).range := Submodule.finiteDimensional_of_le hle
  exact Submodule.isClosed_of_finiteDimensional _

end ProjectionRangeClosed

section ProjectionMethods

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma mem_colSpan_of_mem_ker_orthogonal {n : ℕ} {x : Fin n → X} {A : X →L[ℝ] Y}
    (hker : (colSpan x)ᗮ ≤ A.ker) {u : X} (hu : u ∈ A.kerᗮ) : u ∈ colSpan x := by
  have hclosed : IsClosed (colSpan x : Set X) := Submodule.isClosed_of_finiteDimensional _
  have : CompleteSpace (colSpan x) := hclosed.completeSpace_coe
  simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hker hu

private lemma moorePenrose_congr {A₁ A₂ : X →L[ℝ] Y} (hEq : A₁ = A₂)
    (h₁ : IsClosed (A₁.range : Set Y)) (h₂ : IsClosed (A₂.range : Set Y)) :
    A₁.moorePenrose h₁ = A₂.moorePenrose h₂ :=
  (A₂.eq_moorePenrose_iff_isMoorePenroseInverse h₂ (A₁.moorePenrose h₁)).mp
    (hEq ▸ A₁.isMoorePenroseInverse_moorePenrose h₁)

/-- Exact-operator Method I (least-squares projection): `x_n^I = (K P_{X_n})^\dagger y`. -/
@[nolint defsWithUnderscore]
noncomputable def methodIExact {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y) : X :=
  (K ∘L rangeProj x).moorePenrose (isClosed_range_comp_rangeProj K x) y

theorem methodIExact_def {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y) :
    methodIExact K x y =
      (K ∘L rangeProj x).moorePenrose (isClosed_range_comp_rangeProj K x) y := by rfl

/-- `methodIExact K x y` always belongs to `X_n = colSpan x`. -/
theorem methodIExact_mem_colSpan {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y) :
    methodIExact K x y ∈ colSpan x := by
  refine mem_colSpan_of_mem_ker_orthogonal (fun u hu ↦ ?_)
    ((K ∘L rangeProj x).moorePenrose_apply_mem_ker_orthogonal (isClosed_range_comp_rangeProj K x) y)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, rangeProj_def,
    (colSpan x).starProjection_apply_eq_zero_iff.mpr hu, map_zero]

/-- `methodIExact K x y` minimizes `‖K (P_{X_n} z) - y‖` over `z : X`. -/
theorem methodIExact_isLeastSquares {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X) (y : Y) (z : X) :
    ‖K (rangeProj x (methodIExact K x y)) - y‖ ≤ ‖K (rangeProj x z) - y‖ :=
  (K ∘L rangeProj x).moorePenrose_isLeastSquares (isClosed_range_comp_rangeProj K x) y z

/-- Characterization of `methodIExact K x y` as the unique minimum-norm solution of
`minimize ‖K (P_{X_n} z) - y‖`. -/
theorem eq_methodIExact_iff_minNorm_leastSquares {n : ℕ} (K : X →L[ℝ] Y) (x : Fin n → X)
    (x' : X) (y : Y) :
    x' = methodIExact K x y ↔
      (∀ z : X, ‖K (rangeProj x x') - y‖ ≤ ‖K (rangeProj x z) - y‖) ∧
        ∀ x'' : X,
          (∀ z : X, ‖K (rangeProj x x'') - y‖ ≤ ‖K (rangeProj x z) - y‖) → ‖x'‖ ≤ ‖x''‖ := by
  refine ⟨?_, fun ⟨hx', hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨methodIExact_isLeastSquares K x y, fun _ hx'' ↦
      (K ∘L rangeProj x).norm_moorePenrose_le_of_isLeastSquares
        (isClosed_range_comp_rangeProj K x) hx''⟩
  · exact (K ∘L rangeProj x).eq_moorePenrose_of_isLeastSquares_of_norm_le
      (isClosed_range_comp_rangeProj K x) hx'
      (hmin (methodIExact K x y) (methodIExact_isLeastSquares K x y))

/-- Data-driven Method I: `x_n^I = K_n^\dagger y` using `K_n = empiricalOp x yData`. -/
@[nolint defsWithUnderscore]
noncomputable def methodI {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) : X :=
  (empiricalOp x yData).moorePenrose (isClosed_range_empiricalOp x yData) y

theorem methodI_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) :
    methodI x yData y =
      (empiricalOp x yData).moorePenrose (isClosed_range_empiricalOp x yData) y := by rfl

/-- `methodI x yData y` always belongs to `X_n = colSpan x`. -/
theorem methodI_mem_colSpan {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) :
    methodI x yData y ∈ colSpan x := by
  refine mem_colSpan_of_mem_ker_orthogonal (fun u hu ↦ ?_)
    ((empiricalOp x yData).moorePenrose_apply_mem_ker_orthogonal
      (isClosed_range_empiricalOp x yData) y)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact empiricalOp_apply_of_mem_orthogonal x yData hu

/-- `methodI x yData y` minimizes `‖K_n z - y‖` over `z : X`. -/
theorem methodI_isLeastSquares {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) (y : Y) (z : X) :
    ‖empiricalOp x yData (methodI x yData y) - y‖ ≤ ‖empiricalOp x yData z - y‖ :=
  (empiricalOp x yData).moorePenrose_isLeastSquares (isClosed_range_empiricalOp x yData) y z

/-- Characterization of `methodI x yData y` as the unique minimum-norm solution of
`minimize ‖K_n z - y‖`. -/
theorem eq_methodI_iff_minNorm_leastSquares {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    (x' : X) (y : Y) :
    x' = methodI x yData y ↔
      (∀ z : X, ‖empiricalOp x yData x' - y‖ ≤ ‖empiricalOp x yData z - y‖) ∧
        ∀ x'' : X,
          (∀ z : X, ‖empiricalOp x yData x'' - y‖ ≤ ‖empiricalOp x yData z - y‖) →
            ‖x'‖ ≤ ‖x''‖ := by
  refine ⟨?_, fun ⟨hx', hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨methodI_isLeastSquares x yData y, fun _ hx'' ↦
      (empiricalOp x yData).norm_moorePenrose_le_of_isLeastSquares
        (isClosed_range_empiricalOp x yData) hx''⟩
  · exact (empiricalOp x yData).eq_moorePenrose_of_isLeastSquares_of_norm_le
      (isClosed_range_empiricalOp x yData) hx'
      (hmin (methodI x yData y) (methodI_isLeastSquares x yData y))

/-- For exact training data (`y_k = K x_k` for all `k`), `methodI` equals `methodIExact`. -/
theorem methodI_eq_methodIExact_of_exact {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    {K : X →L[ℝ] Y} (hexact : ∀ k, yData k = K (x k)) (y : Y) :
    methodI x yData y = methodIExact K x y := by
  rw [methodI_def, methodIExact_def,
    moorePenrose_congr (empiricalOp_eq_comp_rangeProj_of_exact hexact)
      (isClosed_range_empiricalOp x yData) (isClosed_range_comp_rangeProj K x)]

/-- Exact recovery for `methodIExact`: if `y = K x^\dagger`, `x^\dagger ∈ colSpan x`, and `K` is
injective on `colSpan x`, then `(K P_{X_n})^\dagger y = x^\dagger`. -/
theorem methodIExact_eq_of_mem_colSpan {n : ℕ} {K : X →L[ℝ] Y} {x : Fin n → X}
    {xDagger : X} {y : Y} (hy : y = K xDagger) (hx : xDagger ∈ colSpan x)
    (hinj : Set.InjOn K (colSpan x)) : methodIExact K x y = xDagger := by
  let A := K ∘L rangeProj x
  have hproj_dag : rangeProj x xDagger = xDagger := by
    rw [rangeProj_def]; exact Submodule.starProjection_eq_self_iff.mpr hx
  have hAdag : A xDagger = y := by rw [ContinuousLinearMap.comp_apply, hproj_dag, hy]
  have hA_sol : A (methodIExact K x y) = y :=
    A.apply_moorePenrose_of_mem_range (isClosed_range_comp_rangeProj K x) ⟨xDagger, hAdag⟩
  have hmem_sol : methodIExact K x y ∈ colSpan x := methodIExact_mem_colSpan K x y
  have hproj_sol : rangeProj x (methodIExact K x y) = methodIExact K x y := by
    rw [rangeProj_def]; exact Submodule.starProjection_eq_self_iff.mpr hmem_sol
  have hK_eq : K (methodIExact K x y) = K xDagger := by
    calc
      K (methodIExact K x y) = A (methodIExact K x y) := by
        rw [ContinuousLinearMap.comp_apply, hproj_sol]
      _ = K xDagger := by rw [hA_sol, hy]
  exact hinj hmem_sol hx hK_eq

/-- Exact recovery for `methodI`: when `y_k = K x_k`, `y = K x^\dagger`, `x^\dagger ∈ colSpan x`,
and `Set.InjOn K (colSpan x)`, `methodI x yData y = x^\dagger`. -/
theorem methodI_eq_of_exact {n : ℕ} {x : Fin n → X} {yData : Fin n → Y} {K : X →L[ℝ] Y}
    {xDagger : X} {y : Y} (hexact : ∀ k, yData k = K (x k)) (hy : y = K xDagger)
    (hx : xDagger ∈ colSpan x) (hinj : Set.InjOn K (colSpan x)) :
    methodI x yData y = xDagger := by
  rw [methodI_eq_methodIExact_of_exact hexact, methodIExact_eq_of_mem_colSpan hy hx hinj]

/-- Noisy observation decomposition (`y = K x^\dagger + η`) under exact training data. -/
theorem methodI_eq_add_of_exact {n : ℕ} {x : Fin n → X} {yData : Fin n → Y} {K : X →L[ℝ] Y}
    {xDagger : X} {y η : Y} (hexact : ∀ k, yData k = K (x k)) (hy : y = K xDagger + η)
    (hx : xDagger ∈ colSpan x) (hinj : Set.InjOn K (colSpan x)) :
    methodI x yData y = xDagger + methodI x yData η := by
  rw [hy, methodI_def, map_add, ← methodI_def, ← methodI_def,
    methodI_eq_of_exact hexact rfl hx hinj]

/-- Method II (Natterer's dual least-squares projection):
`x_n^{II} = (P_{Y_n} K)^\dagger (P_{Y_n} y)` for a projected subspace `Y_n ≤ Y` such that
`P_{Y_n} K` has closed range. -/
@[nolint defsWithUnderscore]
noncomputable def methodII (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y) [Yn.HasOrthogonalProjection]
    (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y)) (y : Y) : X :=
  (Yn.starProjection ∘L K).moorePenrose hClosed (Yn.starProjection y)

theorem methodII_def (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y) [Yn.HasOrthogonalProjection]
    (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y)) (y : Y) :
    methodII K Yn hClosed y =
      (Yn.starProjection ∘L K).moorePenrose hClosed (Yn.starProjection y) := by rfl

/-- `methodII K Yn hClosed y` minimizes `‖P_{Y_n} K x - w_n‖` (`w_n = P_{Y_n} y`) over `z : X`. -/
theorem methodII_isLeastSquares (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y) [Yn.HasOrthogonalProjection]
    (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y)) (y : Y) (z : X) :
    ‖Yn.starProjection (K (methodII K Yn hClosed y)) - Yn.starProjection y‖ ≤
      ‖Yn.starProjection (K z) - Yn.starProjection y‖ :=
  (Yn.starProjection ∘L K).moorePenrose_isLeastSquares hClosed (Yn.starProjection y) z

/-- Every minimizer `x'` of `z ↦ ‖P_{Y_n} K z - P_{Y_n} y‖` satisfies
`‖methodII K Yn hClosed y‖ ≤ ‖x'‖`. -/
theorem norm_methodII_le_of_isLeastSquares (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [Yn.HasOrthogonalProjection] (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y))
    {x' : X} {y : Y} (hx' : ∀ z : X,
      ‖Yn.starProjection (K x') - Yn.starProjection y‖ ≤
        ‖Yn.starProjection (K z) - Yn.starProjection y‖) :
    ‖methodII K Yn hClosed y‖ ≤ ‖x'‖ :=
  (Yn.starProjection ∘L K).norm_moorePenrose_le_of_isLeastSquares hClosed hx'

/-- Characterization of `methodII K Yn hClosed y` as the unique minimum-norm solution of
`minimize ‖P_{Y_n} K x - P_{Y_n} y‖`. -/
theorem eq_methodII_iff_minNorm_leastSquares (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [Yn.HasOrthogonalProjection] (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y))
    (x' : X) (y : Y) :
    x' = methodII K Yn hClosed y ↔
      (∀ z : X,
        ‖Yn.starProjection (K x') - Yn.starProjection y‖ ≤
          ‖Yn.starProjection (K z) - Yn.starProjection y‖) ∧
        ∀ x'' : X,
          (∀ z : X,
            ‖Yn.starProjection (K x'') - Yn.starProjection y‖ ≤
              ‖Yn.starProjection (K z) - Yn.starProjection y‖) → ‖x'‖ ≤ ‖x''‖ := by
  refine ⟨?_, fun ⟨hx', hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨methodII_isLeastSquares K Yn hClosed y,
      fun _ hx'' ↦ norm_methodII_le_of_isLeastSquares K Yn hClosed hx''⟩
  · exact (Yn.starProjection ∘L K).eq_moorePenrose_of_isLeastSquares_of_norm_le hClosed hx'
      (hmin (methodII K Yn hClosed y) (methodII_isLeastSquares K Yn hClosed y))

/-- Unique existence of the minimum-norm solution of `minimize ‖P_{Y_n} K x - w_n‖` with
`w_n = P_{Y_n} y`. -/
theorem existsUnique_minNorm_dualLeastSquares (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [Yn.HasOrthogonalProjection] (hClosed : IsClosed ((Yn.starProjection ∘L K).range : Set Y))
    (y : Y) :
    ∃! x' : X,
      (∀ z : X,
        ‖Yn.starProjection (K x') - Yn.starProjection y‖ ≤
          ‖Yn.starProjection (K z) - Yn.starProjection y‖) ∧
        ∀ x'' : X,
          (∀ z : X,
            ‖Yn.starProjection (K x'') - Yn.starProjection y‖ ≤
              ‖Yn.starProjection (K z) - Yn.starProjection y‖) → ‖x'‖ ≤ ‖x''‖ :=
  (Yn.starProjection ∘L K).existsUnique_minNorm_leastSquares hClosed (Yn.starProjection y)

/-- Finite-dimensional specialization of Method II (`dim Y_n < ∞`). -/
@[nolint defsWithUnderscore]
noncomputable def methodIIFiniteDim (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [FiniteDimensional ℝ Yn] (y : Y) : X :=
  methodII K Yn (isClosed_range_starProjection_comp_of_finiteDimensional K Yn) y

theorem methodIIFiniteDim_def (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [FiniteDimensional ℝ Yn] (y : Y) :
    methodIIFiniteDim K Yn y =
      methodII K Yn (isClosed_range_starProjection_comp_of_finiteDimensional K Yn) y := by rfl

/-- Characterization of `methodIIFiniteDim K Yn y` as the unique minimum-norm solution of
`minimize ‖P_{Y_n} K x - P_{Y_n} y‖` for finite-dimensional `Y_n`. -/
theorem eq_methodIIFiniteDim_iff_minNorm_leastSquares (K : X →L[ℝ] Y) (Yn : Submodule ℝ Y)
    [FiniteDimensional ℝ Yn] (x' : X) (y : Y) :
    x' = methodIIFiniteDim K Yn y ↔
      (∀ z : X,
        ‖Yn.starProjection (K x') - Yn.starProjection y‖ ≤
          ‖Yn.starProjection (K z) - Yn.starProjection y‖) ∧
        ∀ x'' : X,
          (∀ z : X,
            ‖Yn.starProjection (K x'') - Yn.starProjection y‖ ≤
              ‖Yn.starProjection (K z) - Yn.starProjection y‖) → ‖x'‖ ≤ ‖x''‖ :=
  eq_methodII_iff_minNorm_leastSquares K Yn
    (isClosed_range_starProjection_comp_of_finiteDimensional K Yn) x' y

/-- Data-span specialization of Method II with `Y_n = colSpan yData = span{y_1, ..., y_n}`. -/
@[nolint defsWithUnderscore]
noncomputable def methodIIDataSpan {n : ℕ} (K : X →L[ℝ] Y) (yData : Fin n → Y) (y : Y) : X :=
  methodIIFiniteDim K (colSpan yData) y

theorem methodIIDataSpan_def {n : ℕ} (K : X →L[ℝ] Y) (yData : Fin n → Y) (y : Y) :
    methodIIDataSpan K yData y = methodIIFiniteDim K (colSpan yData) y := by rfl

/-- Characterization of `methodIIDataSpan K yData y` as the unique minimum-norm solution of
`minimize ‖P_{colSpan yData} K x - P_{colSpan yData} y‖`. -/
theorem eq_methodIIDataSpan_iff_minNorm_leastSquares {n : ℕ} (K : X →L[ℝ] Y)
    (yData : Fin n → Y) (x' : X) (y : Y) :
    x' = methodIIDataSpan K yData y ↔
      (∀ z : X,
        ‖(colSpan yData).starProjection (K x') - (colSpan yData).starProjection y‖ ≤
          ‖(colSpan yData).starProjection (K z) - (colSpan yData).starProjection y‖) ∧
        ∀ x'' : X,
          (∀ z : X,
            ‖(colSpan yData).starProjection (K x'') - (colSpan yData).starProjection y‖ ≤
              ‖(colSpan yData).starProjection (K z) - (colSpan yData).starProjection y‖) →
            ‖x'‖ ≤ ‖x''‖ :=
  eq_methodIIFiniteDim_iff_minNorm_leastSquares K (colSpan yData) x' y

end ProjectionMethods

end Papers.arxiv_2508_07709
