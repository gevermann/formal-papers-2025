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

public import Papers.arxiv_2508_07709.Defs

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras

/-!
# Setting of Data-Driven Regularization by Projection

This module formalizes the sample-subspace geometry and the Hilbert–Schmidt least-squares
functional `Φ(Z)` from Section 2 (`Setting`, `\label{Sec:Setting}`) of Martin Hanke and Otmar
Scherzer, *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`), over
arbitrary (possibly infinite-dimensional) complete real Hilbert spaces `X` and `Y`:

1. **Sample prefixes, nested trial subspaces, and synthesis/analysis quasimatrices**:
   nested trial subspaces `X_n = colSpan (samplePrefix n seq)` (`colSpan_samplePrefix_zero`,
   `mem_colSpan_samplePrefix_of_lt`, `colSpan_samplePrefix_mono`), action of `X_n = synthesisCLM x`
   on standard Euclidean basis vectors (`synthesisCLM_single`, `synthesisCLM_single_one`) and of
   `X_n^*` via inner products (`adjoint_synthesisCLM_apply`), `range_synthesisCLM`,
   `finrank_colSpan_le`, and `antitone_singularVal_canonicalCompactSVD`.
2. **Hilbert–Schmidt residual functional `Φ(Z)` and unique minimizer `Z_n`**:
   column-sum identity for `‖Y_n - K X_n‖_{HS}^2` (`residual_synthesisCLM_single`,
   `residual_svd_single`, `sum_norm_residual_sq_eq_hilbertSchmidtNorm_sq`,
   `sum_norm_residual_sq_eq_hilbertSchmidtNorm_svd_sq`), noisy residual bounds
   (`hilbertSchmidtNorm_residual_le_of_noisy`, `two_hilbertSchmidtNorm_residual_le_of_noisy`),
   objective `CompactSVD.phiFunctional`, unitary block-concatenation invariance
   `‖(Y_n - Z Λ Ξ*)[Ξ Ξ']‖_{HS}^2 = Φ(Z)^2`
   (`CompactSVD.phiFunctional_sq_eq_hilbertSchmidtNorm_concat`),
   Pythagorean splittings (`CompactSVD.phiFunctional_sq_eq_add_starProjection`,
   `CompactSVD.phiFunctional_sq_eq_add_compl`), and strict uniqueness of `Z_n = Y_n Ξ Λ⁻¹`
   (`CompactSVD.minimizerZ`, `CompactSVD.phiFunctional_le_minimizerZ_iff`,
   `CompactSVD.existsUnique_minimizer_phiFunctional`).

## Source correspondence

`HanSch25.tex` (`arXiv:2508.07709v1`, Section 2, `\label{Sec:Setting}`):

* `\label{eq:op}` and `\label{eq:noisy}`: linear equation `K x = y` and training noise bound
  `‖y_k - K x_k‖ ≤ δ` (`hilbertSchmidtNorm_residual_le_of_noisy`,
  `two_hilbertSchmidtNorm_residual_le_of_noisy`).
* `\label{eq:Xn}` and `\label{eq:SVD}`: nested spans `X_n`, synthesis/adjoint operators `X_n`,
  `X_n^*`, and canonical sorted compact SVD (`colSpan_samplePrefix_mono`, `synthesisCLM_single_one`,
  `adjoint_synthesisCLM_apply`, `range_synthesisCLM`, `finrank_colSpan_le`,
  `antitone_singularVal_canonicalCompactSVD`).
* `\label{eq:YandZ}` and `\label{eq:Phi}`: data quasimatrix `Y_n`, residual columns, and
  functional `Φ(Z) = ‖Y_n - Z Λ Ξ*‖_{HS}` (`residual_synthesisCLM_single`,
  `sum_norm_residual_sq_eq_hilbertSchmidtNorm_sq`, `CompactSVD.phiFunctional`,
  `CompactSVD.phiFunctional_comp_leftCLM`).
* `\label{eq:Phi2}` and `\label{eq:Zn}`: unitary block concatenation `[Ξ Ξ']`, Pythagorean
  splitting `Φ(Z)^2 = ‖Y_n Ξ - Z Λ‖_{HS}^2 + ‖Y_n Ξ'‖_{HS}^2`, and unique minimizer
  `Z_n = Y_n Ξ Λ⁻¹` (`CompactSVD.exists_orthonormal_orthogonal_rightVec`,
  `CompactSVD.phiFunctional_sq_eq_hilbertSchmidtNorm_concat`,
  `CompactSVD.phiFunctional_sq_eq_add_starProjection`, `CompactSVD.phiFunctional_sq_eq_add_compl`,
  `CompactSVD.minimizerZ`, `CompactSVD.phiFunctional_le_minimizerZ_iff`,
  `CompactSVD.existsUnique_minimizer_phiFunctional`).
-/

public section

open HilbertQuasimatrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Sample Prefixes, Nested Trial Subspaces, and Synthesis/Analysis Operators -/

section SampleSubspaces

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- For `n = 0`, the sample subspace `colSpan (samplePrefix 0 seq)` is trivial. -/
@[simp]
theorem colSpan_samplePrefix_zero (seq : ℕ → X) : colSpan (samplePrefix 0 seq) = ⊥ := by
  rw [colSpan_def, Set.range_eq_empty, Submodule.span_empty]

/-- Every element `seq m` with `m < n` lies in `colSpan (samplePrefix n seq)`. -/
theorem mem_colSpan_samplePrefix_of_lt {m n : ℕ} (seq : ℕ → X) (h : m < n) :
    seq m ∈ colSpan (samplePrefix n seq) := by
  rw [← samplePrefix_apply n seq ⟨m, h⟩]
  exact mem_colSpan_self (samplePrefix n seq) ⟨m, h⟩

/-- The finite-dimensional sample subspaces `X_n = colSpan (samplePrefix n seq)` are monotone in
the sample size `n`. -/
theorem colSpan_samplePrefix_mono (seq : ℕ → X) :
    Monotone fun n ↦ colSpan (samplePrefix n seq) := by
  intro m n hmn
  dsimp only
  rw [colSpan_def, colSpan_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE hmn i, by simp⟩

/-- Applying the synthesis operator `X_n` to `c • e_k` scales the `k`-th column `x k` by `c`. -/
theorem synthesisCLM_single {n : ℕ} (x : Fin n → X) (k : Fin n) (c : ℝ) :
    synthesisCLM x (EuclideanSpace.single k c) = c • x k := by
  rw [synthesisCLM_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Applying `X_n = synthesisCLM x` to the `k`-th standard Euclidean basis vector returns `x k`. -/
theorem synthesisCLM_single_one {n : ℕ} (x : Fin n → X) (k : Fin n) :
    synthesisCLM x (EuclideanSpace.single k 1) = x k := by
  rw [synthesisCLM_single, one_smul]

/-- The algebraic range of `synthesisCLM x` equals `colSpan x`. -/
theorem range_synthesisCLM {n : ℕ} (x : Fin n → X) : (synthesisCLM x).range = colSpan x :=
  (colSpan_eq_range_synthesisCLM x).symm

/-- The dimension `p = finrank ℝ (colSpan x)` of the sample subspace is at most `n`. -/
theorem finrank_colSpan_le {n : ℕ} (x : Fin n → X) : Module.finrank ℝ (colSpan x) ≤ n := by
  rw [colSpan_def]
  exact (finrank_range_le_card (R := ℝ) x).trans_eq (Fintype.card_fin n)

/-- The singular values of `canonicalCompactSVD x` are arranged in nonincreasing (`Antitone`)
order. -/
theorem antitone_singularVal_canonicalCompactSVD {n : ℕ} (x : Fin n → X) :
    Antitone (canonicalCompactSVD x).singularVal :=
  HilbertQuasimatrix.antitone_singularVal_canonicalCompactSVD x

/-- Coordinate formula `(X_n^* u)_k = ⟪u, x_k⟫_ℝ` for the adjoint of `synthesisCLM x`. -/
@[simp]
theorem adjoint_synthesisCLM_apply [CompleteSpace X] {n : ℕ} (x : Fin n → X) (u : X) (k : Fin n) :
    (synthesisCLM x).adjoint u k = ⟪u, x k⟫_ℝ := by
  rw [adjoint_synthesisCLM, analysisCLM_apply, real_inner_comm]

end SampleSubspaces

/-! ### 2. Hilbert–Schmidt Residual Functional `Φ(Z)` and Unique Minimizer `Z_n` -/

section ResidualNormSum

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Evaluating `Y_n - K X_n` at the `k`-th Cartesian basis vector `e_k` yields `y_k - K x_k`. -/
theorem residual_synthesisCLM_single {n : ℕ} (x : Fin n → X) (yData : Fin n → Y)
    (K : X →L[ℝ] Y) (k : Fin n) :
    (synthesisCLM yData - K ∘L synthesisCLM x) (EuclideanSpace.single k 1) = yData k - K (x k) := by
  rw [sub_apply, ContinuousLinearMap.comp_apply, synthesisCLM_single_one, synthesisCLM_single_one]

/-- Evaluating `Y_n - K U_n Λ Ξ*` at `e_k` yields `y_k - K x_k`. -/
theorem residual_svd_single {n : ℕ} {x : Fin n → X} (S : CompactSVD x) (yData : Fin n → Y)
    (K : X →L[ℝ] Y) (k : Fin n) :
    (synthesisCLM yData - K ∘L S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint)
        (EuclideanSpace.single k 1) = yData k - K (x k) := by
  rw [← S.decomp_clm]; exact residual_synthesisCLM_single x yData K k

section CompleteY

variable [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma hilbertSchmidtEnergy_euclidean_ne_top {m : ℕ} {ι : Type*}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] Y) (b : HilbertBasis ι ℝ (EuclideanSpace ℝ (Fin m))) :
    T.hilbertSchmidtEnergy b ≠ ⊤ := by
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toHilbertBasis
  rw [T.hilbertSchmidtEnergy_indep b e, ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.pow_lt_top eNorm_lt_top).ne

omit [CompleteSpace Y] in
private lemma hilbertSchmidtNorm_sq_eq_sum_single {m : ℕ} (T : EuclideanSpace ℝ (Fin m) →L[ℝ] Y) :
    T.hilbertSchmidtNorm ^ 2 = ∑ k : Fin m, ‖T (EuclideanSpace.single k 1)‖ ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toHilbertBasis
  rw [T.sq_hilbertSchmidtNorm e, ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_pow, toReal_eNorm, OrthonormalBasis.coe_toHilbertBasis,
    EuclideanSpace.basisFun_apply]

/-- `∑_{k=1}^n ‖y_k - K x_k‖^2` equals the squared Hilbert–Schmidt norm `‖Y_n - K X_n‖_{HS}^2`. -/
theorem sum_norm_residual_sq_eq_hilbertSchmidtNorm_sq {n : ℕ} (x : Fin n → X)
    (yData : Fin n → Y) (K : X →L[ℝ] Y) :
    ∑ k : Fin n, ‖yData k - K (x k)‖ ^ 2 =
      (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm ^ 2 := by
  let _ := ‹CompleteSpace Y›
  rw [hilbertSchmidtNorm_sq_eq_sum_single]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [residual_synthesisCLM_single]

/-- Compact-SVD form `∑_{k=1}^n ‖y_k - K x_k‖^2 = ‖Y_n - K U_n Λ Ξ*‖_{HS}^2`. -/
theorem sum_norm_residual_sq_eq_hilbertSchmidtNorm_svd_sq {n : ℕ} {x : Fin n → X}
    (S : CompactSVD x) (yData : Fin n → Y) (K : X →L[ℝ] Y) :
    ∑ k : Fin n, ‖yData k - K (x k)‖ ^ 2 =
      (synthesisCLM yData - K ∘L S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint).hilbertSchmidtNorm
        ^ 2 := by
  rw [← S.decomp_clm]; exact sum_norm_residual_sq_eq_hilbertSchmidtNorm_sq x yData K

/-- Under `‖y_k - K x_k‖ ≤ δ` (`0 ≤ δ`), `‖Y_n - K X_n‖_{HS} ≤ √n δ`. -/
theorem hilbertSchmidtNorm_residual_le_of_noisy {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    {K : X →L[ℝ] Y} {δ : ℝ} (hδ : 0 ≤ δ) (hnoisy : ∀ k, ‖yData k - K (x k)‖ ≤ δ) :
    (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm ≤ Real.sqrt n * δ := by
  have hsq :
      (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm ^ 2 ≤
        (Real.sqrt n * δ) ^ 2 := by
    rw [← sum_norm_residual_sq_eq_hilbertSchmidtNorm_sq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      ∑ k : Fin n, ‖yData k - K (x k)‖ ^ 2
        ≤ ∑ _ : Fin n, δ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hnoisy k) 2
      _ = (n : ℝ) * δ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) hδ)

/-- Doubled training-residual bound `2 ‖Y_n - K X_n‖_{HS} ≤ 2 √n δ` under `‖y_k - K x_k‖ ≤ δ`
(`0 ≤ δ`). -/
theorem two_hilbertSchmidtNorm_residual_le_of_noisy {n : ℕ} {x : Fin n → X} {yData : Fin n → Y}
    {K : X →L[ℝ] Y} {δ : ℝ} (hδ : 0 ≤ δ) (hnoisy : ∀ k, ‖yData k - K (x k)‖ ≤ δ) :
    2 * (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm ≤ 2 * Real.sqrt n * δ := by
  linarith [hilbertSchmidtNorm_residual_le_of_noisy hδ hnoisy]

end CompleteY

end ResidualNormSum

namespace CompactSVD

section PhiDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {n : ℕ} {x : Fin n → X} (S : CompactSVD x)

/-- Hilbert–Schmidt objective functional `Φ(Z) = ‖Y_n - Z Λ Ξ*‖_{HS}`. -/
noncomputable def phiFunctional (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) : ℝ :=
  (synthesisCLM yData - Z ∘L S.diagCLM ∘L S.rightCLM.adjoint).hilbertSchmidtNorm

theorem phiFunctional_def (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    S.phiFunctional yData Z =
      (synthesisCLM yData - Z ∘L S.diagCLM ∘L S.rightCLM.adjoint).hilbertSchmidtNorm := by rfl

theorem phiFunctional_nonneg (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    0 ≤ S.phiFunctional yData Z :=
  ContinuousLinearMap.hilbertSchmidtNorm_nonneg _

/-- Evaluating `Φ` at `Z = K U_n` recovers `‖Y_n - K X_n‖_{HS}`. -/
theorem phiFunctional_comp_leftCLM (yData : Fin n → Y) (K : X →L[ℝ] Y) :
    S.phiFunctional yData (K ∘L S.leftCLM) =
      (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm := by
  rw [phiFunctional_def, S.decomp_clm, ContinuousLinearMap.comp_assoc]

/-- Identity `2 Φ(K U_n) = 2 ‖Y_n - K X_n‖_{HS}`. -/
theorem two_phiFunctional_comp_leftCLM (yData : Fin n → Y) (K : X →L[ℝ] Y) :
    2 * S.phiFunctional yData (K ∘L S.leftCLM) =
      2 * (synthesisCLM yData - K ∘L synthesisCLM x).hilbertSchmidtNorm := by
  rw [S.phiFunctional_comp_leftCLM]

/-- Unique minimizer `Z_n = Y_n Ξ Λ⁻¹` of `Φ(Z) = ‖Y_n - Z Λ Ξ*‖_{HS}`. -/
noncomputable def minimizerZ (yData : Fin n → Y) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y :=
  synthesisCLM yData ∘L S.rightCLM ∘L S.invDiagCLM

theorem minimizerZ_def (yData : Fin n → Y) :
    S.minimizerZ yData = synthesisCLM yData ∘L S.rightCLM ∘L S.invDiagCLM := by rfl

@[simp]
theorem minimizerZ_comp_diagCLM (yData : Fin n → Y) :
    S.minimizerZ yData ∘L S.diagCLM = synthesisCLM yData ∘L S.rightCLM := by
  rw [minimizerZ_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    S.invDiagCLM_comp_diagCLM, ContinuousLinearMap.comp_id]

private lemma finrank_orthogonal_colSpan_rightVec :
    Module.finrank ℝ (colSpan S.rightVec)ᗮ = n - Module.finrank ℝ (colSpan x) := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (colSpan S.rightVec)
  have hW : Module.finrank ℝ (colSpan S.rightVec) = Module.finrank ℝ (colSpan x) := by
    rw [colSpan_def, finrank_span_eq_card S.orthonormal_rightVec.linearIndependent,
      Fintype.card_fin]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  omega

private lemma colSpan_eq_orthogonal_of_orthonormal
    {ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n)}
    (hOrth : Orthonormal ℝ ξCompl) (hMem : ∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ) :
    colSpan ξCompl = (colSpan S.rightVec)ᗮ := by
  have hle : colSpan ξCompl ≤ (colSpan S.rightVec)ᗮ := by
    rw [colSpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hMem j
  have hfin : Module.finrank ℝ (colSpan ξCompl) = Module.finrank ℝ (colSpan S.rightVec)ᗮ := by
    rw [colSpan_def, finrank_span_eq_card hOrth.linearIndependent, Fintype.card_fin,
      S.finrank_orthogonal_colSpan_rightVec]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- Existence of an orthonormal basis `ξCompl : Fin (n - p) → ℝ^n` of `(colSpan S.rightVec)ᗮ`
forming the complementary orthonormal block `Ξ'` in `[Ξ Ξ']`. -/
theorem exists_orthonormal_orthogonal_rightVec :
    ∃ ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ ξCompl ∧ (∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ) ∧
        colSpan ξCompl = (colSpan S.rightVec)ᗮ := by
  let b := (stdOrthonormalBasis ℝ (colSpan S.rightVec)ᗮ).reindex
    (finCongr S.finrank_orthogonal_colSpan_rightVec)
  let ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (b j : EuclideanSpace ℝ (Fin n))
  have hOrth : Orthonormal ℝ ξCompl := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [← Submodule.coe_inner]; exact orthonormal_iff_ite.mp b.orthonormal i j
  have hMem : ∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ := fun j ↦ (b j).2
  exact ⟨ξCompl, hOrth, hMem, S.colSpan_eq_orthogonal_of_orthonormal hOrth hMem⟩

end PhiDefs

section PhiMinimizerHelpers

private lemma starProjection_congr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  ext u
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((SetLike.ext_iff.mp h _).mpr (Submodule.starProjection_apply_mem V u)) fun w hw ↦ ?_
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero u w ((SetLike.ext_iff.mp h w).mp hw)

private lemma analysisCLM_comp_synthesisCLM_of_orthonormal {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Q : ι → H}
    (hQ : Orthonormal ℝ Q) :
    analysisCLM Q ∘L synthesisCLM Q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  classical
  rw [analysisCLM_comp_synthesisCLM, (orthonormal_iff_gramMatrix_eq_one Q).mp hQ, map_one]; rfl

private lemma isometry_synthesisCLM_of_orthonormal {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Q : ι → H}
    (hQ : Orthonormal ℝ Q) : Isometry (synthesisCLM Q) := by
  refine (synthesisCLM Q).isometry_iff_adjoint_comp_self.mpr ?_
  rw [adjoint_synthesisCLM]
  exact analysisCLM_comp_synthesisCLM_of_orthonormal hQ

end PhiMinimizerHelpers

section PhiMinimizer

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {n : ℕ} {x : Fin n → X} (S : CompactSVD x)

private lemma orthonormal_concat_rightVec
    {ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n)}
    (hOrth : Orthonormal ℝ ξCompl) (hMem : ∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ) :
    Orthonormal ℝ (Fin.append S.rightVec ξCompl ∘ finSumFinEquiv) := by
  refine orthonormal_iff_ite.mpr fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left, Sum.inl.injEq]
    exact orthonormal_iff_ite.mp S.orthonormal_rightVec i j
  · simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left,
      finSumFinEquiv_apply_right, Fin.append_right, reduceCtorEq, ↓reduceIte]
    exact Submodule.inner_right_of_mem_orthogonal (mem_colSpan_self S.rightVec i) (hMem j)
  · simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right,
      finSumFinEquiv_apply_left, Fin.append_left, reduceCtorEq, ↓reduceIte]
    exact Submodule.inner_left_of_mem_orthogonal (mem_colSpan_self S.rightVec j) (hMem i)
  · simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right, Sum.inr.injEq]
    exact orthonormal_iff_ite.mp hOrth i j

/-- Unitary-invariance step in `\label{eq:Phi2}`: right-multiplying `Y_n - Z Λ Ξ*` by the
orthogonal block matrix `[Ξ Ξ']` preserves its squared Hilbert–Schmidt norm. -/
theorem phiFunctional_sq_eq_hilbertSchmidtNorm_concat (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y)
    {ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n)}
    (hOrth : Orthonormal ℝ ξCompl) (hMem : ∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ) :
    (S.phiFunctional yData Z) ^ 2 =
      ((synthesisCLM yData - Z ∘L S.diagCLM ∘L S.rightCLM.adjoint) ∘L
        synthesisCLM (Fin.append S.rightVec ξCompl ∘ finSumFinEquiv)).hilbertSchmidtNorm ^ 2 := by
  let Q := Fin.append S.rightVec ξCompl ∘ finSumFinEquiv
  have hQ_orth : Orthonormal ℝ Q := S.orthonormal_concat_rightVec hOrth hMem
  have hQ_span : colSpan Q = ⊤ := by
    rw [colSpan_def]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hQ_orth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, finrank_euclideanSpace_fin]
    exact Nat.add_sub_of_le (finrank_colSpan_le x)
  have hQ_proj :
      synthesisCLM Q ∘L (synthesisCLM Q).adjoint =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [adjoint_synthesisCLM, ← rangeProj_eq_synthesisCLM_comp_analysisCLM_of_orthonormal hQ_orth,
      rangeProj_def, starProjection_congr_eq hQ_span, Submodule.starProjection_top]
  have hQ_isom : Isometry (synthesisCLM Q) := isometry_synthesisCLM_of_orthonormal hQ_orth
  have hQ_coisom : ∀ u : EuclideanSpace ℝ (Fin n), ‖(synthesisCLM Q).adjoint u‖ = ‖u‖ := fun u ↦ by
    calc
      ‖(synthesisCLM Q).adjoint u‖ = ‖synthesisCLM Q ((synthesisCLM Q).adjoint u)‖ := by
        simpa using (hQ_isom.dist_eq ((synthesisCLM Q).adjoint u) 0).symm
      _ = ‖(synthesisCLM Q ∘L (synthesisCLM Q).adjoint) u‖ := rfl
      _ = ‖u‖ := by rw [hQ_proj, ContinuousLinearMap.id_apply]
  let _ := ‹CompleteSpace Y›
  rw [phiFunctional_def,
    ContinuousLinearMap.hilbertSchmidtNorm_comp_coisometry _ (synthesisCLM Q) hQ_coisom]

/-- Projector form of the Pythagorean identity:
`Φ(Z)^2 = ‖Y_n Ξ - Z Λ‖_{HS}^2 + ‖Y_n P_{(colSpan Ξ)ᗮ}‖_{HS}^2`. -/
theorem phiFunctional_sq_eq_add_starProjection (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    (S.phiFunctional yData Z) ^ 2 =
      (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm ^ 2 +
        (synthesisCLM yData ∘L (colSpan S.rightVec)ᗮ.starProjection).hilbertSchmidtNorm ^ 2 := by
  let T := synthesisCLM yData - Z ∘L S.diagCLM ∘L S.rightCLM.adjoint
  let W := colSpan S.rightVec
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis
  have hpyth := T.hilbertSchmidtEnergy_comp_starProjection_add_orthogonal e W
  have hsq :
      T.hilbertSchmidtNorm ^ 2 =
        (T ∘L W.starProjection).hilbertSchmidtNorm ^ 2 +
          (T ∘L Wᗮ.starProjection).hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm e, (T ∘L W.starProjection).sq_hilbertSchmidtNorm e,
      (T ∘L Wᗮ.starProjection).sq_hilbertSchmidtNorm e, ← hpyth,
      ENNReal.toReal_add (hilbertSchmidtEnergy_euclidean_ne_top _ e)
        (hilbertSchmidtEnergy_euclidean_ne_top _ e)]
  have hproj1 :
      (T ∘L W.starProjection).hilbertSchmidtNorm =
        (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm := by
    have hW : W.starProjection = S.rightCLM ∘L S.rightCLM.adjoint := by
      rw [← rangeProj_def, S.rightCLM_comp_adjoint_rightCLM]
    have hT1 :
        T ∘L W.starProjection =
          (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM) ∘L S.rightCLM.adjoint := by
      rw [hW, ← ContinuousLinearMap.comp_assoc]
      congr 1
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, S.adjoint_rightCLM_comp_rightCLM,
        ContinuousLinearMap.comp_id]
    rw [hT1]
    exact ContinuousLinearMap.hilbertSchmidtNorm_comp_coisometry _ S.rightCLM.adjoint fun u ↦ by
      rw [ContinuousLinearMap.adjoint_adjoint, S.norm_rightCLM_apply]
  have hproj2 : T ∘L Wᗮ.starProjection = synthesisCLM yData ∘L Wᗮ.starProjection := by
    have hzero : S.rightCLM.adjoint ∘L Wᗮ.starProjection = 0 := by
      have hrange : S.rightCLM.range = W := by
        rw [S.rightCLM_def]; exact range_synthesisCLM S.rightVec
      ext ξ : 1
      rw [ContinuousLinearMap.comp_apply, zero_apply,
        ← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ← S.rightCLM.orthogonal_range, hrange]
      exact Submodule.starProjection_apply_mem Wᗮ ξ
    simp [T, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hzero]
  rw [phiFunctional_def, hsq, hproj1, hproj2]

/-- Pythagorean decomposition `Φ(Z)^2 = ‖Y_n Ξ - Z Λ‖_{HS}^2 + ‖Y_n Ξ'‖_{HS}^2` for any
orthonormal `ξCompl : Fin (n - p) → ℝ^n` in `(colSpan S.rightVec)ᗮ`. -/
theorem phiFunctional_sq_eq_add_compl (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y)
    {ξCompl : Fin (n - Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n)}
    (hOrth : Orthonormal ℝ ξCompl) (hMem : ∀ j, ξCompl j ∈ (colSpan S.rightVec)ᗮ) :
    (S.phiFunctional yData Z) ^ 2 =
      (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm ^ 2 +
        (synthesisCLM yData ∘L synthesisCLM ξCompl).hilbertSchmidtNorm ^ 2 := by
  have hSpan := S.colSpan_eq_orthogonal_of_orthonormal hOrth hMem
  have hProj :
      (colSpan S.rightVec)ᗮ.starProjection =
        synthesisCLM ξCompl ∘L (synthesisCLM ξCompl).adjoint := by
    rw [← starProjection_congr_eq hSpan, ← rangeProj_def,
      rangeProj_eq_synthesisCLM_comp_analysisCLM_of_orthonormal hOrth, adjoint_synthesisCLM]
  have hIsom := isometry_synthesisCLM_of_orthonormal hOrth
  have hNorm :
      (synthesisCLM yData ∘L (colSpan S.rightVec)ᗮ.starProjection).hilbertSchmidtNorm =
        (synthesisCLM yData ∘L synthesisCLM ξCompl).hilbertSchmidtNorm := by
    rw [hProj, ← ContinuousLinearMap.comp_assoc]
    exact ContinuousLinearMap.hilbertSchmidtNorm_comp_coisometry _
      (synthesisCLM ξCompl).adjoint fun u ↦ by
        rw [ContinuousLinearMap.adjoint_adjoint]; simpa using hIsom.dist_eq u 0
  rw [S.phiFunctional_sq_eq_add_starProjection, hNorm]

/-- For every `Z`, `‖Y_n Ξ - Z Λ‖_{HS} ≤ Φ(Z)`. -/
theorem hilbertSchmidtNorm_synthesisCLM_comp_rightCLM_sub_le_phiFunctional (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm ≤
      S.phiFunctional yData Z := by
  refine le_of_sq_le_sq ?_ (S.phiFunctional_nonneg yData Z)
  rw [S.phiFunctional_sq_eq_add_starProjection]
  linarith [sq_nonneg
    (synthesisCLM yData ∘L (colSpan S.rightVec)ᗮ.starProjection).hilbertSchmidtNorm]

/-- Exact quadratic excess formula `Φ(Z)^2 = ‖Y_n Ξ - Z Λ‖_{HS}^2 + Φ(Z_n)^2`. -/
theorem phiFunctional_sq_eq_add_minimizerZ (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    (S.phiFunctional yData Z) ^ 2 =
      (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm ^ 2 +
        (S.phiFunctional yData (S.minimizerZ yData)) ^ 2 := by
  have hmin := S.phiFunctional_sq_eq_add_starProjection yData (S.minimizerZ yData)
  rw [S.minimizerZ_comp_diagCLM, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
    zero_pow two_ne_zero, zero_add] at hmin
  rw [S.phiFunctional_sq_eq_add_starProjection, ← hmin]

/-- `Z_n = S.minimizerZ yData` minimizes `Φ` over all `Z : ℝ^p →L[ℝ] Y`. -/
theorem phiFunctional_minimizerZ_le (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    S.phiFunctional yData (S.minimizerZ yData) ≤ S.phiFunctional yData Z := by
  refine le_of_sq_le_sq ?_ (S.phiFunctional_nonneg yData Z)
  rw [S.phiFunctional_sq_eq_add_minimizerZ yData Z]
  linarith [sq_nonneg (synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM).hilbertSchmidtNorm]

/-- Strict uniqueness of the minimizer `Z_n`: `Φ(Z) ≤ Φ(Z_n)` holds if and only if `Z = Z_n`. -/
theorem phiFunctional_le_minimizerZ_iff (yData : Fin n → Y)
    (Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y) :
    S.phiFunctional yData Z ≤ S.phiFunctional yData (S.minimizerZ yData) ↔
      Z = S.minimizerZ yData := by
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hsq_le := pow_le_pow_left₀ (S.phiFunctional_nonneg yData Z) hle 2
  have hpyth := S.phiFunctional_sq_eq_add_minimizerZ yData Z
  set D := synthesisCLM yData ∘L S.rightCLM - Z ∘L S.diagCLM
  have hD_sq : D.hilbertSchmidtNorm ^ 2 ≤ 0 := by linarith
  have hD_hs : D.hilbertSchmidtNorm = 0 := by
    nlinarith [D.hilbertSchmidtNorm_nonneg, sq_nonneg D.hilbertSchmidtNorm]
  let e := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ (colSpan x))) ℝ).toHilbertBasis
  have hD_zero : D = 0 := norm_le_zero_iff.mp <| by
    rw [← hD_hs]; exact D.norm_le_hilbertSchmidtNorm e (hilbertSchmidtEnergy_euclidean_ne_top D e)
  have hZD : synthesisCLM yData ∘L S.rightCLM = Z ∘L S.diagCLM := sub_eq_zero.mp hD_zero
  rw [← ContinuousLinearMap.comp_id Z, ← S.diagCLM_comp_invDiagCLM,
    ← ContinuousLinearMap.comp_assoc, ← hZD]
  rfl

/-- `Z_n = S.minimizerZ yData` is the unique global minimizer of `Φ`. -/
theorem existsUnique_minimizer_phiFunctional (yData : Fin n → Y) :
    ∃! Z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] Y,
      ∀ Z', S.phiFunctional yData Z ≤ S.phiFunctional yData Z' :=
  ⟨S.minimizerZ yData, S.phiFunctional_minimizerZ_le yData,
    fun Z hZ ↦ (S.phiFunctional_le_minimizerZ_iff yData Z).mp (hZ (S.minimizerZ yData))⟩

end PhiMinimizer

end CompactSVD

export CompactSVD (phiFunctional phiFunctional_def phiFunctional_comp_leftCLM
  minimizerZ minimizerZ_def)

end Papers.arxiv_2508_07709
