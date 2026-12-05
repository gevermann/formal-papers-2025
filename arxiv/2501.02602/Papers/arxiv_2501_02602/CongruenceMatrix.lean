module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Congruence, Optimal Pushforward Matrices, Schur Complements, and the Bures Metric

Matrix-analytic foundations for probabilistic frames and quadratic Wasserstein distances on
`Matrix (Fin n) (Fin n) ℝ`: congruence maps, Moore–Penrose optimal pushforward matrices,
range-projector compression on singular matrices, Olkin–Pukelsheim block Schur complements,
the Bures–Wasserstein metric space `Matrix.PosSemidefBures n` and its homeomorphism to the
standard norm topology, Frobenius and `ℓ²` operator-norm bounds, spectral bounds for transport
duals, and `Fin 2` counterexamples.

## Main declarations

- **Core operators & Bures distance**: `Matrix.congruenceMap`, `Matrix.congruenceMap_def`,
  `Matrix.optimalPushMatrix`, `Matrix.optimalPushMatrix_def`, `Matrix.optimalPushMatrix_of_posDef`,
  `Matrix.isHermitian_optimalPushMatrix`, `Matrix.transpose_optimalPushMatrix`,
  `Matrix.posSemidef_optimalPushMatrix`, `Matrix.posDef_optimalPushMatrix`,
  `Matrix.optimalPushMatrix_self`, `Matrix.optimalPushMatrix_smul_right`, `Matrix.frameBuresDist`,
  `Matrix.frameBuresDist_def`, `Matrix.frameBuresDist_eq_sqrt_gaussianWassersteinSq`,
  `Matrix.frameBuresDist_sq_eq_gaussianWassersteinSq`, `Matrix.frameBuresDist_sq`.
- **Congruence equivalences & singular compression**: `Matrix.optimalPushMatrix_mul_mul_self`,
  `Matrix.congruenceMap_optimalPushMatrix`, `Matrix.optimalPushMatrix_mul_self_mul_of_posDef`,
  `Matrix.congruencePosSemidefEquiv`, `Matrix.congruencePosDefEquiv`,
  `Matrix.optimalPushMatrix_inv`, `Matrix.optimalPushMatrix_mul_optimalPushMatrix`,
  `Matrix.optimalPushMatrix_mul_self_mul`.
- **Olkin–Pukelsheim Schur complements**: `Matrix.posSemidef_fromBlocks_iff_schur_right`,
  `Matrix.posSemidef_fromBlocks_iff_schur_left`, `Matrix.posSemidef_fromBlocks_iff_inv_sub_left`,
  `Matrix.posSemidef_fromBlocks_iff_inv_sub_right`, `Matrix.eq_transpose_mul_mul_iff_inv_eq`,
  `Matrix.posSemidef_fromBlocks_graph`, `Matrix.not_posDef_fromBlocks_graph`.
- **Metric space, norm bounds, continuity & spectral bounds**: `Matrix.frameBuresDist_nonneg`,
  `Matrix.frameBuresDist_self`, `Matrix.frameBuresDist_comm`, `Matrix.frameBuresDist_eq_zero_iff`,
  `Matrix.frameBuresDist_triangle`, `Matrix.frameBuresDist_sq_eq_trace_symm`,
  `Matrix.frameBuresDist_sq_eq_trace_optimalPushMatrix`,
  `Matrix.frameBuresDist_sq_eq_trace_one_sub_sq`, `Matrix.PosSemidefBures`,
  `Matrix.frameBuresDist_le_frobenius_sqrt_sub`,
  `Matrix.frameBuresDist_eq_frobenius_sqrt_sub_of_commute`,
  `Matrix.l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute`,
  `Matrix.l2_opNorm_sqrt_sub_sq_le_l2_opNorm_sub`,
  `Matrix.l2_opNorm_sub_le_add_sqrt_trace_mul_frameBuresDist`, `Matrix.posSemidefBuresHomeomorph`,
  `Matrix.isOpen_posDef_subtype`, `Matrix.isOpen_posDef_posSemidefBures`,
  `Matrix.continuousOn_optimalPushMatrix`, `Matrix.spectrum_mul_eq_spectrum_sqrt_conj`,
  `Matrix.one_le_of_mem_spectrum_sqrt_conj`, `Matrix.one_le_of_mem_spectrum_mul`,
  `Matrix.exists_one_lt_spectrum_of_ne_inv`,
  `Matrix.exists_posDef_bures_unsquared_not_metric_finTwo`,
  `Matrix.exists_posDef_frameBuresDist_lt_l2OpNorm_sqrt_sub_finTwo`.

## Source correspondence

- `arXiv:2501.02602` (`Wasserstein2.tex`):
  - Lines `172–188` (`\label{thm_main_1_Wasserstein_dist}`, `\label{AST}`):
    `optimalPushMatrix`, `optimalPushMatrix_of_posDef`, `frameBuresDist_sq_eq_trace_one_sub_sq`.
  - Lines `191–211`, `948–1000` (`\label{prop_metric_equivalence}`,
    `\label{prop_eq_w_dist_symmetric}`, `\label{prop_eq_metric_norm_equivalence}`):
    `frameBuresDist`, `PosSemidefBures`, `posSemidefBuresHomeomorph`, `isOpen_posDef_subtype`,
    `isOpen_posDef_posSemidefBures`, trace identities, and repaired Frobenius and operator-norm
    bounds.
  - Lines `523–540` (`\label{prop_A_is_inverse}`): `congruenceMap`, `congruencePosSemidefEquiv`,
    `congruencePosDefEquiv`, `optimalPushMatrix_inv`.
  - Lines `548–567` (`\label{Lemma:A_properties}`, `\label{lemma:push}`):
    `optimalPushMatrix_mul_self_mul`.
  - Lines `767–818` (`\label{block-matrix}`, `\label{olkin_pukelsheim_semd_condition}`, Remark):
    `posSemidef_fromBlocks_iff_schur_right` through `not_posDef_fromBlocks_graph`.
  - Lines `1157–1175` (Section 5 transport-dual spectral bounds):
    `spectrum_mul_eq_spectrum_sqrt_conj` through `exists_one_lt_spectrum_of_ne_inv`.

## Formalization notes

- Display `\label{prop_eq_w_dist_symmetric}` (`Wasserstein2.tex:195`) and lines `990, 993` omit the
  exponent `2` on `d_W(S, T)`; the unsquared trace expression neither equals `d_W` nor satisfies
  the triangle inequality on `Fin 2` (`Matrix.exists_posDef_bures_unsquared_not_metric_finTwo`).
- The lower bound `‖S^{1/2} - T^{1/2}‖_{op} ≤ d_W(S, T)` in
  `\label{prop_eq_metric_norm_equivalence}` (`Wasserstein2.tex:199`) holds when `S` and `T` commute
  (`Matrix.l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute`), but fails for non-commuting
  positive-definite `2 × 2` matrices
  (`Matrix.exists_posDef_frameBuresDist_lt_l2OpNorm_sqrt_sub_finTwo`); the general operator-norm
  chain `‖S^{1/2} - T^{1/2}‖_{op}^2 ≤ ‖S - T‖_{op} ≤ (√(tr S) + √(tr T)) d_W(S, T)` still yields
  topological equivalence (`Matrix.posSemidefBuresHomeomorph`).
-/

@[expose] public section

noncomputable section

open Filter _root_.Matrix ProbabilityTheory Ring Set Topology
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace Matrix

variable {n : ℕ}

/-! ### 1. Core Matrix Operators and Bures–Wasserstein Distance -/

/-- Matrix congruence operator `C_S(M) = M * S * Mᵀ`. -/
def congruenceMap (S M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := M * S * Mᵀ

/-- Definitional expansion of `Matrix.congruenceMap`. -/
theorem congruenceMap_def (S M : Matrix (Fin n) (Fin n) ℝ) : congruenceMap S M = M * S * Mᵀ := rfl

@[simp, grind =]
theorem congruenceMap_one_right (S : Matrix (Fin n) (Fin n) ℝ) : congruenceMap S 1 = S := by
  simp [congruenceMap]

@[simp, grind =]
theorem congruenceMap_zero_left (M : Matrix (Fin n) (Fin n) ℝ) : congruenceMap 0 M = 0 := by
  simp [congruenceMap]

@[simp, grind =]
theorem congruenceMap_zero_right (S : Matrix (Fin n) (Fin n) ℝ) : congruenceMap S 0 = 0 := by
  simp [congruenceMap]

/-- Composition law `C_S(M * N) = C_{C_S(N)}(M)` for `Matrix.congruenceMap`. -/
theorem congruenceMap_mul (S M N : Matrix (Fin n) (Fin n) ℝ) :
    congruenceMap S (M * N) = congruenceMap (congruenceMap S N) M := by
  simp only [congruenceMap, transpose_mul, Matrix.mul_assoc]

/-- For a symmetric matrix `M`, `congruenceMap S M = M * S * M`. -/
theorem congruenceMap_of_isHermitian (S : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    congruenceMap S M = M * S * M := by
  rw [congruenceMap, show Mᵀ = M by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq]

/-- Congruence preserves positive-semidefiniteness for every matrix `M`. -/
theorem posSemidef_congruenceMap {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin n) (Fin n) ℝ) : (congruenceMap S M).PosSemidef := by
  simpa only [congruenceMap, conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same M

/-- Congruence by an invertible matrix preserves positive-definiteness. -/
theorem posDef_congruenceMap {S M : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hM : IsUnit M) :
    (congruenceMap S M).PosDef := by
  have hstar : (star Mᵀ : Matrix (Fin n) (Fin n) ℝ) = M := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have hu : IsUnit Mᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  rw [congruenceMap, ← hstar]
  exact (IsUnit.posDef_star_left_conjugate_iff hu).mpr hS

/-- Optimal linear pushforward matrix
`A(S, T) = (S^{1/2})⁺ * (S^{1/2} * T * S^{1/2})^{1/2} * (S^{1/2})⁺`, defined uniformly for both
positive-definite and singular positive-semidefinite `S` via `Matrix.covariancePseudoInverse`. -/
def optimalPushMatrix (S T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt S).covariancePseudoInverse * CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) *
    (CFC.sqrt S).covariancePseudoInverse

/-- Definitional expansion of `Matrix.optimalPushMatrix`. -/
theorem optimalPushMatrix_def (S T : Matrix (Fin n) (Fin n) ℝ) :
    optimalPushMatrix S T =
      (CFC.sqrt S).covariancePseudoInverse * CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) *
        (CFC.sqrt S).covariancePseudoInverse := rfl

private lemma posDef_cfc_sqrt {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_isUnit.mpr
    (hS.isStrictlyPositive.isUnit_cfcSqrt S)

/-- When `S` is positive definite, `optimalPushMatrix` uses the inverse `(CFC.sqrt S)⁻¹`. -/
theorem optimalPushMatrix_of_posDef {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    optimalPushMatrix S T =
      (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
  rw [optimalPushMatrix, covariancePseudoInverse_of_posDef (posDef_cfc_sqrt hS)]

private lemma optimalPushMatrix_eq_geometricMean {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    optimalPushMatrix S T = TauCeti.geometricMean S⁻¹ʳ T := by
  rw [optimalPushMatrix_of_posDef hS, hS.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- `Matrix.optimalPushMatrix S T` is symmetric for all `S` and `T`. -/
theorem isHermitian_optimalPushMatrix (S T : Matrix (Fin n) (Fin n) ℝ) :
    (optimalPushMatrix S T).IsHermitian := by
  have hX := (posSemidef_covariancePseudoInverse (CFC.sqrt S)).isHermitian
  have hY := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.sqrt S * T * CFC.sqrt S))).isHermitian
  simpa only [optimalPushMatrix, hX.eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt S).covariancePseudoInverse hY

@[simp, grind =]
theorem transpose_optimalPushMatrix (S T : Matrix (Fin n) (Fin n) ℝ) :
    (optimalPushMatrix S T)ᵀ = optimalPushMatrix S T := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_optimalPushMatrix S T).eq

private lemma posSemidef_sqrt_conj (S : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) : (CFC.sqrt S * T * CFC.sqrt S).PosSemidef := by
  simpa only [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq] using
    hT.conjTranspose_mul_mul_same (CFC.sqrt S)

/-- For any `S` and positive-semidefinite `T`, `optimalPushMatrix S T` is positive semidefinite. -/
theorem posSemidef_optimalPushMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    (optimalPushMatrix S T).PosSemidef := by
  have hmid : (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).PosSemidef := by
    rw [cfc_sqrt_eq_cfc_real_sqrt (posSemidef_sqrt_conj S hT), ← nonneg_iff_posSemidef]
    exact cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  simpa only [optimalPushMatrix,
    (posSemidef_covariancePseudoInverse (CFC.sqrt S)).isHermitian.eq] using
    hmid.mul_mul_conjTranspose_same (CFC.sqrt S).covariancePseudoInverse

/-- For positive-definite `S` and `T`, `optimalPushMatrix S T` is positive definite. -/
theorem posDef_optimalPushMatrix {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) : (optimalPushMatrix S T).PosDef := by
  rw [optimalPushMatrix_eq_geometricMean hS]; exact hS.posDef_geometricMean_ringInverse hT

/-- For positive-definite `S`, `optimalPushMatrix S S = 1`. -/
@[simp, grind =]
theorem optimalPushMatrix_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    optimalPushMatrix S S = 1 := by
  rw [optimalPushMatrix_eq_geometricMean hS]
  exact (hS.existsUnique_posSemidef_mul_mul hS.posSemidef).unique
    ⟨nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _),
      TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse hS.isStrictlyPositive
        hS.posSemidef.nonneg⟩
    ⟨PosSemidef.one, by simp⟩

/-- Scaling the second argument `T` of `optimalPushMatrix` by `c ≥ 0` scales by `Real.sqrt c`. -/
theorem optimalPushMatrix_smul_right {S T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    optimalPushMatrix S (c • T) = Real.sqrt c • optimalPushMatrix S T := by
  let M := CFC.sqrt S * T * CFC.sqrt S
  have hsqrt : CFC.sqrt (CFC.sqrt S * (c • T) * CFC.sqrt S) = Real.sqrt c • CFC.sqrt M := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg M))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
      CFC.sqrt_mul_sqrt_self M (posSemidef_sqrt_conj S hT).nonneg]
  rw [optimalPushMatrix, optimalPushMatrix, hsqrt, Matrix.mul_smul, Matrix.smul_mul]

/-- Bures–Wasserstein distance `d_W(S, T) = √(tr S + tr T - 2 tr((S^{1/2} T S^{1/2})^{1/2}))`. -/
def frameBuresDist (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (S.trace + T.trace - 2 * (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace)

/-- Definitional expansion of `Matrix.frameBuresDist`. -/
theorem frameBuresDist_def (S T : Matrix (Fin n) (Fin n) ℝ) :
    frameBuresDist S T =
      Real.sqrt (S.trace + T.trace - 2 * (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace) := rfl

/-- `Matrix.frameBuresDist S T` is the square root of `TauCeti.gaussianWassersteinSq 0 0 S T`. -/
theorem frameBuresDist_eq_sqrt_gaussianWassersteinSq (S T : Matrix (Fin n) (Fin n) ℝ) :
    frameBuresDist S T = Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S T) := by
  simp [frameBuresDist, TauCeti.gaussianWassersteinSq_def]

/-- For positive-semidefinite `S, T`, `frameBuresDist S T ^ 2 = gaussianWassersteinSq 0 0 S T`. -/
theorem frameBuresDist_sq_eq_gaussianWassersteinSq {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameBuresDist S T ^ 2 = TauCeti.gaussianWassersteinSq 0 0 S T := by
  rw [frameBuresDist_eq_sqrt_gaussianWassersteinSq,
    Real.sq_sqrt (MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hS hT 0 0)]

/-- Explicit trace formula for `frameBuresDist S T ^ 2` on positive-semidefinite matrices. -/
theorem frameBuresDist_sq {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameBuresDist S T ^ 2 =
      S.trace + T.trace - 2 * (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace := by
  simpa [TauCeti.gaussianWassersteinSq_def] using frameBuresDist_sq_eq_gaussianWassersteinSq hS hT

/-! ### 2. Bijectivity of Congruence and Inverse Symmetry -/

/-- For positive-definite `S` and positive-semidefinite `T`, `optimalPushMatrix S T` solves
`A * S * A = T`. -/
theorem optimalPushMatrix_mul_mul_self {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosSemidef) :
    optimalPushMatrix S T * S * optimalPushMatrix S T = T := by
  rw [optimalPushMatrix_eq_geometricMean hS]
  exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
    hS.isStrictlyPositive hT.nonneg

/-- Congruence of `S` by `optimalPushMatrix S T` recovers `T` when `S` is positive definite and
`T` is positive semidefinite. -/
theorem congruenceMap_optimalPushMatrix {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosSemidef) :
    congruenceMap S (optimalPushMatrix S T) = T := by
  rw [congruenceMap_of_isHermitian S (isHermitian_optimalPushMatrix S T),
    optimalPushMatrix_mul_mul_self hS hT]

/-- Left-inverse identity `optimalPushMatrix S (M * S * M) = M` for positive-definite `S` and
positive-semidefinite `M`. -/
theorem optimalPushMatrix_mul_self_mul_of_posDef {S M : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hM : M.PosSemidef) :
    optimalPushMatrix S (M * S * M) = M := by
  have hMSM : (M * S * M).PosSemidef :=
    congruenceMap_of_isHermitian S hM.isHermitian ▸ posSemidef_congruenceMap hS.posSemidef M
  exact (hS.existsUnique_posSemidef_mul_mul hMSM).unique
    ⟨posSemidef_optimalPushMatrix S hMSM, optimalPushMatrix_mul_mul_self hS hMSM⟩ ⟨hM, rfl⟩

/-- Bijection of the positive-semidefinite cone induced by `congruenceMap S` for `S.PosDef`. -/
def congruencePosSemidefEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    {M : Matrix (Fin n) (Fin n) ℝ // M.PosSemidef} ≃
      {T : Matrix (Fin n) (Fin n) ℝ // T.PosSemidef} where
  toFun M := ⟨congruenceMap S M.1, posSemidef_congruenceMap hS.posSemidef M.1⟩
  invFun T := ⟨optimalPushMatrix S T.1, posSemidef_optimalPushMatrix S T.2⟩
  left_inv M := Subtype.ext <| by
    dsimp only
    rw [congruenceMap_of_isHermitian S M.2.isHermitian]
    exact optimalPushMatrix_mul_self_mul_of_posDef hS M.2
  right_inv T := Subtype.ext (congruenceMap_optimalPushMatrix hS T.2)

@[simp, grind =]
theorem congruencePosSemidefEquiv_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (M : {M : Matrix (Fin n) (Fin n) ℝ // M.PosSemidef}) :
    (congruencePosSemidefEquiv hS M).1 = congruenceMap S M.1 := rfl

@[simp, grind =]
theorem congruencePosSemidefEquiv_symm_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (T : {T : Matrix (Fin n) (Fin n) ℝ // T.PosSemidef}) :
    ((congruencePosSemidefEquiv hS).symm T).1 = optimalPushMatrix S T.1 := rfl

/-- Bijection of the positive-definite cone induced by `congruenceMap S` for `S.PosDef`. -/
def congruencePosDefEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    {M : Matrix (Fin n) (Fin n) ℝ // M.PosDef} ≃
      {T : Matrix (Fin n) (Fin n) ℝ // T.PosDef} where
  toFun M := ⟨congruenceMap S M.1, posDef_congruenceMap hS M.2.isUnit⟩
  invFun T := ⟨optimalPushMatrix S T.1, posDef_optimalPushMatrix hS T.2⟩
  left_inv M := Subtype.ext <| by
    dsimp only
    rw [congruenceMap_of_isHermitian S M.2.isHermitian]
    exact optimalPushMatrix_mul_self_mul_of_posDef hS M.2.posSemidef
  right_inv T := Subtype.ext (congruenceMap_optimalPushMatrix hS T.2.posSemidef)

@[simp, grind =]
theorem congruencePosDefEquiv_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (M : {M : Matrix (Fin n) (Fin n) ℝ // M.PosDef}) :
    (congruencePosDefEquiv hS M).1 = congruenceMap S M.1 := rfl

@[simp, grind =]
theorem congruencePosDefEquiv_symm_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (T : {T : Matrix (Fin n) (Fin n) ℝ // T.PosDef}) :
    ((congruencePosDefEquiv hS).symm T).1 = optimalPushMatrix S T.1 := rfl

/-- Inverse symmetry `(optimalPushMatrix T S)⁻¹ = optimalPushMatrix S T` for positive-definite
`S` and `T`. -/
@[simp, grind =]
theorem optimalPushMatrix_inv {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hT : T.PosDef) :
    (optimalPushMatrix T S)⁻¹ = optimalPushMatrix S T := by
  rw [optimalPushMatrix_eq_geometricMean hT, optimalPushMatrix_eq_geometricMean hS,
    hT.inv_geometricMean_ringInverse hS]

/-- Multiplicative inverse identity `optimalPushMatrix T S * optimalPushMatrix S T = 1` for
positive-definite `S` and `T`. -/
@[simp, grind =]
theorem optimalPushMatrix_mul_optimalPushMatrix {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) :
    optimalPushMatrix T S * optimalPushMatrix S T = 1 := by
  rw [← optimalPushMatrix_inv hS hT]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (posDef_optimalPushMatrix hT hS).isUnit)

/-! ### 3. Singular Range-Projector Congruence Identity -/

/-- For arbitrary positive-semidefinite `S₀` and `M` (allowing singular `S₀`),
`optimalPushMatrix S₀ (M * S₀ * M)` equals `S₀.hermitianRangeProj * M * S₀.hermitianRangeProj`. -/
theorem optimalPushMatrix_mul_self_mul {S₀ M : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) (hM : M.PosSemidef) :
    optimalPushMatrix S₀ (M * S₀ * M) = S₀.hermitianRangeProj * M * S₀.hermitianRangeProj := by
  set R := CFC.sqrt S₀
  have hR : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)
  have hKK : (R * M * R) * (R * M * R) = R * (M * S₀ * M) * R := by
    calc (R * M * R) * (R * M * R) = R * M * (R * R) * M * R := by simp only [Matrix.mul_assoc]
      _ = R * (M * S₀ * M) * R := by
          rw [CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg]; simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (R * (M * S₀ * M) * R) = R * M * R :=
    CFC.sqrt_unique hKK (posSemidef_sqrt_conj S₀ hM).nonneg
  have hcov : R.covariancePseudoInverse = R.hermitianPseudoInverse := by
    rw [covariancePseudoInverse_of_posSemidef hR, hermitianPseudoInverse_def]
  have hprojL : R.hermitianPseudoInverse * R = S₀.hermitianRangeProj := by
    rw [← (commute_hermitianPseudoInverse R).eq, ← hermitianRangeProj_def,
      hermitianRangeProj_cfc_sqrt hS₀]
  have hprojR : R * R.hermitianPseudoInverse = S₀.hermitianRangeProj := by
    rw [← hermitianRangeProj_def, hermitianRangeProj_cfc_sqrt hS₀]
  calc optimalPushMatrix S₀ (M * S₀ * M)
      = (R.hermitianPseudoInverse * R) * M * (R * R.hermitianPseudoInverse) := by
          rw [optimalPushMatrix, hsqrt, hcov]; simp only [Matrix.mul_assoc]
    _ = S₀.hermitianRangeProj * M * S₀.hermitianRangeProj := by rw [hprojL, hprojR]

/-! ### 4. Olkin–Pukelsheim Block Positive-Semidefiniteness and Schur Complements -/

/-- When `T` is positive definite, `fromBlocks S Ψ Ψᵀ T` is positive semidefinite if and only if
its right Schur complement `S - Ψ * T⁻¹ * Ψᵀ` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur_right {S T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosDef) (Ψ : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks S Ψ Ψᵀ T).PosSemidef ↔ (S - Ψ * T⁻¹ * Ψᵀ).PosSemidef := by
  rw [posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂,
    one_sub_mul_hermitianPseudoInverse_of_posDef hT, Matrix.mul_zero,
    hermitianPseudoInverse_of_posDef hT]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hT.posSemidef, rfl, h⟩⟩

/-- When `S` is positive definite, `fromBlocks S Ψ Ψᵀ T` is positive semidefinite if and only if
its left Schur complement `T - Ψᵀ * S⁻¹ * Ψ` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur_left {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (Ψ : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks S Ψ Ψᵀ T).PosSemidef ↔ (T - Ψᵀ * S⁻¹ * Ψ).PosSemidef := by
  rw [posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁,
    one_sub_mul_hermitianPseudoInverse_mul_of_posDef hS, hermitianPseudoInverse_of_posDef hS]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hS.posSemidef, rfl, h⟩⟩

/-- Olkin–Pukelsheim inverse-difference criterion (`A = S⁻¹ * Ψ`) for positive-definite `S, T`. -/
theorem posSemidef_fromBlocks_iff_inv_sub_left {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (Ψ : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks S Ψ Ψᵀ T).PosSemidef ↔
      (S⁻¹ - (S⁻¹ * Ψ) * T⁻¹ * (S⁻¹ * Ψ)ᵀ).PosSemidef := by
  rw [posSemidef_fromBlocks_iff_schur_right hT]
  let _ : Invertible S := hS.isUnit.invertible
  have hSt : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hcong : S⁻¹ * (S - Ψ * T⁻¹ * Ψᵀ) * (S⁻¹)ᴴ = S⁻¹ - (S⁻¹ * Ψ) * T⁻¹ * (S⁻¹ * Ψ)ᵀ := by
    rw [hS.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.inv_mul_of_invertible,
      Matrix.one_mul, transpose_mul, hSt]
    simp only [Matrix.mul_assoc]
  refine ⟨fun h ↦ hcong ▸ h.mul_mul_conjTranspose_same S⁻¹, fun h ↦ ?_⟩
  have hback : S * (S⁻¹ - (S⁻¹ * Ψ) * T⁻¹ * (S⁻¹ * Ψ)ᵀ) * Sᴴ = S - Ψ * T⁻¹ * Ψᵀ := by
    rw [← hcong, hS.inv.isHermitian.eq, hS.isHermitian.eq]
    simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.mul_assoc _ S⁻¹ S, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  exact hback ▸ h.mul_mul_conjTranspose_same S

/-- Olkin–Pukelsheim inverse-difference criterion (`A = Ψ * T⁻¹`) for positive-definite `S, T`. -/
theorem posSemidef_fromBlocks_iff_inv_sub_right {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (Ψ : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks S Ψ Ψᵀ T).PosSemidef ↔
      (T⁻¹ - (Ψ * T⁻¹)ᵀ * S⁻¹ * (Ψ * T⁻¹)).PosSemidef := by
  rw [← posSemidef_submatrix_equiv (Equiv.sumComm (Fin n) (Fin n)), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  simpa only [transpose_transpose, transpose_mul,
    show (T⁻¹)ᵀ = T⁻¹ by simpa only [conjTranspose_eq_transpose_of_trivial] using
      hT.inv.isHermitian.eq, Matrix.mul_assoc] using posSemidef_fromBlocks_iff_inv_sub_left hT hS Ψᵀ

/-- Algebraic equivalence `T = Aᵀ * S * A ↔ S⁻¹ = A * T⁻¹ * Aᵀ` for positive-definite `S, T` and
invertible `A`. -/
theorem eq_transpose_mul_mul_iff_inv_eq {S T A : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hA : IsUnit A) :
    T = Aᵀ * S * A ↔ S⁻¹ = A * T⁻¹ * Aᵀ := by
  have hAt : IsUnit Aᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible T := hT.isUnit.invertible
  let _ : Invertible A := hA.invertible
  let _ : Invertible Aᵀ := hAt.invertible
  constructor <;> intro h
  · have hinv : T⁻¹ = A⁻¹ * S⁻¹ * (Aᵀ)⁻¹ := by
      rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hinv]; simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.mul_assoc _ (Aᵀ)⁻¹ Aᵀ, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  · have hinv : (S⁻¹)⁻¹ = (Aᵀ)⁻¹ * (T⁻¹)⁻¹ * A⁻¹ := by
      rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hinv
    rw [hinv]; simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.mul_assoc _ A⁻¹ A, Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- The block matrix `fromBlocks S (S * A) (Aᵀ * S) (Aᵀ * S * A)` of a linear graph coupling is
positive semidefinite whenever `S` is positive definite. -/
theorem posSemidef_fromBlocks_graph {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (Matrix.fromBlocks S (S * A) (Aᵀ * S) (Aᵀ * S * A)).PosSemidef := by
  have hΨt : (S * A)ᵀ = Aᵀ * S := by
    rw [transpose_mul, show Sᵀ = S by simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian.eq]
  rw [← hΨt, posSemidef_fromBlocks_iff_schur_left hS, hΨt]
  let _ : Invertible S := hS.isUnit.invertible
  have hzero : Aᵀ * S * A - Aᵀ * S * S⁻¹ * (S * A) = 0 := by
    calc Aᵀ * S * A - Aᵀ * S * S⁻¹ * (S * A)
        = Aᵀ * S * A - (Aᵀ * S) * (S⁻¹ * S) * A := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, sub_self]
  exact hzero ▸ PosSemidef.zero

/-- In positive dimension `n ≥ 1`, `fromBlocks S (S * A) (Aᵀ * S) (Aᵀ * S * A)` is never positive
definite since `(-A v, v)` lies in its kernel for every nonzero `v`. -/
theorem not_posDef_fromBlocks_graph [NeZero n] (S A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ (Matrix.fromBlocks S (S * A) (Aᵀ * S) (Aᵀ * S * A)).PosDef := by
  intro hpd
  let v : Fin n → ℝ := Pi.single 0 1
  let w : Fin n ⊕ Fin n → ℝ := Sum.elim (-(A *ᵥ v)) v
  have hw : w ≠ 0 := fun h0 ↦ by simpa [w, v] using congrFun h0 (Sum.inr 0)
  have hmul : Matrix.fromBlocks S (S * A) (Aᵀ * S) (Aᵀ * S * A) *ᵥ w = 0 := by
    dsimp only [w]
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, mulVec_neg,
      mulVec_mulVec, mulVec_mulVec, neg_add_cancel, neg_add_cancel, Sum.elim_zero_zero]
  have hpos := hpd.dotProduct_mulVec_pos hw
  rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### 5. Bures–Wasserstein Metric Geometry, Norm Bounds, Continuity, and Spectra -/

private lemma wassersteinEDist_multivariateGaussian_zero_eq {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    TauCeti.wassersteinEDist 2
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) =
      ENNReal.ofReal (frameBuresDist S T) := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hS hT,
    ← frameBuresDist_eq_sqrt_gaussianWassersteinSq]

/-- Nonnegativity of `Matrix.frameBuresDist` on positive-semidefinite matrices. -/
theorem frameBuresDist_nonneg {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) : 0 ≤ frameBuresDist S T := by
  have h := congrArg ENNReal.toReal (wassersteinEDist_multivariateGaussian_zero_eq hS hT)
  rw [ENNReal.toReal_ofReal (show 0 ≤ frameBuresDist S T from Real.sqrt_nonneg _)] at h
  exact h ▸ ENNReal.toReal_nonneg

/-- `Matrix.frameBuresDist` vanishes on the diagonal for positive-semidefinite matrices. -/
@[simp, grind =]
theorem frameBuresDist_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    frameBuresDist S S = 0 := by
  rw [frameBuresDist_eq_sqrt_gaussianWassersteinSq, MeasureTheory.gaussianWassersteinSq_self hS,
    Real.sqrt_zero]

/-- Symmetry of `Matrix.frameBuresDist` on positive-semidefinite matrices. -/
theorem frameBuresDist_comm {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) : frameBuresDist S T = frameBuresDist T S := by
  rw [frameBuresDist_eq_sqrt_gaussianWassersteinSq, frameBuresDist_eq_sqrt_gaussianWassersteinSq,
    MeasureTheory.gaussianWassersteinSq_comm hS hT]

/-- For positive-semidefinite `S` and `T`, `frameBuresDist S T = 0` if and only if `S = T`. -/
theorem frameBuresDist_eq_zero_iff {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) : frameBuresDist S T = 0 ↔ S = T := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ frameBuresDist_self hS⟩
  have hW : TauCeti.wassersteinEDist 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) = 0 := by
    rw [wassersteinEDist_multivariateGaussian_zero_eq hS hT, h0, ENNReal.ofReal_zero]
  have hcov := congrArg TauCeti.covMatrix
    (TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ hW)
  rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hT] at hcov

/-- Triangle inequality for `Matrix.frameBuresDist` on positive-semidefinite matrices. -/
theorem frameBuresDist_triangle {S P T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hP : P.PosSemidef) (hT : T.PosSemidef) :
    frameBuresDist S T ≤ frameBuresDist S P + frameBuresDist P T := by
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist one_le_two
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
  rw [wassersteinEDist_multivariateGaussian_zero_eq hS hT,
    wassersteinEDist_multivariateGaussian_zero_eq hS hP,
    wassersteinEDist_multivariateGaussian_zero_eq hP hT,
    ← ENNReal.ofReal_add (frameBuresDist_nonneg hS hP) (frameBuresDist_nonneg hP hT)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (frameBuresDist_nonneg hS hP) (frameBuresDist_nonneg hP hT))).mp htri

@[simp, grind =]
theorem frameBuresDist_zero_right (S : Matrix (Fin n) (Fin n) ℝ) :
    frameBuresDist S 0 = Real.sqrt S.trace := by simp [frameBuresDist]

/-- Symmetrized trace formula for `frameBuresDist S T ^ 2` on positive-semidefinite matrices. -/
theorem frameBuresDist_sq_eq_trace_symm {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameBuresDist S T ^ 2 =
      (S + T - CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) -
        CFC.sqrt (CFC.sqrt T * S * CFC.sqrt T)).trace := by
  have hsym := MeasureTheory.gaussianWassersteinSq_comm hS hT 0 0
  simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add] at hsym
  rw [frameBuresDist_sq hS hT, trace_sub, trace_sub, trace_add]
  linarith

/-- Symmetrized trace formula in terms of `optimalPushMatrix` for positive-definite `S` and `T`. -/
theorem frameBuresDist_sq_eq_trace_optimalPushMatrix {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) :
    frameBuresDist S T ^ 2 =
      (S * (1 - optimalPushMatrix S T) + T * (1 - optimalPushMatrix T S)).trace := by
  have hST : (S * optimalPushMatrix S T).trace =
      (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace := by
    rw [trace_mul_comm, optimalPushMatrix_eq_geometricMean hS,
      hS.trace_geometricMean_ringInverse_mul]
  have hTS : (T * optimalPushMatrix T S).trace =
      (CFC.sqrt (CFC.sqrt T * S * CFC.sqrt T)).trace := by
    rw [trace_mul_comm, optimalPushMatrix_eq_geometricMean hT,
      hT.trace_geometricMean_ringInverse_mul]
  rw [frameBuresDist_sq_eq_trace_symm hS.posSemidef hT.posSemidef, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_one, trace_add, trace_sub, trace_sub, trace_sub, trace_sub,
    trace_add, hST, hTS]
  ring

/-- Squared-displacement trace formula `frameBuresDist S T ^ 2 = (S * (1 - A(S, T)) ^ 2).trace`. -/
theorem frameBuresDist_sq_eq_trace_one_sub_sq {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) :
    frameBuresDist S T ^ 2 = (S * (1 - optimalPushMatrix S T) ^ 2).trace := by
  rw [frameBuresDist_sq hS.posSemidef hT.posSemidef,
    ← hS.trace_one_sub_geometricMean_ringInverse_mul_mul_conjTranspose hT.posSemidef,
    ← optimalPushMatrix_eq_geometricMean hS]
  have h1A : (1 - optimalPushMatrix S T)ᴴ = 1 - optimalPushMatrix S T := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_optimalPushMatrix S T).eq]
  rw [h1A, trace_mul_comm ((1 - optimalPushMatrix S T) * S) (1 - optimalPushMatrix S T),
    ← Matrix.mul_assoc,
    trace_mul_comm ((1 - optimalPushMatrix S T) * (1 - optimalPushMatrix S T)) S, ← sq]

/-- Real `n × n` positive-semidefinite matrices equipped with `Matrix.frameBuresDist`. -/
@[ext]
structure PosSemidefBures (n : ℕ) where
  /-- Underlying `n × n` real matrix. -/
  val : Matrix (Fin n) (Fin n) ℝ
  /-- Positive-semidefiniteness of `val`. -/
  posSemidef : val.PosSemidef

/-- Zero positive-semidefinite matrix in `Matrix.PosSemidefBures n`. -/
instance instZeroPosSemidefBures : Zero (PosSemidefBures n) := ⟨⟨0, PosSemidef.zero⟩⟩

/-- Identity positive-semidefinite matrix in `Matrix.PosSemidefBures n`. -/
instance instOnePosSemidefBures : One (PosSemidefBures n) := ⟨⟨1, PosSemidef.one⟩⟩

/-- Default inhabitant `1` of `Matrix.PosSemidefBures n`. -/
instance instInhabitedPosSemidefBures : Inhabited (PosSemidefBures n) := ⟨1⟩

@[simp, grind =]
theorem PosSemidefBures.val_zero : (0 : PosSemidefBures n).val = 0 := rfl

@[simp, grind =]
theorem PosSemidefBures.val_one : (1 : PosSemidefBures n).val = 1 := rfl

/-- Non-scalar anisotropic `2 × 2` positive-definite inhabitant `diag(1, 4)`. -/
def PosSemidefBures.anisotropicFinTwo : PosSemidefBures 2 :=
  ⟨Matrix.diagonal (![1, 4] : Fin 2 → ℝ),
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩

/-- Metric space structure on `Matrix.PosSemidefBures n` induced by `Matrix.frameBuresDist`. -/
instance instMetricSpacePosSemidefBures : MetricSpace (PosSemidefBures n) where
  dist x y := frameBuresDist x.val y.val
  dist_self x := frameBuresDist_self x.posSemidef
  dist_comm x y := frameBuresDist_comm x.posSemidef y.posSemidef
  dist_triangle x y z := frameBuresDist_triangle x.posSemidef y.posSemidef z.posSemidef
  eq_of_dist_eq_zero {x y} h :=
    PosSemidefBures.ext ((frameBuresDist_eq_zero_iff x.posSemidef y.posSemidef).mp h)

@[simp, grind =]
theorem PosSemidefBures.dist_eq (x y : PosSemidefBures n) :
    dist x y = frameBuresDist x.val y.val := rfl

/-! ### Norm Inequalities and Topological Equivalence -/

section FrobeniusBounds

open scoped _root_.Matrix.Norms.Frobenius

/-- Under the Frobenius norm, `frameBuresDist S T ≤ ‖CFC.sqrt S - CFC.sqrt T‖` for all
positive-semidefinite `S` and `T`. -/
theorem frameBuresDist_le_frobenius_sqrt_sub {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameBuresDist S T ≤ ‖CFC.sqrt S - CFC.sqrt T‖ := by
  have hge := Matrix.frobenius_sub_mul_sq_ge (CFC.sqrt S) (CFC.sqrt T) (Q := 1) (by simp)
  rw [Matrix.mul_one, ← gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm,
    hS.sqrt_mul_transpose_sqrt, hT.sqrt_mul_transpose_sqrt,
    ← frameBuresDist_sq_eq_gaussianWassersteinSq hS hT] at hge
  exact (sq_le_sq₀ (frameBuresDist_nonneg hS hT) (norm_nonneg _)).mp hge

/-- When positive-semidefinite `S` and `T` commute, `frameBuresDist S T` equals the Frobenius
distance `‖CFC.sqrt S - CFC.sqrt T‖`. -/
theorem frameBuresDist_eq_frobenius_sqrt_sub_of_commute {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T) :
    frameBuresDist S T = ‖CFC.sqrt S - CFC.sqrt T‖ := by
  have h1 : Commute (CFC.sqrt S) T := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hS]; exact Commute.cfc_real hcomm Real.sqrt
  have h2 : Commute (CFC.sqrt S) (CFC.sqrt T) := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hT]; exact (Commute.cfc_real h1.symm Real.sqrt).symm
  let A := CFC.sqrt S; let B := CFC.sqrt T
  have hA : A.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have hAB_comm : Commute (CFC.sqrt A) B := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hA]; exact Commute.cfc_real h2 Real.sqrt
  have hAB_psd : (A * B).PosSemidef := by
    have hfac : A * B = CFC.sqrt A * B * CFC.sqrt A := by
      calc A * B = (CFC.sqrt A * CFC.sqrt A) * B := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
        _ = CFC.sqrt A * (CFC.sqrt A * B) := by rw [Matrix.mul_assoc]
        _ = CFC.sqrt A * (B * CFC.sqrt A) := by rw [hAB_comm.eq]
        _ = CFC.sqrt A * B * CFC.sqrt A := (Matrix.mul_assoc _ _ _).symm
    exact hfac ▸ posSemidef_sqrt_conj A hB
  have hAB_sq : (A * B) * (A * B) = A * T * A := by
    calc (A * B) * (A * B) = A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = A * (A * B) * B := by rw [h2.symm.eq]
      _ = A * (A * (B * B)) := by simp only [Matrix.mul_assoc]
      _ = A * ((B * B) * A) := by rw [(h2.mul_right h2).eq]
      _ = A * (B * B) * A := (Matrix.mul_assoc _ _ _).symm
      _ = A * T * A := by rw [CFC.sqrt_mul_sqrt_self T hT.nonneg]
  have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBt : Bᵀ = B := by simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hexp : (A - B)ᵀ * (A - B) = S + T - A * B - A * B := by
    rw [transpose_sub, hAt, hBt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, CFC.sqrt_mul_sqrt_self T hT.nonneg, h2.symm.eq]; abel
  have hsq : frameBuresDist S T ^ 2 = ‖A - B‖ ^ 2 := by
    rw [frameBuresDist_sq hS hT, frobenius_norm_sq_eq_trace_transpose_mul_self]
    change S.trace + T.trace - 2 * (CFC.sqrt (A * T * A)).trace = ((A - B)ᵀ * (A - B)).trace
    rw [CFC.sqrt_unique hAB_sq hAB_psd.nonneg, hexp, trace_sub, trace_sub, trace_add]; ring
  exact (sq_eq_sq₀ (frameBuresDist_nonneg hS hT) (norm_nonneg _)).mp hsq

end FrobeniusBounds

section OperatorNormBounds

open scoped _root_.Matrix.Norms.L2Operator

/-- When positive-semidefinite `S` and `T` commute, `‖CFC.sqrt S - CFC.sqrt T‖ ≤ frameBuresDist S T`
in the `ℓ²` operator norm. -/
theorem l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ frameBuresDist S T := by
  rw [frameBuresDist_eq_frobenius_sqrt_sub_of_commute hS hT hcomm]
  exact l2_opNorm_le_frobeniusNorm (CFC.sqrt S - CFC.sqrt T)

/-- Operator-monotone square-root perturbation inequality `‖CFC.sqrt S - CFC.sqrt T‖ ^ 2 ≤ ‖S - T‖`
in the `ℓ²` operator norm for all positive-semidefinite `S` and `T`. -/
theorem l2_opNorm_sqrt_sub_sq_le_l2_opNorm_sub {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ^ 2 ≤ ‖S - T‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (CFC.sqrt S - CFC.sqrt T) 0, Subsingleton.elim (S - T) 0]
  let AM := CFC.sqrt S; let BM := CFC.sqrt T
  have hA_psd : AM.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hB_psd : BM.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  let A := toEuclideanCLM (𝕜 := ℝ) AM; let B := toEuclideanCLM (𝕜 := ℝ) BM
  let D := A - B
  have hA_sa : IsSelfAdjoint A := hA_psd.isHermitian.isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))
  have hB_sa : IsSelfAdjoint B := hB_psd.isHermitian.isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))
  have hD_sa : IsSelfAdjoint D := hA_sa.sub hB_sa
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
  have heig (i : Fin n) : |hD_sa.isSymmetric.eigenvalues hfin i| ^ 2 ≤ ‖S - T‖ := by
    set u := hD_sa.isSymmetric.eigenvectorBasis hfin i
    set μ := hD_sa.isSymmetric.eigenvalues hfin i
    have hu_norm : ‖u‖ = 1 := (hD_sa.isSymmetric.eigenvectorBasis hfin).orthonormal.norm_eq_one i
    have hu_sq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hDu : A u - B u = μ • u := hD_sa.isSymmetric.apply_eigenvectorBasis hfin i
    set a : ℝ := ⟪A u, u⟫_ℝ; set b : ℝ := ⟪B u, u⟫_ℝ
    have ha0 : 0 ≤ a := by
      dsimp only [a, A]; rw [toEuclideanCLM_apply]
      simpa only [RCLike.re_to_real] using
        (isPositive_toEuclideanLin_iff.mpr hA_psd).re_inner_nonneg_left u
    have hb0 : 0 ≤ b := by
      dsimp only [b, B]; rw [toEuclideanCLM_apply]
      simpa only [RCLike.re_to_real] using
        (isPositive_toEuclideanLin_iff.mpr hB_psd).re_inner_nonneg_left u
    have hμ_eq : μ = a - b := by
      have h1 : ⟪A u - B u, u⟫_ℝ = a - b := inner_sub_left _ _ _
      rwa [hDu, inner_smul_left, RCLike.conj_to_real, hu_sq, mul_one] at h1
    have hST_inner : ⟪toEuclideanCLM (𝕜 := ℝ) (S - T) u, u⟫_ℝ = a ^ 2 - b ^ 2 := by
      have hAA : A (A u) = toEuclideanCLM (𝕜 := ℝ) S u := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          CFC.sqrt_mul_sqrt_self S hS.nonneg]
      have hBB : B (B u) = toEuclideanCLM (𝕜 := ℝ) T u := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          CFC.sqrt_mul_sqrt_self T hT.nonneg]
      have hA2 : ⟪toEuclideanCLM (𝕜 := ℝ) S u, u⟫_ℝ = ⟪A u, A u⟫_ℝ := by
        rw [← hAA]; exact hA_sa.isSymmetric (A u) u
      have hB2 : ⟪toEuclideanCLM (𝕜 := ℝ) T u, u⟫_ℝ = ⟪B u, B u⟫_ℝ := by
        rw [← hBB]; exact hB_sa.isSymmetric (B u) u
      rw [map_sub, sub_apply, inner_sub_left, hA2, hB2, sub_eq_iff_eq_add'.mp hDu]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, show ⟪u, B u⟫_ℝ = b from real_inner_comm (B u) u, hu_sq, mul_one]
      rw [show ⟪B u, u⟫_ℝ = b from rfl, hμ_eq]; ring
    have hab_bound : |a ^ 2 - b ^ 2| ≤ ‖S - T‖ := by
      rw [← hST_inner]
      calc |⟪toEuclideanCLM (𝕜 := ℝ) (S - T) u, u⟫_ℝ|
          ≤ ‖toEuclideanCLM (𝕜 := ℝ) (S - T)‖ * ‖u‖ * ‖u‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg u))
        _ = ‖S - T‖ := by rw [hu_norm, mul_one, mul_one, l2_opNorm_toEuclideanCLM]
    rw [sq_abs, hμ_eq]
    rcases le_total b a with hba | hab
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)] at hab_bound; nlinarith
    · rw [abs_of_nonpos (by nlinarith : a ^ 2 - b ^ 2 ≤ 0)] at hab_bound; nlinarith
  rw [← l2_opNorm_toEuclideanCLM, map_sub,
    IsSelfAdjoint.opNorm_eq_sup'_abs_eigenvalues hD_sa hfin hn]
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ |hD_sa.isSymmetric.eigenvalues hfin i|) ≤ Real.sqrt ‖S - T‖ :=
    (Finset.sup'_le_iff _ _).mpr fun i _ ↦ Real.le_sqrt_of_sq_le (heig i)
  calc (Finset.univ.sup' _ _) ^ 2 ≤ (Real.sqrt ‖S - T‖) ^ 2 :=
        pow_le_pow_left₀ ((abs_nonneg _).trans
          (Finset.le_sup' (fun i ↦ |hD_sa.isSymmetric.eigenvalues hfin i|)
            (Finset.mem_univ ⟨0, hn⟩))) hsup 2
    _ = ‖S - T‖ := Real.sq_sqrt (norm_nonneg _)

/-- Quantitative upper bound `‖S - T‖ ≤ (√(tr S) + √(tr T)) * frameBuresDist S T` in the `ℓ²`
operator norm for all positive-semidefinite `S` and `T`. -/
theorem l2_opNorm_sub_le_add_sqrt_trace_mul_frameBuresDist {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ‖S - T‖ ≤ (Real.sqrt S.trace + Real.sqrt T.trace) * frameBuresDist S T := by
  let L := CFC.sqrt S; let M := CFC.sqrt T
  obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let N := M * Q
  have hLLt : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hNNt : N * Nᵀ = T := by
    calc N * Nᵀ = M * (Q * Qᵀ) * Mᵀ := by simp only [N, transpose_mul, Matrix.mul_assoc]
      _ = T := by rw [mul_eq_one_comm.mp hQ, Matrix.mul_one, hT.sqrt_mul_transpose_sqrt]
  let fNorm := @Norm.norm (Matrix (Fin n) (Fin n) ℝ) frobeniusNormedAddCommGroup.toNorm
  have hfrob_sub : fNorm (L - N) = frameBuresDist S T := by
    open scoped _root_.Matrix.Norms.Frobenius in
    refine (sq_eq_sq₀ (norm_nonneg _) (frameBuresDist_nonneg hS hT)).mp ?_
    rw [(frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax,
      ← gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm, hLLt,
      hT.sqrt_mul_transpose_sqrt, ← frameBuresDist_sq_eq_gaussianWassersteinSq hS hT]
  have hfrob_sub_t : fNorm (L - N)ᵀ = frameBuresDist S T := by
    open scoped _root_.Matrix.Norms.Frobenius in
    have hsq : ‖(L - N)ᵀ‖ ^ 2 = ‖L - N‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_transpose, trace_mul_comm]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hfrob_sub
  have hfrob_Lt : fNorm Lᵀ = Real.sqrt S.trace := by
    open scoped _root_.Matrix.Norms.Frobenius in
    have hsq : ‖Lᵀ‖ ^ 2 = S.trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_transpose, hLLt]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfrob_N : fNorm N = Real.sqrt T.trace := by
    open scoped _root_.Matrix.Norms.Frobenius in
    have hsq : ‖N‖ ^ 2 = T.trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self, trace_mul_comm, hNNt]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsplit : S - T = (L - N) * Lᵀ + N * (L - N)ᵀ := by
    rw [← hLLt, ← hNNt, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  calc ‖(L - N) * Lᵀ + N * (L - N)ᵀ‖
      ≤ ‖L - N‖ * ‖Lᵀ‖ + ‖N‖ * ‖(L - N)ᵀ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ fNorm (L - N) * fNorm Lᵀ + fNorm N * fNorm (L - N)ᵀ :=
        add_le_add
          (mul_le_mul (l2_opNorm_le_frobeniusNorm _) (l2_opNorm_le_frobeniusNorm _)
            (norm_nonneg _) (by open scoped _root_.Matrix.Norms.Frobenius in exact norm_nonneg _))
          (mul_le_mul (l2_opNorm_le_frobeniusNorm _) (l2_opNorm_le_frobeniusNorm _)
            (norm_nonneg _) (by open scoped _root_.Matrix.Norms.Frobenius in exact norm_nonneg _))
    _ = (Real.sqrt S.trace + Real.sqrt T.trace) * frameBuresDist S T := by
        rw [hfrob_sub, hfrob_sub_t, hfrob_Lt, hfrob_N]; ring

end OperatorNormBounds

/-- Homeomorphism between `Matrix.PosSemidefBures n` and the positive-semidefinite subtype of
`Matrix (Fin n) (Fin n) ℝ` equipped with the standard matrix norm topology. -/
def posSemidefBuresHomeomorph :
    PosSemidefBures n ≃ₜ {S : Matrix (Fin n) (Fin n) ℝ // S.PosSemidef} where
  toFun x := ⟨x.val, x.posSemidef⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ fun x ↦ x.posSemidef
    rw [continuous_iff_continuousAt]; intro x₀
    change ContinuousAt (fun x : PosSemidefBures n ↦ fun i j ↦ x.val i j) x₀
    rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
    rw [Metric.continuousAt_iff]; intro ε hε
    let M : ℝ := 2 * Real.sqrt x₀.val.trace + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun x hx ↦ ?_⟩
    have hd1 := (PosSemidefBures.dist_eq x x₀ ▸ hx).trans_le (min_le_left _ _)
    have hdε := (PosSemidefBures.dist_eq x x₀ ▸ hx).trans_le (min_le_right _ _)
    have htr : Real.sqrt x.val.trace ≤ Real.sqrt x₀.val.trace + frameBuresDist x.val x₀.val := by
      have htri := frameBuresDist_triangle x.posSemidef x₀.posSemidef PosSemidef.zero
      rwa [frameBuresDist_zero_right, frameBuresDist_zero_right, add_comm] at htri
    open scoped _root_.Matrix.Norms.L2Operator in
    calc dist (x.val i j) (x₀.val i j)
        ≤ ‖x.val - x₀.val‖ := by
          rw [Real.dist_eq, ← Real.norm_eq_abs]
          exact norm_apply_le_l2_opNorm (x.val - x₀.val) i j
      _ ≤ (Real.sqrt x.val.trace + Real.sqrt x₀.val.trace) * frameBuresDist x.val x₀.val :=
          l2_opNorm_sub_le_add_sqrt_trace_mul_frameBuresDist x.posSemidef x₀.posSemidef
      _ ≤ M * frameBuresDist x.val x₀.val :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
            (frameBuresDist_nonneg x.posSemidef x₀.posSemidef)
      _ < ε := (mul_lt_mul_of_pos_left hdε hM).trans_eq (mul_div_cancel₀ ε hM.ne')
  continuous_invFun := by
    have hsqrt_cont : Continuous
        (fun S : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} ↦ CFC.sqrt S.1) :=
      continuousOn_univ.mp (continuousOn_cfc_sqrt.comp continuous_subtype_val.continuousOn
        fun S _ ↦ S.2)
    rw [continuous_iff_continuousAt]; intro S₀
    let g : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} → ℝ := fun S ↦
      Real.sqrt (((CFC.sqrt S.1 - CFC.sqrt S₀.1)ᵀ * (CFC.sqrt S.1 - CFC.sqrt S₀.1)).trace)
    have hsub := hsqrt_cont.sub (continuous_const (y := CFC.sqrt S₀.1))
    have hg_cont : ContinuousAt g S₀ :=
      (Real.continuous_sqrt.comp (hsub.matrix_transpose.mul hsub).matrix_trace).continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hg_cont.eventually (gt_mem_nhds (by simpa [g] using hε))] with S hS
    rw [PosSemidefBures.dist_eq]
    have hle : frameBuresDist S.1 S₀.1 ≤ g S := by
      open scoped _root_.Matrix.Norms.Frobenius in
      have hfn : ‖CFC.sqrt S.1 - CFC.sqrt S₀.1‖ = g S := by
        rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_trace_transpose_mul_self]
      exact hfn ▸ frameBuresDist_le_frobenius_sqrt_sub S.2 S₀.2
    exact hle.trans_lt hS

@[simp, grind =]
theorem posSemidefBuresHomeomorph_apply (x : PosSemidefBures n) :
    (posSemidefBuresHomeomorph x).1 = x.val := rfl

@[simp, grind =]
theorem posSemidefBuresHomeomorph_symm_apply
    (S : {S : Matrix (Fin n) (Fin n) ℝ // S.PosSemidef}) :
    (posSemidefBuresHomeomorph.symm S).val = S.1 := rfl

/-- Positive-definite matrices form an open subset of
`{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}`. -/
theorem isOpen_posDef_subtype :
    IsOpen {S : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} | S.1.PosDef} := by
  have heq : {S : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} | S.1.PosDef} =
      (fun S : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} ↦ S.1.det) ⁻¹' Set.Ioi 0 := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, S.2.posDef_iff_det_ne_zero]
    exact ⟨fun hne ↦ lt_of_le_of_ne S.2.det_nonneg hne.symm, ne_of_gt⟩
  exact heq ▸ isOpen_Ioi.preimage continuous_subtype_val.matrix_det

/-- The positive-definite matrices form an open subset of `Matrix.PosSemidefBures n`. -/
theorem isOpen_posDef_posSemidefBures : IsOpen {x : PosSemidefBures n | x.val.PosDef} :=
  isOpen_posDef_subtype.preimage posSemidefBuresHomeomorph.continuous

/-- Joint continuity of `Matrix.optimalPushMatrix` on `{S | S.PosDef} ×ˢ {T | T.PosSemidef}`. -/
theorem continuousOn_optimalPushMatrix :
    ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ optimalPushMatrix p.1 p.2)
      ({S | S.PosDef} ×ˢ {T | T.PosSemidef}) := by
  set D : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
    {S | S.PosDef} ×ˢ {T | T.PosSemidef}
  refine ContinuousOn.congr (f := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (CFC.sqrt p.1)⁻¹ * CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1) * (CFC.sqrt p.1)⁻¹) ?_
      fun p hp ↦ optimalPushMatrix_of_posDef hp.1 p.2
  have hsqrt₁ : ContinuousOn (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      CFC.sqrt p.1) D :=
    continuousOn_cfc_sqrt.comp continuous_fst.continuousOn fun p hp ↦ hp.1.posSemidef
  have hinv_cont : ContinuousOn (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹)
      {A : Matrix (Fin n) (Fin n) ℝ | A.det ≠ 0} :=
    (isOpen_compl_singleton.preimage continuous_id.matrix_det).continuousOn_iff.mpr
      fun A hA ↦ continuousAt_id.matrix_inv hA
  have hsqrt₁_inv := hinv_cont.comp hsqrt₁ fun p hp ↦ (posDef_cfc_sqrt hp.1).det_pos.ne'
  have hmid := continuousOn_cfc_sqrt.comp ((hsqrt₁.mul continuous_snd.continuousOn).mul hsqrt₁)
    fun p hp ↦ posSemidef_sqrt_conj p.1 hp.2
  exact (hsqrt₁_inv.mul hmid).mul hsqrt₁_inv

/-! ### Spectral Bounds for Transport-Dual Frame Operators -/

/-- For positive-semidefinite `T` and any `S`, `S * T` and `CFC.sqrt T * S * CFC.sqrt T` have the
same real spectrum. -/
theorem spectrum_mul_eq_spectrum_sqrt_conj (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    spectrum ℝ (S * T) = spectrum ℝ (CFC.sqrt T * S * CFC.sqrt T) := by
  have hchar : (S * T).charpoly = (CFC.sqrt T * S * CFC.sqrt T).charpoly := by
    rw [Matrix.charpoly_mul_comm (CFC.sqrt T * S) (CFC.sqrt T), ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self T hT.nonneg, Matrix.charpoly_mul_comm T S]
  ext μ
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have h1 : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - S * T).det = (S * T).charpoly.eval μ :=
    (Matrix.eval_charpoly (S * T) μ).symm
  have h2 : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - CFC.sqrt T * S * CFC.sqrt T).det =
      (CFC.sqrt T * S * CFC.sqrt T).charpoly.eval μ :=
    (Matrix.eval_charpoly (CFC.sqrt T * S * CFC.sqrt T) μ).symm
  rw [h1, h2, hchar]

private lemma one_le_sqrt_conj_of_posSemidef_sub_inv {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hdiff : (T - S⁻¹).PosSemidef) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ CFC.sqrt T * S * CFC.sqrt T := by
  have hblk : (Matrix.fromBlocks S 1 (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ T).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_schur_left hS]; simpa using hdiff
  have hschur : (S - T⁻¹).PosSemidef := by
    simpa using (posSemidef_fromBlocks_iff_schur_right hT 1).mp hblk
  set R := CFC.sqrt T
  let _ : Invertible R := (posDef_cfc_sqrt hT).isUnit.invertible
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg
  have hRinv : R * T⁻¹ * R = 1 := by
    rw [← hRR, Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.inv_mul_of_invertible]
  have hpsd : (R * (S - T⁻¹) * R).PosSemidef := posSemidef_sqrt_conj T hschur
  rw [Matrix.mul_sub, Matrix.sub_mul, hRinv] at hpsd
  exact Matrix.le_iff.mpr hpsd

/-- If `S` and `T` are positive definite and `(T - S⁻¹).PosSemidef`, every eigenvalue in
`spectrum ℝ (CFC.sqrt T * S * CFC.sqrt T)` is at least `1`. -/
theorem one_le_of_mem_spectrum_sqrt_conj {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hdiff : (T - S⁻¹).PosSemidef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (CFC.sqrt T * S * CFC.sqrt T)) : 1 ≤ μ := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  open scoped _root_.Matrix.Norms.L2Operator in
  have hsa : IsSelfAdjoint (CFC.sqrt T * S * CFC.sqrt T) :=
    (isHermitian_sqrt_mul_mul_sqrt T hS.isHermitian).isSelfAdjoint
  have hle : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) 1 ≤ CFC.sqrt T * S * CFC.sqrt T := by
    simpa using one_le_sqrt_conj_of_posSemidef_sub_inv hS hT hdiff
  exact (algebraMap_le_iff_le_spectrum (ha := hsa)).mp hle μ hμ

/-- If `S` and `T` are positive definite and `(T - S⁻¹).PosSemidef`, every eigenvalue in
`spectrum ℝ (S * T)` is at least `1`. -/
theorem one_le_of_mem_spectrum_mul {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hdiff : (T - S⁻¹).PosSemidef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (S * T)) : 1 ≤ μ :=
  one_le_of_mem_spectrum_sqrt_conj hS hT hdiff
    (spectrum_mul_eq_spectrum_sqrt_conj S hT.posSemidef ▸ hμ)

/-- If `S` and `T` are positive definite, `(T - S⁻¹).PosSemidef`, and `T ≠ S⁻¹`, then both
`CFC.sqrt T * S * CFC.sqrt T` and `S * T` admit a real spectral value strictly greater than `1`. -/
theorem exists_one_lt_spectrum_of_ne_inv {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hdiff : (T - S⁻¹).PosSemidef) (hne : T ≠ S⁻¹) :
    (∃ μ ∈ spectrum ℝ (CFC.sqrt T * S * CFC.sqrt T), 1 < μ) ∧
      (∃ μ ∈ spectrum ℝ (S * T), 1 < μ) := by
  suffices h : ∃ μ ∈ spectrum ℝ (CFC.sqrt T * S * CFC.sqrt T), 1 < μ by
    exact ⟨h, by rwa [spectrum_mul_eq_spectrum_sqrt_conj S hT.posSemidef]⟩
  by_contra! hall
  set M := CFC.sqrt T * S * CFC.sqrt T
  have hM_sa : IsSelfAdjoint M := (isHermitian_sqrt_mul_mul_sqrt T hS.isHermitian).isSelfAdjoint
  have hM_eq_one : M = 1 := by
    calc M = cfc (fun x : ℝ ↦ x) M := (cfc_id' ℝ M hM_sa).symm
      _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) M := cfc_congr fun μ hμ ↦
            le_antisymm (hall μ hμ) (one_le_of_mem_spectrum_sqrt_conj hS hT hdiff hμ)
      _ = 1 := by rw [cfc_const 1 M hM_sa, map_one]
  set R := CFC.sqrt T
  let _ : Invertible R := (posDef_cfc_sqrt hT).isUnit.invertible
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible T := hT.isUnit.invertible
  have hSeq : S = T⁻¹ := by
    calc S = R⁻¹ * M * R⁻¹ := by
          simp only [M, R, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
            Matrix.mul_assoc _ R R⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = R⁻¹ * R⁻¹ := by rw [hM_eq_one, Matrix.mul_one]
      _ = T⁻¹ := by rw [← CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg, Matrix.mul_inv_rev]
  exact hne (by rw [hSeq, Matrix.inv_inv_of_invertible])

/-! ### Source-Errata Counterexamples on `Fin 2` -/

private lemma cfc_sqrt_smul_one_finTwo {a c : ℝ} (hc : 0 ≤ c) (ha : a = c ^ 2) :
    CFC.sqrt (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  subst ha
  refine CFC.sqrt_unique ?_ (smul_nonneg hc PosSemidef.one.nonneg)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]

/-- Explicit `2 × 2` positive-definite witness (`S = 1`, `P = 4 • 1`, `T = 9 • 1`) showing that
the unsquared Bures trace expression `(S + T - 2 • CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace`
neither equals `frameBuresDist S T` nor satisfies the triangle inequality. -/
theorem exists_posDef_bures_unsquared_not_metric_finTwo :
    ∃ S P T : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ P.PosDef ∧ T.PosDef ∧
      frameBuresDist S T ≠ (S + T - 2 • CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace ∧
      (S + P - 2 • CFC.sqrt (CFC.sqrt S * P * CFC.sqrt S)).trace +
        (P + T - 2 • CFC.sqrt (CFC.sqrt P * T * CFC.sqrt P)).trace <
        (S + T - 2 • CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := I₂
  let P : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • I₂
  let T : Matrix (Fin 2) (Fin 2) ℝ := (9 : ℝ) • I₂
  have hsqrtS : CFC.sqrt S = I₂ := by
    simpa only [one_smul] using cfc_sqrt_smul_one_finTwo (a := 1) (c := 1) zero_le_one (by norm_num)
  have hsqrtP : CFC.sqrt P = (2 : ℝ) • I₂ :=
    cfc_sqrt_smul_one_finTwo (a := 4) (c := 2) (by norm_num) (by norm_num)
  have hmidSP : CFC.sqrt (CFC.sqrt S * P * CFC.sqrt S) = (2 : ℝ) • I₂ := by
    rw [hsqrtS, Matrix.one_mul, Matrix.mul_one]; exact hsqrtP
  have hmidPT : CFC.sqrt (CFC.sqrt P * T * CFC.sqrt P) = (6 : ℝ) • I₂ := by
    have hprod : CFC.sqrt P * T * CFC.sqrt P = (36 : ℝ) • I₂ := by
      rw [hsqrtP]; simp only [T, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [hprod]; exact cfc_sqrt_smul_one_finTwo (a := 36) (c := 6) (by norm_num) (by norm_num)
  have hmidST : CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) = (3 : ℝ) • I₂ := by
    rw [hsqrtS, Matrix.one_mul, Matrix.mul_one]
    exact cfc_sqrt_smul_one_finTwo (a := 9) (c := 3) (by norm_num) (by norm_num)
  have htrI : I₂.trace = 2 := by simp [I₂]
  refine ⟨S, P, T, PosDef.one, PosDef.one.smul (by norm_num), PosDef.one.smul (by norm_num),
    ?_, ?_⟩
  · have hunsquared : (S + T - 2 • CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace = 8 := by
      rw [hmidST, two_nsmul]
      simp only [S, T, trace_sub, trace_add, trace_smul, htrI, smul_eq_mul]; norm_num
    have hbures : frameBuresDist S T = Real.sqrt 8 := by
      rw [frameBuresDist, hmidST]; simp only [S, T, trace_smul, htrI, smul_eq_mul]; norm_num
    rw [hbures, hunsquared]; intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · rw [hmidSP, hmidPT, hmidST, two_nsmul, two_nsmul, two_nsmul]
    simp only [S, P, T, trace_sub, trace_add, trace_smul, htrI, smul_eq_mul]; norm_num

private lemma trace_sq_eq_trace_mul_self_add_two_det (R : Matrix (Fin 2) (Fin 2) ℝ) :
    R.trace ^ 2 = (R * R).trace + 2 * R.det := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.det_fin_two]; ring

open scoped _root_.Matrix.Norms.L2Operator in
/-- Explicit non-commuting `2 × 2` positive-definite witness
(`A = [[10, 0], [0, 1]]`, `B = [[11, 1], [1, 2]]`, `S = A * A`, `T = B * B`) with
`frameBuresDist S T < ‖CFC.sqrt S - CFC.sqrt T‖` in the `ℓ²` operator norm. -/
theorem exists_posDef_frameBuresDist_lt_l2OpNorm_sqrt_sub_finTwo :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ T.PosDef ∧ frameBuresDist S T < ‖CFC.sqrt S - CFC.sqrt T‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![10, 0], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11, 1], ![1, 2]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := A * A
  let T : Matrix (Fin 2) (Fin 2) ℝ := B * B
  have hA_herm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hvec_ne {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  have hA_pd : A.PosDef := PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, A, of_apply,
      cons_val_zero, cons_val_one]
    rcases hvec_ne hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
  have hB_pd : B.PosDef := PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, B, of_apply,
      cons_val_zero, cons_val_one]
    rcases hvec_ne hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hS_pd : S.PosDef := (show congruenceMap 1 A = S by
    rw [congruenceMap, Matrix.mul_one, show Aᵀ = A by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA_herm.eq]) ▸
    posDef_congruenceMap PosDef.one hA_pd.isUnit
  have hT_pd : T.PosDef := (show congruenceMap 1 B = T by
    rw [congruenceMap, Matrix.mul_one, show Bᵀ = B by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hB_herm.eq]) ▸
    posDef_congruenceMap PosDef.one hB_pd.isUnit
  have hsqrtS : CFC.sqrt S = A := CFC.sqrt_unique rfl hA_pd.posSemidef.nonneg
  have hsqrtT : CFC.sqrt T = B := CFC.sqrt_unique rfl hB_pd.posSemidef.nonneg
  have hop_ge : 2 ≤ ‖CFC.sqrt S - CFC.sqrt T‖ := by
    rw [hsqrtS, hsqrtT]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
    have hAv_sq : ‖toEuclideanCLM (𝕜 := ℝ) (A - B) v‖ ^ 2 = 8 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, A, B, Fin.sum_univ_two]; norm_num
    have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) (A - B)) v
    rw [l2_opNorm_toEuclideanCLM] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hAv_sq, mul_pow, hv_sq] at hsq
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by linarith : (2 : ℝ) ^ 2 ≤ ‖A - B‖ ^ 2)
  have hbures_lt : frameBuresDist S T < 2 := by
    set K := A * T * A; set R := CFC.sqrt K
    have hR_psd : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
    have hK_psd : K.PosSemidef := (show K = CFC.sqrt S * T * CFC.sqrt S by rw [hsqrtS]) ▸
      posSemidef_sqrt_conj S hT_pd.posSemidef
    have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK_psd.nonneg
    have hK_tr : K.trace = 12205 := by simp [K, T, A, B, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hK_det : K.det = 210 ^ 2 := by simp [K, T, A, B, Matrix.det_fin_two]; norm_num
    have hR_det : R.det = 210 :=
      (sq_eq_sq₀ hR_psd.det_nonneg (by norm_num)).mp (by rw [sq, ← det_mul, hRR, hK_det])
    have hR_tr_sq : R.trace ^ 2 = 12625 := by
      rw [trace_sq_eq_trace_mul_self_add_two_det, hRR, hK_tr, hR_det]; norm_num
    have hR_tr_gt : 112 < R.trace :=
      (sq_lt_sq₀ (by norm_num) hR_psd.trace_nonneg).mp (by rw [hR_tr_sq]; norm_num)
    have hS_tr : S.trace = 101 := by simp [S, A, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hT_tr : T.trace = 127 := by simp [T, B, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hbures_sq : frameBuresDist S T ^ 2 < 2 ^ 2 := by
      rw [frameBuresDist_sq hS_pd.posSemidef hT_pd.posSemidef, hsqrtS, hS_tr, hT_tr]
      change (101 : ℝ) + 127 - 2 * R.trace < 2 ^ 2; linarith
    exact (sq_lt_sq₀ (frameBuresDist_nonneg hS_pd.posSemidef hT_pd.posSemidef)
      (by norm_num)).mp hbures_sq
  exact ⟨S, T, hS_pd, hT_pd, hbures_lt.trans_le hop_ge⟩

end Matrix

end Papers.arxiv_2501_02602

end

end
