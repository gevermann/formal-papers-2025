module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.FunctionEncoder
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation

import PaperLib.Probability.Concentration.MatrixBernstein.Classic
import PaperLib.Probability.Concentration.MatrixBernstein.Rectangular
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite-Sample Least-Squares Concentration Bounds (`\Cref{thm:LS_Error}` and Appendix)

This module formalizes `\Cref{thm:LS_Error}` (Section 3, L301-309) and its complete Matrix/Vector
Bernstein and resolvent perturbation proof from the Appendix (`\label{sec:appendix}`, L686-808) of
*Zero-Shot Transferable Solution Method for Parametric Optimal Control Problems*
(`arXiv:2509.18404` (`2026-03-11`)):

1. **Population least-squares quantities and boundedness (`\eqref{eq:ls_solution_pop}`,
   `\eqref{eq:B_star_bound}`, `\eqref{eq:r_star_bound}`)**:
   `FunctionEncoder.popGram`, `FunctionEncoder.popRHS`, `FunctionEncoder.popCoeffs`,
   `FunctionEncoder.empiricalCoeffs`, `FunctionEncoder.isHermitian_popGram`,
   `FunctionEncoder.norm_popGram_le`, and `FunctionEncoder.norm_popRHS_le`.
2. **Deterministic inverse Gram & least-squares coefficient perturbation
   (`\eqref{eq:N_large_enough}`, `\eqref{eq:bound_BM_inverse}`, `\eqref{eq:bound_BM_B_inverse}`,
   L798-808)**:
   `FunctionEncoder.norm_empiricalCoeffs_sub_popCoeffs_le` bounds `‖c_M - c_*‖₂` whenever
   `‖B_M - B_*‖₂ ≤ (1 / 2) * λ_min(B_*)`.
3. **Matrix & Rectangular Bernstein concentration (`\eqref{eq:bound_B}`, `\eqref{eq:bound_r}`,
   L736-767)**:
   - `FunctionEncoder.probReal_opNorm_empiricalGram_sub_ge_le` applies
     `Matrix.matrix_bernstein_norm` (Tropp Theorem 6.6.1) to `Z_i = Φ(X_i)ᵀ Φ(X_i) - B_*`,
     yielding the exact prefactor `2 * p`, and
     `FunctionEncoder.one_sub_le_probReal_opNorm_empiricalGram_sub_le` gives the exact
     `\eqref{eq:bound_B}` confidence bound with `ln(2p/δ)`.
   - `FunctionEncoder.probReal_norm_empiricalRHS_sub_ge_le_rect` applies
     `Matrix.rectangular_matrix_bernstein_norm` to `p × 1` column vectors
     `w_i = Φ(X_i)ᵀ u(X_i) - r_*`, yielding the exact prefactor `p + 1`, and
     `FunctionEncoder.one_sub_le_probReal_norm_empiricalRHS_sub_le` gives the exact
     `\eqref{eq:bound_r}` confidence bound with `ln((p+1)/δ)` (alongside the dimension-free
     `4 * exp(...)` dilation bound `FunctionEncoder.probReal_norm_empiricalRHS_sub_ge_le`).
4. **High-probability finite-sample least-squares error bound (`\Cref{thm:LS_Error}`)**:
   `FunctionEncoder.one_sub_le_probReal_norm_empiricalCoeffs_sub_le` and
   `FunctionEncoder.one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le` combine the Matrix and
   Rectangular Bernstein tail bounds via union bound (`δ / 2` per event, giving `ln(4p/δ)` and
   `ln(2(p+1)/δ)`) for sample sizes `M` satisfying the explicit Bernstein threshold, together with
   a concrete non-vacuity witness `FunctionEncoder.exists_nontrivial_lsError_witness`.

## Main declarations

- `FunctionEncoder.popGram`, `FunctionEncoder.popRHS`, `FunctionEncoder.popCoeffs`,
  `FunctionEncoder.empiricalCoeffs`, `FunctionEncoder.isHermitian_popGram`,
  `FunctionEncoder.norm_popGram_le`, `FunctionEncoder.norm_popRHS_le`
- `FunctionEncoder.norm_empiricalCoeffs_sub_popCoeffs_le`
- `FunctionEncoder.probReal_opNorm_empiricalGram_sub_ge_le`,
  `FunctionEncoder.probReal_norm_empiricalRHS_sub_ge_le`,
  `FunctionEncoder.probReal_norm_empiricalRHS_sub_ge_le_rect`
- `FunctionEncoder.bernsteinRadius`,
  `FunctionEncoder.one_sub_le_probReal_opNorm_empiricalGram_sub_le`,
  `FunctionEncoder.one_sub_le_probReal_norm_empiricalRHS_sub_le`,
  `FunctionEncoder.one_sub_le_probReal_norm_empiricalCoeffs_sub_le`,
  `FunctionEncoder.one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le`
- `FunctionEncoder.exists_nontrivial_lsError_witness`

## Source correspondence

From `arxiv-ver.tex`:
- `\Cref{thm:LS_Error}` (`\label{thm:LS_Error}`, L301-309) and Appendix proof
  (`\label{sec:appendix}`, L686-808):
  - `\eqref{eq:ls_solution_pop}`, `\eqref{eq:ls_solution_sa}` (L688-719): `popGram`, `popRHS`,
    `popCoeffs`, `empiricalCoeffs`.
  - `\eqref{eq:B_star_bound}`, `\eqref{eq:r_star_bound}` (L726-733): `norm_popGram_le`,
    `norm_popRHS_le`.
  - `\eqref{eq:bound_B}`, `\eqref{eq:bound_r}` (L736-767):
    `probReal_opNorm_empiricalGram_sub_ge_le`, `one_sub_le_probReal_opNorm_empiricalGram_sub_le`,
    `probReal_norm_empiricalRHS_sub_ge_le_rect`, `one_sub_le_probReal_norm_empiricalRHS_sub_le`.
  - `\eqref{eq:N_large_enough}`–`\eqref{eq:bound_BM_B_inverse}` and L798-808:
    `norm_empiricalCoeffs_sub_popCoeffs_le`,
    `one_sub_le_probReal_norm_empiricalCoeffs_sub_le`,
    `one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le`.

## Formalization notes

- In Appendix L805-806, combining `\eqref{eq:bound_B}` (prefactor `2p`) and `\eqref{eq:bound_r}`
  (prefactor `p + 1`) via union bound for total failure probability `δ` requires evaluating each
  tail bound at `δ / 2`, yielding `ln(4p/δ)` and `ln(2(p+1)/δ)` (both bounded by `ln(4p/δ)` for
  `p ≥ 1`, and by `3 ln(p/δ)` for `p ≥ 2`; at `p = 1`, the literal `ln(p/δ)` bound in
  `\Cref{thm:LS_Error}` fails as `δ → 1⁻`; see `Papers/arxiv_2509_18404/ConcentrationBridge.lean`).
- In `\Cref{thm:LS_Error}` (L301-309), the informal statement leaves implicit the sample-size
  threshold `\eqref{eq:N_large_enough}` and `ln(...) ≤ M` used in Appendix L771-774.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_18404

namespace FunctionEncoder

/-! ### Population Least-Squares Quantities & Boundedness -/

section PopulationLS

variable {Ω Z : Type*} [MeasurableSpace Ω] {p m M : ℕ}

/-- Population Gram matrix `B_* = E[Φ(X)ᵀ Φ(X)] ∈ ℝ^{p × p}` (`\eqref{eq:ls_solution_pop}`). -/
noncomputable def popGram (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) : Matrix (Fin p) (Fin p) ℝ :=
  ∫ ω, (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω) ∂μ

/-- Definitional expansion of `FunctionEncoder.popGram`. -/
lemma popGram_def (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z) :
    popGram μ φ X = ∫ ω, (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω) ∂μ := rfl

/-- Population right-hand side correlation vector `r_* = E[Φ(X)ᵀ u(X)] ∈ ℝ^p`
(`\eqref{eq:ls_solution_pop}`). -/
noncomputable def popRHS (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  ∫ ω, (featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp ∂μ

/-- Definitional expansion of `FunctionEncoder.popRHS`. -/
lemma popRHS_def (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m)) :
    popRHS μ φ X u = ∫ ω, (featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp ∂μ := rfl

/-- Population least-squares coefficient vector `c_* = B_*⁻¹ r_*` (`\eqref{eq:ls_solution_pop}`).
-/
noncomputable def popCoeffs (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  (popGram μ φ X)⁻¹ *ᵥ popRHS μ φ X u

/-- Definitional expansion of `FunctionEncoder.popCoeffs`. -/
lemma popCoeffs_def (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m)) :
    popCoeffs μ φ X u = (popGram μ φ X)⁻¹ *ᵥ popRHS μ φ X u := rfl

/-- Sample-average least-squares coefficient vector `c_M = B_M⁻¹ r_M` (`\eqref{eq:ls_solution_sa}`).
-/
noncomputable def empiricalCoeffs (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  (empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u

/-- Definitional expansion of `FunctionEncoder.empiricalCoeffs`. -/
lemma empiricalCoeffs_def (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    empiricalCoeffs φ z u = (empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u := rfl

private lemma isSymm_transpose_mul_self {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (Aᵀ * A).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma l2_opNorm_transpose_mul_self {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  rw [sq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

/-- `popGram μ φ X` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_popGram (μ : Measure Ω) (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (X : Ω → Z) : (popGram μ φ X).IsHermitian := by
  by_cases hint : Integrable (fun ω ↦ (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω)) μ
  · let trCLM : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose
          map_add' := Matrix.transpose_add
          map_smul' := Matrix.transpose_smul }
    rw [Matrix.isHermitian_iff_isSymm]
    change (popGram μ φ X)ᵀ = popGram μ φ X
    rw [popGram_def]
    change trCLM (∫ ω, (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω) ∂μ) = _
    rw [← trCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (isSymm_transpose_mul_self (featureMatrix φ (X ω))).eq
  · rw [popGram_def, integral_undef hint]
    exact Matrix.isHermitian_zero

/-- **Population Gram operator-norm bound (`\eqref{eq:B_star_bound}`)**: if
`‖Φ(X ω)‖ ^ 2 ≤ C₁` almost surely under a probability measure `μ`, then `‖popGram μ φ X‖ ≤ C₁`. -/
theorem norm_popGram_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (hX_meas : AEMeasurable (fun ω ↦ (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω)) μ)
    {C₁ : ℝ} (hC₁ : ∀ᵐ ω ∂μ, ‖featureMatrix φ (X ω)‖ ^ 2 ≤ C₁) :
    ‖popGram μ φ X‖ ≤ C₁ := by
  have hnorm_ae : ∀ᵐ ω ∂μ, ‖(featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω)‖ ≤ C₁ := by
    filter_upwards [hC₁] with ω hω
    rwa [l2_opNorm_transpose_mul_self]
  have hint : Integrable (fun ω ↦ (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω)) μ :=
    Integrable.of_bound hX_meas.aestronglyMeasurable C₁ hnorm_ae
  calc ‖popGram μ φ X‖
      ≤ ∫ ω, ‖(featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, C₁ ∂μ :=
        integral_mono_ae hint.norm (integrable_const C₁) hnorm_ae
    _ = C₁ := by simp

/-- **Population RHS Euclidean-norm bound (`\eqref{eq:r_star_bound}`)**: if
`‖Φ(X ω)ᵀ *ᵥ u(X ω)‖₂ ≤ C₂` almost surely under a probability measure `μ`, then
`‖WithLp.toLp 2 (popRHS μ φ X u)‖ ≤ C₂`. -/
theorem norm_popRHS_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m))
    (hr_meas : AEMeasurable
      (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp)) μ)
    {C₂ : ℝ}
    (hC₂ : ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp)‖ ≤ C₂) :
    ‖WithLp.toLp 2 (popRHS μ φ X u)‖ ≤ C₂ := by
  let e : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap
  let eInv : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin p → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap
  have hint_euclid :
      Integrable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp)) μ :=
    Integrable.of_bound hr_meas.aestronglyMeasurable C₂ hC₂
  have hint : Integrable (fun ω ↦ (featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp) μ :=
    eInv.integrable_comp hint_euclid
  have hcomm : WithLp.toLp 2 (popRHS μ φ X u) =
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp) ∂μ := by
    change e (∫ ω, (featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp ∂μ) = _
    exact (e.integral_comp_comm hint).symm
  calc ‖WithLp.toLp 2 (popRHS μ φ X u)‖
      = ‖∫ ω, WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp) ∂μ‖ := by rw [hcomm]
    _ ≤ ∫ ω, ‖WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, C₂ ∂μ :=
        integral_mono_ae hint_euclid.norm (integrable_const C₂) hC₂
    _ = C₂ := by simp

end PopulationLS

/-! ### Deterministic Matrix-Inverse & LS Coefficient Perturbation
(`\eqref{eq:N_large_enough}`–L808) -/

section DeterministicPerturbation

private lemma l2_opNorm_mulVec_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hTv : T (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := by
    ext i
    rfl
  rw [← hTv, Matrix.l2_opNorm_def]
  exact T.le_opNorm (WithLp.toLp 2 v)

/-- **Deterministic least-squares coefficient perturbation bound (Appendix L771-808)**:
if `B_* := popGram μ φ X` is positive definite (`[NeZero p]`), `‖r_*‖₂ ≤ C₂`, and the sample Gram
matrix `B_M := empiricalGram φ z` satisfies `‖B_M - B_*‖ ≤ (1 / 2) * λ_min(B_*)`, then:
1. `B_M` is positive definite,
2. `‖B_M⁻¹‖ ≤ 2 / λ_min(B_*)`,
3. `‖B_M⁻¹ - B_*⁻¹‖ ≤ (2 / λ_min(B_*) ^ 2) * ‖B_M - B_*‖`, and
4. `‖c_M - c_*‖₂ ≤ (2 / λ_min(B_*)) * ‖r_M - r_*‖₂ + (2 * C₂ / λ_min(B_*) ^ 2) * ‖B_M - B_*‖`. -/
theorem norm_empiricalCoeffs_sub_popCoeffs_le {Ω Z : Type*} [MeasurableSpace Ω]
    {p m M : ℕ} [NeZero p] (μ : Measure Ω)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z) (u : Z → EuclideanSpace ℝ (Fin m))
    (z : Fin M → Z) (uSamp : Fin M → EuclideanSpace ℝ (Fin m))
    (hB_star : (popGram μ φ X).PosDef)
    {C₂ : ℝ} (hr_star : ‖WithLp.toLp 2 (popRHS μ φ X u)‖ ≤ C₂)
    (hB_close :
      ‖empiricalGram φ z - popGram μ φ X‖ ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X)) :
    (empiricalGram φ z).PosDef ∧
    ‖(empiricalGram φ z)⁻¹‖ ≤ 2 / Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X) ∧
    ‖(empiricalGram φ z)⁻¹ - (popGram μ φ X)⁻¹‖ ≤
      (2 / Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X) ^ 2) *
        ‖empiricalGram φ z - popGram μ φ X‖ ∧
    ‖WithLp.toLp 2 (empiricalCoeffs φ z uSamp - popCoeffs μ φ X u)‖ ≤
      (2 / Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X)) *
          ‖WithLp.toLp 2 (empiricalRHS φ z uSamp - popRHS μ φ X u)‖ +
        (2 * C₂ / Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X) ^ 2) *
          ‖empiricalGram φ z - popGram μ φ X‖ := by
  let Bstar := popGram μ φ X
  let BM := empiricalGram φ z
  let rstar := popRHS μ φ X u
  let rM := empiricalRHS φ z uSamp
  let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X)
  have hlam_pos : 0 < lam := hB_star.minEigenvalue_pos
  have hBM_herm : BM.IsHermitian := (posSemidef_empiricalGram φ z).isHermitian
  have hclose' : ‖Bstar - BM‖ ≤ (1 / 2 : ℝ) * lam := by
    rw [norm_sub_rev]
    exact hB_close
  have hBM_pd : BM.PosDef :=
    hB_star.posDef_of_l2_opNorm_sub_le hBM_herm (by norm_num) hclose'
  have hBM_inv_le : ‖BM⁻¹‖ ≤ 2 / lam := by
    have hraw := hB_star.l2_opNorm_inv_le_of_l2_opNorm_sub_le hBM_herm (by norm_num) hclose'
    have hhalf : ((1 - (1 / 2 : ℝ)) * lam)⁻¹ = 2 / lam := by
      field_simp [hlam_pos.ne']
      norm_num
    rwa [hhalf] at hraw
  have hinv_sub_le : ‖BM⁻¹ - Bstar⁻¹‖ ≤ (2 / lam ^ 2) * ‖BM - Bstar‖ := by
    have hraw := hB_star.l2_opNorm_inv_sub_inv_le hBM_herm (by norm_num) hclose'
    have hhalf : ‖Bstar - BM‖ / ((1 - (1 / 2 : ℝ)) * lam ^ 2) =
        (2 / lam ^ 2) * ‖BM - Bstar‖ := by
      rw [norm_sub_rev]
      field_simp [hlam_pos.ne']
      norm_num
    rwa [hhalf] at hraw
  have hdecomp : empiricalCoeffs φ z uSamp - popCoeffs μ φ X u =
      BM⁻¹ *ᵥ (rM - rstar) + (BM⁻¹ - Bstar⁻¹) *ᵥ rstar := by
    rw [empiricalCoeffs_def, popCoeffs_def]
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  have htri : ‖WithLp.toLp 2 (empiricalCoeffs φ z uSamp - popCoeffs μ φ X u)‖ ≤
      ‖WithLp.toLp 2 (BM⁻¹ *ᵥ (rM - rstar))‖ +
        ‖WithLp.toLp 2 ((BM⁻¹ - Bstar⁻¹) *ᵥ rstar)‖ := by
    rw [hdecomp, WithLp.toLp_add]
    exact norm_add_le _ _
  have hterm1 : ‖WithLp.toLp 2 (BM⁻¹ *ᵥ (rM - rstar))‖ ≤
      (2 / lam) * ‖WithLp.toLp 2 (rM - rstar)‖ :=
    (l2_opNorm_mulVec_le BM⁻¹ (rM - rstar)).trans
      (mul_le_mul_of_nonneg_right hBM_inv_le (norm_nonneg _))
  have hterm2 : ‖WithLp.toLp 2 ((BM⁻¹ - Bstar⁻¹) *ᵥ rstar)‖ ≤
      (2 * C₂ / lam ^ 2) * ‖BM - Bstar‖ := by
    calc ‖WithLp.toLp 2 ((BM⁻¹ - Bstar⁻¹) *ᵥ rstar)‖
        ≤ ‖BM⁻¹ - Bstar⁻¹‖ * ‖WithLp.toLp 2 rstar‖ := l2_opNorm_mulVec_le _ _
      _ ≤ ((2 / lam ^ 2) * ‖BM - Bstar‖) * C₂ :=
          mul_le_mul hinv_sub_le hr_star (norm_nonneg _)
            (mul_nonneg (by positivity) (norm_nonneg _))
      _ = (2 * C₂ / lam ^ 2) * ‖BM - Bstar‖ := by ring
  refine ⟨hBM_pd, hBM_inv_le, hinv_sub_le, htri.trans (add_le_add hterm1 hterm2)⟩

end DeterministicPerturbation

/-! ### Matrix & Rectangular Bernstein Concentration Bounds (`\eqref{eq:bound_B}`,
  `\eqref{eq:bound_r}`)
-/

section ConcentrationBounds

private lemma probReal_union_setOf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P Q : Ω → Prop) :
    μ.real {ω | P ω ∨ Q ω} ≤ μ.real {ω | P ω} + μ.real {ω | Q ω} := by
  have heq : {ω | P ω ∨ Q ω} = {ω | P ω} ∪ {ω | Q ω} := by ext ω; simp
  rw [heq]
  exact measureReal_union_le _ _

private lemma one_sub_le_probReal_of_not_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (hP : MeasurableSet {ω | P ω})
    {δ : ℝ} (hfail : μ.real {ω | ¬ P ω} ≤ δ) :
    1 - δ ≤ μ.real {ω | P ω} := by
  have hcompl : {ω | ¬ P ω} = {ω | P ω}ᶜ := by ext ω; simp
  rw [hcompl, measureReal_compl hP, probReal_univ] at hfail
  linarith

private lemma measurable_featureMatrix {Z : Type*} [MeasurableSpace Z] {p m : ℕ}
    {φ : Fin p → Z → EuclideanSpace ℝ (Fin m)} (hφ : ∀ j : Fin p, Measurable (φ j)) :
    Measurable (featureMatrix φ) := by
  have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
  change Measurable (fun (z : Z) (r : Fin m) (c : Fin p) ↦ (φ c z).ofLp r)
  rw [measurable_pi_iff]
  intro r
  rw [measurable_pi_iff]
  intro c
  exact (measurable_pi_iff.mp (hofLp.measurable.comp (hφ c))) r

private lemma measurable_gram_term {Z : Type*} [MeasurableSpace Z] {p m : ℕ}
    {φ : Fin p → Z → EuclideanSpace ℝ (Fin m)} (hφ : ∀ j : Fin p, Measurable (φ j)) :
    Measurable (fun z : Z ↦ (featureMatrix φ z)ᵀ * featureMatrix φ z) := by
  have hf := measurable_featureMatrix hφ
  change Measurable (fun (z : Z) (i : Fin p) (j : Fin p) ↦
    ∑ k : Fin m, featureMatrix φ z k i * featureMatrix φ z k j)
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
  have hki : Measurable (fun z : Z ↦ featureMatrix φ z k i) :=
    (measurable_pi_iff.mp ((measurable_pi_iff.mp hf) k)) i
  have hkj : Measurable (fun z : Z ↦ featureMatrix φ z k j) :=
    (measurable_pi_iff.mp ((measurable_pi_iff.mp hf) k)) j
  exact hki.mul hkj

private lemma measurable_rhs_term {Z : Type*} [MeasurableSpace Z] {p m : ℕ}
    {φ : Fin p → Z → EuclideanSpace ℝ (Fin m)} (hφ : ∀ j : Fin p, Measurable (φ j))
    {u : Z → EuclideanSpace ℝ (Fin m)} (hu : Measurable u) :
    Measurable (fun z : Z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)) := by
  have hf := measurable_featureMatrix hφ
  have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
  have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
  refine htoLp.measurable.comp ?_
  rw [measurable_pi_iff]
  intro i
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
  have hki : Measurable (fun z : Z ↦ featureMatrix φ z k i) :=
    (measurable_pi_iff.mp ((measurable_pi_iff.mp hf) k)) i
  have huk : Measurable (fun z : Z ↦ (u z).ofLp k) :=
    (measurable_pi_iff.mp (hofLp.measurable.comp hu)) k
  exact hki.mul huk

private lemma measurable_empiricalGram {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {p m M : ℕ} (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (X : Fin M → Ω → Z) (hX_meas : ∀ i : Fin M, Measurable (X i)) :
    Measurable (fun ω : Ω ↦ empiricalGram φ (fun k ↦ X k ω)) := by
  change Measurable (fun (ω : Ω) (r : Fin p) (c : Fin p) ↦
    (empiricalGram φ (fun k ↦ X k ω)) r c)
  rw [measurable_pi_iff]
  intro r
  rw [measurable_pi_iff]
  intro c
  simp only [empiricalGram_eq_average_transpose_mul, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hk := (measurable_gram_term hφ_meas).comp (hX_meas k)
  exact (measurable_pi_iff.mp ((measurable_pi_iff.mp hk) r)) c

private lemma measurable_empiricalRHS {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {p m M : ℕ} (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    (X : Fin M → Ω → Z) (hX_meas : ∀ i : Fin M, Measurable (X i)) :
    Measurable (fun ω : Ω ↦ empiricalRHS φ (fun k ↦ X k ω) (fun k ↦ u (X k ω))) := by
  rw [measurable_pi_iff]
  intro r
  simp only [empiricalRHS_eq_average_transpose_mulVec, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hk := (measurable_rhs_term hφ_meas hu_meas).comp (hX_meas k)
  have hk' :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap.continuous.measurable.comp hk
  exact (measurable_pi_iff.mp hk') r

/-- **Sample Gram matrix Bernstein concentration (`\eqref{eq:bound_B}`, Tropp Theorem 6.6.1,
L736-763)**: for `[NeZero M]`, `[NeZero p]`, and i.i.d. samples `X : Fin M → Ω → Z` under a
probability measure `μ` with `‖Φ(X i ω)‖ ^ 2 ≤ C₁` almost surely (`0 < C₁`), for every `t ≥ 0`:
`μ.real {ω | t ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} ≤`
`2 * (p : ℝ) * Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t)))`. -/
theorem probReal_opNorm_empiricalGram_sub_ge_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ}
    [NeZero p] [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) ∂μ = popGram μ φ (X 0))
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ C₁)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} ≤
      2 * (p : ℝ) * Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t))) := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (NeZero.pos p)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ)).trans (by linarith)
  · set Bstar : Matrix (Fin p) (Fin p) ℝ := popGram μ φ (X 0)
    let g : Z → Matrix (Fin p) (Fin p) ℝ :=
      fun z ↦ (featureMatrix φ z)ᵀ * featureMatrix φ z - Bstar
    have hg_meas : Measurable g := (measurable_gram_term hφ_meas).sub measurable_const
    let Zmat : Fin M → Ω → Matrix (Fin p) (Fin p) ℝ := fun i ω ↦ g (X i ω)
    have hZ_ind : iIndepFun Zmat μ := hX_ind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hZ_meas : ∀ i : Fin M, AEMeasurable (Zmat i) μ := fun i ↦
      (hg_meas.comp (hX_meas i)).aemeasurable
    have hA_meas : ∀ i : Fin M,
        AEMeasurable (fun ω ↦ (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω)) μ := fun i ↦
      ((measurable_gram_term hφ_meas).comp (hX_meas i)).aemeasurable
    have hBstar_norm : ‖Bstar‖ ≤ C₁ := norm_popGram_le φ (X 0) (hA_meas 0) (hC₁ 0)
    have hA_int : ∀ i : Fin M,
        Integrable (fun ω ↦ (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω)) μ := fun i ↦
      Integrable.of_bound (hA_meas i).aestronglyMeasurable C₁ (by
        filter_upwards [hC₁ i] with ω hω
        rwa [l2_opNorm_transpose_mul_self])
    have hZ_symm_all : ∀ (i : Fin M) (ω : Ω), (Zmat i ω).IsSymm := fun i ω ↦
      (isSymm_transpose_mul_self _).sub
        (Matrix.isHermitian_iff_isSymm.mp (isHermitian_popGram μ φ (X 0)))
    have hZ_symm : ∀ i ∈ (univ : Finset (Fin M)), ∀ᵐ ω ∂μ, (Zmat i ω).IsSymm :=
      fun i _ ↦ Filter.Eventually.of_forall (hZ_symm_all i)
    have hZ_mean : ∀ i ∈ (univ : Finset (Fin M)), ∫ ω, Zmat i ω ∂μ = 0 := by
      intro i _
      change ∫ ω, ((featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) - Bstar) ∂μ = 0
      rw [integral_sub (hA_int i) (integrable_const Bstar), integral_const, probReal_univ,
        one_smul, hX_ident i, sub_self]
    have hZ_bdd : ∀ i ∈ (univ : Finset (Fin M)), ∀ᵐ ω ∂μ, ‖Zmat i ω‖ ≤ 2 * C₁ := by
      intro i _
      filter_upwards [hC₁ i] with ω hω
      calc ‖Zmat i ω‖
          ≤ ‖(featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω)‖ + ‖Bstar‖ :=
            norm_sub_le _ _
        _ = ‖featureMatrix φ (X i ω)‖ ^ 2 + ‖Bstar‖ := by rw [l2_opNorm_transpose_mul_self]
        _ ≤ C₁ + C₁ := add_le_add hω hBstar_norm
        _ = 2 * C₁ := by ring
    let V : Matrix (Fin p) (Fin p) ℝ := ∑ i ∈ (univ : Finset (Fin M)), ∫ ω, (Zmat i ω) ^ 2 ∂μ
    have hV_term_norm : ∀ i : Fin M, ‖∫ ω, (Zmat i ω) ^ 2 ∂μ‖ ≤ 2 * C₁ ^ 2 := by
      intro i
      let Ai : Ω → Matrix (Fin p) (Fin p) ℝ :=
        fun ω ↦ (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω)
      have hAi_sq_int : Integrable (fun ω ↦ (Ai ω) ^ 2) μ :=
        Integrable.of_bound (((hA_meas i).pow_const 2).aestronglyMeasurable) (C₁ ^ 2) (by
          filter_upwards [hC₁ i] with ω hω
          calc ‖(Ai ω) ^ 2‖
              ≤ ‖Ai ω‖ ^ 2 := norm_pow_le' _ (by omega)
            _ = (‖featureMatrix φ (X i ω)‖ ^ 2) ^ 2 := by
                simp only [Ai, l2_opNorm_transpose_mul_self]
            _ ≤ C₁ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hω 2)
      let mulR : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A ↦ A * Bstar
            map_add' := fun A B ↦ add_mul A B Bstar
            map_smul' := fun c A ↦ smul_mul_assoc c A Bstar }
      let mulL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A ↦ Bstar * A
            map_add' := fun A B ↦ mul_add Bstar A B
            map_smul' := fun c A ↦ mul_smul_comm c Bstar A }
      have hsplit : ∫ ω, (Zmat i ω) ^ 2 ∂μ = (∫ ω, (Ai ω) ^ 2 ∂μ) - Bstar ^ 2 := by
        have hpt : (fun ω ↦ (Zmat i ω) ^ 2) =
            fun ω ↦ ((Ai ω) ^ 2 - Ai ω * Bstar) - Bstar * Ai ω + Bstar ^ 2 := by
          funext ω
          have hdef : Zmat i ω = Ai ω - Bstar := rfl
          rw [hdef, sq, sq, sq, sub_mul, mul_sub, mul_sub]
          abel_nf
        have h12 : Integrable (fun ω ↦ Ai ω ^ 2 - Ai ω * Bstar) μ :=
          hAi_sq_int.sub ((hA_int i).mul_const Bstar)
        have h123 : Integrable (fun ω ↦ (Ai ω ^ 2 - Ai ω * Bstar) - Bstar * Ai ω) μ :=
          h12.sub ((hA_int i).const_mul Bstar)
        rw [hpt, integral_add h123 (integrable_const (Bstar ^ 2)),
          integral_sub h12 ((hA_int i).const_mul Bstar),
          integral_sub hAi_sq_int ((hA_int i).mul_const Bstar)]
        have h1 : ∫ ω, Ai ω * Bstar ∂μ = Bstar ^ 2 := by
          change ∫ ω, mulR (Ai ω) ∂μ = Bstar ^ 2
          rw [mulR.integral_comp_comm (hA_int i)]
          change (∫ ω, Ai ω ∂μ) * Bstar = Bstar ^ 2
          rw [hX_ident i, sq]
        have h2 : ∫ ω, Bstar * Ai ω ∂μ = Bstar ^ 2 := by
          change ∫ ω, mulL (Ai ω) ∂μ = Bstar ^ 2
          rw [mulL.integral_comp_comm (hA_int i)]
          change Bstar * (∫ ω, Ai ω ∂μ) = Bstar ^ 2
          rw [hX_ident i, sq]
        rw [h1, h2, integral_const, probReal_univ, one_smul]
        abel
      rw [hsplit]
      calc ‖(∫ ω, (Ai ω) ^ 2 ∂μ) - Bstar ^ 2‖
          ≤ ‖∫ ω, (Ai ω) ^ 2 ∂μ‖ + ‖Bstar ^ 2‖ := norm_sub_le _ _
        _ ≤ (∫ ω, ‖(Ai ω) ^ 2‖ ∂μ) + ‖Bstar‖ ^ 2 :=
            add_le_add (norm_integral_le_integral_norm _) (norm_pow_le' _ (by omega))
        _ ≤ (∫ _ω : Ω, C₁ ^ 2 ∂μ) + C₁ ^ 2 := by
            refine add_le_add ?_ (pow_le_pow_left₀ (norm_nonneg _) hBstar_norm 2)
            refine integral_mono_ae hAi_sq_int.norm (integrable_const (C₁ ^ 2)) ?_
            filter_upwards [hC₁ i] with ω hω
            calc ‖(Ai ω) ^ 2‖
                ≤ ‖Ai ω‖ ^ 2 := norm_pow_le' _ (by omega)
              _ = (‖featureMatrix φ (X i ω)‖ ^ 2) ^ 2 := by
                  simp only [Ai, l2_opNorm_transpose_mul_self]
              _ ≤ C₁ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hω 2
        _ = 2 * C₁ ^ 2 := by simp; ring
    have hV_norm : ‖V‖ ≤ (M : ℝ) * (2 * C₁ ^ 2) := by
      calc ‖V‖
          ≤ ∑ i ∈ (univ : Finset (Fin M)), ‖∫ ω, (Zmat i ω) ^ 2 ∂μ‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ (univ : Finset (Fin M)), (2 * C₁ ^ 2) :=
            sum_le_sum fun i _ ↦ hV_term_norm i
        _ = (M : ℝ) * (2 * C₁ ^ 2) := by simp
    set s : ℝ := (M : ℝ) * t
    have hs_pos : 0 < s := mul_pos hM_pos ht_pos
    have hevent : {ω | t ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} =
        {ω | s ≤ ‖∑ i ∈ (univ : Finset (Fin M)), Zmat i ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hdiff : empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0) =
          (M : ℝ)⁻¹ • ∑ i ∈ (univ : Finset (Fin M)), Zmat i ω := by
        rw [empiricalGram_eq_average_transpose_mul]
        have hsum : ∑ i ∈ (univ : Finset (Fin M)), Zmat i ω =
            (∑ i : Fin M, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω)) -
              (M : ℝ) • Bstar := by
          simp [Zmat, g, sum_sub_distrib, Nat.cast_smul_eq_nsmul]
        rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
        ← div_eq_inv_mul, le_div_iff₀' hM_pos]
    rw [hevent]
    have hbern := Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas
      (s := univ) (by positivity) hZ_symm hZ_mean hZ_bdd hs_pos.le
    simp only [Fintype.card_fin] at hbern
    have hexp_le :
        Real.exp (-(s ^ 2 / 2) / (‖V‖ + 2 * C₁ * s / 3)) ≤
          Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t))) := by
      apply Real.exp_le_exp.mpr
      have hden_le : ‖V‖ + 2 * C₁ * s / 3 ≤
          (M : ℝ) * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t) := by
        have h1 : ‖V‖ + 2 * C₁ * s / 3 ≤
            (M : ℝ) * (2 * C₁ ^ 2) + 2 * C₁ * s / 3 := by linarith [hV_norm]
        exact h1.trans_eq (by simp only [s]; ring)
      have hfrac : -((M : ℝ) * t ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t)) =
          -(s ^ 2 / 2) / ((M : ℝ) * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * t)) := by
        simp only [s]
        field_simp [hM_pos.ne']
      rw [hfrac, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
    exact hbern.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

private lemma integral_norm_sq_rhs_dev_le {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p m M : ℕ} [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (u : Z → EuclideanSpace ℝ (Fin m))
    (X : Fin M → Ω → Z)
    (hv_meas : ∀ i : Fin M,
      AEMeasurable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ)
    (hv_int : ∀ i : Fin M,
      Integrable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ)
    (hX_ident : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    {C₂ : ℝ} (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    (i : Fin M) :
    ∫ ω, ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) -
        WithLp.toLp 2 (popRHS μ φ (X 0) u)‖ ^ 2 ∂μ ≤ 2 * C₂ ^ 2 := by
  set rstar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (popRHS μ φ (X 0) u)
  let vi : Ω → EuclideanSpace ℝ (Fin p) :=
    fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)
  have hvi_sq_int : Integrable (fun ω ↦ ‖vi ω‖ ^ 2) μ :=
    Integrable.of_bound (((hv_meas i).norm.pow_const 2).aestronglyMeasurable) (C₂ ^ 2) (by
      filter_upwards [hC₂ i] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hinner_int : Integrable (fun ω ↦ inner ℝ rstar (vi ω)) μ :=
    (innerSL ℝ rstar).integrable_comp (hv_int i)
  have hsub_int : Integrable (fun ω ↦ ‖vi ω‖ ^ 2 - 2 * inner ℝ rstar (vi ω)) μ :=
    hvi_sq_int.sub (hinner_int.const_mul 2)
  have hvar_id : ∫ ω, ‖vi ω - rstar‖ ^ 2 ∂μ = (∫ ω, ‖vi ω‖ ^ 2 ∂μ) - ‖rstar‖ ^ 2 := by
    have hpt : (fun ω ↦ ‖vi ω - rstar‖ ^ 2) =
        fun ω ↦ (‖vi ω‖ ^ 2 - 2 * inner ℝ rstar (vi ω)) + ‖rstar‖ ^ 2 := by
      ext ω
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hpt, integral_add hsub_int (integrable_const (‖rstar‖ ^ 2)),
      integral_sub hvi_sq_int (hinner_int.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hinner_eq : ∫ ω, inner ℝ rstar (vi ω) ∂μ = ‖rstar‖ ^ 2 := by
      change ∫ ω, (innerSL ℝ rstar) (vi ω) ∂μ = ‖rstar‖ ^ 2
      rw [(innerSL ℝ rstar).integral_comp_comm (hv_int i)]
      change inner ℝ rstar (∫ ω, vi ω ∂μ) = ‖rstar‖ ^ 2
      rw [hX_ident i, real_inner_self_eq_norm_sq]
    rw [hinner_eq]
    ring
  have hvi_sq_le : ∫ ω, ‖vi ω‖ ^ 2 ∂μ ≤ C₂ ^ 2 := by
    calc ∫ ω, ‖vi ω‖ ^ 2 ∂μ
        ≤ ∫ _ω : Ω, C₂ ^ 2 ∂μ := by
          refine integral_mono_ae hvi_sq_int (integrable_const (C₂ ^ 2)) ?_
          filter_upwards [hC₂ i] with ω hω
          exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      _ = C₂ ^ 2 := by simp
  linarith [sq_nonneg ‖rstar‖, sq_nonneg C₂]

private lemma rhsDev_norm_eq {Z : Type*} {p m M : ℕ} [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (u : Z → EuclideanSpace ℝ (Fin m))
    (rstar : EuclideanSpace ℝ (Fin p)) (z : Fin M → Z) :
    ‖WithLp.toLp 2 (empiricalRHS φ z (fun i ↦ u (z i))) - rstar‖ =
      (M : ℝ)⁻¹ *
        ‖∑ i ∈ (univ : Finset (Fin M)),
          (WithLp.toLp 2 ((featureMatrix φ (z i))ᵀ *ᵥ (u (z i)).ofLp) - rstar)‖ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hdiff :
      WithLp.toLp 2 (empiricalRHS φ z (fun i ↦ u (z i))) - rstar =
        (M : ℝ)⁻¹ •
          ∑ i ∈ (univ : Finset (Fin M)),
            (WithLp.toLp 2 ((featureMatrix φ (z i))ᵀ *ᵥ (u (z i)).ofLp) - rstar) := by
    rw [empiricalRHS_eq_average_transpose_mulVec, WithLp.toLp_smul]
    have hsum :
        ∑ i ∈ (univ : Finset (Fin M)),
          (WithLp.toLp 2 ((featureMatrix φ (z i))ᵀ *ᵥ (u (z i)).ofLp) - rstar) =
          WithLp.toLp 2 (∑ i : Fin M, (featureMatrix φ (z i))ᵀ *ᵥ (u (z i)).ofLp) -
            (M : ℝ) • rstar := by
      simp [sum_sub_distrib, WithLp.toLp_sum, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]

/-- **Dimension-free sample RHS vector Bernstein concentration**:
for `[NeZero M]` and i.i.d. samples `X : Fin M → Ω → Z` under a probability measure `μ` with
`‖Φ(X i ω)ᵀ *ᵥ u(X i ω)‖₂ ≤ C₂` almost surely (`0 < C₂`), for every `t ≥ 0`:
`μ.real {ω | t ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -`
`popRHS μ φ (X 0) u)‖} ≤`
`4 * Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t)))`. -/
theorem probReal_norm_empiricalRHS_sub_ge_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ} [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤
        ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖} ≤
      4 * Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ)).trans (by norm_num)
  · set rstar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (popRHS μ φ (X 0) u)
    let g : Z → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp) - rstar
    have hg_meas : Measurable g := (measurable_rhs_term hφ_meas hu_meas).sub measurable_const
    let W : Fin M → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ g (X i ω)
    have hW_ind : iIndepFun W μ := hX_ind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hW_meas : ∀ i : Fin M, AEMeasurable (W i) μ := fun i ↦
      (hg_meas.comp (hX_meas i)).aemeasurable
    have hv_meas : ∀ i : Fin M,
        AEMeasurable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ :=
      fun i ↦ ((measurable_rhs_term hφ_meas hu_meas).comp (hX_meas i)).aemeasurable
    have hrstar_norm : ‖rstar‖ ≤ C₂ := norm_popRHS_le φ (X 0) u (hv_meas 0) (hC₂ 0)
    have hv_int : ∀ i : Fin M,
        Integrable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ :=
      fun i ↦ Integrable.of_bound (hv_meas i).aestronglyMeasurable C₂ (hC₂ i)
    have hW_mean : ∀ i ∈ (univ : Finset (Fin M)), ∫ ω, W i ω ∂μ = 0 := by
      intro i _
      change ∫ ω, (WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) - rstar) ∂μ = 0
      rw [integral_sub (hv_int i) (integrable_const rstar), integral_const, probReal_univ,
        one_smul, hX_ident i, sub_self]
    have hW_bdd : ∀ i ∈ (univ : Finset (Fin M)), ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ 2 * C₂ := by
      intro i _
      filter_upwards [hC₂ i] with ω hω
      calc ‖W i ω‖
          ≤ ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ + ‖rstar‖ :=
            norm_sub_le _ _
        _ ≤ C₂ + C₂ := add_le_add hω hrstar_norm
        _ = 2 * C₂ := by ring
    have hW_var : ∑ i ∈ (univ : Finset (Fin M)), ∫ ω, ‖W i ω‖ ^ 2 ∂μ ≤
        (M : ℝ) * (2 * C₂ ^ 2) :=
      (sum_le_sum fun i _ ↦
        integral_norm_sq_rhs_dev_le φ u X hv_meas hv_int hX_ident hC₂ i).trans_eq (by simp)
    set s : ℝ := (M : ℝ) * t
    have hs_pos : 0 < s := mul_pos hM_pos ht_pos
    have hevent :
        {ω | t ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popRHS μ φ (X 0) u)‖} =
          {ω | s ≤ ‖∑ i ∈ (univ : Finset (Fin M)), W i ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithLp.toLp_sub]
      rw [rhsDev_norm_eq φ u rstar (fun i ↦ X i ω), ← div_eq_inv_mul, le_div_iff₀' hM_pos]
    rw [hevent]
    have hbern := ProbabilityTheory.probReal_norm_sum_euclidean_indep_ge_le
      hW_ind hW_meas (s_idx := univ) (by positivity) (by positivity) hW_mean hW_bdd hW_var
      hs_pos.le (Or.inl hs_pos)
    have hfrac : -((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t)) =
        -(s ^ 2 / 2) / ((M : ℝ) * (2 * C₂ ^ 2) + 2 * C₂ * s / 3) := by
      simp only [s]
      field_simp [hM_pos.ne']
    rw [hfrac]
    exact hbern

private lemma l2_opNorm_replicateCol_fin_one {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.replicateCol (Fin 1) v.ofLp‖ = ‖v‖ := by
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
    (Matrix.replicateCol (Fin 1) v.ofLp)
  have hTx (x : EuclideanSpace ℝ (Fin 1)) : T x = x.ofLp 0 • v := by
    refine PiLp.ext fun i ↦ ?_
    change (Matrix.replicateCol (Fin 1) v.ofLp *ᵥ x.ofLp) i = (x.ofLp 0 • v).ofLp i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hx_norm (x : EuclideanSpace ℝ (Fin 1)) : |x.ofLp 0| = ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    rw [← Real.sqrt_sq (abs_nonneg (x.ofLp 0)), ← hsq, Real.sqrt_sq (norm_nonneg x)]
  have hle : ‖T‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg v) fun x ↦ ?_
    rw [hTx x, norm_smul, Real.norm_eq_abs, hx_norm x, mul_comm]
  have hge : ‖v‖ ≤ ‖T‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_val : e₀.ofLp 0 = 1 := by simp [e₀]
    have h1 := T.le_opNorm e₀
    rw [hTx e₀, he₀_val, one_smul, he₀_norm, mul_one] at h1
    exact h1
  rw [Matrix.l2_opNorm_def]
  exact le_antisymm hle hge

private lemma l2_opNorm_replicateCol_mul_transpose {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.replicateCol (Fin 1) v.ofLp * (Matrix.replicateCol (Fin 1) v.ofLp)ᵀ‖ = ‖v‖ ^ 2 := by
  let A : Matrix (Fin p) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v.ofLp
  have h1 : A * Aᵀ = (Aᵀ)ᵀ * Aᵀ := by rw [Matrix.transpose_transpose]
  rw [h1, l2_opNorm_transpose_mul_self]
  have h2 : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  rw [h2, l2_opNorm_replicateCol_fin_one]

/-- **Rectangular Matrix Bernstein concentration for sample RHS (`\eqref{eq:bound_r}`, Tropp
Theorem 1.6 on `p × 1` column vectors, L764-767)**:
for `[NeZero M]` and i.i.d. samples `X : Fin M → Ω → Z` under a probability measure `μ` with
`‖Φ(X i ω)ᵀ *ᵥ u(X i ω)‖₂ ≤ C₂` almost surely (`0 < C₂`), for every `t ≥ 0`:
`μ.real {ω | t ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -`
`popRHS μ φ (X 0) u)‖} ≤`
`((p : ℝ) + 1) * Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t)))`. -/
theorem probReal_norm_empiricalRHS_sub_ge_le_rect {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ} [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤
        ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖} ≤
      ((p : ℝ) + 1) *
        Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ)).trans (by linarith [Nat.cast_nonneg (α := ℝ) p])
  · set rstar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (popRHS μ φ (X 0) u)
    let colCLM : EuclideanSpace ℝ (Fin p) →L[ℝ] Matrix (Fin p) (Fin 1) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ Matrix.replicateCol (Fin 1) v.ofLp
          map_add' := fun v₁ v₂ ↦ by ext i j; simp
          map_smul' := fun c v ↦ by ext i j; simp }
    let g : Z → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp) - rstar
    have hg_meas : Measurable g := (measurable_rhs_term hφ_meas hu_meas).sub measurable_const
    let W : Fin M → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ g (X i ω)
    let Wmat : Fin M → Ω → Matrix (Fin p) (Fin 1) ℝ := fun i ω ↦ colCLM (W i ω)
    have hWmat_ind : iIndepFun Wmat μ :=
      (hX_ind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)).comp
        (fun _ ↦ colCLM) (fun _ ↦ colCLM.continuous.measurable)
    have hWmat_meas : ∀ i : Fin M, AEMeasurable (Wmat i) μ := fun i ↦
      (colCLM.continuous.measurable.comp (hg_meas.comp (hX_meas i))).aemeasurable
    have hv_meas : ∀ i : Fin M,
        AEMeasurable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ :=
      fun i ↦ ((measurable_rhs_term hφ_meas hu_meas).comp (hX_meas i)).aemeasurable
    have hrstar_norm : ‖rstar‖ ≤ C₂ := norm_popRHS_le φ (X 0) u (hv_meas 0) (hC₂ 0)
    have hv_int : ∀ i : Fin M,
        Integrable (fun ω ↦ WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)) μ :=
      fun i ↦ Integrable.of_bound (hv_meas i).aestronglyMeasurable C₂ (hC₂ i)
    have hWmat_mean : ∀ i ∈ (univ : Finset (Fin M)), ∫ ω, Wmat i ω ∂μ = 0 := by
      intro i _
      have hW_int : Integrable (W i) μ := (hv_int i).sub (integrable_const rstar)
      have hcomm := colCLM.integral_comp_comm hW_int
      have hW0 : ∫ ω, W i ω ∂μ = 0 := by
        change ∫ ω, (WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) - rstar) ∂μ = 0
        rw [integral_sub (hv_int i) (integrable_const rstar), integral_const, probReal_univ,
          one_smul, hX_ident i, sub_self]
      change ∫ ω, colCLM (W i ω) ∂μ = 0
      rw [hcomm, hW0, map_zero]
    have hWmat_bdd : ∀ i ∈ (univ : Finset (Fin M)), ∀ᵐ ω ∂μ, ‖Wmat i ω‖ ≤ 2 * C₂ := by
      intro i _
      filter_upwards [hC₂ i] with ω hω
      change ‖Matrix.replicateCol (Fin 1) (W i ω).ofLp‖ ≤ 2 * C₂
      rw [l2_opNorm_replicateCol_fin_one]
      calc ‖W i ω‖
          ≤ ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ + ‖rstar‖ :=
            norm_sub_le _ _
        _ ≤ C₂ + C₂ := add_le_add hω hrstar_norm
        _ = 2 * C₂ := by ring
    have hW_var : ∑ i ∈ (univ : Finset (Fin M)), ∫ ω, ‖W i ω‖ ^ 2 ∂μ ≤
        (M : ℝ) * (2 * C₂ ^ 2) :=
      (sum_le_sum fun i _ ↦
        integral_norm_sq_rhs_dev_le φ u X hv_meas hv_int hX_ident hC₂ i).trans_eq (by simp)
    have hV1_norm :
        ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, Wmat i ω * (Wmat i ω)ᵀ ∂μ‖ ≤
          (M : ℝ) * (2 * C₂ ^ 2) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ ?_).trans hW_var)
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        l2_opNorm_replicateCol_mul_transpose (W i ω))
    have hV2_norm :
        ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, (Wmat i ω)ᵀ * Wmat i ω ∂μ‖ ≤
          (M : ℝ) * (2 * C₂ ^ 2) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ ?_).trans hW_var)
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change ‖(Matrix.replicateCol (Fin 1) (W i ω).ofLp)ᵀ *
          Matrix.replicateCol (Fin 1) (W i ω).ofLp‖ = ‖W i ω‖ ^ 2
      rw [l2_opNorm_transpose_mul_self, l2_opNorm_replicateCol_fin_one]
    set s : ℝ := (M : ℝ) * t
    have hs_pos : 0 < s := mul_pos hM_pos ht_pos
    have hevent :
        {ω | t ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popRHS μ φ (X 0) u)‖} =
          {ω | s ≤ ‖∑ i ∈ (univ : Finset (Fin M)), Wmat i ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithLp.toLp_sub]
      have hsum_mat :
          ‖∑ i ∈ (univ : Finset (Fin M)), Wmat i ω‖ =
            ‖∑ i ∈ (univ : Finset (Fin M)), W i ω‖ := by
        have hmap : ∑ i ∈ (univ : Finset (Fin M)), Wmat i ω =
            colCLM (∑ i ∈ (univ : Finset (Fin M)), W i ω) :=
          (map_sum colCLM.toLinearMap (fun i ↦ W i ω) univ).symm
        rw [hmap]
        exact l2_opNorm_replicateCol_fin_one _
      rw [hsum_mat, rhsDev_norm_eq φ u rstar (fun i ↦ X i ω), ← div_eq_inv_mul,
        le_div_iff₀' hM_pos]
    rw [hevent]
    have hbern := Matrix.rectangular_matrix_bernstein_norm_eq hWmat_ind hWmat_meas
      (s := univ) (by positivity) hWmat_mean hWmat_bdd hs_pos.le
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hbern
    have hexp_le :
        Real.exp (-(s ^ 2 / 2) /
          (max ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, Wmat i ω * (Wmat i ω)ᵀ ∂μ‖
            ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, (Wmat i ω)ᵀ * Wmat i ω ∂μ‖ +
            (2 * C₂) * s / 3)) ≤
          Real.exp (-((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t))) := by
      apply Real.exp_le_exp.mpr
      have hden_le :
          max ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, Wmat i ω * (Wmat i ω)ᵀ ∂μ‖
            ‖∑ i ∈ (univ : Finset (Fin M)), ∫ ω, (Wmat i ω)ᵀ * Wmat i ω ∂μ‖ +
            (2 * C₂) * s / 3 ≤
            (M : ℝ) * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t) := by
        have hmax := max_le hV1_norm hV2_norm
        linarith [show (M : ℝ) * (2 * C₂ ^ 2) + (2 * C₂) * s / 3 =
          (M : ℝ) * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t) by simp only [s]; ring]
      have hfrac : -((M : ℝ) * t ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t)) =
          -(s ^ 2 / 2) / ((M : ℝ) * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * t)) := by
        simp only [s]
        field_simp [hM_pos.ne']
      rw [hfrac, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
    exact hbern.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-! ### Finite-Sample Least-Squares Coefficient Concentration (`\Cref{thm:LS_Error}`, L301-309)
-/

/-- Bernstein deviation radius `√(4 C² L / M) + 4 C L / (3 M)` (`\eqref{eq:bound_B}`,
`\eqref{eq:bound_r}`, L762-766). -/
noncomputable def bernsteinRadius (C L : ℝ) (M : ℕ) : ℝ :=
  Real.sqrt (4 * C ^ 2 * L / (M : ℝ)) + 4 * C * L / (3 * (M : ℝ))

/-- Definitional expansion of `FunctionEncoder.bernsteinRadius`. -/
lemma bernsteinRadius_def (C L : ℝ) (M : ℕ) :
    bernsteinRadius C L M =
      Real.sqrt (4 * C ^ 2 * L / (M : ℝ)) + 4 * C * L / (3 * (M : ℝ)) := rfl

lemma bernsteinRadius_nonneg {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (M : ℕ) :
    0 ≤ bernsteinRadius C L M := by
  rw [bernsteinRadius_def]
  positivity

private lemma bernstein_exponent_ge_of_radius {C L : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    {M : ℕ} [NeZero M] :
    L ≤ ((M : ℝ) * (bernsteinRadius C L M) ^ 2) /
      (2 * (2 * C ^ 2 + (2 / 3 : ℝ) * C * bernsteinRadius C L M)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set A : ℝ := Real.sqrt (4 * C ^ 2 * L / (M : ℝ))
  set D : ℝ := 4 * C * L / (3 * (M : ℝ))
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hD_nonneg : 0 ≤ D := by positivity
  have hA_sq : A ^ 2 = 4 * C ^ 2 * L / (M : ℝ) := Real.sq_sqrt (by positivity)
  have ht_eq : bernsteinRadius C L M = A + D := rfl
  have hden_pos : 0 < 2 * (2 * C ^ 2 + (2 / 3 : ℝ) * C * (A + D)) := by positivity
  rw [ht_eq, le_div_iff₀ hden_pos]
  have hMA : (M : ℝ) * A ^ 2 = 4 * C ^ 2 * L := by
    rw [hA_sq]; field_simp [hM_pos.ne']
  have hMD : (M : ℝ) * D = (4 / 3 : ℝ) * C * L := by
    simp only [D]; field_simp [hM_pos.ne']
  have hnum_expand : (M : ℝ) * (A + D) ^ 2 =
      4 * C ^ 2 * L + (8 / 3 : ℝ) * C * L * A + (M : ℝ) * D ^ 2 := by
    calc (M : ℝ) * (A + D) ^ 2
        = (M : ℝ) * A ^ 2 + 2 * ((M : ℝ) * D) * A + (M : ℝ) * D ^ 2 := by ring
      _ = 4 * C ^ 2 * L + (8 / 3 : ℝ) * C * L * A + (M : ℝ) * D ^ 2 := by
          rw [hMA, hMD]; ring
  have hden_expand : L * (2 * (2 * C ^ 2 + (2 / 3 : ℝ) * C * (A + D))) =
      4 * C ^ 2 * L + (4 / 3 : ℝ) * C * L * A + (M : ℝ) * D ^ 2 := by
    calc L * (2 * (2 * C ^ 2 + (2 / 3 : ℝ) * C * (A + D)))
        = 4 * C ^ 2 * L + (4 / 3 : ℝ) * C * L * A + ((M : ℝ) * D) * D := by
          rw [hMD]; ring
      _ = 4 * C ^ 2 * L + (4 / 3 : ℝ) * C * L * A + (M : ℝ) * D ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg hC.le hL) hA_nonneg]

private lemma measurable_empiricalCoeffs {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {p m M : ℕ} (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    (X : Fin M → Ω → Z) (hX_meas : ∀ i : Fin M, Measurable (X i)) :
    Measurable (fun ω : Ω ↦ empiricalCoeffs φ (fun k ↦ X k ω) (fun k ↦ u (X k ω))) := by
  have hB_meas := measurable_empiricalGram φ hφ_meas X hX_meas
  have hr_meas := measurable_empiricalRHS φ hφ_meas u hu_meas X hX_meas
  have hinv_meas :
      Measurable (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
    have heq : (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
        fun A ↦ (A.det)⁻¹ • A.adjugate := by
      ext A i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hdet_meas : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ (A.det)⁻¹) :=
      measurable_inv.comp continuous_id.matrix_det.measurable
    have hadj_cont : ∀ i j : Fin p,
        Continuous (fun A : (Fin p → Fin p → ℝ) ↦ Matrix.adjugate A i j) :=
      fun i j ↦ (continuous_apply_apply i j).comp continuous_id.matrix_adjugate
    change Measurable (fun (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (j : Fin p) ↦
      (A.det)⁻¹ * Matrix.adjugate A i j)
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hdet_meas.mul (hadj_cont i j).measurable
  rw [measurable_pi_iff]
  intro i
  simp only [empiricalCoeffs_def, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hij : Measurable (fun ω : Ω ↦ (empiricalGram φ (fun k ↦ X k ω))⁻¹ i j) :=
    (measurable_pi_iff.mp ((measurable_pi_iff.mp (hinv_meas.comp hB_meas)) i)) j
  have hj : Measurable (fun ω : Ω ↦ empiricalRHS φ (fun k ↦ X k ω) (fun k ↦ u (X k ω)) j) :=
    (measurable_pi_iff.mp hr_meas) j
  exact hij.mul hj

/-- **High-probability sample Gram concentration (`\eqref{eq:bound_B}`, L761-763)**:
for `[NeZero p]`, `[NeZero M]`, and `δ ∈ (0, 1]`, with probability at least `1 - δ`,
`‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ≤`
`bernsteinRadius C₁ (Real.log (2 * (p : ℝ) / δ)) M`. -/
theorem one_sub_le_probReal_opNorm_empiricalGram_sub_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ}
    [NeZero p] [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) ∂μ = popGram μ φ (X 0))
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ C₁)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω |
        ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ≤
          bernsteinRadius C₁ (Real.log (2 * (p : ℝ) / δ)) M} := by
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlog_nonneg : 0 ≤ Real.log (2 * (p : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
  set epsB : ℝ := bernsteinRadius C₁ (Real.log (2 * (p : ℝ) / δ)) M
  have hepsB_nonneg : 0 ≤ epsB := bernsteinRadius_nonneg hC₁_pos.le hlog_nonneg M
  have hmeas_good :
      MeasurableSet {ω | ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ≤ epsB} :=
    measurableSet_le ((measurable_empiricalGram φ hφ_meas X hX_meas).sub measurable_const).norm
      measurable_const
  refine one_sub_le_probReal_of_not_le hmeas_good ?_
  have hnot_sub :
      {ω | ¬ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ≤ epsB} ⊆
        {ω | epsB ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} :=
    fun _ hω ↦ le_of_not_ge hω
  refine (measureReal_mono hnot_sub).trans ?_
  refine (probReal_opNorm_empiricalGram_sub_ge_le φ hφ_meas hX_ind hX_meas hX_ident
    hC₁_pos hC₁ hepsB_nonneg).trans ?_
  have hexp := bernstein_exponent_ge_of_radius (M := M) hC₁_pos hlog_nonneg
  calc 2 * (p : ℝ) *
        Real.exp (-((M : ℝ) * epsB ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * epsB)))
      ≤ 2 * (p : ℝ) * Real.exp (-Real.log (2 * (p : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp))
          (by positivity)
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hδ_pos.ne', (show (p : ℝ) ≠ 0 by positivity)]

/-- **High-probability sample RHS concentration (`\eqref{eq:bound_r}`, L765-767)**:
for `[NeZero M]` and `δ ∈ (0, 1]`, with probability at least `1 - δ`,
`‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) - popRHS μ φ (X 0) u)‖ ≤`
`bernsteinRadius C₂ (Real.log (((p : ℝ) + 1) / δ)) M`. -/
theorem one_sub_le_probReal_norm_empiricalRHS_sub_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ} [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω |
        ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖ ≤
          bernsteinRadius C₂ (Real.log (((p : ℝ) + 1) / δ)) M} := by
  have hlog_nonneg : 0 ≤ Real.log (((p : ℝ) + 1) / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  set epsR : ℝ := bernsteinRadius C₂ (Real.log (((p : ℝ) + 1) / δ)) M
  have hepsR_nonneg : 0 ≤ epsR := bernsteinRadius_nonneg hC₂_pos.le hlog_nonneg M
  have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
  have hmeas_good :
      MeasurableSet {ω |
        ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖ ≤ epsR} :=
    measurableSet_le (htoLp.measurable.comp
      ((measurable_empiricalRHS φ hφ_meas u hu_meas X hX_meas).sub measurable_const)).norm
      measurable_const
  refine one_sub_le_probReal_of_not_le hmeas_good ?_
  have hnot_sub :
      {ω | ¬ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖ ≤ epsR} ⊆
        {ω | epsR ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖} :=
    fun _ hω ↦ le_of_not_ge hω
  refine (measureReal_mono hnot_sub).trans ?_
  refine (probReal_norm_empiricalRHS_sub_ge_le_rect φ hφ_meas u hu_meas hX_ind hX_meas hX_ident
    hC₂_pos hC₂ hepsR_nonneg).trans ?_
  have hexp := bernstein_exponent_ge_of_radius (M := M) hC₂_pos hlog_nonneg
  calc ((p : ℝ) + 1) *
        Real.exp (-((M : ℝ) * epsR ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * epsR)))
      ≤ ((p : ℝ) + 1) * Real.exp (-Real.log (((p : ℝ) + 1) / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp))
          (by positivity)
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hδ_pos.ne', (show (p : ℝ) + 1 ≠ 0 by positivity)]

/-- **High-probability finite-sample least-squares error bound (`\Cref{thm:LS_Error}`, L301-309,
and Appendix L805-806)**: under i.i.d. sampling `X : Fin M → Ω → Z` (`[NeZero M]`),
positive-definite population Gram matrix `B_* = popGram μ φ (X 0)` (`[NeZero p]`), and
almost-sure bounds `‖Φ(X i ω)‖ ^ 2 ≤ C₁` (`0 < C₁`) and `‖Φ(X i ω)ᵀ *ᵥ u(X i ω)‖₂ ≤ C₂`
(`0 < C₂`), for any `δ ∈ (0, 1)` and sample size `M` large enough that
`bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤ (1 / 2) * λ_min(B_*)`
(`\eqref{eq:N_large_enough}`), with probability at least `1 - δ`:
`‖c_M - c_*‖₂ ≤ (2 / λ_min(B_*)) * bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M +`
`(2 * C₂ / λ_min(B_*) ^ 2) * bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M`. -/
theorem one_sub_le_probReal_norm_empiricalCoeffs_sub_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ}
    [NeZero p] [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident_gram : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) ∂μ = popGram μ φ (X 0))
    (hX_ident_rhs : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    (hB_star : (popGram μ φ (X 0)).PosDef)
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hC₁ : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ C₁)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_lt : δ < 1)
    (hM_large :
      bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))) :
    let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))
    let epsB := bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M
    let epsR := bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M
    1 - δ ≤
      μ.real {ω |
        ‖WithLp.toLp 2
            (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popCoeffs μ φ (X 0) u)‖ ≤
          (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB} := by
  intro lam epsB epsR
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlogB_pos : 0 < Real.log (4 * (p : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by nlinarith))
  have hlogR_pos : 0 < Real.log (2 * ((p : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by nlinarith))
  have hepsB_nonneg : 0 ≤ epsB := bernsteinRadius_nonneg hC₁_pos.le hlogB_pos.le M
  have hepsR_nonneg : 0 ≤ epsR := bernsteinRadius_nonneg hC₂_pos.le hlogR_pos.le M
  have htailB :
      μ.real {ω | epsB ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} ≤ δ / 2 := by
    refine (probReal_opNorm_empiricalGram_sub_ge_le φ hφ_meas hX_ind hX_meas hX_ident_gram
      hC₁_pos hC₁ hepsB_nonneg).trans ?_
    have hexp := bernstein_exponent_ge_of_radius (M := M) hC₁_pos hlogB_pos.le
    calc 2 * (p : ℝ) *
          Real.exp (-((M : ℝ) * epsB ^ 2) / (2 * (2 * C₁ ^ 2 + (2 / 3 : ℝ) * C₁ * epsB)))
        ≤ 2 * (p : ℝ) * Real.exp (-Real.log (4 * (p : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp))
            (by positivity)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp [hδ_pos.ne', (show (p : ℝ) ≠ 0 by positivity)]
          ring
  have htailR :
      μ.real {ω | epsR ≤
          ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popRHS μ φ (X 0) u)‖} ≤ δ / 2 := by
    refine (probReal_norm_empiricalRHS_sub_ge_le_rect φ hφ_meas u hu_meas hX_ind hX_meas
      hX_ident_rhs hC₂_pos hC₂ hepsR_nonneg).trans ?_
    have hexp := bernstein_exponent_ge_of_radius (M := M) hC₂_pos hlogR_pos.le
    calc ((p : ℝ) + 1) *
          Real.exp (-((M : ℝ) * epsR ^ 2) / (2 * (2 * C₂ ^ 2 + (2 / 3 : ℝ) * C₂ * epsR)))
        ≤ ((p : ℝ) + 1) * Real.exp (-Real.log (2 * ((p : ℝ) + 1) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp))
            (by positivity)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp [hδ_pos.ne', (show (p : ℝ) + 1 ≠ 0 by positivity)]
  have hr_star : ‖WithLp.toLp 2 (popRHS μ φ (X 0) u)‖ ≤ C₂ :=
    norm_popRHS_le φ (X 0) u
      (((measurable_rhs_term hφ_meas hu_meas).comp (hX_meas 0)).aemeasurable) (hC₂ 0)
  have hsub_fail :
      {ω | ¬ (‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popCoeffs μ φ (X 0) u)‖ ≤
        (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB)} ⊆
      {ω | epsB ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ∨
        epsR ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
          popRHS μ φ (X 0) u)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    by_contra hboth
    push Not at hboth
    obtain ⟨hB_lt, hR_lt⟩ := hboth
    have hdet := (norm_empiricalCoeffs_sub_popCoeffs_le μ φ (X 0) u
      (fun i ↦ X i ω) (fun i ↦ u (X i ω)) hB_star hr_star
      (hB_lt.le.trans hM_large)).2.2.2
    have hlam_pos : 0 < lam := hB_star.minEigenvalue_pos
    have hmon :
        (2 / lam) *
            ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popRHS μ φ (X 0) u)‖ +
          (2 * C₂ / lam ^ 2) * ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ≤
        (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB :=
      add_le_add
        (mul_le_mul_of_nonneg_left hR_lt.le (by positivity))
        (mul_le_mul_of_nonneg_left hB_lt.le (by positivity))
    linarith
  have hfail_le :
      μ.real {ω | ¬ (‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popCoeffs μ φ (X 0) u)‖ ≤
        (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB)} ≤ δ := by
    calc _ ≤ μ.real {ω | epsB ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖ ∨
              epsR ≤ ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
                popRHS μ φ (X 0) u)‖} := measureReal_mono hsub_fail
      _ ≤ μ.real {ω | epsB ≤ ‖empiricalGram φ (fun i ↦ X i ω) - popGram μ φ (X 0)‖} +
            μ.real {ω | epsR ≤
              ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
                popRHS μ φ (X 0) u)‖} := probReal_union_setOf_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add htailB htailR
      _ = δ := by ring
  have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
  have hmeas_good :
      MeasurableSet {ω | ‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popCoeffs μ φ (X 0) u)‖ ≤
        (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB} :=
    measurableSet_le (htoLp.measurable.comp
      ((measurable_empiricalCoeffs φ hφ_meas u hu_meas X hX_meas).sub measurable_const)).norm
      measurable_const
  exact one_sub_le_probReal_of_not_le hmeas_good hfail_le

private lemma bernsteinRadius_le_mul_sqrt {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    {M : ℕ} [NeZero M] (hLM : L ≤ (M : ℝ)) :
    bernsteinRadius C L M ≤ ((10 / 3 : ℝ) * C) * Real.sqrt (L / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set q : ℝ := L / (M : ℝ)
  have hq_nonneg : 0 ≤ q := div_nonneg hL hM_pos.le
  have hq_le_one : q ≤ 1 := (div_le_one hM_pos).mpr hLM
  have hq_le_sqrt : q ≤ Real.sqrt q := by
    calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq_nonneg).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt1 : Real.sqrt (4 * C ^ 2 * q) = 2 * C * Real.sqrt q := by
    rw [show 4 * C ^ 2 * q = (2 * C) ^ 2 * q by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [bernsteinRadius_def]
  have h1 : 4 * C ^ 2 * L / (M : ℝ) = 4 * C ^ 2 * q := by simp only [q]; ring
  have h2 : 4 * C * L / (3 * (M : ℝ)) = (4 / 3 : ℝ) * C * q := by simp only [q]; ring
  rw [h1, h2, hsqrt1]
  have hmul : (4 / 3 : ℝ) * C * q ≤ (4 / 3 : ℝ) * C * Real.sqrt q :=
    mul_le_mul_of_nonneg_left hq_le_sqrt (by positivity)
  linarith

/-- **Single-square-root `\Cref{thm:LS_Error}` bound (L301-309)**: for
`Real.log (4 * (p : ℝ) / δ) ≤ M` and
`bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤ (1 / 2) * λ_min(B_*)`, with probability at
least `1 - δ`,
`‖c_M - c_*‖₂ ≤ ((λ_min(B_*) * σ₁ + σ₂) / λ_min(B_*) ^ 2) * √(ln(4p/δ) / M)`
where `σ₁ = (20 / 3) * C₂` and `σ₂ = (20 / 3) * C₁ * C₂`. -/
theorem one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {p m M : ℕ}
    [NeZero p] [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident_gram : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) ∂μ = popGram μ φ (X 0))
    (hX_ident_rhs : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    (hB_star : (popGram μ φ (X 0)).PosDef)
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hC₁ : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ C₁)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hM_log : Real.log (4 * (p : ℝ) / δ) ≤ (M : ℝ))
    (hM_large :
      bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))) :
    let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))
    let sigma1 := (20 / 3 : ℝ) * C₂
    let sigma2 := (20 / 3 : ℝ) * C₁ * C₂
    1 - δ ≤
      μ.real {ω |
        ‖WithLp.toLp 2
            (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popCoeffs μ φ (X 0) u)‖ ≤
          ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))} := by
  intro lam sigma1 sigma2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlogB_pos : 0 < Real.log (4 * (p : ℝ) / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ_pos]
    nlinarith
  have hlogR_pos : 0 < Real.log (2 * ((p : ℝ) + 1) / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ_pos]
    nlinarith
  have hlogR_le : Real.log (2 * ((p : ℝ) + 1) / δ) ≤ Real.log (4 * (p : ℝ) / δ) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
  have hlam_pos : 0 < lam := hB_star.minEigenvalue_pos
  have hepsB := bernsteinRadius_le_mul_sqrt (M := M) hC₁_pos.le hlogB_pos.le hM_log
  have hepsR :
      bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M ≤
        ((10 / 3 : ℝ) * C₂) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) := by
    refine (bernsteinRadius_le_mul_sqrt (M := M) hC₂_pos.le hlogR_pos.le
      (hlogR_le.trans hM_log)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlogR_le hM_pos.le)) (by positivity)
  have hmain := one_sub_le_probReal_norm_empiricalCoeffs_sub_le φ hφ_meas u hu_meas
    hX_ind hX_meas hX_ident_gram hX_ident_rhs hB_star hC₁_pos hC₂_pos hC₁ hC₂ hδ_pos hδ_lt hM_large
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hrhs_le :
      (2 / lam) * bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M +
          (2 * C₂ / lam ^ 2) * bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤
        ((lam * sigma1 + sigma2) / lam ^ 2) *
          Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) := by
    calc (2 / lam) * bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M +
            (2 * C₂ / lam ^ 2) * bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M
        ≤ (2 / lam) * (((10 / 3 : ℝ) * C₂) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))) +
            (2 * C₂ / lam ^ 2) *
              (((10 / 3 : ℝ) * C₁) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hepsR (by positivity))
            (mul_le_mul_of_nonneg_left hepsB (by positivity))
      _ = ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) := by
          simp only [sigma1, sigma2]
          field_simp [hlam_pos.ne']
          ring
  exact hω.trans hrhs_le

/-! ### Non-Vacuity Witness on a Nontrivial 2-Dimensional System -/

/-- **Non-vacuity witness for `\Cref{thm:LS_Error}`**: on the 2-dimensional system (`p = 2`,
`m = 2`) with `M = 200` i.i.d. uniform coordinate samples on `Fin 2`, orthonormal basis
`φ_j(z) = e_j`, target `u(z) = e_z`, `C₁ = 1`, `C₂ = 1`, and `δ = 1 / 2`, every hypothesis
of `one_sub_le_probReal_norm_empiricalCoeffs_sub_le` and
`one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le` holds jointly with `λ_min(B_*) = 1` and
high-probability bound `1 / 2 ≤ μ.real {ω | ‖c_M(ω) - c_*‖₂ ≤ ...}`. -/
theorem exists_nontrivial_lsError_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Fin 200 → Ω → Fin 2),
      IsProbabilityMeasure μ ∧
      let p : ℕ := 2
      let m : ℕ := 2
      let M : ℕ := 200
      let φ : Fin p → Fin 2 → EuclideanSpace ℝ (Fin m) :=
        fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
      let u : Fin 2 → EuclideanSpace ℝ (Fin m) :=
        fun z ↦ EuclideanSpace.single z (1 : ℝ)
      (popGram μ φ (X 0)).PosDef ∧
      Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) = 1 ∧
      bernsteinRadius 1 (Real.log (4 * (p : ℝ) / (1 / 2 : ℝ))) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) ∧
      1 - (1 / 2 : ℝ) ≤
        μ.real {ω |
          ‖WithLp.toLp 2
              (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
                popCoeffs μ φ (X 0) u)‖ ≤
            ((1 * ((20 / 3 : ℝ) * 1) + (20 / 3 : ℝ) * 1 * 1) / 1 ^ 2) *
              Real.sqrt (Real.log (4 * (p : ℝ) / (1 / 2 : ℝ)) / (M : ℝ))} := by
  let μ₀ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have _ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀, Measure.count_apply_finite _ (Set.toFinite _), ENNReal.inv_mul_cancel]
  let Ω := Fin 200 → Fin 2
  let μ : Measure Ω := Measure.pi (fun _ : Fin 200 ↦ μ₀)
  let p : ℕ := 2
  let m : ℕ := 2
  let M : ℕ := 200
  let φ : Fin p → Fin 2 → EuclideanSpace ℝ (Fin m) :=
    fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
  let u : Fin 2 → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ EuclideanSpace.single z (1 : ℝ)
  let X : Fin 200 → Ω → Fin 2 := fun i ω ↦ ω i
  have hX_meas : ∀ i : Fin 200, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_ind : iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hfmat (z : Fin 2) : featureMatrix φ z = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c
    simp only [featureMatrix_apply, φ, Matrix.one_apply]
    fin_cases r <;> fin_cases c <;> simp
  have hgram_pt (z : Fin 2) :
      (featureMatrix φ z)ᵀ * featureMatrix φ z = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hfmat z, Matrix.transpose_one, one_mul]
  have hpopGram_eq : popGram μ φ (X 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [popGram_def]
    simp_rw [hgram_pt]
    rw [integral_const, probReal_univ, one_smul]
  have hB_star : (popGram μ φ (X 0)).PosDef := by
    rw [hpopGram_eq]
    exact Matrix.PosDef.one
  have hlam_eq : Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) = 1 :=
    (Matrix.IsHermitian.minEigenvalue_congr hpopGram_eq
      (isHermitian_popGram μ φ (X 0)) Matrix.isHermitian_one).trans
      Matrix.IsHermitian.minEigenvalue_one
  have hlog_lt : Real.log (4 * (p : ℝ) / (1 / 2 : ℝ)) < 4 := by
    have h16 : 4 * (p : ℝ) / (1 / 2 : ℝ) = 16 := by simp [p]; norm_num
    rw [h16, Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      exact hsum
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2_pos : 0 ≤ (Real.exp 1) ^ 2 := sq_nonneg _
    have he_sq : (64 / 9 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    have he_fourth : (4096 / 81 : ℝ) ≤ (Real.exp 1) ^ 4 := by
      have hsq2 : ((Real.exp 1) ^ 2) ^ 2 = (Real.exp 1) ^ 4 := by ring
      nlinarith
    linarith
  have hlog_pos : 0 < Real.log (4 * (p : ℝ) / (1 / 2 : ℝ)) := by
    apply Real.log_pos
    simp [p]; norm_num
  have hM_large :
      bernsteinRadius 1 (Real.log (4 * (p : ℝ) / (1 / 2 : ℝ))) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) := by
    rw [hlam_eq, bernsteinRadius_def]
    have hsqrt_lt : Real.sqrt (4 * 1 ^ 2 * Real.log (4 * (p : ℝ) / (1 / 2 : ℝ)) / (M : ℝ)) <
        (3 / 10 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      simp only [M, Nat.cast_ofNat]
      linarith
    have hlin_lt : 4 * 1 * Real.log (4 * (p : ℝ) / (1 / 2 : ℝ)) / (3 * (M : ℝ)) <
        (1 / 10 : ℝ) := by
      simp only [M, Nat.cast_ofNat]
      linarith
    linarith
  have hident_rhs : ∀ i : Fin 200,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u) := by
    intro i
    have hmp : MeasurePreserving (X i) μ μ₀ :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 200 ↦ μ₀) i
    have h0 : MeasurePreserving (X 0) μ μ₀ :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 200 ↦ μ₀) 0
    let f : Fin 2 → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)
    have hi_eq : ∫ ω, f (X i ω) ∂μ = ∫ z, f z ∂μ₀ := by
      rw [← hmp.map_eq, MeasureTheory.integral_map (hX_meas i).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    have h0_eq : ∫ ω, f (X 0 ω) ∂μ = ∫ z, f z ∂μ₀ := by
      rw [← h0.map_eq, MeasureTheory.integral_map (hX_meas 0).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    have hcomm : WithLp.toLp 2 (popRHS μ φ (X 0) u) = ∫ ω, f (X 0 ω) ∂μ := by
      let e : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap
      have hint : Integrable (fun ω ↦ (featureMatrix φ (X 0 ω))ᵀ *ᵥ (u (X 0 ω)).ofLp) μ :=
        Integrable.of_finite
      exact (e.integral_comp_comm hint).symm
    rw [hcomm, hi_eq, h0_eq]
  have hprob := one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le
    (Ω := Ω) (Z := Fin 2) (μ := μ) (p := p) (m := m) (M := M)
    φ (fun _ ↦ measurable_of_finite _) u (measurable_of_finite _)
    hX_ind hX_meas
    (fun i ↦ by simp_rw [hgram_pt]; rw [hpopGram_eq, integral_const, probReal_univ, one_smul])
    hident_rhs hB_star zero_lt_one zero_lt_one
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [hfmat]
      exact (pow_le_pow_left₀ (norm_nonneg _) Matrix.l2_opNorm_one_le 2).trans_eq (by norm_num))
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [hfmat, Matrix.transpose_one, Matrix.one_mulVec]
      simp [u])
    (by norm_num) (by norm_num)
    (by simp only [M, Nat.cast_ofNat]; linarith)
    hM_large
  refine ⟨Ω, inferInstance, μ, X, inferInstance, hB_star, hlam_eq, hM_large, ?_⟩
  simpa only [hlam_eq] using hprob

end ConcentrationBounds

end FunctionEncoder

end Papers.arxiv_2509_18404
