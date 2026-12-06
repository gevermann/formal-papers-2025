module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, Paul-Christian
   Bürkner, "Dependency-Aware Shrinkage Priors for High Dimensional Regression",
   arXiv:2505.10715 (v1), https://arxiv.org/abs/2505.10715. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import PaperLib.Probability.GraphicalModel.Gaussian
public import PaperLib.Statistics.SampleCovariance.LedoitWolf
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2505_10715.DivergenceAndShrinkage

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.Statistics.SampleCovariance.LedoitWolfConsistency

/-!
# Precision-Correlation Structure, Graphical Independence, Structured Correlations, and Consistency

Formalization of Section 2.3 (`content/02_methods.tex`, Eqs. 18–19),
Section 2.4 (`content/02_methods.tex`, Eqs. 20–23),
Appendix 5.3 (`content/appendix.tex`, Section "Correlation Matrices"), and Appendix 5.4
(`content/appendix.tex`, Section "Ledoit-Wolf estimator", Proposition 1) of Javier Enrique Aguilar
and Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High Dimensional Regression*
(`arXiv:2505.10715v1`).

## Main declarations

* `precisionCorr`, `partialCorrMatrix`: the precision-standardized correlation matrix
  `Ω = Cor(Σ_X⁻¹) = Matrix.covToCorr (Σ_X⁻¹)` and the partial correlation matrix `Ψ_X`, with
  positive definiteness, unit diagonal, positive scalar invariance `precisionCorr (c • Σ_X) =
  precisionCorr Σ_X` (showing that `(n - 1)⁻¹ • Xᵀ * X` and `Xᵀ * X` induce identical `Ω`), sign
  reversal `precisionCorr Σ_X i j = -partialCorrMatrix Σ_X i j` for `i ≠ j`, and precision-zero
  equivalence `precisionCorr Σ_X i j = 0 ↔ Σ_X⁻¹ i j = 0`.
* `indepFun_eval_daspPrior_precisionCorr_iff`, `condIndepFun_eval_daspPrior_iff`,
  `indepFun_eval_rest_daspPrior_precisionCorr_iff`: exact Gaussian graphical-model characterizations
  separating pairwise marginal independence `IndepFun (b i) (b j) ↔ Σ_X⁻¹ i j = 0` from pairwise
  conditional independence `CondIndepFun ... (b i) (b j) ↔ Ω⁻¹ i j = 0`.
* `ar1Corr`, `ma1Corr`, `ma2Corr`, `ma2SingleParamCorr`: the AR(1), MA(1), and MA(2) correlation
  matrix families of Appendix 5.3, with positive definiteness proved for AR(1) (`|ρ| < 1`), exact
  necessary and sufficient criterion `posDef_ma1Corr_iff` for MA(1)
  (`2 ≤ p → 4 * ρ ^ 2 * cos(π / (p + 1)) ^ 2 < 1`), and MA(2) positive definiteness via both
  diagonal dominance (`|ρ₁| + |ρ₂| < 1/2`) and Toeplitz spectral-density positivity
  (`posDef_ma2Corr_of_spectral_pos`, `posDef_ma2Corr_of_quad_pos`,
  `posDef_ma2SingleParamCorr_of_quad_pos`), together with explicit `Fin 3` sharpness counterexamples
  for MA(1) at `ρ = 3/4`, general MA(2) at `(3/4, 0)`, and single-parameter MA(2) at `ρ = 4/5`.
* `dasp_ledoitWolf_consistency`, `dasp_ledoitWolf_consistency_risk`,
  `posDef_precisionCorr_ledoitWolfEstimate`: high-dimensional quadratic-mean consistency of
  `(m_n, d_n², b̄_n², b_n², a_n², S*)` (Appendix 5.4, Proposition 1), asymptotic oracle risk
  equivalence, and strict positive definiteness of the plug-in precision-correlation matrix
  `Cor((S*)⁻¹)`.

## Source correspondence

* `content/02_methods.tex`, Section 2.3:
  - Eq. (18) (line 302) and Eq. (19) (line 309):
    `precisionCorr`, `posDef_precisionCorr`, `isStandardized_precisionCorr`.
  - Partial correlation sign reversal (line 319) and graphical zero equivalence (line 322):
    `partialCorrMatrix`, `precisionCorr_eq_neg_partialCorrMatrix_of_ne`,
    `precisionCorr_apply_eq_zero_iff`, `indepFun_eval_daspPrior_precisionCorr_iff`,
    `condIndepFun_eval_daspPrior_iff`, `indepFun_eval_rest_daspPrior_precisionCorr_iff`.
* `content/02_methods.tex`, Section 2.4:
  - Eq. (20) (lines 340–341): `precisionCorr_smul`.
  - Eq. (21) (lines 353–354), Eq. (22) (lines 360–361), and Eq. (23) (lines 371–372):
    `posDef_precisionCorr_ledoitWolfEstimate`.
* `content/appendix.tex`, Section 5.3 (`\subsection{Correlation Matrices}`, lines 309–347):
  - AR(1) (line 318): `ar1Corr`, `posDef_ar1Corr`.
  - MA(1) (lines 325–333): `ma1Corr`, `ma1Corr_apply`, `posDef_ma1Corr`, `posDef_ma1Corr_iff`,
    `not_posDef_ma1Corr_fin3_three_quarters`.
  - MA(2) and single-parameter MA(2) (lines 337–346): `ma2Corr`, `ma2SingleParamCorr`,
    `posDef_ma2Corr_of_abs_add_lt_half`, `posDef_ma2Corr_of_spectral_pos`,
    `posDef_ma2Corr_of_quad_pos`, `posDef_ma2SingleParamCorr_of_abs_add_lt_half`,
    `posDef_ma2SingleParamCorr_of_quad_pos`, `not_posDef_ma2Corr_fin3_three_quarters_zero`,
    `not_posDef_ma2SingleParamCorr_fin3_four_fifths`.
* `content/appendix.tex`, Section 5.4 (`\subsection{Ledoit-Wolf estimator}`, lines 349–389,
  Proposition 1): `dasp_ledoitWolf_consistency`, `dasp_ledoitWolf_consistency_risk`.

## Formalization Notes

* `content/02_methods.tex`, lines 306, 310 (Eq. (19)), and 322: uses standard square-root
  correlation standardization `Matrix.covToCorr`, retains `σ ^ 2` per Eq. (3), and separates
  marginal independence (`Ω_{ij} = 0`) from conditional independence (`(Ω⁻¹)_{ij} = 0`). See
  `README.md#formalization-notes`, Item 3.
* `content/appendix.tex`, lines 325–346: refutes unrestricted `ρ ∈ (-1, 1)` positive definiteness
  for `MA(1)` and `MA(2)` on `Fin 3`, proves the sharp `iff` criterion `posDef_ma1Corr_iff` for
  `MA(1)`, and proves `MA(2)` positive definiteness under both diagonal dominance and spectral
  positivity. See `README.md#formalization-notes`, Item 6.
* `content/02_methods.tex`, lines 357–368 and `content/appendix.tex`, lines 357–387: uses
  population `μ = tr(Σ)/p`, squared scaled Frobenius norm, non-degeneracy guards `0 < m_n` and
  `0 < w_n`, and explicit Ledoit–Wolf (2004) regularity hypotheses. See
  `README.md#formalization-notes`, Item 7.
-/

public section

namespace Papers.arxiv_2505_10715

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Precision-Correlation Structure, Partial Correlations, and Graphical Independence -/

section PrecisionCorrelation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Precision-standardized correlation matrix `Ω = Cor(Σ_X⁻¹) = Matrix.covToCorr (Σ_X⁻¹)` using the
standard square-root correlation standardization `Θ_{ij} / (√Θ_{ii} √Θ_{jj})`. -/
noncomputable def precisionCorr (SigX : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  Matrix.covToCorr SigX⁻¹

theorem precisionCorr_def (SigX : Matrix κ κ ℝ) :
    precisionCorr SigX = Matrix.covToCorr SigX⁻¹ := by
  rfl

@[simp, grind =]
theorem precisionCorr_apply (SigX : Matrix κ κ ℝ) (i j : κ) :
    precisionCorr SigX i j = (√(SigX⁻¹ i i))⁻¹ * SigX⁻¹ i j * (√(SigX⁻¹ j j))⁻¹ := by
  simp [precisionCorr]

/-- Partial correlation matrix `Ψ_X` associated with a covariance matrix `Σ_X`, with unit diagonal
and off-diagonal entries `-Θ_{ij} / (√Θ_{ii} √Θ_{jj})` where `Θ = Σ_X⁻¹`. -/
noncomputable def partialCorrMatrix (SigX : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else -((√(SigX⁻¹ i i))⁻¹ * SigX⁻¹ i j * (√(SigX⁻¹ j j))⁻¹)

/-- Positive definiteness of `precisionCorr SigX` whenever `SigX.PosDef`. -/
theorem posDef_precisionCorr {SigX : Matrix κ κ ℝ} (hSigX : SigX.PosDef) :
    (precisionCorr SigX).PosDef :=
  hSigX.inv.posDef_covToCorr

/-- Unit diagonal (`Matrix.IsStandardized`) of `precisionCorr SigX` whenever `SigX.PosDef`. -/
theorem isStandardized_precisionCorr {SigX : Matrix κ κ ℝ} (hSigX : SigX.PosDef) :
    (precisionCorr SigX).IsStandardized :=
  hSigX.inv.isStandardized_covToCorr

/-- **Off-diagonal partial-correlation sign reversal**:
for all `i ≠ j`, `precisionCorr SigX i j = -partialCorrMatrix SigX i j`. -/
theorem precisionCorr_eq_neg_partialCorrMatrix_of_ne (SigX : Matrix κ κ ℝ) {i j : κ}
    (hij : i ≠ j) :
    precisionCorr SigX i j = -partialCorrMatrix SigX i j := by
  simp [precisionCorr_apply, partialCorrMatrix, hij]

/-- **Positive scalar invariance of `precisionCorr`**:
for any `0 < c` and invertible `SigX` (`IsUnit SigX.det`),
`precisionCorr (c • SigX) = precisionCorr SigX`.
In particular, `S = (n - 1)⁻¹ • (Xᵀ * X)` and `Xᵀ * X` define the exact same correlation
structure. -/
theorem precisionCorr_smul {c : ℝ} (hc : 0 < c) {SigX : Matrix κ κ ℝ} (hdet : IsUnit SigX.det) :
    precisionCorr (c • SigX) = precisionCorr SigX := by
  have hinv : (c • SigX)⁻¹ = c⁻¹ • SigX⁻¹ := by
    have h := Matrix.inv_smul' SigX (Units.mk0 c hc.ne') hdet
    simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] using h
  ext i j
  simp only [precisionCorr_apply, hinv, Matrix.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_mul (inv_nonneg.mpr hc.le),
    mul_inv, mul_inv]
  let s := √c⁻¹
  have hs_sq : s * s = c⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hc.le)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hc)).ne'
  have hcancel : s⁻¹ * c⁻¹ * s⁻¹ = 1 := by
    calc s⁻¹ * c⁻¹ * s⁻¹
        = (s⁻¹ * s) * (s * s⁻¹) := by rw [← hs_sq]; ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hs_ne, mul_inv_cancel₀ hs_ne]
      _ = 1 := one_mul 1
  change (s⁻¹ * (√(SigX⁻¹ i i))⁻¹) * (c⁻¹ * SigX⁻¹ i j) * (s⁻¹ * (√(SigX⁻¹ j j))⁻¹) =
    (√(SigX⁻¹ i i))⁻¹ * SigX⁻¹ i j * (√(SigX⁻¹ j j))⁻¹
  calc (s⁻¹ * (√(SigX⁻¹ i i))⁻¹) * (c⁻¹ * SigX⁻¹ i j) * (s⁻¹ * (√(SigX⁻¹ j j))⁻¹)
      = (s⁻¹ * c⁻¹ * s⁻¹) * ((√(SigX⁻¹ i i))⁻¹ * SigX⁻¹ i j * (√(SigX⁻¹ j j))⁻¹) := by ring
    _ = (√(SigX⁻¹ i i))⁻¹ * SigX⁻¹ i j * (√(SigX⁻¹ j j))⁻¹ := by rw [hcancel, one_mul]

/-- Exact precision-zero equivalence: for positive-definite `SigX`,
`precisionCorr SigX i j = 0 ↔ SigX⁻¹ i j = 0`. -/
theorem precisionCorr_apply_eq_zero_iff {SigX : Matrix κ κ ℝ} (hSigX : SigX.PosDef) (i j : κ) :
    precisionCorr SigX i j = 0 ↔ SigX⁻¹ i j = 0 := by
  rw [precisionCorr_apply]
  have hi : (√(SigX⁻¹ i i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hSigX.inv.diag_pos).ne'
  have hj : (√(SigX⁻¹ j j))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hSigX.inv.diag_pos).ne'
  constructor
  · intro h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hj)).resolve_left hi
  · intro h
    rw [h, mul_zero, zero_mul]

/-- **Pairwise marginal independence under `daspPrior` with `Ω = precisionCorr SigX`**:
when `σ ≠ 0`, `τ ≠ 0`, `∀ k, lam k ≠ 0`, and `SigX.PosDef`, two regression coefficients `b i` and
`b j` are marginally independent under `daspPrior σ τ lam (precisionCorr SigX)` if and only if
`SigX⁻¹ i j = 0` (i.e., predictors `X_i` and `X_j` are conditionally independent). -/
theorem indepFun_eval_daspPrior_precisionCorr_iff
    {σ τ : ℝ} {lam : κ → ℝ} {SigX : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ k, lam k ≠ 0) (hSigX : SigX.PosDef) (i j : κ) :
    IndepFun (fun b : EuclideanSpace ℝ κ ↦ b i) (fun b : EuclideanSpace ℝ κ ↦ b j)
        (daspPrior σ τ lam (precisionCorr SigX)) ↔
      SigX⁻¹ i j = 0 := by
  rw [daspPrior_def,
    indepFun_eval_multivariateGaussian_iff_cov_eq_zero 0
      (posSemidef_daspCov σ τ lam (posDef_precisionCorr hSigX).posSemidef) i j,
    daspCov_apply]
  have hscale : σ ^ 2 * τ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero 2 hτ)
  constructor
  · intro h0
    have h1 := (mul_eq_zero.mp h0).resolve_left hscale
    have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hlam j))).resolve_left (hlam i)
    exact (precisionCorr_apply_eq_zero_iff hSigX i j).mp h2
  · intro h0
    rw [(precisionCorr_apply_eq_zero_iff hSigX i j).mpr h0]
    ring

/-- **Pairwise conditional independence under `daspPrior`**:
when `σ ≠ 0`, `τ ≠ 0`, `∀ k, lam k ≠ 0`, `Ω.PosDef`, and `i ≠ j`, regression coefficients `b i` and
`b j` are conditionally independent given all remaining coefficients `restCoords i j b` under
`daspPrior σ τ lam Ω` if and only if `Ω⁻¹ i j = 0`. -/
theorem condIndepFun_eval_daspPrior_iff
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ k, lam k ≠ 0) (hΩ : Ω.PosDef) {i j : κ} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
        (measurable_restCoords i j).comap_le
        (fun b : EuclideanSpace ℝ κ ↦ b i) (fun b : EuclideanSpace ℝ κ ↦ b j)
        (daspPrior σ τ lam Ω) ↔
      Ω⁻¹ i j = 0 := by
  have hS_pd := posDef_daspCov hσ hτ hlam hΩ
  have hci : CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le
      (fun b : EuclideanSpace ℝ κ ↦ b i) (fun b : EuclideanSpace ℝ κ ↦ b j)
      (daspPrior σ τ lam Ω) ↔ (daspCov σ τ lam Ω)⁻¹ i j = 0 := by
    simpa only [daspPrior_def] using
      condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero 0 hS_pd hij
  rw [hci, inv_daspCov hσ hτ hlam (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), inv_daspScaleMatrix hlam]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hc : (σ ^ 2 * τ ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero 2 hτ))
  have hli : (lam i)⁻¹ ≠ 0 := inv_ne_zero (hlam i)
  have hlj : (lam j)⁻¹ ≠ 0 := inv_ne_zero (hlam j)
  constructor
  · intro h0
    have h1 := (mul_eq_zero.mp h0).resolve_left hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hlj)).resolve_left hli
  · intro h0
    rw [h0]; ring

/-- Joint coordinate-vs-rest independence under `daspPrior` with `Ω = precisionCorr SigX`:
coordinate `b j` is independent of the entire complementary vector `(b i)_{i ≠ j}` if and only if
`SigX⁻¹ i j = 0` for every `i ≠ j`. -/
theorem indepFun_eval_rest_daspPrior_precisionCorr_iff
    {σ τ : ℝ} {lam : κ → ℝ} {SigX : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ k, lam k ≠ 0) (hSigX : SigX.PosDef) (j : κ) :
    IndepFun (fun b : EuclideanSpace ℝ κ ↦ b j) (fun b (i : {i : κ // i ≠ j}) ↦ b i.1)
        (daspPrior σ τ lam (precisionCorr SigX)) ↔
      ∀ i ≠ j, SigX⁻¹ i j = 0 := by
  let d : κ → ℝ := fun k ↦ σ * τ * lam k
  have hd : ∀ k, d k ≠ 0 := fun k ↦ mul_ne_zero (mul_ne_zero hσ hτ) (hlam k)
  have hcov : daspCov σ τ lam (precisionCorr SigX) =
      Matrix.diagonal d * precisionCorr SigX * Matrix.diagonal d := by
    ext i k
    simp only [daspCov_apply, d, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [daspPrior_def, hcov,
    indepFun_eval_rest_multivariateGaussian_diagonal_mul_iff 0 hd (posDef_precisionCorr hSigX) j]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ precisionCorr_apply_eq_zero_iff hSigX i j

end PrecisionCorrelation

/-! ### 2. Structured Correlation Matrix Families: AR(1), MA(1), MA(2) -/

section StructuredCorrelations

/-- **Autoregressive correlation matrix of order 1 (`AR(1)`)**:
`ar1Corr p ρ i j = ρ ^ (Int.natAbs ((i : ℤ) - (j : ℤ)))`. -/
def ar1Corr (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ρ ^ ((i : ℤ) - (j : ℤ)).natAbs

@[simp, grind =]
theorem ar1Corr_apply_self {p : ℕ} (ρ : ℝ) (i : Fin p) :
    ar1Corr p ρ i i = 1 := by
  simp [ar1Corr]

theorem isSymm_ar1Corr (p : ℕ) (ρ : ℝ) : (ar1Corr p ρ).IsSymm := by
  ext i j
  simp only [ar1Corr, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  omega

/-- Lower-triangular innovations factor `L` such that `L * Lᵀ = ar1Corr p ρ` for `|ρ| < 1`. -/
private noncomputable def ar1CholFactor (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if j.1 ≤ i.1 then
      (if j.1 = 0 then (1 : ℝ) else √(1 - ρ ^ 2)) * ρ ^ (i.1 - j.1)
    else 0

private lemma geom_telescoping_ar1 (ρ : ℝ) (a : ℕ) :
    ρ ^ (2 * a) + (1 - ρ ^ 2) * (∑ k ∈ Finset.Icc 1 a, ρ ^ (2 * (a - k))) = 1 := by
  induction a with
  | zero => simp
  | succ m ih =>
      have hsplit : ∑ k ∈ Finset.Icc 1 (m + 1), ρ ^ (2 * (m + 1 - k)) =
          (∑ k ∈ Finset.Icc 1 m, ρ ^ (2 * (m + 1 - k))) + 1 := by
        have hinsert : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hinsert, Finset.sum_insert (by simp)]
        simp [add_comm]
      have hfactor : ∑ k ∈ Finset.Icc 1 m, ρ ^ (2 * (m + 1 - k)) =
          ρ ^ 2 * ∑ k ∈ Finset.Icc 1 m, ρ ^ (2 * (m - k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have hexp : 2 * (m + 1 - k) = 2 + 2 * (m - k) := by omega
        rw [hexp, pow_add]
      calc ρ ^ (2 * (m + 1)) + (1 - ρ ^ 2) * (∑ k ∈ Finset.Icc 1 (m + 1), ρ ^ (2 * (m + 1 - k)))
          = ρ ^ 2 * (ρ ^ (2 * m) + (1 - ρ ^ 2) * (∑ k ∈ Finset.Icc 1 m, ρ ^ (2 * (m - k)))) +
              (1 - ρ ^ 2) := by
            rw [hsplit, hfactor, show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; ring
        _ = ρ ^ 2 * 1 + (1 - ρ ^ 2) := by rw [ih]
        _ = 1 := by ring

private lemma ar1CholFactor_mul_transpose {p : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    ar1CholFactor p ρ * (ar1CholFactor p ρ)ᵀ = ar1Corr p ρ := by
  have h1mρ2 : 0 ≤ 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ; nlinarith
  have hrow_le : ∀ (i j : Fin p), j.1 ≤ i.1 →
      (∑ k : Fin p, ar1CholFactor p ρ i k * ar1CholFactor p ρ j k) =
        ρ ^ (i.1 - j.1) := by
    intro i j hij
    have hterm : ∀ k : Fin p,
        ar1CholFactor p ρ i k * ar1CholFactor p ρ j k =
          if k.1 ≤ j.1 then
            (if k.1 = 0 then (1 : ℝ) else 1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - k.1)))
          else 0 := fun k ↦ by
      by_cases hkj : k.1 ≤ j.1
      · have hki : k.1 ≤ i.1 := hkj.trans hij
        have hki' : k ≤ i := hki
        have hkj' : k ≤ j := hkj
        simp only [ar1CholFactor, Matrix.of_apply, Fin.val_fin_le, hki', hkj', ↓reduceIte]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte, one_mul, Nat.sub_zero, ← pow_add]
          have hexp0 : i.1 + j.1 = (i.1 - j.1) + 2 * j.1 := by omega
          rw [hexp0]
        · simp only [hk0, ↓reduceIte]
          have hsq : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt h1mρ2
          calc (√(1 - ρ ^ 2) * ρ ^ (i.1 - k.1)) * (√(1 - ρ ^ 2) * ρ ^ (j.1 - k.1))
              = (√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) * (ρ ^ (i.1 - k.1) * ρ ^ (j.1 - k.1)) := by ring
            _ = (1 - ρ ^ 2) * ρ ^ ((i.1 - k.1) + (j.1 - k.1)) := by rw [hsq, ← pow_add]
            _ = (1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - k.1))) := by
                rw [← pow_add]
                have hexp : (i.1 - k.1) + (j.1 - k.1) = (i.1 - j.1) + 2 * (j.1 - k.1) := by omega
                rw [hexp]
      · have hkj' : ¬ (k ≤ j) := hkj
        simp [ar1CholFactor, Fin.val_fin_le, hkj']
    simp_rw [hterm, ← Finset.sum_filter]
    have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ k.1 ≤ j.1),
        (if k.1 = 0 then (1 : ℝ) else 1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - k.1)))) =
        ∑ m ∈ Finset.range (j.1 + 1),
          (if m = 0 then (1 : ℝ) else 1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - m))) := by
      refine Finset.sum_bij'
        (fun k _ ↦ k.1)
        (fun m hm ↦ ⟨m, by have := Finset.mem_range.mp hm; have := j.2; omega⟩)
        (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        (fun m hm ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hm; omega⟩)
        (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hsplit : (∑ m ∈ Finset.range (j.1 + 1),
        (if m = 0 then (1 : ℝ) else 1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - m)))) =
        ρ ^ (i.1 - j.1) *
          (ρ ^ (2 * j.1) + (1 - ρ ^ 2) * ∑ m ∈ Finset.Icc 1 j.1, ρ ^ (2 * (j.1 - m))) := by
      have hrange : Finset.range (j.1 + 1) = insert 0 (Finset.Icc 1 j.1) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hrest : (∑ m ∈ Finset.Icc 1 j.1,
          (if m = 0 then (1 : ℝ) else 1 - ρ ^ 2) * (ρ ^ (i.1 - j.1) * ρ ^ (2 * (j.1 - m)))) =
          ρ ^ (i.1 - j.1) * ((1 - ρ ^ 2) * ∑ m ∈ Finset.Icc 1 j.1, ρ ^ (2 * (j.1 - m))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp only [hm0, ↓reduceIte]; ring
      simp only [↓reduceIte, one_mul, Nat.sub_zero, hrest]
      ring
    rw [hsplit, geom_telescoping_ar1, mul_one]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ar1Corr, Matrix.of_apply]
  rcases le_total j.1 i.1 with hij | hji
  · rw [hrow_le i j hij]
    congr 1; omega
  · have hcomm : (∑ k : Fin p, ar1CholFactor p ρ i k * ar1CholFactor p ρ j k) =
        ∑ k : Fin p, ar1CholFactor p ρ j k * ar1CholFactor p ρ i k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm, hrow_le j i hji]
    congr 1; omega

/-- **Positive definiteness of `ar1Corr p ρ`**:
for every dimension `p` and correlation parameter `|ρ| < 1`, `(ar1Corr p ρ).PosDef`. -/
theorem posDef_ar1Corr (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (ar1Corr p ρ).PosDef := by
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ; nlinarith
  have hblock : (ar1CholFactor p ρ).IsLowerTriangular := by
    intro i j hij
    have hnle : ¬ (j ≤ i) := not_le.mpr hij
    simp [ar1CholFactor, Fin.val_fin_le, hnle]
  have hdet_pos : 0 < (ar1CholFactor p ρ).det := by
    rw [Matrix.det_of_isLowerTriangular (ar1CholFactor p ρ) hblock]
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [ar1CholFactor, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
    split_ifs
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr h1mρ2
  have hL_unit : IsUnit (ar1CholFactor p ρ).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hLT_unit : IsUnit (ar1CholFactor p ρ)ᵀ.det := by
    rw [Matrix.det_transpose]; exact hL_unit
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ar1Corr p ρ)) fun x hx ↦ ?_
  rw [star_trivial, ← ar1CholFactor_mul_transpose hρ, ← Matrix.mulVec_mulVec]
  have hdot : x ⬝ᵥ (ar1CholFactor p ρ *ᵥ ((ar1CholFactor p ρ)ᵀ *ᵥ x)) =
      ((ar1CholFactor p ρ)ᵀ *ᵥ x) ⬝ᵥ ((ar1CholFactor p ρ)ᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hdot]
  have hne : (ar1CholFactor p ρ)ᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    calc x = ((ar1CholFactor p ρ)ᵀ⁻¹ * (ar1CholFactor p ρ)ᵀ) *ᵥ x := by
            rw [Matrix.nonsing_inv_mul _ hLT_unit, Matrix.one_mulVec]
      _ = (ar1CholFactor p ρ)ᵀ⁻¹ *ᵥ ((ar1CholFactor p ρ)ᵀ *ᵥ x) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

/-- **Moving-average correlation matrix of order 1 (`MA(1)`)**:
unit-diagonal symmetric tridiagonal matrix with superdiagonal and subdiagonal `ρ`, defined via the
canonical `Matrix.symTridiag` carrier. -/
def ma1Corr (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.symTridiag p (fun _ ↦ 1) (fun _ ↦ ρ)

theorem ma1Corr_def (p : ℕ) (ρ : ℝ) :
    ma1Corr p ρ = Matrix.symTridiag p (fun _ ↦ 1) (fun _ ↦ ρ) := by
  rfl

@[simp, grind =]
theorem ma1Corr_apply_self {p : ℕ} (ρ : ℝ) (i : Fin p) :
    ma1Corr p ρ i i = 1 := by
  rw [ma1Corr_def, Matrix.symTridiag_apply_self]

theorem isSymm_ma1Corr (p : ℕ) (ρ : ℝ) : (ma1Corr p ρ).IsSymm :=
  Matrix.isSymm_symTridiag p _ _

/-- Entrywise Toeplitz characterization: `ma1Corr p ρ i j` equals `1` if `i = j`, `ρ` if
`|i - j| = 1`, and `0` otherwise. -/
theorem ma1Corr_apply {p : ℕ} (ρ : ℝ) (i j : Fin p) :
    ma1Corr p ρ i j =
      if i = j then 1
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then ρ
      else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ma1Corr_def, Matrix.symTridiag_def]
    simp only [hij, ↓reduceIte, Matrix.of_apply]
    by_cases h1 : i.1 + 1 = j.1
    · have habs : ((i : ℤ) - (j : ℤ)).natAbs = 1 := by omega
      simp [h1, habs]
    · by_cases h2 : j.1 + 1 = i.1
      · have habs : ((i : ℤ) - (j : ℤ)).natAbs = 1 := by omega
        simp [h1, h2, habs]
      · have habs : ((i : ℤ) - (j : ℤ)).natAbs ≠ 1 := by omega
        simp [h1, h2, habs]

/-- **Positive definiteness of `ma1Corr p ρ` via Anđelić–da Fonseca**:
when `4 * ρ ^ 2 * cos(π / (p + 1)) ^ 2 < 1` (for `2 ≤ p`), `ma1Corr p ρ` is positive definite. -/
theorem posDef_ma1Corr (p : ℕ) {ρ : ℝ}
    (hρ : 2 ≤ p → 4 * ρ ^ 2 * Real.cos (Real.pi / ((p : ℝ) + 1)) ^ 2 < 1) :
    (ma1Corr p ρ).PosDef := by
  cases p with
  | zero =>
      exact Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_symTridiag 0 _ _) fun x hx ↦
          absurd (Subsingleton.elim x 0) hx
  | succ m =>
      refine Matrix.posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt (by omega)
        (fun _ ↦ zero_lt_one) fun h2 _ ↦ ?_
      simpa only [mul_one] using hρ h2

private lemma ma1Corr_mulVec_sin {p : ℕ} (ρ : ℝ) (s : ℝ) (hs : s ^ 2 = 1) (hp : 2 ≤ p)
    (i : Fin p) :
    (ma1Corr p ρ *ᵥ fun j : Fin p ↦ s ^ j.1 * Real.sin (((j.1 : ℝ) + 1) *
      (Real.pi / ((p : ℝ) + 1)))) i =
      (1 + 2 * s * ρ * Real.cos (Real.pi / ((p : ℝ) + 1))) *
        (s ^ i.1 * Real.sin (((i.1 : ℝ) + 1) * (Real.pi / ((p : ℝ) + 1)))) := by
  let θ : ℝ := Real.pi / ((p : ℝ) + 1)
  let v : Fin p → ℝ := fun j ↦ s ^ j.1 * Real.sin (((j.1 : ℝ) + 1) * θ)
  change (∑ j : Fin p, ma1Corr p ρ i j * v j) = (1 + 2 * s * ρ * Real.cos θ) * v i
  have hsum : (∑ j : Fin p, ma1Corr p ρ i j * v j) =
      v i + (if h : 0 < i.1 then ρ * v ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : i.1 + 1 < p then ρ * v ⟨i.1 + 1, by omega⟩ else 0) := by
    have hsplit : ∀ j : Fin p, ma1Corr p ρ i j * v j =
        (if j = i then v i else 0) +
          (if j.1 + 1 = i.1 then ρ * v j else 0) +
          (if j.1 = i.1 + 1 then ρ * v j else 0) := fun j ↦ by
      rw [ma1Corr_apply]
      by_cases hji : j = i
      · have hij : i = j := hji.symm
        split_ifs <;>
          first
          | (exfalso; have := congrArg Fin.val hji; omega)
          | (rw [hji]; ring)
      · have hij : i ≠ j := Ne.symm hji
        by_cases h1 : j.1 + 1 = i.1
        · have habs : ((i : ℤ) - (j : ℤ)).natAbs = 1 := by omega
          split_ifs <;> first | omega | ring
        · by_cases h2 : j.1 = i.1 + 1
          · have habs : ((i : ℤ) - (j : ℤ)).natAbs = 1 := by omega
            split_ifs <;> first | omega | ring
          · have habs : ((i : ℤ) - (j : ℤ)).natAbs ≠ 1 := by
              have hne : j.1 ≠ i.1 := fun he ↦ hji (Fin.ext he)
              omega
            split_ifs <;> first | contradiction | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin p, if j = i then v i else 0) = v i := by simp
    have hleft : (∑ j : Fin p, if j.1 + 1 = i.1 then ρ * v j else 0) =
        if h : 0 < i.1 then ρ * v ⟨i.1 - 1, by omega⟩ else 0 := by
      split_ifs with hi0
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [show (i.1 - 1) + 1 = i.1 by omega]
        · intro b _ hb
          have hne : b.1 + 1 ≠ i.1 := fun he ↦ hb (Fin.ext (by dsimp; omega))
          simp [hne]
        · simp
      · have hne : ∀ b : Fin p, b.1 + 1 ≠ i.1 := fun b ↦ by omega
        simp [hne]
    have hright : (∑ j : Fin p, if j.1 = i.1 + 1 then ρ * v j else 0) =
        if h : i.1 + 1 < p then ρ * v ⟨i.1 + 1, by omega⟩ else 0 := by
      split_ifs with hip
      · rw [Finset.sum_eq_single ⟨i.1 + 1, hip⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ i.1 + 1 := fun he ↦ hb (Fin.ext (by dsimp; omega))
          simp [hne]
        · simp
      · have hne : ∀ b : Fin p, b.1 ≠ i.1 + 1 := fun b ↦ by
          have := b.isLt; omega
        simp [hne]
    rw [hdiag, hleft, hright]
  have hL : (if h : 0 < i.1 then ρ * v ⟨i.1 - 1, by omega⟩ else 0) =
      ρ * (s * s ^ i.1 * Real.sin ((i.1 : ℝ) * θ)) := by
    split_ifs with hi0
    · dsimp only [v]
      have hcast : (((i.1 - 1 : ℕ) : ℝ) + 1) = (i.1 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hi0
      have hpow : s ^ (i.1 - 1) = s * s ^ i.1 := by
        calc s ^ (i.1 - 1) = s ^ 2 * s ^ (i.1 - 1) := by rw [hs, one_mul]
          _ = s * (s ^ (i.1 - 1) * s) := by ring
          _ = s * s ^ ((i.1 - 1) + 1) := by rw [pow_succ]
          _ = s * s ^ i.1 := by rw [Nat.sub_add_cancel hi0]
      rw [hcast, hpow]
    · have hi0' : i.1 = 0 := by omega
      simp [hi0']
  have hR : (if h : i.1 + 1 < p then ρ * v ⟨i.1 + 1, by omega⟩ else 0) =
      ρ * (s * s ^ i.1 * Real.sin (((i.1 : ℝ) + 2) * θ)) := by
    split_ifs with hip
    · dsimp only [v]
      have hcast : (((i.1 + 1 : ℕ) : ℝ) + 1) = (i.1 : ℝ) + 2 := by push_cast; ring
      rw [hcast, pow_succ]
      ring
    · have hip' : i.1 + 1 = p := by omega
      have hsin : Real.sin (((i.1 : ℝ) + 2) * θ) = 0 := by
        have hp0 : (p : ℝ) + 1 ≠ 0 := by positivity
        have harg : ((i.1 : ℝ) + 2) * θ = Real.pi := by
          dsimp only [θ]
          have : (i.1 : ℝ) + 2 = (p : ℝ) + 1 := by exact_mod_cast by omega
          rw [this, mul_div_cancel₀ _ hp0]
        rw [harg, Real.sin_pi]
      rw [hsin]; ring
  rw [hsum, hL, hR]
  have htrig : Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 : ℝ) + 2) * θ) =
      2 * Real.sin (((i.1 : ℝ) + 1) * θ) * Real.cos θ := by
    have ha : (i.1 : ℝ) * θ = ((i.1 : ℝ) + 1) * θ - θ := by ring
    have hb : ((i.1 : ℝ) + 2) * θ = ((i.1 : ℝ) + 1) * θ + θ := by ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]
    ring
  calc v i + ρ * (s * s ^ i.1 * Real.sin ((i.1 : ℝ) * θ)) +
        ρ * (s * s ^ i.1 * Real.sin (((i.1 : ℝ) + 2) * θ))
      = s ^ i.1 * Real.sin (((i.1 : ℝ) + 1) * θ) +
          ρ * (s * s ^ i.1 * (Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 : ℝ) + 2) * θ))) := by
        dsimp only [v]; ring
    _ = (1 + 2 * s * ρ * Real.cos θ) * (s ^ i.1 * Real.sin (((i.1 : ℝ) + 1) * θ)) := by
        rw [htrig]; ring

/-- **Exact positive-definiteness characterization of `ma1Corr p ρ`**:
`ma1Corr p ρ` is positive definite if and only if `4 * ρ ^ 2 * cos(π / (p + 1)) ^ 2 < 1`
whenever `2 ≤ p`. -/
theorem posDef_ma1Corr_iff (p : ℕ) (ρ : ℝ) :
    (ma1Corr p ρ).PosDef ↔
      (2 ≤ p → 4 * ρ ^ 2 * Real.cos (Real.pi / ((p : ℝ) + 1)) ^ 2 < 1) := by
  refine ⟨fun hpd hp ↦ ?_, posDef_ma1Corr p⟩
  let θ : ℝ := Real.pi / ((p : ℝ) + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < p + 1))
  have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hmode : ∀ s : ℝ, s ^ 2 = 1 → 0 < 1 + 2 * s * ρ * Real.cos θ := fun s hs ↦ by
    let v : Fin p → ℝ := fun j ↦ s ^ j.1 * Real.sin (((j.1 : ℝ) + 1) * θ)
    have hv0 : v ⟨0, by omega⟩ ≠ 0 := by
      simp [v, hsin0.ne']
    have hv_ne : v ≠ 0 := fun h ↦ hv0 (congrFun h ⟨0, by omega⟩)
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    rw [star_trivial] at hpos
    have hmul : ma1Corr p ρ *ᵥ v = (1 + 2 * s * ρ * Real.cos θ) • v := by
      ext i; exact ma1Corr_mulVec_sin ρ s hs hp i
    rw [hmul, dotProduct_smul, smul_eq_mul] at hpos
    have hnorm_pos : 0 < v ⬝ᵥ v := by
      simp only [dotProduct]
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, mul_self_pos.mpr hv0⟩
    exact (mul_pos_iff_of_pos_right hnorm_pos).mp hpos
  have hp1 := hmode 1 (by norm_num)
  have hm1 := hmode (-1) (by norm_num)
  have hprod : 0 < (1 + 2 * 1 * ρ * Real.cos θ) * (1 + 2 * (-1) * ρ * Real.cos θ) :=
    mul_pos hp1 hm1
  have hid : (1 + 2 * 1 * ρ * Real.cos θ) * (1 + 2 * (-1) * ρ * Real.cos θ) =
      1 - 4 * ρ ^ 2 * Real.cos θ ^ 2 := by ring
  linarith [hid, hprod]

/-- **Sharpness counterexample for `ma1Corr`**:
at `p = 3` and `ρ = 3 / 4 ∈ (-1, 1)`, `ma1Corr 3 (3 / 4)` is NOT positive definite (its quadratic
form at `![1, -(3/2), 1]` equals `-1 / 4 < 0`, since `3/4 > 1 / √2 = (2 cos(π/4))⁻¹`). -/
theorem not_posDef_ma1Corr_fin3_three_quarters :
    ¬ (ma1Corr 3 (3 / 4 : ℝ)).PosDef := by
  intro hpd
  let x : Fin 3 → ℝ := ![1, -(3 / 2), 1]
  have hx : x ≠ 0 := by
    intro h0
    have : x 0 = 0 := congrFun h0 0
    norm_num [x] at this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [star_trivial] at hpos
  have hval : x ⬝ᵥ (ma1Corr 3 (3 / 4 : ℝ) *ᵥ x) = -(1 / 4) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, ma1Corr_apply]
    norm_num [x]
  linarith

/-- **Moving-average correlation matrix of order 2 (`MA(2)`)**:
symmetric pentadiagonal Toeplitz matrix with unit diagonal, first off-diagonal `ρ₁`, and second
off-diagonal `ρ₂`. -/
def ma2Corr (p : ℕ) (ρ₁ ρ₂ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then ρ₁
    else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then ρ₂
    else 0

/-- Single-parameter `MA(2)` specialization setting `ρ₁ = ρ` and `ρ₂ = (1 - ρ) * ρ`. -/
def ma2SingleParamCorr (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ma2Corr p ρ ((1 - ρ) * ρ)

@[simp, grind =]
theorem ma2Corr_apply_self {p : ℕ} (ρ₁ ρ₂ : ℝ) (i : Fin p) :
    ma2Corr p ρ₁ ρ₂ i i = 1 := by
  simp [ma2Corr]

theorem isSymm_ma2Corr (p : ℕ) (ρ₁ ρ₂ : ℝ) : (ma2Corr p ρ₁ ρ₂).IsSymm := by
  ext i j
  simp only [ma2Corr, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : i ≠ j := Ne.symm hij
    have habs : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
    simp [hij, hne, habs]

/-- Positive definiteness of `ma2Corr p ρ₁ ρ₂` across all dimensions `p` whenever
`|ρ₁| + |ρ₂| < 1 / 2` (strict diagonal dominance of the pentadiagonal quadratic form). -/
theorem posDef_ma2Corr_of_abs_add_lt_half (p : ℕ) {ρ₁ ρ₂ : ℝ}
    (hρ : |ρ₁| + |ρ₂| < 1 / 2) :
    (ma2Corr p ρ₁ ρ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ma2Corr p ρ₁ ρ₂)) fun x hx ↦ ?_
  rw [star_trivial]
  have hoff_term : ∀ i j : Fin p, i ≠ j →
      ma2Corr p ρ₁ ρ₂ i j * (x i * x j) ≥
        -(if ((i : ℤ) - (j : ℤ)).natAbs = 1 then |ρ₁| * (x i ^ 2 + x j ^ 2) / 2
          else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then |ρ₂| * (x i ^ 2 + x j ^ 2) / 2
          else 0) := by
    intro i j hij
    simp only [ma2Corr, Matrix.of_apply, hij, ↓reduceIte]
    split_ifs with h1 h2
    · have hab : -( |ρ₁| * |x i * x j| ) ≤ ρ₁ * (x i * x j) := by
        have := neg_abs_le (ρ₁ * (x i * x j))
        rwa [abs_mul] at this
      have hamgm : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith [abs_nonneg ρ₁]
    · have hab : -( |ρ₂| * |x i * x j| ) ≤ ρ₂ * (x i * x j) := by
        have := neg_abs_le (ρ₂ * (x i * x j))
        rwa [abs_mul] at this
      have hamgm : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith [abs_nonneg ρ₂]
    · simp
  have hcard_dist : ∀ (i : Fin p) (d : ℕ), 1 ≤ d →
      ((Finset.univ.filter fun j : Fin p ↦ ((i : ℤ) - (j : ℤ)).natAbs = d).card : ℝ) ≤ 2 := by
    intro i d hd
    have hsub : (Finset.univ.filter fun j : Fin p ↦ ((i : ℤ) - (j : ℤ)).natAbs = d) ⊆
        (Finset.univ.filter fun j : Fin p ↦ (j : ℤ) = (i : ℤ) - d) ∪
          (Finset.univ.filter fun j : Fin p ↦ (j : ℤ) = (i : ℤ) + d) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      omega
    have hc1 : (Finset.univ.filter fun j : Fin p ↦ (j : ℤ) = (i : ℤ) - d).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    have hc2 : (Finset.univ.filter fun j : Fin p ↦ (j : ℤ) = (i : ℤ) + d).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    have hcard_nat :
        (Finset.univ.filter fun j : Fin p ↦ ((i : ℤ) - (j : ℤ)).natAbs = d).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact_mod_cast hcard_nat
  have hquad_eq : x ⬝ᵥ (ma2Corr p ρ₁ ρ₂ *ᵥ x) =
      ∑ i : Fin p, ∑ j : Fin p, ma2Corr p ρ₁ ρ₂ i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  let w : Fin p → Fin p → ℝ := fun i j ↦
    if ((i : ℤ) - (j : ℤ)).natAbs = 1 then |ρ₁|
    else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then |ρ₂|
    else 0
  have hw_symm : ∀ i j : Fin p, w i j = w j i := fun i j ↦ by
    have habs : ((i : ℤ) - (j : ℤ)).natAbs = ((j : ℤ) - (i : ℤ)).natAbs := by omega
    dsimp only [w]; rw [habs]
  have hw_row : ∀ i : Fin p, (∑ j : Fin p, w i j) ≤ 2 * (|ρ₁| + |ρ₂|) := fun i ↦ by
    have hsplit : ∀ j : Fin p, w i j =
        (if ((i : ℤ) - (j : ℤ)).natAbs = 1 then |ρ₁| else 0) +
          (if ((i : ℤ) - (j : ℤ)).natAbs = 2 then |ρ₂| else 0) := fun j ↦ by
      dsimp only [w]
      by_cases h1 : ((i : ℤ) - (j : ℤ)).natAbs = 1
      · simp [h1]
      · simp [h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 := hcard_dist i 1 (by omega)
    have hc2 := hcard_dist i 2 (by omega)
    nlinarith [abs_nonneg ρ₁, abs_nonneg ρ₂]
  have hlower : (1 - 2 * (|ρ₁| + |ρ₂|)) * (∑ i : Fin p, x i ^ 2) ≤
      ∑ i : Fin p, ∑ j : Fin p, ma2Corr p ρ₁ ρ₂ i j * (x i * x j) := by
    have hstep1 : (∑ i : Fin p, (x i ^ 2 - ∑ j : Fin p, w i j * (x i ^ 2 + x j ^ 2) / 2)) ≤
        ∑ i : Fin p, ∑ j : Fin p, ma2Corr p ρ₁ ρ₂ i j * (x i * x j) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiag_split : (∑ j : Fin p, ma2Corr p ρ₁ ρ₂ i j * (x i * x j)) =
          x i ^ 2 + ∑ j ∈ Finset.univ.erase i, ma2Corr p ρ₁ ρ₂ i j * (x i * x j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [sq]
      have hw_split : (∑ j : Fin p, w i j * (x i ^ 2 + x j ^ 2) / 2) =
          ∑ j ∈ Finset.univ.erase i, w i j * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hwii : w i i = 0 := by simp [w]
        simp [hwii]
      rw [hdiag_split, hw_split]
      have hsum_ge : -(∑ j ∈ Finset.univ.erase i, w i j * (x i ^ 2 + x j ^ 2) / 2) ≤
          ∑ j ∈ Finset.univ.erase i, ma2Corr p ρ₁ ρ₂ i j * (x i * x j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have ht := hoff_term i j hji
        dsimp only [w]
        split_ifs at ht ⊢ <;> linarith
      linarith
    have hstep2 : (∑ i : Fin p, ∑ j : Fin p, w i j * (x i ^ 2 + x j ^ 2) / 2) =
        ∑ i : Fin p, (∑ j : Fin p, w i j) * x i ^ 2 := by
      have ha : (∑ i : Fin p, ∑ j : Fin p, w i j * (x i ^ 2 + x j ^ 2) / 2) =
          (∑ i : Fin p, ∑ j : Fin p, w i j * x i ^ 2 / 2) +
            (∑ i : Fin p, ∑ j : Fin p, w i j * x j ^ 2 / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hb : (∑ i : Fin p, ∑ j : Fin p, w i j * x j ^ 2 / 2) =
          ∑ i : Fin p, ∑ j : Fin p, w i j * x i ^ 2 / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw_symm i j]
      rw [ha, hb]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hstep3 : (∑ i : Fin p, (∑ j : Fin p, w i j) * x i ^ 2) ≤
        2 * (|ρ₁| + |ρ₂|) * ∑ i : Fin p, x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_row i) (sq_nonneg _)
    have hrew : (∑ i : Fin p, (x i ^ 2 - ∑ j : Fin p, w i j * (x i ^ 2 + x j ^ 2) / 2)) =
        (∑ i : Fin p, x i ^ 2) - ∑ i : Fin p, (∑ j : Fin p, w i j) * x i ^ 2 := by
      rw [Finset.sum_sub_distrib, hstep2]
    linarith
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ i : Fin p, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
  have hgap : 0 < 1 - 2 * (|ρ₁| + |ρ₂|) := by linarith
  exact lt_of_lt_of_le (mul_pos hgap hsum_pos) hlower

/-- Positive definiteness of the single-parameter `MA(2)` matrix `ma2SingleParamCorr p ρ` across
all dimensions `p` whenever `|ρ| + |(1 - ρ) * ρ| < 1 / 2` (satisfied e.g. for `ρ ∈ (-0.219, 0.292)`,
including `ρ = 1 / 4`). -/
theorem posDef_ma2SingleParamCorr_of_abs_add_lt_half (p : ℕ) {ρ : ℝ}
    (hρ : |ρ| + |(1 - ρ) * ρ| < 1 / 2) :
    (ma2SingleParamCorr p ρ).PosDef := by
  exact posDef_ma2Corr_of_abs_add_lt_half p hρ

/-- **Sharpness counterexample for `ma2SingleParamCorr`**:
at `p = 3` and `ρ = 4 / 5 ∈ (-1, 1)`, `ma2SingleParamCorr 3 (4 / 5)` is NOT positive definite
(its quadratic form at `![5, -7, 5]` equals `-5 < 0`). -/
theorem not_posDef_ma2SingleParamCorr_fin3_four_fifths :
    ¬ (ma2SingleParamCorr 3 (4 / 5 : ℝ)).PosDef := by
  intro hpd
  let x : Fin 3 → ℝ := ![5, -7, 5]
  have hx : x ≠ 0 := by
    intro h0
    have : x 0 = 0 := congrFun h0 0
    norm_num [x] at this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [star_trivial] at hpos
  have hval : x ⬝ᵥ (ma2SingleParamCorr 3 (4 / 5 : ℝ) *ᵥ x) = -5 := by
    have hn1 : (-1 : ℤ).natAbs = 1 := rfl
    have hn2 : (-2 : ℤ).natAbs = 2 := rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, ma2SingleParamCorr,
      ma2Corr, Matrix.of_apply]
    norm_num [x, hn1, hn2]
  linarith

/-- **General `MA(2)` counterexample (`content/appendix.tex`, line 346)**:
for `(ρ₁, ρ₂) = (3 / 4, 0)`, both `ρ₁, ρ₂ ∈ (-1, 1)` and `ρ₁ ± ρ₂ < 1` hold, yet
`ma2Corr 3 (3 / 4) 0` (which coincides with `ma1Corr 3 (3 / 4)`) is NOT positive definite. -/
theorem not_posDef_ma2Corr_fin3_three_quarters_zero :
    (3 / 4 : ℝ) ∈ Set.Ioo (-1) 1 ∧ (0 : ℝ) ∈ Set.Ioo (-1) 1 ∧
      (3 / 4 : ℝ) + 0 < 1 ∧ (3 / 4 : ℝ) - 0 < 1 ∧
      ¬ (ma2Corr 3 (3 / 4 : ℝ) 0).PosDef := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hpd ↦ ?_⟩
  apply not_posDef_ma1Corr_fin3_three_quarters
  have heq : ma1Corr 3 (3 / 4 : ℝ) = ma2Corr 3 (3 / 4 : ℝ) 0 := by
    ext i j
    rw [ma1Corr_apply, ma2Corr]
    simp only [Matrix.of_apply]
    split_ifs <;> rfl
  rwa [heq]

private lemma integral_finset_sum_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hrest : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have heq : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j :=
        funext fun x ↦ (Finset.sum_apply x s f).symm
      rw [heq]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hrest,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_cos_int_mul_two_pi (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ)) =
      if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [hk, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ Real.cos x) hk',
      integral_cos, mul_zero, Real.sin_zero, sub_zero]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have harg : (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [hsin]

/-- **Toeplitz spectral-density criterion for `MA(2)`**:
if the trigonometric spectral density `1 + 2 * ρ₁ * cos θ + 2 * ρ₂ * cos (2 * θ)` is strictly
positive for all `θ`, then `ma2Corr p ρ₁ ρ₂` is positive definite for every dimension `p`. -/
theorem posDef_ma2Corr_of_spectral_pos (p : ℕ) {ρ₁ ρ₂ : ℝ}
    (hspec : ∀ θ : ℝ, 0 < 1 + 2 * ρ₁ * Real.cos θ + 2 * ρ₂ * Real.cos (2 * θ)) :
    (ma2Corr p ρ₁ ρ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ma2Corr p ρ₁ ρ₂)) fun x hx ↦ ?_
  rw [star_trivial]
  let w : ℝ → ℝ := fun θ ↦ 1 + 2 * ρ₁ * Real.cos θ + 2 * ρ₂ * Real.cos (2 * θ)
  let C : ℝ → ℝ := fun θ ↦ ∑ i : Fin p, x i * Real.cos ((i.1 : ℝ) * θ)
  let S : ℝ → ℝ := fun θ ↦ ∑ i : Fin p, x i * Real.sin ((i.1 : ℝ) * θ)
  let P : ℝ → ℝ := fun θ ↦ C θ ^ 2 + S θ ^ 2
  have hC_cont : Continuous C := by fun_prop
  have hS_cont : Continuous S := by fun_prop
  have hw_cont : Continuous w := by fun_prop
  have hP_cont : Continuous P := by fun_prop
  have hP_expand : ∀ θ : ℝ,
      P θ = ∑ i : Fin p, ∑ j : Fin p, (x i * x j) * Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ) := by
    intro θ
    have hC2 : C θ ^ 2 = ∑ i : Fin p, ∑ j : Fin p,
        (x i * x j) * (Real.cos ((i.1 : ℝ) * θ) * Real.cos ((j.1 : ℝ) * θ)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hS2 : S θ ^ 2 = ∑ i : Fin p, ∑ j : Fin p,
        (x i * x j) * (Real.sin ((i.1 : ℝ) * θ) * Real.sin ((j.1 : ℝ) * θ)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [P]
    rw [hC2, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ = (i.1 : ℝ) * θ - (j.1 : ℝ) * θ := by
      push_cast; ring
    rw [hsub, Real.cos_sub]
    ring
  have hterm_int : ∀ i j : Fin p,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ) * w θ) =
        2 * Real.pi * ma2Corr p ρ₁ ρ₂ i j := fun i j ↦ by
    set d : ℤ := (i : ℤ) - (j : ℤ)
    have hcos_eq : ∀ θ : ℝ, Real.cos ((d : ℝ) * θ) * w θ =
        Real.cos ((d : ℝ) * θ) +
          ρ₁ * (Real.cos (((d - 1 : ℤ) : ℝ) * θ) + Real.cos (((d + 1 : ℤ) : ℝ) * θ)) +
          ρ₂ * (Real.cos (((d - 2 : ℤ) : ℝ) * θ) + Real.cos (((d + 2 : ℤ) : ℝ) * θ)) := fun θ ↦ by
      have hm1 : ((d - 1 : ℤ) : ℝ) * θ = (d : ℝ) * θ - θ := by push_cast; ring
      have hp1 : ((d + 1 : ℤ) : ℝ) * θ = (d : ℝ) * θ + θ := by push_cast; ring
      have hm2 : ((d - 2 : ℤ) : ℝ) * θ = (d : ℝ) * θ - 2 * θ := by push_cast; ring
      have hp2 : ((d + 2 : ℤ) : ℝ) * θ = (d : ℝ) * θ + 2 * θ := by push_cast; ring
      dsimp only [w]
      rw [hm1, hp1, hm2, hp2, Real.cos_sub, Real.cos_add, Real.cos_sub, Real.cos_add]
      ring
    have hint_k : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ))
        MeasureTheory.volume 0 (2 * Real.pi) := fun k ↦
      Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hcos_eq]
    rw [intervalIntegral.integral_add
        ((hint_k d).add (((hint_k (d - 1)).add (hint_k (d + 1))).const_mul ρ₁))
        (((hint_k (d - 2)).add (hint_k (d + 2))).const_mul ρ₂),
      intervalIntegral.integral_add (hint_k d)
        (((hint_k (d - 1)).add (hint_k (d + 1))).const_mul ρ₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_k (d - 1)) (hint_k (d + 1)),
      intervalIntegral.integral_add (hint_k (d - 2)) (hint_k (d + 2)),
      integral_cos_int_mul_two_pi d, integral_cos_int_mul_two_pi (d - 1),
      integral_cos_int_mul_two_pi (d + 1), integral_cos_int_mul_two_pi (d - 2),
      integral_cos_int_mul_two_pi (d + 2)]
    dsimp only [ma2Corr]
    rw [Matrix.of_apply]
    by_cases hij : i = j
    · have hd0 : d = 0 := by dsimp only [d]; omega
      simp [hij, hd0]
    · have hd0 : d ≠ 0 := by dsimp only [d]; intro h; apply hij; exact Fin.ext (by omega)
      by_cases h1 : ((i : ℤ) - (j : ℤ)).natAbs = 1
      · have hd1 : d = 1 ∨ d = -1 := by dsimp only [d] at *; omega
        rcases hd1 with h | h <;> simp [hij, h1, h] <;> ring
      · by_cases h2 : ((i : ℤ) - (j : ℤ)).natAbs = 2
        · have hd2 : d = 2 ∨ d = -2 := by dsimp only [d] at *; omega
          rcases hd2 with h | h <;> simp [hij, h2, h] <;> ring
        · have hne1 : d - 1 ≠ 0 := by dsimp only [d] at *; omega
          have hne2 : d + 1 ≠ 0 := by dsimp only [d] at *; omega
          have hne3 : d - 2 ≠ 0 := by dsimp only [d] at *; omega
          have hne4 : d + 2 ≠ 0 := by dsimp only [d] at *; omega
          simp [hij, hd0, h1, h2, hne1, hne2, hne3, hne4]
  have hint_P : (∫ θ in (0 : ℝ)..(2 * Real.pi), P θ) = 2 * Real.pi * ∑ i : Fin p, x i ^ 2 := by
    have hP_rw : ∀ θ : ℝ,
        P θ = ∑ i : Fin p, ∑ j : Fin p, (x i * x j) * Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ) :=
      hP_expand
    simp_rw [hP_rw]
    rw [integral_finset_sum_interval Finset.univ _ 0 (2 * Real.pi)]
    · have hinner : ∀ i : Fin p,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin p,
            (x i * x j) * Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ)) =
            2 * Real.pi * x i ^ 2 := fun i ↦ by
        rw [integral_finset_sum_interval Finset.univ _ 0 (2 * Real.pi)]
        · simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_two_pi]
          have hdiag : ∀ j : Fin p,
              x i * x j * (if (i : ℤ) - (j : ℤ) = 0 then 2 * Real.pi else 0) =
                if j = i then 2 * Real.pi * x i ^ 2 else 0 := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp only [sub_self, ↓reduceIte]; ring
            · have hne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h ↦ hji (Fin.ext (by omega))
              simp [hji, hne]
          simp_rw [hdiag]
          simp
        · intro j _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hinner, ← Finset.mul_sum]
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_Pw : (∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * w θ) =
      2 * Real.pi * (x ⬝ᵥ (ma2Corr p ρ₁ ρ₂ *ᵥ x)) := by
    have hPw_rw : ∀ θ : ℝ, P θ * w θ = ∑ i : Fin p, ∑ j : Fin p,
        (x i * x j) * (Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ) * w θ) := fun θ ↦ by
      rw [hP_expand θ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hPw_rw]
    rw [integral_finset_sum_interval Finset.univ _ 0 (2 * Real.pi)]
    · have hinner : ∀ i : Fin p,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin p,
            (x i * x j) * (Real.cos (((i : ℤ) - (j : ℤ) : ℤ) * θ) * w θ)) =
            2 * Real.pi * (x i * ∑ j : Fin p, ma2Corr p ρ₁ ρ₂ i j * x j) := fun i ↦ by
        rw [integral_finset_sum_interval Finset.univ _ 0 (2 * Real.pi)]
        · simp_rw [intervalIntegral.integral_const_mul, hterm_int]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · intro j _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hinner, ← Finset.mul_sum]
      rfl
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hP_nonneg : ∀ θ : ℝ, 0 ≤ P θ := fun θ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hPw_nonneg : ∀ θ : ℝ, 0 ≤ P θ * w θ := fun θ ↦ mul_nonneg (hP_nonneg θ) (hspec θ).le
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ i : Fin p, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
  have hint_P_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ := by
    rw [hint_P]; positivity
  have hex_pos : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < P θ := by
    by_contra hnone
    push Not at hnone
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ = 0 := by
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), P θ) =
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          exact le_antisymm (hnone θ hθ) (hP_nonneg θ)
      rw [hcongr, intervalIntegral.integral_zero]
    linarith
  obtain ⟨θ₀, hθ₀, hPθ₀⟩ := hex_pos
  have hint_Pw_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * w θ :=
    intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      (hP_cont.mul hw_cont).continuousOn (fun θ _ ↦ hPw_nonneg θ)
      ⟨θ₀, hθ₀, mul_pos hPθ₀ (hspec θ₀)⟩
  rw [hint_Pw] at hint_Pw_pos
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hint_Pw_pos

/-- **Polynomial criterion for `MA(2)` positive definiteness**:
if `4 * ρ₂ * t ^ 2 + 2 * ρ₁ * t + (1 - 2 * ρ₂) > 0` for all `t ∈ [-1, 1]`, then
`ma2Corr p ρ₁ ρ₂` is positive definite for every dimension `p`. -/
theorem posDef_ma2Corr_of_quad_pos (p : ℕ) {ρ₁ ρ₂ : ℝ}
    (hquad : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 4 * ρ₂ * t ^ 2 + 2 * ρ₁ * t + (1 - 2 * ρ₂)) :
    (ma2Corr p ρ₁ ρ₂).PosDef := by
  refine posDef_ma2Corr_of_spectral_pos p fun θ ↦ ?_
  have hmem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [two_mul, Real.cos_add]
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  have hpos := hquad (Real.cos θ) hmem
  have heq : 1 + 2 * ρ₁ * Real.cos θ + 2 * ρ₂ * Real.cos (2 * θ) =
      4 * ρ₂ * Real.cos θ ^ 2 + 2 * ρ₁ * Real.cos θ + (1 - 2 * ρ₂) := by
    rw [hcos2]; ring
  linarith

/-- **Spectral positive definiteness of `ma2SingleParamCorr p ρ`**:
if `4 * ((1 - ρ) * ρ) * t ^ 2 + 2 * ρ * t + (1 - 2 * ((1 - ρ) * ρ)) > 0` for all `t ∈ [-1, 1]`,
then `ma2SingleParamCorr p ρ` is positive definite for every dimension `p` (covering in particular
`ρ = 1 / 2` across all `p`). -/
theorem posDef_ma2SingleParamCorr_of_quad_pos (p : ℕ) {ρ : ℝ}
    (hquad : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 < 4 * ((1 - ρ) * ρ) * t ^ 2 + 2 * ρ * t + (1 - 2 * ((1 - ρ) * ρ))) :
    (ma2SingleParamCorr p ρ).PosDef := by
  exact posDef_ma2Corr_of_quad_pos p hquad

end StructuredCorrelations

/-! ### 3. High-Dimensional Ledoit–Wolf Consistency for DASP -/

section LedoitWolfDASP

/-- **Plug-in positive definiteness of `precisionCorr (ledoitWolfEstimate S X)`**:
whenever `S` is positive semidefinite (e.g. `S = TauCeti.sampleSecondMoment X` even when `p > n`),
`0 < ledoitWolfSampleMeanEig S` (at least one non-zero sample coordinate), and
`0 < ledoitWolfShrinkageWeight S X` (positive shrinkage weight), the shrunk covariance estimator
`S* = ledoitWolfEstimate S X` is strictly positive definite, and its precision-correlation matrix
`precisionCorr (ledoitWolfEstimate S X)` is strictly positive definite with unit diagonal. -/
theorem posDef_precisionCorr_ledoitWolfEstimate
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {X : κ → EuclideanSpace ℝ ι}
    (hS : S.PosSemidef) (hm : 0 < ledoitWolfSampleMeanEig S)
    (hw : 0 < ledoitWolfShrinkageWeight S X) :
    (ledoitWolfEstimate S X).PosDef ∧
      (precisionCorr (ledoitWolfEstimate S X)).PosDef ∧
      (precisionCorr (ledoitWolfEstimate S X)).IsStandardized := by
  have hpd := posDef_ledoitWolfEstimate hS hm hw
  exact ⟨hpd, posDef_precisionCorr hpd, isStandardized_precisionCorr hpd⟩

/-- **High-Dimensional Quadratic-Mean Consistency of Ledoit–Wolf**:
under the proportional high-dimensional regime `p_n / k_n ≤ C` as `k_n → ∞` with uniform spectral
norm bound `‖Σ_n‖ ≤ C_Σ`, uniform eighth-moment bound `C_8`, and pairwise inner-product
fourth-moment bound `C_p`, the sample estimators `m_n`, `d_n²`, `b̄_n²`, `b_n²`, `a_n²`, and the
Ledoit–Wolf shrunk covariance `S_n*` converge in quadratic mean to `μ_n`, `δ_n²`, `β_n²`, `β_n²`,
`α_n²`, and the population oracle `Σ_n*`. -/
theorem dasp_ledoitWolf_consistency
    {κ ι Ω : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, κ n → Ω n → EuclideanSpace ℝ (ι n))
    (Sig : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hX_meas : ∀ n j, Measurable (X n j))
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_mem : ∀ n j, MemLp (fun ω ↦ ‖X n j ω‖ ^ 2) 4 (P n))
    (hX_cov : ∀ n j (i₁ i₂ : ι n), ∫ ω, X n j ω i₁ * X n j ω i₂ ∂(P n) = Sig n i₁ i₂)
    {C C₈ CSig Cp : ℝ} (hCp : 0 ≤ Cp)
    (hratio : ∀ n, (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) ≤ C)
    (hM8 : ∀ n j, ∫ ω, (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 ∂(P n) ≤ C₈)
    (hSig : ∀ n, ‖Sig n‖ ≤ CSig)
    (hPair : ∀ n (a b : κ n), a ≠ b →
      ∫ ω, (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 2 ∂(P n) ≤
        Cp * (Fintype.card (ι n) : ℝ))
    (hn_top : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) atTop atTop) :
    let S : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ :=
      fun n ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X n j ω) i
    let SigStar : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ := fun n ω ↦
      if ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0 then ledoitWolfMu (Sig n) • 1
      else ledoitWolfOracle
        ((ledoitWolfBetaSq (P n) (S n) (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) *
          ledoitWolfMu (Sig n))
        (ledoitWolfAlphaSq (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) (S n ω)
    Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleMeanEig (S n ω) - ledoitWolfMu (Sig n)) ^ 2 ∂(P n))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleDSq (S n ω) -
          ledoitWolfDeltaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBBarSq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBSq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleASq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfAlphaSq (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n))
        atTop (nhds 0) :=
  ledoitWolf_l2_consistency P X Sig hX_meas hX_indep hX_mem hX_cov hCp hratio hM8 hSig hPair hn_top

/-- **Asymptotic Oracle Quadratic-Risk Equivalence**:
under the same high-dimensional proportional regime, the expected scaled Frobenius risk of the
data-driven Ledoit–Wolf estimator `S_n*` is asymptotically equivalent to that of the population
linear shrinkage oracle `Σ_n*`. -/
theorem dasp_ledoitWolf_consistency_risk
    {κ ι Ω : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, κ n → Ω n → EuclideanSpace ℝ (ι n))
    (Sig : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hX_meas : ∀ n j, Measurable (X n j))
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_mem : ∀ n j, MemLp (fun ω ↦ ‖X n j ω‖ ^ 2) 4 (P n))
    (hX_cov : ∀ n j (i₁ i₂ : ι n), ∫ ω, X n j ω i₁ * X n j ω i₂ ∂(P n) = Sig n i₁ i₂)
    {C C₈ CSig Cp : ℝ} (hCp : 0 ≤ Cp)
    (hratio : ∀ n, (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) ≤ C)
    (hM8 : ∀ n j, ∫ ω, (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 ∂(P n) ≤ C₈)
    (hSig : ∀ n, ‖Sig n‖ ≤ CSig)
    (hPair : ∀ n (a b : κ n), a ≠ b →
      ∫ ω, (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 2 ∂(P n) ≤
        Cp * (Fintype.card (ι n) : ℝ))
    (hn_top : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) atTop atTop) :
    let S : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ :=
      fun n ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X n j ω) i
    let SigStar : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ := fun n ω ↦
      if ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0 then ledoitWolfMu (Sig n) • 1
      else ledoitWolfOracle
        ((ledoitWolfBetaSq (P n) (S n) (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) *
          ledoitWolfMu (Sig n))
        (ledoitWolfAlphaSq (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) (S n ω)
    Tendsto (fun n ↦
      |∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - Sig n) ∂(P n) -
        ∫ ω, Matrix.scaledFrobeniusNormSq (SigStar n ω - Sig n) ∂(P n)|)
      atTop (nhds 0) :=
  ledoitWolf_l2_consistency_risk P X Sig hX_meas hX_indep hX_mem hX_cov hCp hratio hM8 hSig
    hPair hn_top

end LedoitWolfDASP

end Papers.arxiv_2505_10715
