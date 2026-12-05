module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15536.SystemModel
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Maximum-Likelihood AoA Estimation and Inner-Product Utility

This module formalizes the unauthorized dual-functional base station (DFBS) maximum-likelihood
(ML) angle-of-arrival (AoA) estimator, its profile-likelihood reduction via closed-form nuisance
gain optimization, and the expectation-based inner-product utility reformulation for intelligent
surface (IS) radar stealth, proved under standard Lean axioms.

## Main declarations

- `mlRankOneModel`, `mlRankOneModel_eq_kronecker`: vectorized rank-one signal model
  `(I_L ⊗ ξR(ψ')) x` on `Fin L × Fin M`.
- `mlObjective`, `mlObjective_eq_vecNormSq`, `mlObjective_eq_kronecker_vecNormSq`: squared
  Frobenius / vectorized least-squares ML objective over complex channel gain `α'` and AoA `ψ'`.
- `mlOptimalGain`, `mlOptimalGain_eq_kronecker_ratio`, `ml_gain_minimizes`: closed-form optimal
  complex scalar gain `α̃(ψ')` minimizing `mlObjective` for fixed `ψ'`.
- `mlAngleCorrelation`, `mlAngleCorrelation_eq_dotProduct`, `ml_profile_likelihood_identity`,
  `ml_aoa_isMinOn_iff_isMaxOn`: profile-likelihood identity reducing ML AoA minimization to
  maximizing `‖xᵀ Ytildeᴴ ξR(ψ')‖ ^ 2` for unit-modulus steering vectors.
- `echo_correlation_decomp`: algebraic decomposition of `mlAngleCorrelation` on the actual
  IS-assisted radar echo `echoSignal` into target-channel and noise terms.
- `expected_echo_correlation`: integrability and Bochner expectation of the radar echo angle
  correlation over random transmit waveforms and zero-mean uncorrelated receiver noise.
- `expected_correlation_isMaxOn_iff`, `integral_echo_correlation_isMaxOn_iff`: equivalence
  between maximizing the expected echo correlation norm and maximizing `innerProductUtility` under
  nonzero target reflection and positive communication SNR threshold.

## Source correspondence

Corresponds to the problem formulation and problem approximation in
`IS_edited.tex`:
- Vectorized rank-one ML estimation, closed-form nuisance parameter `α̃`, and profile ML AoA
  criterion: `mlRankOneModel`, `mlObjective`, `mlOptimalGain`, `ml_gain_minimizes`,
  `mlAngleCorrelation`, `ml_profile_likelihood_identity`, and `ml_aoa_isMinOn_iff_isMaxOn`.
- Echo correlation expansion, expectation over random transmit signal and noise, and reduction to
  inner-product utility maximization: `echo_correlation_decomp`, `expected_echo_correlation`,
  `expected_correlation_isMaxOn_iff`, and `integral_echo_correlation_isMaxOn_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace Papers.arxiv_2501_15536

section RankOneMLModel

/-- Vectorized rank-one steering-signal model `(I_L ⊗ ξR(ψ')) x` on `Fin L × Fin M`, mapping
`(l, m)` to `ξR ψ' m * x l`. -/
def mlRankOneModel {M L : ℕ} (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    Fin L × Fin M → ℂ :=
  fun p ↦ ξR ψ' p.2 * x p.1

/-- Definitional unfolding of `mlRankOneModel`. -/
theorem mlRankOneModel_def {M L : ℕ} (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlRankOneModel ξR x ψ' = fun p ↦ ξR ψ' p.2 * x p.1 :=
  rfl

/-- Entrywise formula for `mlRankOneModel` at `(l, m) : Fin L × Fin M`. -/
@[simp]
theorem mlRankOneModel_apply {M L : ℕ} (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ)
    (p : Fin L × Fin M) :
    mlRankOneModel ξR x ψ' p = ξR ψ' p.2 * x p.1 :=
  rfl

/-- `mlRankOneModel ξR x ψ'` equals the Kronecker matrix-vector product
`(I_L ⊗ ξR(ψ')) *ᵥ x` with `ξR(ψ')` viewed as an `M × 1` column matrix. -/
theorem mlRankOneModel_eq_kronecker {M L : ℕ} (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ)
    (ψ' : ℝ) :
    mlRankOneModel ξR x ψ' =
      Matrix.kronecker (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.replicateCol (Fin 1) (ξR ψ')) *ᵥ (fun p : Fin L × Fin 1 ↦ x p.1) := by
  ext ⟨l, m⟩
  simp only [mlRankOneModel_apply, Matrix.mulVec, dotProduct, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.replicateCol_apply, Fintype.sum_prod_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [Ne.symm hl']
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Squared Frobenius norm ML objective `∑ m, ∑ l, ‖Ytilde m l - α' * ξR ψ' m * x l‖ ^ 2` for
joint estimation of complex reflection gain `α'` and AoA `ψ'`. -/
noncomputable def mlObjective {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (α' : ℂ) (ψ' : ℝ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, ‖Ytilde m l - α' * ξR ψ' m * x l‖ ^ 2

/-- Definitional unfolding of `mlObjective`. -/
theorem mlObjective_def {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (α' : ℂ) (ψ' : ℝ) :
    mlObjective Ytilde ξR x α' ψ' =
      ∑ m : Fin M, ∑ l : Fin L, ‖Ytilde m l - α' * ξR ψ' m * x l‖ ^ 2 :=
  rfl

/-- Vectorized Euclidean norm-squared form of `mlObjective` over `Fin L × Fin M`. -/
theorem mlObjective_eq_vecNormSq {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (α' : ℂ) (ψ' : ℝ) :
    mlObjective Ytilde ξR x α' ψ' =
      ∑ p : Fin L × Fin M, ‖Ytilde p.2 p.1 - α' * mlRankOneModel ξR x ψ' p‖ ^ 2 := by
  rw [mlObjective_def, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mlRankOneModel_apply, mul_assoc]

/-- Kronecker-product form of `mlObjective` matching `‖vec(Ytilde) - α' (I_L ⊗ ξR(ψ')) x‖²`. -/
theorem mlObjective_eq_kronecker_vecNormSq {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (α' : ℂ) (ψ' : ℝ) :
    mlObjective Ytilde ξR x α' ψ' =
      ∑ p : Fin L × Fin M,
        ‖Ytilde p.2 p.1 -
          α' *
            (Matrix.kronecker (1 : Matrix (Fin L) (Fin L) ℂ)
              (Matrix.replicateCol (Fin 1) (ξR ψ')) *ᵥ
                (fun q : Fin L × Fin 1 ↦ x q.1)) p‖ ^ 2 := by
  rw [mlObjective_eq_vecNormSq, mlRankOneModel_eq_kronecker]

/-- Closed-form optimal complex nuisance gain `α̃(ψ')` minimizing `mlObjective` for a fixed
candidate angle `ψ'`. -/
noncomputable def mlOptimalGain {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) : ℂ :=
  (∑ m : Fin M, ∑ l : Fin L, star (ξR ψ' m) * Ytilde m l * star (x l)) /
    ((∑ m : Fin M, (‖ξR ψ' m‖ ^ 2 : ℂ)) * (∑ l : Fin L, (‖x l‖ ^ 2 : ℂ)))

/-- Definitional unfolding of `mlOptimalGain`. -/
theorem mlOptimalGain_def {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlOptimalGain Ytilde ξR x ψ' =
      (∑ m : Fin M, ∑ l : Fin L, star (ξR ψ' m) * Ytilde m l * star (x l)) /
        ((∑ m : Fin M, (‖ξR ψ' m‖ ^ 2 : ℂ)) * (∑ l : Fin L, (‖x l‖ ^ 2 : ℂ))) :=
  rfl

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm

private lemma prod_normSq_sum_eq {M L : ℕ} (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    (∑ p : Fin L × Fin M, ‖mlRankOneModel ξR x ψ' p‖ ^ 2) =
      (∑ m : Fin M, ‖ξR ψ' m‖ ^ 2) * (∑ l : Fin L, ‖x l‖ ^ 2) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [mlRankOneModel_apply, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Kronecker-ratio expression for `mlOptimalGain` as the Rayleigh-type quotient of
`star (mlRankOneModel ξR x ψ') ⬝ᵥ vec(Ytilde)` by `∑ p, ‖mlRankOneModel ξR x ψ' p‖ ^ 2`. -/
theorem mlOptimalGain_eq_kronecker_ratio {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlOptimalGain Ytilde ξR x ψ' =
      dotProduct (star (mlRankOneModel ξR x ψ')) (fun p : Fin L × Fin M ↦ Ytilde p.2 p.1) /
        ∑ p : Fin L × Fin M, ‖mlRankOneModel ξR x ψ' p‖ ^ 2 := by
  rw [mlOptimalGain_def]
  congr 1
  · rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.star_apply, mlRankOneModel_apply, star_mul]
    ring
  · rw [prod_normSq_sum_eq]
    push_cast
    rfl

private theorem complex_least_squares_decomp {ι : Type*} [Fintype ι] (y v : ι → ℂ) (α' : ℂ) :
    let αOpt : ℂ := (∑ i : ι, star (v i) * y i) / ∑ i : ι, (‖v i‖ ^ 2 : ℂ)
    ∑ i : ι, ‖y i - α' * v i‖ ^ 2 =
      ∑ i : ι, ‖y i - αOpt * v i‖ ^ 2 + ‖α' - αOpt‖ ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 := by
  intro αOpt
  have hOrtho : ∑ i : ι, (y i - αOpt * v i) * star (v i) = 0 := by
    by_cases hS : (∑ i : ι, ‖v i‖ ^ 2) = 0
    · have hv : ∀ i ∈ (Finset.univ : Finset ι), ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (‖v i‖)).mp hS
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hvi : v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hv i hi))
      simp [hvi]
    · have hSC : (∑ i : ι, (‖v i‖ ^ 2 : ℂ)) ≠ 0 := by
        have : ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
        simpa using this
      calc
        ∑ i : ι, (y i - αOpt * v i) * star (v i)
            = (∑ i : ι, star (v i) * y i) - αOpt * ∑ i : ι, v i * star (v i) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
              · refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
        _ = (∑ i : ι, star (v i) * y i) -
              ((∑ i : ι, star (v i) * y i) / ∑ i : ι, (‖v i‖ ^ 2 : ℂ)) *
                ∑ i : ι, (‖v i‖ ^ 2 : ℂ) := by
              simp_rw [← complex_norm_sq_eq_mul_star]
              rfl
        _ = 0 := by
              rw [div_mul_cancel₀ _ hSC, sub_self]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [complex_norm_sq_eq_mul_star]
  have hTerm : ∀ i : ι,
      (y i - α' * v i) * star (y i - α' * v i) =
        (y i - αOpt * v i) * star (y i - αOpt * v i) +
          (α' - αOpt) * star (α' - αOpt) * (v i * star (v i)) +
          star (αOpt - α') * ((y i - αOpt * v i) * star (v i)) +
          (αOpt - α') * star ((y i - αOpt * v i) * star (v i)) := by
    intro i
    simp only [star_sub, star_mul, star_star]
    ring
  simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum, hOrtho, star_zero,
    mul_zero, add_zero]

/-- For every candidate angle `ψ'`, `mlOptimalGain Ytilde ξR x ψ'` globally minimizes
`α' ↦ mlObjective Ytilde ξR x α' ψ'` over all `α' : ℂ`. -/
theorem ml_gain_minimizes {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) (α' : ℂ) :
    mlObjective Ytilde ξR x (mlOptimalGain Ytilde ξR x ψ') ψ' ≤
      mlObjective Ytilde ξR x α' ψ' := by
  rw [mlObjective_eq_vecNormSq, mlObjective_eq_vecNormSq]
  have hDecomp := complex_least_squares_decomp
    (fun p : Fin L × Fin M ↦ Ytilde p.2 p.1) (mlRankOneModel ξR x ψ') α'
  have hOpt :
      (∑ p : Fin L × Fin M, star (mlRankOneModel ξR x ψ' p) * Ytilde p.2 p.1) /
          ∑ p : Fin L × Fin M, (‖mlRankOneModel ξR x ψ' p‖ ^ 2 : ℂ) =
        mlOptimalGain Ytilde ξR x ψ' := by
    rw [mlOptimalGain_eq_kronecker_ratio]
    simp [dotProduct]
  dsimp only at hDecomp
  rw [hOpt] at hDecomp
  have hNonneg :
      0 ≤ ‖α' - mlOptimalGain Ytilde ξR x ψ'‖ ^ 2 *
        ∑ p : Fin L × Fin M, ‖mlRankOneModel ξR x ψ' p‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Angle correlation `xᵀ Yᴴ ξR(ψ')` between a received radar matrix `Y`, transmit waveform `x`,
and steering vector `ξR(ψ')`. -/
def mlAngleCorrelation {M L : ℕ} (Y : Matrix (Fin M) (Fin L) ℂ) (ξR : ℝ → Fin M → ℂ)
    (x : Fin L → ℂ) (ψ' : ℝ) : ℂ :=
  ∑ l : Fin L, x l * (∑ m : Fin M, star (Y m l) * ξR ψ' m)

/-- Definitional unfolding of `mlAngleCorrelation`. -/
theorem mlAngleCorrelation_def {M L : ℕ} (Y : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlAngleCorrelation Y ξR x ψ' =
      ∑ l : Fin L, x l * (∑ m : Fin M, star (Y m l) * ξR ψ' m) :=
  rfl

/-- Matrix-vector form `x ⬝ᵥ (Yᴴ *ᵥ ξR ψ')` of `mlAngleCorrelation`. -/
theorem mlAngleCorrelation_eq_dotProduct {M L : ℕ} (Y : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlAngleCorrelation Y ξR x ψ' = dotProduct x (Yᴴ *ᵥ ξR ψ') := by
  simp [mlAngleCorrelation_def, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply]

/-- Vectorized inner-product form of `mlAngleCorrelation` over `Fin L × Fin M`. -/
theorem mlAngleCorrelation_eq_vecDotProduct {M L : ℕ} (Y : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ) :
    mlAngleCorrelation Y ξR x ψ' =
      dotProduct (fun p : Fin L × Fin M ↦ star (Y p.2 p.1)) (mlRankOneModel ξR x ψ') := by
  rw [mlAngleCorrelation_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mlRankOneModel_apply]
  ring

/-- Profile-likelihood identity: when `∑ m, ‖ξR ψ' m‖ ^ 2 = M` with `0 < M` and
`0 < ∑ l, ‖x l‖ ^ 2`, substituting `mlOptimalGain` into `mlObjective` yields
`‖Ytilde‖_F² - ‖mlAngleCorrelation Ytilde ξR x ψ'‖² / (M * ‖x‖₂²)`. -/
theorem ml_profile_likelihood_identity {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ψ' : ℝ)
    (hξ : ∑ m : Fin M, ‖ξR ψ' m‖ ^ 2 = (M : ℝ))
    (hM : 0 < M) (hx : 0 < ∑ l : Fin L, ‖x l‖ ^ 2) :
    mlObjective Ytilde ξR x (mlOptimalGain Ytilde ξR x ψ') ψ' =
      (∑ m : Fin M, ∑ l : Fin L, ‖Ytilde m l‖ ^ 2) -
        ‖mlAngleCorrelation Ytilde ξR x ψ'‖ ^ 2 / ((M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2) := by
  have hZero := complex_least_squares_decomp
    (fun p : Fin L × Fin M ↦ Ytilde p.2 p.1) (mlRankOneModel ξR x ψ') 0
  dsimp only at hZero
  have hOpt :
      (∑ p : Fin L × Fin M, star (mlRankOneModel ξR x ψ' p) * Ytilde p.2 p.1) /
          ∑ p : Fin L × Fin M, (‖mlRankOneModel ξR x ψ' p‖ ^ 2 : ℂ) =
        mlOptimalGain Ytilde ξR x ψ' := by
    rw [mlOptimalGain_eq_kronecker_ratio]
    simp [dotProduct]
  rw [hOpt] at hZero
  have hLHS :
      (∑ p : Fin L × Fin M, ‖Ytilde p.2 p.1 - (0 : ℂ) * mlRankOneModel ξR x ψ' p‖ ^ 2) =
        ∑ m : Fin M, ∑ l : Fin L, ‖Ytilde m l‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hObj :
      (∑ p : Fin L × Fin M,
          ‖Ytilde p.2 p.1 - mlOptimalGain Ytilde ξR x ψ' * mlRankOneModel ξR x ψ' p‖ ^ 2) =
        mlObjective Ytilde ξR x (mlOptimalGain Ytilde ξR x ψ') ψ' :=
    (mlObjective_eq_vecNormSq Ytilde ξR x (mlOptimalGain Ytilde ξR x ψ') ψ').symm
  have hDen :
      (∑ p : Fin L × Fin M, ‖mlRankOneModel ξR x ψ' p‖ ^ 2) =
        (M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2 := by
    rw [prod_normSq_sum_eq, hξ]
  have hNumNorm :
      ‖dotProduct (star (mlRankOneModel ξR x ψ')) (fun p : Fin L × Fin M ↦ Ytilde p.2 p.1)‖ =
        ‖mlAngleCorrelation Ytilde ξR x ψ'‖ := by
    have hStar :
        star (dotProduct (star (mlRankOneModel ξR x ψ'))
            (fun p : Fin L × Fin M ↦ Ytilde p.2 p.1)) =
          mlAngleCorrelation Ytilde ξR x ψ' := by
      rw [mlAngleCorrelation_eq_vecDotProduct, dotProduct, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_comm]
    rw [← hStar, norm_star]
  have hDpos : 0 < (M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2 := by positivity
  have hGainTerm :
      ‖(0 : ℂ) - mlOptimalGain Ytilde ξR x ψ'‖ ^ 2 *
          ∑ p : Fin L × Fin M, ‖mlRankOneModel ξR x ψ' p‖ ^ 2 =
        ‖mlAngleCorrelation Ytilde ξR x ψ'‖ ^ 2 / ((M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2) := by
    rw [zero_sub, norm_neg, mlOptimalGain_eq_kronecker_ratio, hDen, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hDpos.le, hNumNorm]
    have hDne : (M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2 ≠ 0 := hDpos.ne'
    field_simp
  rw [hLHS, hObj, hGainTerm] at hZero
  linarith

/-- Profile ML AoA estimation equivalence: for unit-modulus steering vectors
`∀ ψ', ∑ m, ‖ξR ψ' m‖ ^ 2 = M` with `0 < M` and `0 < ∑ l, ‖x l‖ ^ 2`, minimizing the profiled ML
objective over `S` is equivalent to maximizing `‖mlAngleCorrelation Ytilde ξR x ψ'‖ ^ 2` over
`S`. -/
theorem ml_aoa_isMinOn_iff_isMaxOn {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ)
    (hξ : ∀ ψ', ∑ m : Fin M, ‖ξR ψ' m‖ ^ 2 = (M : ℝ))
    (hM : 0 < M) (hx : 0 < ∑ l : Fin L, ‖x l‖ ^ 2)
    (S : Set ℝ) (ψOpt : ℝ) :
    IsMinOn (fun ψ' ↦ mlObjective Ytilde ξR x (mlOptimalGain Ytilde ξR x ψ') ψ') S ψOpt ↔
      IsMaxOn (fun ψ' ↦ ‖mlAngleCorrelation Ytilde ξR x ψ'‖ ^ 2) S ψOpt := by
  have hD : 0 < (M : ℝ) * ∑ l : Fin L, ‖x l‖ ^ 2 := by positivity
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, Filter.eventually_principal]
  refine forall₂_congr fun ψ' _ ↦ ?_
  rw [ml_profile_likelihood_identity Ytilde ξR x ψOpt (hξ ψOpt) hM hx,
    ml_profile_likelihood_identity Ytilde ξR x ψ' (hξ ψ') hM hx,
    sub_le_sub_iff_left, div_le_div_iff_of_pos_right hD]

/-- Specialization of `ml_aoa_isMinOn_iff_isMaxOn` to a uniform linear array steering vector
`ulaSteering M dROverLam`. -/
theorem ml_aoa_isMinOn_iff_isMaxOn_ula {M L : ℕ} (Ytilde : Matrix (Fin M) (Fin L) ℂ)
    (dROverLam : ℝ) (x : Fin L → ℂ) (hM : 0 < M) (hx : 0 < ∑ l : Fin L, ‖x l‖ ^ 2)
    (S : Set ℝ) (ψOpt : ℝ) :
    IsMinOn
        (fun ψ' ↦
          mlObjective Ytilde (ulaSteering M dROverLam) x
            (mlOptimalGain Ytilde (ulaSteering M dROverLam) x ψ') ψ')
        S ψOpt ↔
      IsMaxOn (fun ψ' ↦ ‖mlAngleCorrelation Ytilde (ulaSteering M dROverLam) x ψ'‖ ^ 2)
        S ψOpt :=
  ml_aoa_isMinOn_iff_isMaxOn Ytilde (ulaSteering M dROverLam) x
    (ulaSteering_normSq_sum M dROverLam) hM hx S ψOpt

end RankOneMLModel

section EchoCorrelationAndUtility

/-- Algebraic decomposition of `mlAngleCorrelation` evaluated on the actual IS-assisted radar
echo `echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR` into the scaled channel inner product and the additive
noise correlation `mlAngleCorrelation ZR ξR x ψ'`. -/
theorem echo_correlation_decomp {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ)
    (ξR : ℝ → Fin M → ℂ) (x : Fin L → ℂ) (ZR : Matrix (Fin M) (Fin L) ℂ) (ψ' : ℝ) :
    mlAngleCorrelation (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR) ξR x ψ' =
      star ζ * ↑(∑ l : Fin L, ‖x l‖ ^ 2) * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
        (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) +
        mlAngleCorrelation ZR ξR x ψ' := by
  rw [mlAngleCorrelation_def, mlAngleCorrelation_def]
  have hInner : ∀ l : Fin L,
      x l * (∑ m : Fin M, star (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR m l) * ξR ψ' m) =
        (‖x l‖ ^ 2 : ℂ) *
          (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
            ∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) +
          x l * (∑ m : Fin M, star (ZR m l) * ξR ψ' m) := by
    intro l
    have hTerm : ∀ m : Fin M,
        star (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR m l) * ξR ψ' m =
          (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
            (star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)) * star (x l) +
            star (ZR m l) * ξR ψ' m := by
      intro m
      simp only [echoSignal_apply, star_add, star_mul]
      ring
    have hSumM :
        ∑ m : Fin M, star (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ x ZR m l) * ξR ψ' m =
          (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
            ∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) * star (x l) +
            ∑ m : Fin M, star (ZR m l) * ξR ψ' m := by
      simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hSumM, mul_add]
    congr 1
    have hNormSq : x l * star (x l) = (‖x l‖ ^ 2 : ℂ) := (complex_norm_sq_eq_mul_star (x l)).symm
    calc
      x l * (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
          (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) * star (x l))
          = (x l * star (x l)) *
              (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
                ∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) := by ring
      _ = (‖x l‖ ^ 2 : ℂ) *
            (star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
              ∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) := by
          rw [hNormSq]
  simp_rw [hInner, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  push_cast
  ring

/-- Probabilistic expectation of the radar echo angle correlation over random transmit symbols `x`
with per-use average power `P` and zero-mean uncorrelated receiver noise `ZR`: the correlation is
Bochner integrable and its integral equals
`star ζ * L * P * star (effectiveDirectChannel h₁ h₂ h₃ θ) *`
`(∑ m, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)`. -/
theorem expected_echo_correlation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ) (ξR : ℝ → Fin M → ℂ)
    (P : ℝ) (ψ' : ℝ)
    (x : Ω → Fin L → ℂ) (ZR : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hIntX : ∀ l, Integrable (fun ω ↦ (‖x ω l‖ ^ 2 : ℂ)) μ)
    (hPow : ∀ l, ∫ ω, (‖x ω l‖ ^ 2 : ℂ) ∂μ = (P : ℂ))
    (hIntXZ : ∀ m l, Integrable (fun ω ↦ x ω l * star (ZR ω m l)) μ)
    (hUncorr : ∀ m l, ∫ ω, x ω l * star (ZR ω m l) ∂μ = 0) :
    Integrable
      (fun ω ↦ mlAngleCorrelation (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ (x ω) (ZR ω)) ξR (x ω) ψ')
      μ ∧
      ∫ ω, mlAngleCorrelation (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ (x ω) (ZR ω)) ξR (x ω) ψ' ∂μ =
        star ζ * (L : ℂ) * (P : ℂ) * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
          (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m) := by
  let c : ℂ :=
    star ζ * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
      (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)
  have hDecompFn :
      (fun ω ↦ mlAngleCorrelation (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ (x ω) (ZR ω)) ξR (x ω) ψ') =
        fun ω ↦
          (∑ l : Fin L, (‖x ω l‖ ^ 2 : ℂ) * c) +
            ∑ l : Fin L, ∑ m : Fin M, (x ω l * star (ZR ω m l)) * ξR ψ' m := by
    ext ω
    rw [echo_correlation_decomp]
    congr 1
    · push_cast
      rw [← Finset.sum_mul]
      dsimp [c]
      ring
    · rw [mlAngleCorrelation_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  have hIntSig : Integrable (fun ω ↦ ∑ l : Fin L, (‖x ω l‖ ^ 2 : ℂ) * c) μ :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hIntX l).mul_const c
  have hIntNoise :
      Integrable (fun ω ↦ ∑ l : Fin L, ∑ m : Fin M, (x ω l * star (ZR ω m l)) * ξR ψ' m) μ :=
    integrable_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hIntXZ m l).mul_const (ξR ψ' m)
  rw [hDecompFn]
  refine ⟨hIntSig.add hIntNoise, ?_⟩
  rw [integral_add hIntSig hIntNoise]
  have hSigInt :
      ∫ ω, (∑ l : Fin L, (‖x ω l‖ ^ 2 : ℂ) * c) ∂μ = (L : ℂ) * (P : ℂ) * c := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hIntX l).mul_const c]
    simp_rw [integral_mul_const, hPow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  have hNoiseInt :
      ∫ ω, (∑ l : Fin L, ∑ m : Fin M, (x ω l * star (ZR ω m l)) * ξR ψ' m) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hIntXZ m l).mul_const (ξR ψ' m)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hIntXZ m l).mul_const (ξR ψ' m)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_mul_const, hUncorr m l, zero_mul]
  rw [hSigInt, hNoiseInt, add_zero]
  dsimp [c]
  ring

/-- Equivalence between maximizing the norm of the expected echo correlation over `ψ' ∈ S` and
maximizing `innerProductUtility h₄ H₅ h₃ ξR ψ' θ` over `ψ' ∈ S` when `ζ ≠ 0`, `0 < L`, `0 < P`,
`0 < σSq`, `0 < η`, and `commSNR P σSq h₁ h₂ h₃ θ ≥ η`. -/
theorem expected_correlation_isMaxOn_iff {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ)
    (h₄ : Fin M → ℂ) (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ)
    (ξR : ℝ → Fin M → ℂ) (P σSq η : ℝ)
    (hζ : ζ ≠ 0) (hL : 0 < L) (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 < η)
    (hSNR : commSNR P σSq h₁ h₂ h₃ θ ≥ η) (S : Set ℝ) (ψOpt : ℝ) :
    IsMaxOn
        (fun ψ' ↦
          ‖star ζ * (L : ℂ) * (P : ℂ) * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
            (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)‖)
        S ψOpt ↔
      IsMaxOn (fun ψ' ↦ innerProductUtility h₄ H₅ h₃ ξR ψ' θ) S ψOpt := by
  have hDirSq : ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ ^ 2 ≥ η * σSq / P :=
    (commSNR_ge_iff hP hσ h₁ h₂ h₃ θ).mp hSNR
  have hDirPos : 0 < ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ := by
    by_contra hNot
    have hZero : ‖effectiveDirectChannel h₁ h₂ h₃ θ‖ = 0 :=
      le_antisymm (not_lt.mp hNot) (norm_nonneg _)
    have hRhs : 0 < η * σSq / P := by positivity
    linarith [show (0 : ℝ) ≥ η * σSq / P by simpa [hZero] using hDirSq]
  let scale : ℝ := ‖star ζ * (L : ℂ) * (P : ℂ) * star (effectiveDirectChannel h₁ h₂ h₃ θ)‖
  have hScalePos : 0 < scale := by
    dsimp [scale]
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_natCast, Complex.norm_of_nonneg hP.le]
    exact mul_pos (mul_pos (mul_pos (norm_pos_iff.mpr hζ) (Nat.cast_pos.mpr hL)) hP)
      hDirPos
  have hNormEq : ∀ ψ' : ℝ,
      ‖star ζ * (L : ℂ) * (P : ℂ) * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
          (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)‖ =
        scale * innerProductUtility h₄ H₅ h₃ ξR ψ' θ := by
    intro ψ'
    rw [norm_mul, innerProductUtility_def]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  refine forall₂_congr fun ψ' _ ↦ ?_
  rw [hNormEq ψ', hNormEq ψOpt, mul_le_mul_iff_right₀ hScalePos]

/-- Integral form of `expected_correlation_isMaxOn_iff`: maximizing the norm of the Bochner
integral of the radar echo angle correlation over `ψ' ∈ S` is equivalent to maximizing
`innerProductUtility h₄ H₅ h₃ ξR ψ' θ` over `ψ' ∈ S`. -/
theorem integral_echo_correlation_isMaxOn_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N L : ℕ} (ζ h₁ : ℂ) (h₂ h₃ : Fin N → ℂ) (h₄ : Fin M → ℂ)
    (H₅ : Matrix (Fin M) (Fin N) ℂ) (θ : Fin N → ℂ) (ξR : ℝ → Fin M → ℂ)
    (P σSq η : ℝ) (x : Ω → Fin L → ℂ) (ZR : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hIntX : ∀ l, Integrable (fun ω ↦ (‖x ω l‖ ^ 2 : ℂ)) μ)
    (hPow : ∀ l, ∫ ω, (‖x ω l‖ ^ 2 : ℂ) ∂μ = (P : ℂ))
    (hIntXZ : ∀ m l, Integrable (fun ω ↦ x ω l * star (ZR ω m l)) μ)
    (hUncorr : ∀ m l, ∫ ω, x ω l * star (ZR ω m l) ∂μ = 0)
    (hζ : ζ ≠ 0) (hL : 0 < L) (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 < η)
    (hSNR : commSNR P σSq h₁ h₂ h₃ θ ≥ η) (S : Set ℝ) (ψOpt : ℝ) :
    IsMaxOn
        (fun ψ' ↦
          ‖∫ ω, mlAngleCorrelation
            (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ (x ω) (ZR ω)) ξR (x ω) ψ' ∂μ‖)
        S ψOpt ↔
      IsMaxOn (fun ψ' ↦ innerProductUtility h₄ H₅ h₃ ξR ψ' θ) S ψOpt := by
  have hIntEq : ∀ ψ' : ℝ,
      ‖∫ ω, mlAngleCorrelation (echoSignal ζ h₁ h₂ h₃ h₄ H₅ θ (x ω) (ZR ω)) ξR (x ω) ψ' ∂μ‖ =
        ‖star ζ * (L : ℂ) * (P : ℂ) * star (effectiveDirectChannel h₁ h₂ h₃ θ) *
          (∑ m : Fin M, star (effectiveEchoChannel h₄ H₅ h₃ θ m) * ξR ψ' m)‖ := by
    intro ψ'
    rw [(expected_echo_correlation μ ζ h₁ h₂ h₃ h₄ H₅ θ ξR P ψ' x ZR
      hIntX hPow hIntXZ hUncorr).2]
  simp_rw [hIntEq]
  exact expected_correlation_isMaxOn_iff ζ h₁ h₂ h₃ h₄ H₅ θ ξR P σSq η hζ hL hP hσ hη hSNR S ψOpt

end EchoCorrelationAndUtility

end Papers.arxiv_2501_15536
