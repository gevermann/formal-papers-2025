module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20467.AltMatrixBridges

import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Restricted WMDPDE, KKT Projection Matrices, and Asymptotic Normality

This module formalizes the restricted minimum density power divergence estimator (RWMDPDE) and its
asymptotic theory from Section 5.2 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Restricted parameter space and measurable RWMDPDE existence/consistency**:
   `restrictedParamSet`, `isCompact_restrictedParamSet`, `exists_measurable_rwmdpMinimizer`,
   `exists_measurable_rwmdpKLMinimizer`, `exists_measurable_rwmdpMLE`, and consistency in
   probability `tendsto_measureReal_dist_ge_rwmdpMinimizer` (part (a) of the RWMDPDE Theorem).
2. **Projection matrices `P_γ`, `Q_γ` and repaired MLE covariance `S(θ₀)`**:
   `raoProjectionQ`, `rwmdpProjMatrixP`, `rwmdpCovMatrix`, `mleRestrictedCovMatrix`,
   `rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix`, and the augmented KKT equivalence `augKKTEquiv`.
3. **Lagrange multiplier equations**:
   `exists_lagrangeMultiplier_of_isMinOn_restricted` (`U_γ(θ̃) + M(θ̃) λ_γ = 0`) and the explicit
   measurable multiplier estimator `rwmdpMultiplierHat`.
4. **Augmented Bahadur linearization and asymptotic normality**:
   `tendsto_bahadur_rwmdp_and_multiplier`, `tendstoInDistribution_rwmdpMinimizer` (part (b) of
   the RWMDPDE Theorem), `tendstoInDistribution_rwmdpKLMinimizer`, and
   `tendstoInDistribution_rwmdpMLE` (repaired MLE Corollary).

## Main declarations

* `Papers.arxiv_2502_20467.restrictedParamSet`, `exists_measurable_rwmdpMinimizer`,
  `exists_measurable_rwmdpKLMinimizer`, `exists_measurable_rwmdpMLE`,
  `tendsto_measureReal_dist_ge_rwmdpMinimizer`.
* `Papers.arxiv_2502_20467.raoProjectionQ`, `rwmdpProjMatrixP`, `rwmdpCovMatrix`,
  `mleRestrictedCovMatrix`, `rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix`,
  `posDef_transpose_raoProjectionQ_mul_mul`.
* `Papers.arxiv_2502_20467.rwmdpMultiplierHat`,
  `exists_lagrangeMultiplier_of_isMinOn_restricted`, `tendsto_bahadur_rwmdp_and_multiplier`,
  `tendstoInDistribution_rwmdpMinimizer`, `tendstoInDistribution_rwmdpKLMinimizer`,
  `tendstoInDistribution_rwmdpMLE`.

## Source correspondence

* Section 5.2: Definition of the RWMDPDE `θ̃_γ`, Lagrange multiplier system
  `U_γ(θ) + M(θ) λ_γ = 0`, `m(θ) = 0`, RWMDPDE Theorem (parts (a) and (b)), and MLE Corollary.

## Formalization Notes

* In the MLE Corollary (`γ = 0`), the paper writes
  `S(θ₀) = I_F(θ₀)⁻¹ (I - M(θ₀) (M(θ₀)ᵀ I_F(θ₀)⁻¹ M(θ₀))⁻¹ M(θ₀)ᵀ) I_F(θ₀)⁻¹`, omitting the
  factor `I_F(θ₀)` on the inner identity matrix; `mleRestrictedCovMatrix` and
  `rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix` establish the exact formula
  `I_F(θ₀)⁻¹ (I_F(θ₀) - M(θ₀) (M(θ₀)ᵀ I_F(θ₀)⁻¹ M(θ₀))⁻¹ M(θ₀)ᵀ) I_F(θ₀)⁻¹ = P₀(θ₀)`
  (see `ErrataCounterexamples.lean`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Restricted Parameter Space, Measurable Existence, and Consistency -/

section RestrictedExistence

/-- Restricted parameter space `Θ₀ = {θ ∈ Θ | m(θ) = 0}` for composite null testing. -/
def restrictedParamSet {J : ℕ} {ρ : Type*} (Θ : Set (ParamSpace J))
    (m : ParamSpace J → EuclideanSpace ℝ ρ) : Set (ParamSpace J) :=
  {θ ∈ Θ | m θ = 0}

/-- Unfolding lemma for `restrictedParamSet`. -/
theorem restrictedParamSet_def {J : ℕ} {ρ : Type*} (Θ : Set (ParamSpace J))
    (m : ParamSpace J → EuclideanSpace ℝ ρ) :
    restrictedParamSet Θ m = {θ ∈ Θ | m θ = 0} := rfl

/-- Membership characterization for `restrictedParamSet`. -/
@[simp]
theorem mem_restrictedParamSet_iff {J : ℕ} {ρ : Type*} {Θ : Set (ParamSpace J)}
    {m : ParamSpace J → EuclideanSpace ℝ ρ} {θ : ParamSpace J} :
    θ ∈ restrictedParamSet Θ m ↔ θ ∈ Θ ∧ m θ = 0 := Iff.rfl

/-- `restrictedParamSet Θ m` is compact whenever `Θ` is compact and `m` is continuous on `Θ`. -/
lemma isCompact_restrictedParamSet {J : ℕ} {ρ : Type*} {Θ : Set (ParamSpace J)}
    (hΘ : IsCompact Θ) {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm : ContinuousOn m Θ) :
    IsCompact (restrictedParamSet Θ m) := by
  have hcl : IsClosed {x : ↥Θ | m x.1 = 0} :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hm)
  have himg : Subtype.val '' {x : ↥Θ | m x.1 = 0} = restrictedParamSet Θ m := by
    ext θ; simp [restrictedParamSet_def, and_comm]
  rw [← himg]
  have := isCompact_iff_compactSpace.mp hΘ
  exact hcl.isCompact.image continuous_subtype_val

/-- Existence of a measurable RWMDPDE minimizing `weightedDPDCore` (and `weightedDPD`) over
`restrictedParamSet Θ m`. -/
theorem exists_measurable_rwmdpMinimizer {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ restrictedParamSet Θ m) (K : Fin I → ℕ) (γ : ℝ) :
    ∃ θ_tilde : DeviceSample K → ParamSpace J,
      Measurable θ_tilde ∧ (∀ ω, θ_tilde ω ∈ restrictedParamSet Θ m) ∧
        (∀ ω, IsMinOn (weightedDPDCore x τ K (failureCount K ω) γ)
          (restrictedParamSet Θ m) (θ_tilde ω)) ∧
        (∀ ω, IsMinOn (weightedDPD x τ K (failureCount K ω) γ)
          (restrictedParamSet Θ m) (θ_tilde ω)) :=
  exists_measurable_wmdpMinimizer x hτ (isCompact_restrictedParamSet hΘ_compact hm_cont)
    ⟨θ₀, hθ₀⟩ K γ

/-- Existence of a measurable restricted weighted-KL minimizer (`γ = 0`) on
`restrictedParamSet Θ m`. -/
theorem exists_measurable_rwmdpKLMinimizer {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ restrictedParamSet Θ m) (K : Fin I → ℕ) :
    ∃ θ_tilde : DeviceSample K → ParamSpace J,
      Measurable θ_tilde ∧ (∀ ω, θ_tilde ω ∈ restrictedParamSet Θ m) ∧
        ∀ ω, IsMinOn (weightedKL x τ K (failureCount K ω))
          (restrictedParamSet Θ m) (θ_tilde ω) :=
  exists_measurable_weightedKLMinimizer x hτ (isCompact_restrictedParamSet hΘ_compact hm_cont)
    ⟨θ₀, hθ₀⟩ K

/-- Existence of a measurable restricted maximum likelihood estimator maximizing
`Real.log (altLikelihood ...)` over `restrictedParamSet Θ m`. -/
theorem exists_measurable_rwmdpMLE {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ restrictedParamSet Θ m) (K : Fin I → ℕ) :
    ∃ θ_tilde : DeviceSample K → ParamSpace J,
      Measurable θ_tilde ∧ (∀ ω, θ_tilde ω ∈ restrictedParamSet Θ m) ∧
        ∀ ω, IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ K (failureCount K ω) θ))
          (restrictedParamSet Θ m) (θ_tilde ω) :=
  exists_measurable_logLogisticMLE x hτ (isCompact_restrictedParamSet hΘ_compact hm_cont)
    ⟨θ₀, hθ₀⟩ K

/-- **RWMDPDE Theorem, Part (a) (`γ > 0`)**: under `θ₀ ∈ Θ₀ = restrictedParamSet Θ m`, any sequence
of global minimizers of `weightedDPDCore` on `Θ₀` is consistent in probability (`θ_tilde m → θ₀`).
-/
theorem tendsto_measureReal_dist_ge_rwmdpMinimizer {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ restrictedParamSet Θ m) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ restrictedParamSet Θ m,
      (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0) :=
  tendsto_measureReal_dist_ge_wmdpMinimizer x hτ
    (isCompact_restrictedParamSet hΘ_compact hm_cont) hθ₀ hident hγ K hK_pos hKtot hw
    hθ_mem hθ_min hε

/-- **Consistency in probability of the restricted weighted-KL minimizer (`γ = 0`)**. -/
theorem tendsto_measureReal_dist_ge_rwmdpKLMinimizer {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ restrictedParamSet Θ m) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ restrictedParamSet Θ m,
      (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0) :=
  tendsto_measureReal_dist_ge_weightedKLMinimizer x hτ
    (isCompact_restrictedParamSet hΘ_compact hm_cont) hθ₀ hident K hK_pos hKtot hw
    hθ_mem hθ_min hε

end RestrictedExistence

/-! ### 2. Projection Matrices `P_γ`, `Q_γ` and Repaired MLE Covariance -/

section ProjectionMatrices

/-- Oblique projection matrix `Q_γ = J₀⁻¹ M (Mᵀ J₀⁻¹ M)⁻¹` from Section 5.2. -/
def raoProjectionQ {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ) : Matrix κ ρ ℝ :=
  J₀⁻¹ * M * (M.transpose * J₀⁻¹ * M)⁻¹

/-- Unfolding lemma for `raoProjectionQ`. -/
theorem raoProjectionQ_def {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ) :
    raoProjectionQ J₀ M = J₀⁻¹ * M * (M.transpose * J₀⁻¹ * M)⁻¹ := rfl

/-- Restricted covariance projection matrix `P_γ = J₀⁻¹ - Q_γ Mᵀ J₀⁻¹` from Section 5.2. -/
def rwmdpProjMatrixP {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ) : Matrix κ κ ℝ :=
  J₀⁻¹ - raoProjectionQ J₀ M * M.transpose * J₀⁻¹

/-- Unfolding lemma for `rwmdpProjMatrixP`. -/
theorem rwmdpProjMatrixP_def {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ) :
    rwmdpProjMatrixP J₀ M = J₀⁻¹ - raoProjectionQ J₀ M * M.transpose * J₀⁻¹ := rfl

/-- Asymptotic covariance matrix `P_γ(θ) K_γ(θ) P_γ(θ)` of the RWMDPDE. -/
def rwmdpCovMatrix {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ) (M θ) * logLogisticKMatrix x τ w γ θ *
    rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ) (M θ)

/-- Unfolding lemma for `rwmdpCovMatrix`. -/
theorem rwmdpCovMatrix_def {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    rwmdpCovMatrix x τ w γ M θ =
      rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ) (M θ) * logLogisticKMatrix x τ w γ θ *
        rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ) (M θ) := rfl

/-- Repaired restricted MLE (`γ = 0`) asymptotic covariance matrix
`S(θ) = I_F(θ)⁻¹ (I_F(θ) - M(θ) (M(θ)ᵀ I_F(θ)⁻¹ M(θ))⁻¹ M(θ)ᵀ) I_F(θ)⁻¹`. -/
def mleRestrictedCovMatrix {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  let I_F := logLogisticFisherMatrix x τ w θ
  I_F⁻¹ * (I_F - M θ * ((M θ).transpose * I_F⁻¹ * M θ)⁻¹ * (M θ).transpose) * I_F⁻¹

/-- Unfolding lemma for `mleRestrictedCovMatrix`. -/
theorem mleRestrictedCovMatrix_def {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    mleRestrictedCovMatrix x τ w M θ =
      (logLogisticFisherMatrix x τ w θ)⁻¹ *
        (logLogisticFisherMatrix x τ w θ -
          M θ * ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹ *
            (M θ).transpose) *
        (logLogisticFisherMatrix x τ w θ)⁻¹ := rfl

section BlockAlgebra

variable {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

lemma transpose_mul_raoProjectionQ (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    M.transpose * raoProjectionQ J₀ M = 1 := by
  rw [raoProjectionQ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hMJM]

lemma transpose_raoProjectionQ (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ_symm : J₀.transpose = J₀) :
    (raoProjectionQ J₀ M).transpose =
      (M.transpose * J₀⁻¹ * M)⁻¹ * M.transpose * J₀⁻¹ := by
  have hJinv_symm : J₀⁻¹.transpose = J₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hJ_symm]
  have hMJM_symm : (M.transpose * J₀⁻¹ * M).transpose = M.transpose * J₀⁻¹ * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJinv_symm, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [raoProjectionQ_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hMJM_symm, hJinv_symm]
  simp only [Matrix.mul_assoc]

lemma transpose_rwmdpProjMatrixP (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ_symm : J₀.transpose = J₀) :
    (rwmdpProjMatrixP J₀ M).transpose = rwmdpProjMatrixP J₀ M := by
  have hJinv_symm : J₀⁻¹.transpose = J₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hJ_symm]
  rw [rwmdpProjMatrixP_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hJinv_symm, Matrix.transpose_transpose, transpose_raoProjectionQ J₀ M hJ_symm,
    raoProjectionQ_def]
  simp only [Matrix.mul_assoc]

lemma transpose_mul_rwmdpProjMatrixP (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    M.transpose * rwmdpProjMatrixP J₀ M = 0 := by
  rw [rwmdpProjMatrixP_def, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transpose_mul_raoProjectionQ J₀ M hMJM, Matrix.one_mul, sub_self]

lemma rwmdpProjMatrixP_mul_right (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ_symm : J₀.transpose = J₀) (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    rwmdpProjMatrixP J₀ M * M = 0 := by
  have h := congrArg Matrix.transpose (transpose_mul_rwmdpProjMatrixP J₀ M hMJM)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_rwmdpProjMatrixP J₀ M hJ_symm, Matrix.transpose_zero] at h

lemma self_mul_rwmdpProjMatrixP (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ : IsUnit J₀.det) (hJ_symm : J₀.transpose = J₀) :
    J₀ * rwmdpProjMatrixP J₀ M = 1 - M * (raoProjectionQ J₀ M).transpose := by
  rw [rwmdpProjMatrixP_def, Matrix.mul_sub, Matrix.mul_nonsing_inv _ hJ,
    transpose_raoProjectionQ J₀ M hJ_symm, raoProjectionQ_def]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul]

lemma self_mul_raoProjectionQ (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ : IsUnit J₀.det) :
    J₀ * raoProjectionQ J₀ M = M * (M.transpose * J₀⁻¹ * M)⁻¹ := by
  rw [raoProjectionQ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul]

lemma rwmdpProjMatrixP_mul_self_mul_rwmdpProjMatrixP (J₀ : Matrix κ κ ℝ) (M : Matrix κ ρ ℝ)
    (hJ : IsUnit J₀.det) (hJ_symm : J₀.transpose = J₀)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    rwmdpProjMatrixP J₀ M * J₀ * rwmdpProjMatrixP J₀ M = rwmdpProjMatrixP J₀ M := by
  rw [Matrix.mul_assoc, self_mul_rwmdpProjMatrixP J₀ M hJ hJ_symm, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc, rwmdpProjMatrixP_mul_right J₀ M hJ_symm hMJM,
    Matrix.zero_mul, sub_zero]

/-- Positive definiteness of `Qᵀ K₀ Q` when `K₀` is positive definite, `J₀` and `Mᵀ J₀⁻¹ M` are
nonsingular, and `M` has full column rank (`M *ᵥ v = 0 → v = 0`). -/
theorem posDef_transpose_raoProjectionQ_mul_mul {J₀ K₀ : Matrix κ κ ℝ} {M : Matrix κ ρ ℝ}
    (hK₀ : K₀.PosDef) (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    ((raoProjectionQ J₀ M).transpose * K₀ * raoProjectionQ J₀ M).PosDef := by
  refine posDef_transpose_mul_mul hK₀ fun v hv ↦ ?_
  have hmul := congrArg M.transpose.mulVec hv
  rwa [Matrix.mulVec_mulVec, transpose_mul_raoProjectionQ J₀ M hMJM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul

end BlockAlgebra

/-- Positive definiteness of `Mᵀ J₀⁻¹ M` when `J₀` is positive definite and `M` has full column
rank. -/
theorem posDef_transpose_mul_inv_mul {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ]
    {J₀ : Matrix κ κ ℝ} {M : Matrix κ ρ ℝ}
    (hJ₀ : J₀.PosDef) (hM_inj : ∀ v : ρ → ℝ, M *ᵥ v = 0 → v = 0) :
    (M.transpose * J₀⁻¹ * M).PosDef :=
  posDef_transpose_mul_mul hJ₀.inv hM_inj

/-- At `γ = 0`, `rwmdpCovMatrix` reduces to `mleRestrictedCovMatrix` (the repaired MLE restricted
asymptotic covariance `I_F⁻¹ (I_F - M (Mᵀ I_F⁻¹ M)⁻¹ Mᵀ) I_F⁻¹ = P₀`). -/
theorem rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ).det)
    (hMIM_unit : IsUnit ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ).det) :
    rwmdpCovMatrix x τ w 0 M θ = mleRestrictedCovMatrix x τ w M θ := by
  have hI_symm : (logLogisticFisherMatrix x τ w θ).transpose =
      logLogisticFisherMatrix x τ w θ := by
    ext a b
    simp only [Matrix.transpose_apply, logLogisticFisherMatrix_def, infoBlockMatrix_def,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [rwmdpCovMatrix_def, logLogisticJMatrix_zero_eq_fisher,
    logLogisticKMatrix_zero_eq_fisher x τ w θ hτ,
    rwmdpProjMatrixP_mul_self_mul_rwmdpProjMatrixP _ _ hI_unit hI_symm hMIM_unit,
    rwmdpProjMatrixP_def, mleRestrictedCovMatrix_def, raoProjectionQ_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.nonsing_inv_mul _ hI_unit, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- Invertible KKT block linear equivalence on `ParamSpace J × EuclideanSpace ℝ ρ` induced by
`[[J₀, M], [Mᵀ, 0]]`, with inverse `[[P, Q], [Qᵀ, -(Mᵀ J₀⁻¹ M)⁻¹]]`. -/
def augKKTEquiv {J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ)
    (M : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (hJ : IsUnit J₀.det) (hJ_symm : J₀.transpose = J₀)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det) :
    (ParamSpace J × EuclideanSpace ℝ ρ) ≃L[ℝ] (ParamSpace J × EuclideanSpace ℝ ρ) where
  toFun z :=
    (J₀.toEuclideanLin z.1 + toLp 2 (M *ᵥ z.2.ofLp), toLp 2 (M.transpose *ᵥ z.1.ofLp))
  invFun w :=
    ((rwmdpProjMatrixP J₀ M).toEuclideanLin w.1 + toLp 2 ((raoProjectionQ J₀ M) *ᵥ w.2.ofLp),
      toLp 2 ((raoProjectionQ J₀ M).transpose *ᵥ w.1.ofLp) -
        toLp 2 (((M.transpose * J₀⁻¹ * M)⁻¹) *ᵥ w.2.ofLp))
  map_add' z₁ z₂ := by
    ext a
    · simp [map_add, Matrix.mulVec_add]; ring
    · simp [Matrix.mulVec_add]
  map_smul' c z := by
    ext a
    · simp [map_smul, Matrix.mulVec_smul]
    · simp [Matrix.mulVec_smul]
  left_inv z := by
    rcases z with ⟨hθ, hμ⟩
    have hP_symm := transpose_rwmdpProjMatrixP J₀ M hJ_symm
    have hPJ : rwmdpProjMatrixP J₀ M * J₀ = 1 - raoProjectionQ J₀ M * M.transpose := by
      have h := congrArg Matrix.transpose (self_mul_rwmdpProjMatrixP J₀ M hJ hJ_symm)
      rwa [Matrix.transpose_mul, hJ_symm, hP_symm, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose] at h
    have hQJ : (raoProjectionQ J₀ M).transpose * J₀ =
        (M.transpose * J₀⁻¹ * M)⁻¹ * M.transpose := by
      have h := congrArg Matrix.transpose (self_mul_raoProjectionQ J₀ M hJ)
      have hMJM_symm : (M.transpose * J₀⁻¹ * M).transpose = M.transpose * J₀⁻¹ * M := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hJ_symm,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [Matrix.transpose_mul, hJ_symm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        hMJM_symm] at h
      simpa only [Matrix.mul_assoc] using h
    have hQM : (raoProjectionQ J₀ M).transpose * M = 1 := by
      have h := congrArg Matrix.transpose (transpose_mul_raoProjectionQ J₀ M hMJM)
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
    ext a
    · simp [Matrix.toLpLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPJ,
        rwmdpProjMatrixP_mul_right J₀ M hJ_symm hMJM, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec]
    · simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, hQJ, hQM, Matrix.one_mulVec]
  right_inv w := by
    rcases w with ⟨u, v⟩
    ext a
    · simp [Matrix.toLpLin_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        self_mul_rwmdpProjMatrixP J₀ M hJ hJ_symm, self_mul_raoProjectionQ J₀ M hJ,
        Matrix.sub_mulVec, Matrix.one_mulVec]
    · simp [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        transpose_mul_rwmdpProjMatrixP J₀ M hMJM, transpose_mul_raoProjectionQ J₀ M hMJM,
        Matrix.zero_mulVec, Matrix.one_mulVec]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) J₀).continuous.comp continuous_fst).add ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun b _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_snd)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun b _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (rwmdpProjMatrixP J₀ M)).continuous.comp
        continuous_fst).add ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun b _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_snd)
    · refine Continuous.sub ?_ ?_
      · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun b _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
      · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun b _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_snd)

@[simp]
theorem augKKTEquiv_apply {J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ)
    (M : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (hJ : IsUnit J₀.det) (hJ_symm : J₀.transpose = J₀)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det)
    (z : ParamSpace J × EuclideanSpace ℝ ρ) :
    augKKTEquiv J₀ M hJ hJ_symm hMJM z =
      (J₀.toEuclideanLin z.1 + toLp 2 (M *ᵥ z.2.ofLp), toLp 2 (M.transpose *ᵥ z.1.ofLp)) := rfl

@[simp]
theorem augKKTEquiv_symm_apply {J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (J₀ : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ)
    (M : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (hJ : IsUnit J₀.det) (hJ_symm : J₀.transpose = J₀)
    (hMJM : IsUnit (M.transpose * J₀⁻¹ * M).det)
    (w : ParamSpace J × EuclideanSpace ℝ ρ) :
    (augKKTEquiv J₀ M hJ hJ_symm hMJM).symm w =
      ((rwmdpProjMatrixP J₀ M).toEuclideanLin w.1 + toLp 2 ((raoProjectionQ J₀ M) *ᵥ w.2.ofLp),
        toLp 2 ((raoProjectionQ J₀ M).transpose *ᵥ w.1.ofLp) -
          toLp 2 (((M.transpose * J₀⁻¹ * M)⁻¹) *ᵥ w.2.ofLp)) := rfl

end ProjectionMatrices

/-! ### 3. Lagrange Multiplier System and Explicit Measurable Multiplier Estimator -/

section LagrangeMultipliers

/-- Explicit least-squares Lagrange multiplier estimator
`μ_hat(θ̃) = -(M(θ̃)ᵀ M(θ̃))⁻¹ M(θ̃)ᵀ (K⁻¹ U_γ(θ̃))`, which is measurable in `ω` and equals
`K⁻¹ λ_γ` whenever `U_γ(θ̃) + M(θ̃) λ_γ = 0` and `M(θ̃)` has full column rank. -/
def rwmdpMultiplierHat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ_tilde : ParamSpace J) : EuclideanSpace ℝ ρ :=
  -toLp 2 ((((M θ_tilde).transpose * M θ_tilde)⁻¹) *ᵥ
    ((M θ_tilde).transpose *ᵥ
      ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde).ofLp))

/-- Unfolding lemma for `rwmdpMultiplierHat`. -/
theorem rwmdpMultiplierHat_def {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ_tilde : ParamSpace J) :
    rwmdpMultiplierHat x τ K n γ M θ_tilde =
      -toLp 2 ((((M θ_tilde).transpose * M θ_tilde)⁻¹) *ᵥ
        ((M θ_tilde).transpose *ᵥ
          ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde).ofLp)) := rfl

/-- If `U_γ(θ̃) + M(θ̃) λ = 0` and `(M(θ̃)ᵀ M(θ̃)).det` is a unit, then
`rwmdpMultiplierHat ... θ̃ = K⁻¹ • λ` and solves the normalized KKT stationarity equation. -/
lemma rwmdpMultiplierHat_eq_of_kkt {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    {θ_tilde : ParamSpace J} (hMM : IsUnit ((M θ_tilde).transpose * M θ_tilde).det)
    {lam : EuclideanSpace ℝ ρ}
    (hkkt : logLogisticScoreVec x τ K n γ θ_tilde + toLp 2 ((M θ_tilde) *ᵥ lam.ofLp) = 0) :
    rwmdpMultiplierHat x τ K n γ M θ_tilde = (totalDevices K : ℝ)⁻¹ • lam ∧
      (totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde +
        toLp 2 ((M θ_tilde) *ᵥ (rwmdpMultiplierHat x τ K n γ M θ_tilde).ofLp) = 0 := by
  have hnorm_kkt : (totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde +
      toLp 2 ((M θ_tilde) *ᵥ ((totalDevices K : ℝ)⁻¹ • lam).ofLp) = 0 := by
    have hsmul := congrArg ((totalDevices K : ℝ)⁻¹ • ·) hkkt
    rw [smul_add, smul_zero] at hsmul
    convert hsmul using 2
    ext a; simp [Matrix.mulVec_smul]
  have hmul_MT : (M θ_tilde).transpose *ᵥ
      ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde).ofLp +
      ((M θ_tilde).transpose * M θ_tilde) *ᵥ ((totalDevices K : ℝ)⁻¹ • lam).ofLp = 0 := by
    have hof := congrArg (fun v : ParamSpace J ↦ (M θ_tilde).transpose *ᵥ v.ofLp) hnorm_kkt
    simpa only [WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, WithLp.ofLp_zero,
      Matrix.mulVec_zero] using hof
  have hmu : rwmdpMultiplierHat x τ K n γ M θ_tilde = (totalDevices K : ℝ)⁻¹ • lam := by
    have hsub : (M θ_tilde).transpose *ᵥ
        ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde).ofLp =
        -(((M θ_tilde).transpose * M θ_tilde) *ᵥ ((totalDevices K : ℝ)⁻¹ • lam).ofLp) :=
      eq_neg_of_add_eq_zero_left hmul_MT
    ext a
    simp only [rwmdpMultiplierHat_def, PiLp.neg_apply, hsub, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMM, Matrix.one_mulVec, Pi.neg_apply,
      neg_neg]
  exact ⟨hmu, hmu ▸ hnorm_kkt⟩

/-- Continuity of `θ ↦ logLogisticScoreVec x τ K n γ θ` on `ParamSpace J` when `∀ i, 0 < τ i`. -/
lemma continuous_logLogisticScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (K n : Fin I → ℕ) (γ : ℝ) :
    Continuous (logLogisticScoreVec x τ K n γ) := by
  have heq : logLogisticScoreVec x τ K n γ = fun θ ↦ ∑ i : Fin I,
      (((K i : ℝ) * modelFailureProb x τ θ i - (n i : ℝ)) *
        ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
        modelFailureGrad x τ θ i := by
    funext θ
    exact logLogisticScoreVec_eq_sum_grad x τ K n γ θ hτ
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hF : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_modelFailureProb x hτ i
  have hR : Continuous (fun θ : ParamSpace J ↦ modelSurvivalProb x τ θ i) := by
    simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
  have hFg : Continuous (fun θ : ParamSpace J ↦ (modelFailureProb x τ θ i) ^ (γ - 1)) :=
    hF.rpow_const fun θ ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
  have hRg : Continuous (fun θ : ParamSpace J ↦ (modelSurvivalProb x τ θ i) ^ (γ - 1)) :=
    hR.rpow_const fun θ ↦ Or.inl (modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
  exact (((continuous_const.mul hF).sub continuous_const).mul (hFg.add hRg)).smul
    (continuous_modelFailureGrad x hτ i)

/-- **Lagrange multiplier optimality condition**: if `θ̃ ∈ interior Θ`
minimizes `weightedDPDCore` (`γ > 0`) or `weightedKL` (`γ = 0`) on `restrictedParamSet Θ m`,
`m` is continuously differentiable near `θ̃` with transposed Jacobian `M`, and `M(θ̃)` has full
column rank, then there exists `λ : EuclideanSpace ℝ ρ` such that
`U_γ(θ̃) + M(θ̃) λ = 0`. -/
theorem exists_lagrangeMultiplier_of_isMinOn_restricted {I J : ℕ} {ρ : Type*}
    [Fintype ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K n : Fin I → ℕ) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K)
    {γ : ℝ} (hγ : 0 ≤ γ) {Θ : Set (ParamSpace J)}
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hm_deriv : ∀ θ ∈ interior Θ,
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
    {θ_tilde : ParamSpace J} (hθ_int : θ_tilde ∈ interior Θ) (hm0 : m θ_tilde = 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ_tilde) *ᵥ v = 0 → v = 0)
    (hopt : if γ = 0 then
      IsMinOn (weightedKL x τ K n) (restrictedParamSet Θ m) θ_tilde
    else
      IsMinOn (weightedDPDCore x τ K n γ) (restrictedParamSet Θ m) θ_tilde) :
    ∃ lam : EuclideanSpace ℝ ρ,
      logLogisticScoreVec x τ K n γ θ_tilde + toLp 2 ((M θ_tilde) *ᵥ lam.ofLp) = 0 := by
  let f : ρ → ParamSpace J → ℝ := fun j θ ↦ m θ j
  let f' : ρ → StrongDual ℝ (ParamSpace J) := fun j ↦
    innerSL ℝ (toLp 2 fun s ↦ M θ_tilde s j)
  have hf'_strict (j : ρ) : HasStrictFDerivAt (f j) (f' j) θ_tilde := by
    let g' : ParamSpace J → StrongDual ℝ (ParamSpace J) := fun θ ↦
      innerSL ℝ (toLp 2 fun s ↦ M θ s j)
    have hder : ∀ᶠ θ in 𝓝 θ_tilde, HasFDerivAt (f j) (g' θ) θ := by
      filter_upwards [isOpen_interior.mem_nhds hθ_int] with θ hθ
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ ρ ↦ y j)
          (PiLp.proj 2 (fun _ : ρ ↦ ℝ) j : EuclideanSpace ℝ ρ →L[ℝ] ℝ) (m θ) :=
        (PiLp.proj 2 (fun _ : ρ ↦ ℝ) j : EuclideanSpace ℝ ρ →L[ℝ] ℝ).hasFDerivAt
      refine (hproj.comp θ (hm_deriv θ hθ)).congr_fderiv ?_
      ext v
      simp [g', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
    have hcont : ContinuousAt g' θ_tilde := by
      have hM_at : ContinuousAt M θ_tilde :=
        ((hM_cont.mono interior_subset).continuousWithinAt hθ_int).continuousAt
          (isOpen_interior.mem_nhds hθ_int)
      have hvec : ContinuousAt (fun θ : ParamSpace J ↦ toLp 2 fun s ↦ M θ s j) θ_tilde :=
        (PiLp.continuous_toLp 2 _).continuousAt.comp
          (continuousAt_pi.mpr fun s ↦ (continuous_id.matrix_elem s j).continuousAt.comp hM_at)
      exact (innerSL ℝ).continuous.continuousAt.comp hvec
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder hcont
  let φ : ParamSpace J → ℝ :=
    if γ = 0 then weightedKL x τ K n else weightedDPDCore x τ K n γ
  let c₀ : ℝ := if γ = 0 then 1 / (totalDevices K : ℝ) else (γ + 1) / (totalDevices K : ℝ)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; split_ifs <;> positivity
  let φ' : StrongDual ℝ (ParamSpace J) := innerSL ℝ (c₀ • logLogisticScoreVec x τ K n γ θ_tilde)
  have hφ'_strict : HasStrictFDerivAt φ φ' θ_tilde := by
    let ψ' : ParamSpace J → StrongDual ℝ (ParamSpace J) := fun θ ↦
      innerSL ℝ (c₀ • logLogisticScoreVec x τ K n γ θ)
    have hder : ∀ᶠ θ in 𝓝 θ_tilde, HasFDerivAt φ (ψ' θ) θ := by
      refine Eventually.of_forall fun θ ↦ ?_
      dsimp only [φ, ψ', c₀]
      split_ifs with hγ0
      · subst hγ0
        exact hasFDerivAt_weightedKL x τ K n hτ hK hKtot θ
      · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        exact hasFDerivAt_weightedDPDCore x τ K n hγ_pos hτ hK hKtot θ
    have hcont : ContinuousAt ψ' θ_tilde :=
      ((innerSL ℝ).continuous.comp
        ((continuous_const_smul c₀).comp (continuous_logLogisticScoreVec x hτ K n γ))).continuousAt
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder hcont
  have hextr : IsLocalExtrOn φ {θ | ∀ j : ρ, f j θ = f j θ_tilde} θ_tilde := by
    refine Or.inl ?_
    simp only [IsMinFilter, eventually_nhdsWithin_iff, eventually_nhds_iff]
    refine ⟨interior Θ, fun θ hθ_in hθ_eq ↦ ?_, isOpen_interior, hθ_int⟩
    have hθ_mem : θ ∈ restrictedParamSet Θ m := by
      refine ⟨interior_subset hθ_in, ?_⟩
      ext j
      have hj := hθ_eq j
      dsimp only [f] at hj
      rw [hj, hm0, PiLp.zero_apply]
    dsimp only [φ]
    split_ifs with hγ0
    · simp only [hγ0, ↓reduceIte] at hopt
      exact hopt hθ_mem
    · simp only [hγ0, ↓reduceIte] at hopt
      exact hopt hθ_mem
  obtain ⟨Λ, Λ₀, hΛ_ne, hsum⟩ :=
    hextr.exists_multipliers_of_hasStrictFDerivAt hf'_strict hφ'_strict
  have hvec_zero : toLp 2 ((M θ_tilde) *ᵥ Λ) +
      (Λ₀ * c₀) • logLogisticScoreVec x τ K n γ θ_tilde = 0 := by
    have heval (v : ParamSpace J) :
        ⟪toLp 2 ((M θ_tilde) *ᵥ Λ) + (Λ₀ * c₀) • logLogisticScoreVec x τ K n γ θ_tilde, v⟫ =
          0 := by
      have h0 := congrArg (fun L : StrongDual ℝ (ParamSpace J) ↦ L v) hsum
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, f', φ',
        innerSL_apply_apply, zero_apply] at h0
      rw [inner_add_left, real_inner_smul_left, mul_assoc, ← real_inner_smul_left, ← h0]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    exact inner_self_eq_zero.mp (heval _)
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_smul, add_zero] at hvec_zero
    have hMv : (M θ_tilde) *ᵥ Λ = 0 := by
      ext s; exact congrArg (fun w : ParamSpace J ↦ w s) hvec_zero
    have hΛ0 : Λ = 0 := hM_inj Λ hMv
    exact hΛ_ne (Prod.ext hΛ0 h0)
  let lam : EuclideanSpace ℝ ρ := toLp 2 ((Λ₀ * c₀)⁻¹ • Λ)
  refine ⟨lam, ?_⟩
  have hscale := congrArg ((Λ₀ * c₀)⁻¹ • ·) hvec_zero
  rw [smul_add, smul_smul, inv_mul_cancel₀ (mul_ne_zero hΛ₀_ne hc₀_pos.ne'), one_smul,
    smul_zero] at hscale
  ext s
  have hs := congrArg (fun v : ParamSpace J ↦ v.ofLp s) hscale
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply, lam,
    Matrix.mulVec_smul] at hs ⊢
  rw [add_comm] at hs
  exact hs

end LagrangeMultipliers

end Papers.arxiv_2502_20467

end
