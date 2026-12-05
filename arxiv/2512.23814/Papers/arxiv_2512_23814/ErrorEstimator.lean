module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2512_23814.AffineDecomposition
public import Papers.arxiv_2512_23814.Dissipativity

/-!
# Residual-Based A Posteriori Error Estimator and Weak Greedy Quasi-Optimality

Residual-based error certification, offline–online parameter-affine residual norm evaluation,
uniform singular-value norm equivalence, and weak-greedy selection quasi-optimality for reduced
basis model order reduction of stationary parametric linear systems in Filip Bělík, Yanlai Chen,
and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain Model Reduction of
Parametric LTI Systems* (`arXiv:2512.23814v1`, Sections 3.1, 3.3, and 3.4).

## Main declarations

* **ROM state error, residual, and Petrov–Galerkin orthogonality**:
  `RBM.romError`, `RBM.romResidual`, `RBM.romResidual_eq_linearResidual`,
  `RBM.toEuclideanLin_romError_eq_romResidual`, `RBM.romError_eq_inv_toEuclideanLin_romResidual`,
  `RBM.romResidual_eq_zero_iff_romError_eq_zero`, `RBM.romError_eq_sub_of_toEuclideanLin_eq`,
  `RBM.conjTranspose_toEuclideanLin_romResidual_eq_zero`,
  `RBM.inner_toEuclideanLin_romResidual_eq_zero`.
* **Offline–online parameter-affine residual Gram expansion**:
  `RBM.offlineRhsGram`, `RBM.offlineCrossVec`, `RBM.offlineMatGram`, `RBM.onlineResidualNormSq`,
  `RBM.norm_romResidual_affine_sq_eq_onlineResidualNormSq`, `RBM.norm_romResidual_affine_sq_eq`,
  `RBM.norm_romResidual_affineFreqMatrix_sq_eq`.
* **Upper-bound error estimator and lower-bound stability surrogate**:
  `RBM.errorEstimator`, `RBM.errorEstimator_eq_opNorm_inv_mul`,
  `RBM.norm_romError_le_errorEstimator`, `RBM.errorEstimator_eq_zero_iff_romError_eq_zero`,
  `RBM.surrogateErrorEstimator`, `RBM.errorEstimator_le_surrogateErrorEstimator`,
  `RBM.norm_romError_le_surrogateErrorEstimator`,
  `RBM.norm_romError_smul_one_sub_le_surrogateErrorEstimator`.
* **Uniform regularity and norm-equivalence chain**:
  `RBM.sigmaInf`, `RBM.sigmaSup`, `RBM.sigmaInf_le_minSingularValue`,
  `RBM.maxSingularValue_le_sigmaSup`, `RBM.sigmaInf_le_sigmaSup`,
  `RBM.errorEstimator_norm_equivalence_chain`, `RBM.errorEstimator_le_div_mul_norm_romError`.
* **Weak-greedy maximization quasi-optimality and coupled `Fin 2` witness**:
  `RBM.weak_greedy_romError_bound_of_maximizer`,
  `RBM.weak_greedy_romError_bound_of_surrogate_maximizer`,
  `RBM.coupled_fin2_errorEstimator_witness`.

## Source correspondence

Corresponds to `contents.tex` (`arXiv:2512.23814v1`):
* Section 3.1:
  `RBM.romError`, `RBM.romError_eq_sub_of_toEuclideanLin_eq`,
  `RBM.conjTranspose_toEuclideanLin_romResidual_eq_zero`,
  `RBM.inner_toEuclideanLin_romResidual_eq_zero`.
* Section 3.3 & Section 3.4 (`contents.tex` lines 237–256, 268–271, 292):
  `RBM.offlineRhsGram`, `RBM.offlineCrossVec`, `RBM.offlineMatGram`, `RBM.onlineResidualNormSq`,
  `RBM.norm_romResidual_affine_sq_eq_onlineResidualNormSq`, `RBM.norm_romResidual_affine_sq_eq`,
  `RBM.norm_romResidual_affineFreqMatrix_sq_eq`.
* Section 3.4 (`\label{errorr}`, lines 259–297):
  `RBM.romResidual`, `RBM.toEuclideanLin_romError_eq_romResidual`,
  `RBM.romError_eq_inv_toEuclideanLin_romResidual`, `RBM.errorEstimator`,
  `RBM.errorEstimator_eq_opNorm_inv_mul`, `RBM.norm_romError_le_errorEstimator`,
  `RBM.surrogateErrorEstimator`, `RBM.norm_romError_le_surrogateErrorEstimator`,
  `RBM.sigmaInf`, `RBM.sigmaSup`, `RBM.errorEstimator_norm_equivalence_chain`,
  `RBM.weak_greedy_romError_bound_of_maximizer`,
  `RBM.weak_greedy_romError_bound_of_surrogate_maximizer`,
  `RBM.coupled_fin2_errorEstimator_witness`.

## Formalization Notes

* In `\eqref{errore}` (`contents.tex` line 195), the inline expression
  `\bs{\Phi}_k (\bs{\Phi}_k^* \bs{M}(\bs{P}) \bs{\Phi}_k)^{-1} \bs{b}(\bs{P})` omits the test-basis
  factor `\bs{\Phi}_k^*` before `\bs{b}(\bs{P})` (compare `\widetilde{\bs{b}}(\bs{P}) =
  \bs{\Phi}^* \bs{b}(\bs{P})` in `\eqref{eq:transfer_function_stationary_reduced}` and line 252).
* On `contents.tex` line 279, the prose writes `0 < \sigma_{\text{min}}` and
  `\sigma_{\text{max}} < \infty` for the parameter-independent uniform regularity bounds defined two
  lines above as `\sigma_{\text{inf}}` and `\sigma_{\text{sup}}` and used in
  `\eqref{lowerbound-estimator}`; `RBM.errorEstimator_norm_equivalence_chain` states the hypotheses
  in terms of `0 < RBM.sigmaInf M S` and `BddAbove` of `(maxSingularValue (M ·))` on `S`.
-/

public section
noncomputable section
open Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2512_23814

namespace RBM

/-! ### 1. ROM State Error, Residual Vector, and Petrov–Galerkin Orthogonality -/

section ErrorAndResidual
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- State-space error vector $e_\Phi = M^{-1} b - \Phi \widetilde{w}$ in `EuclideanSpace ℂ ι`
between the exact inverse solution $M^{-1} b$ and the reduced-basis approximation
$\Phi \widetilde{w}$. -/
def romError (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) : EuclideanSpace ℂ ι :=
  M⁻¹.toEuclideanLin b - Φ.toEuclideanLin wTilde
theorem romError_def (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) :
    romError M b Φ wTilde = M⁻¹.toEuclideanLin b - Φ.toEuclideanLin wTilde := by rfl
@[simp, grind =] theorem ofLp_romError (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    (romError M b Φ wTilde).ofLp = M⁻¹ *ᵥ b.ofLp - Φ *ᵥ wTilde.ofLp := by rfl
@[simp, grind =] theorem romError_apply (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) (i : ι) :
    (romError M b Φ wTilde).ofLp i = (M⁻¹ *ᵥ b.ofLp) i - (Φ *ᵥ wTilde.ofLp) i := by rfl

/-- Full-order residual vector $r_\Phi = b - M \Phi \widetilde{w}$ in `EuclideanSpace ℂ ι`
associated with the trial-space approximation $\Phi \widetilde{w}$. -/
def romResidual (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) : EuclideanSpace ℂ ι :=
  b - M.toEuclideanLin (Φ.toEuclideanLin wTilde)
theorem romResidual_def (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) :
    romResidual M b Φ wTilde = b - M.toEuclideanLin (Φ.toEuclideanLin wTilde) := by rfl
@[simp, grind =] theorem ofLp_romResidual (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    (romResidual M b Φ wTilde).ofLp = b.ofLp - M *ᵥ (Φ *ᵥ wTilde.ofLp) := by rfl
@[simp, grind =] theorem romResidual_apply (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) (i : ι) :
    (romResidual M b Φ wTilde).ofLp i = b.ofLp i - (M *ᵥ (Φ *ᵥ wTilde.ofLp)) i := by rfl
@[simp, grind =] theorem romResidual_zero_wTilde (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) : romResidual M b Φ 0 = b := by simp [romResidual_def]

/-- `RBM.romResidual` coincides with `Matrix.linearResidual` evaluated at the lifted reduced state
`Φ.toEuclideanLin wTilde`. -/
theorem romResidual_eq_linearResidual (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    romResidual M b Φ wTilde = M.linearResidual b (Φ.toEuclideanLin wTilde) := by
  rw [romResidual_def, Matrix.linearResidual_def]

private lemma toEuclideanLin_inv_cancel {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (v : EuclideanSpace ℂ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v ∧
      M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨WithLp.ofLp_injective 2 ?_, WithLp.ofLp_injective 2 ?_⟩
  · change M *ᵥ (M⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · change M⁻¹ *ᵥ (M *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- For nonsingular `M`, applying `M.toEuclideanLin` to `romError` recovers `romResidual`
($M e_\Phi = r_\Phi$). -/
theorem toEuclideanLin_romError_eq_romResidual {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    M.toEuclideanLin (romError M b Φ wTilde) = romResidual M b Φ wTilde := by
  rw [romError_def, map_sub, (toEuclideanLin_inv_cancel hM b).1, ← romResidual_def]

/-- For nonsingular `M`, `romError` equals `M⁻¹.toEuclideanLin` applied to `romResidual`
($e_\Phi = M^{-1} r_\Phi$). -/
theorem romError_eq_inv_toEuclideanLin_romResidual {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    romError M b Φ wTilde = M⁻¹.toEuclideanLin (romResidual M b Φ wTilde) := by
  rw [romResidual_def, map_sub, (toEuclideanLin_inv_cancel hM (Φ.toEuclideanLin wTilde)).2,
    ← romError_def]

/-- For nonsingular `M`, the residual `romResidual` vanishes if and only if the state error
`romError` vanishes. -/
theorem romResidual_eq_zero_iff_romError_eq_zero {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    romResidual M b Φ wTilde = 0 ↔ romError M b Φ wTilde = 0 := by
  refine ⟨fun hr ↦ ?_, fun he ↦ ?_⟩
  · rw [romError_eq_inv_toEuclideanLin_romResidual hM, hr, map_zero]
  · rw [← toEuclideanLin_romError_eq_romResidual hM, he, map_zero]

/-- When `M` is nonsingular and `w` solves the full-order equation `M.toEuclideanLin w = b`,
`romError M b Φ wTilde` equals `w - Φ.toEuclideanLin wTilde`. -/
theorem romError_eq_sub_of_toEuclideanLin_eq {M : Matrix ι ι ℂ} (hM : IsUnit M)
    {w b : EuclideanSpace ℂ ι} (hw : M.toEuclideanLin w = b) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) :
    romError M b Φ wTilde = w - Φ.toEuclideanLin wTilde := by
  rw [romError_def, ← hw, (toEuclideanLin_inv_cancel hM w).2]

/-- **Petrov–Galerkin residual test-projection vanishing**: if `wTilde` satisfies the projected
reduced system `(Ψᴴ * M * Φ) *ᵥ wTilde.ofLp = Ψᴴ *ᵥ b.ofLp`, then
`Ψᴴ.toEuclideanLin (romResidual M b Φ wTilde) = 0`. -/
theorem conjTranspose_toEuclideanLin_romResidual_eq_zero {M : Matrix ι ι ℂ}
    {b : EuclideanSpace ℂ ι} {Φ Ψ : Matrix ι ρ ℂ} {wTilde : EuclideanSpace ℂ ρ}
    (hPG : (Ψᴴ * M * Φ) *ᵥ wTilde.ofLp = Ψᴴ *ᵥ b.ofLp) :
    Ψᴴ.toEuclideanLin (romResidual M b Φ wTilde) = 0 := by
  apply WithLp.ofLp_injective 2
  change Ψᴴ *ᵥ (romResidual M b Φ wTilde).ofLp = 0
  rw [ofLp_romResidual, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPG,
    sub_self]

/-- **Petrov–Galerkin and Galerkin Euclidean orthogonality**: if `wTilde` satisfies
`(Ψᴴ * M * Φ) *ᵥ wTilde.ofLp = Ψᴴ *ᵥ b.ofLp`, then `romResidual M b Φ wTilde` is orthogonal in
`EuclideanSpace ℂ ι` to the entire test subspace `range Ψ.toEuclideanLin`. -/
theorem inner_toEuclideanLin_romResidual_eq_zero {M : Matrix ι ι ℂ} {b : EuclideanSpace ℂ ι}
    {Φ Ψ : Matrix ι ρ ℂ} {wTilde : EuclideanSpace ℂ ρ}
    (hPG : (Ψᴴ * M * Φ) *ᵥ wTilde.ofLp = Ψᴴ *ᵥ b.ofLp) (z : EuclideanSpace ℂ ρ) :
    ⟪Ψ.toEuclideanLin z, romResidual M b Φ wTilde⟫_ℂ = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_toEuclideanLin_romResidual_eq_zero hPG, inner_zero_right]

end ErrorAndResidual

/-! ### 2. Offline–Online Parameter-Affine Gram Expansion of `‖romResidual‖ ^ 2` -/

section OfflineOnlineResidual
section OnlineEvaluator
variable {param σb σM ρ : Type*} [Fintype σb] [Fintype σM] [Fintype ρ]

/-- Online evaluator for $\|r_\Phi(p)\|_2^2$ summing exclusively over the affine index types
`σb`, `σM` and the reduced basis index type `ρ`, with zero dependence on the full-order state
dimension. -/
def onlineResidualNormSq (rhsGram : σb → σb → ℂ) (crossVec : σM → σb → (ρ → ℂ))
    (matGram : σM → σM → Matrix ρ ρ ℂ) (θb : σb → param → ℝ) (θM : σM → param → ℝ) (p : param)
    (wTilde : EuclideanSpace ℂ ρ) : ℝ :=
  (∑ i : σb, ∑ j : σb, θb i p * θb j p * (rhsGram i j).re) -
    2 * (∑ m : σM, ∑ i : σb, θM m p * θb i p * (star wTilde.ofLp ⬝ᵥ crossVec m i).re) +
    (∑ l : σM, ∑ m : σM, θM l p * θM m p *
      (star wTilde.ofLp ⬝ᵥ (matGram l m *ᵥ wTilde.ofLp)).re)
theorem onlineResidualNormSq_def (rhsGram : σb → σb → ℂ) (crossVec : σM → σb → (ρ → ℂ))
    (matGram : σM → σM → Matrix ρ ρ ℂ) (θb : σb → param → ℝ) (θM : σM → param → ℝ) (p : param)
    (wTilde : EuclideanSpace ℂ ρ) :
    onlineResidualNormSq rhsGram crossVec matGram θb θM p wTilde =
      (∑ i : σb, ∑ j : σb, θb i p * θb j p * (rhsGram i j).re) -
        2 * (∑ m : σM, ∑ i : σb, θM m p * θb i p * (star wTilde.ofLp ⬝ᵥ crossVec m i).re) +
        (∑ l : σM, ∑ m : σM, θM l p * θM m p *
          (star wTilde.ofLp ⬝ᵥ (matGram l m *ᵥ wTilde.ofLp)).re) := by rfl

end OnlineEvaluator

section OfflineQuantitiesAndExpansion
variable {param σb σM ι ρ : Type*} [Fintype ι]

/-- Offline parameter-independent right-hand-side Gram scalars
$\langle b_i, b_j \rangle_{\mathbb{C}}$ in `EuclideanSpace ℂ ι`. -/
def offlineRhsGram (b_aff : σb → (ι → ℂ)) (i j : σb) : ℂ :=
  ⟪(WithLp.toLp 2 (b_aff i) : EuclideanSpace ℂ ι), WithLp.toLp 2 (b_aff j)⟫_ℂ
theorem offlineRhsGram_def (b_aff : σb → (ι → ℂ)) (i j : σb) :
    offlineRhsGram b_aff i j =
      ⟪(WithLp.toLp 2 (b_aff i) : EuclideanSpace ℂ ι), WithLp.toLp 2 (b_aff j)⟫_ℂ := by rfl
@[simp, grind =] theorem offlineRhsGram_apply (b_aff : σb → (ι → ℂ)) (i j : σb) :
    offlineRhsGram b_aff i j =
      ⟪(WithLp.toLp 2 (b_aff i) : EuclideanSpace ℂ ι), WithLp.toLp 2 (b_aff j)⟫_ℂ := by rfl

/-- Offline parameter-independent reduced cross-vectors
$(\Phi^{\mathrm{H}} M_m^{\mathrm{H}}) b_i \in \mathbb{C}^\rho$. -/
def offlineCrossVec (M_aff : σM → Matrix ι ι ℂ) (b_aff : σb → (ι → ℂ)) (Φ : Matrix ι ρ ℂ)
    (m : σM) (i : σb) : ρ → ℂ :=
  (Φᴴ * (M_aff m)ᴴ) *ᵥ b_aff i
theorem offlineCrossVec_def (M_aff : σM → Matrix ι ι ℂ) (b_aff : σb → (ι → ℂ))
    (Φ : Matrix ι ρ ℂ) (m : σM) (i : σb) :
    offlineCrossVec M_aff b_aff Φ m i = (Φᴴ * (M_aff m)ᴴ) *ᵥ b_aff i := by rfl
@[simp, grind =] theorem offlineCrossVec_apply (M_aff : σM → Matrix ι ι ℂ) (b_aff : σb → (ι → ℂ))
    (Φ : Matrix ι ρ ℂ) (m : σM) (i : σb) (r : ρ) :
    offlineCrossVec M_aff b_aff Φ m i r = ((Φᴴ * (M_aff m)ᴴ) *ᵥ b_aff i) r := by rfl

/-- Offline parameter-independent reduced $\rho \times \rho$ Gram matrices
$\Phi^{\mathrm{H}} M_l^{\mathrm{H}} M_m \Phi$. -/
def offlineMatGram (M_aff : σM → Matrix ι ι ℂ) (Φ : Matrix ι ρ ℂ) (l m : σM) : Matrix ρ ρ ℂ :=
  Φᴴ * (M_aff l)ᴴ * M_aff m * Φ
theorem offlineMatGram_def (M_aff : σM → Matrix ι ι ℂ) (Φ : Matrix ι ρ ℂ) (l m : σM) :
    offlineMatGram M_aff Φ l m = Φᴴ * (M_aff l)ᴴ * M_aff m * Φ := by rfl
@[simp, grind =] theorem offlineMatGram_apply (M_aff : σM → Matrix ι ι ℂ) (Φ : Matrix ι ρ ℂ)
    (l m : σM) (r s : ρ) :
    offlineMatGram M_aff Φ l m r s = (Φᴴ * (M_aff l)ᴴ * M_aff m * Φ) r s := by rfl

private lemma inner_toLp_eq_star_dotProduct (x y : ι → ℂ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℂ ι), WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_sq_eq_re_inner_self (x : EuclideanSpace ℂ ι) : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
  have h : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  exact (congrArg Complex.re h).symm.trans (Complex.ofReal_re _)

private lemma re_inner_bilinear_sum {α β : Type*} [Fintype α] [Fintype β] (c : α → ℝ) (d : β → ℝ)
    (u : α → EuclideanSpace ℂ ι) (v : β → EuclideanSpace ℂ ι) :
    (⟪∑ a : α, (c a : ℂ) • u a, ∑ b : β, (d b : ℂ) • v b⟫_ℂ).re =
      ∑ a : α, ∑ b : β, c a * d b * (⟪u a, v b⟫_ℂ).re := by
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Offline–online parameter-affine Gram decomposition of `‖romResidual‖ ^ 2`** (in terms of
`RBM.onlineResidualNormSq`): for `M p = LTI.affineParametricMatrix θM M_aff p` and
`b p = WithLp.toLp 2 (LTI.affineParametricVec θb b_aff p)`, the squared Euclidean residual norm
equals `onlineResidualNormSq` evaluated on the precomputed `offlineRhsGram`, `offlineCrossVec`,
and `offlineMatGram` arrays. -/
theorem norm_romResidual_affine_sq_eq_onlineResidualNormSq [DecidableEq ι] [Fintype ρ]
    [DecidableEq ρ] [Fintype σb] [Fintype σM] (θM : σM → param → ℝ) (M_aff : σM → Matrix ι ι ℂ)
    (θb : σb → param → ℝ) (b_aff : σb → (ι → ℂ)) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) (p : param) :
    ‖romResidual (LTI.affineParametricMatrix θM M_aff p)
        (WithLp.toLp 2 (LTI.affineParametricVec θb b_aff p)) Φ wTilde‖ ^ 2 =
      onlineResidualNormSq (offlineRhsGram b_aff) (offlineCrossVec M_aff b_aff Φ)
        (offlineMatGram M_aff Φ) θb θM p wTilde := by
  let e := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let bp : EuclideanSpace ℂ ι := WithLp.toLp 2 (LTI.affineParametricVec θb b_aff p)
  let up : EuclideanSpace ℂ ι :=
    (LTI.affineParametricMatrix θM M_aff p).toEuclideanLin (Φ.toEuclideanLin wTilde)
  have hbp_sum : bp = ∑ i : σb, (θb i p : ℂ) • WithLp.toLp 2 (b_aff i) := by
    change e (LTI.affineParametricVec θb b_aff p) = _
    rw [LTI.affineParametricVec_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul e (θb i p : ℂ) (b_aff i)
  have hup_sum : up =
      ∑ m : σM, (θM m p : ℂ) • WithLp.toLp 2 (M_aff m *ᵥ (Φ *ᵥ wTilde.ofLp)) := by
    change e (LTI.affineParametricMatrix θM M_aff p *ᵥ (Φ *ᵥ wTilde.ofLp)) = _
    rw [LTI.affineParametricMatrix_mulVec, LTI.affineParametricVec_def, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ map_smul e (θM m p : ℂ) (M_aff m *ᵥ (Φ *ᵥ wTilde.ofLp))
  have hsub_sq : ‖bp - up‖ ^ 2 = ‖bp‖ ^ 2 - 2 * (⟪up, bp⟫_ℂ).re + ‖up‖ ^ 2 := by
    rw [norm_sq_eq_re_inner_self (bp - up), inner_sub_left, inner_sub_right, inner_sub_right,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, ← norm_sq_eq_re_inner_self bp,
      ← norm_sq_eq_re_inner_self up]
    have hsymm : (⟪bp, up⟫_ℂ).re = (⟪up, bp⟫_ℂ).re := by
      rw [← inner_conj_symm up bp]; exact Complex.conj_re _
    linarith
  have hbp_sq : ‖bp‖ ^ 2 =
      ∑ i : σb, ∑ j : σb, θb i p * θb j p * (offlineRhsGram b_aff i j).re := by
    rw [norm_sq_eq_re_inner_self bp, hbp_sum, re_inner_bilinear_sum]; rfl
  have hcross_term (m : σM) (i : σb) :
      ⟪(WithLp.toLp 2 (M_aff m *ᵥ (Φ *ᵥ wTilde.ofLp)) : EuclideanSpace ℂ ι),
          WithLp.toLp 2 (b_aff i)⟫_ℂ =
        star wTilde.ofLp ⬝ᵥ offlineCrossVec M_aff b_aff Φ m i := by
    rw [inner_toLp_eq_star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, offlineCrossVec_def]
  have hmat_term (l m : σM) :
      ⟪(WithLp.toLp 2 (M_aff l *ᵥ (Φ *ᵥ wTilde.ofLp)) : EuclideanSpace ℂ ι),
          WithLp.toLp 2 (M_aff m *ᵥ (Φ *ᵥ wTilde.ofLp))⟫_ℂ =
        star wTilde.ofLp ⬝ᵥ (offlineMatGram M_aff Φ l m *ᵥ wTilde.ofLp) := by
    rw [inner_toLp_eq_star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, offlineMatGram_def]
  have hcross : (⟪up, bp⟫_ℂ).re =
      ∑ m : σM, ∑ i : σb, θM m p * θb i p *
        (star wTilde.ofLp ⬝ᵥ offlineCrossVec M_aff b_aff Φ m i).re := by
    rw [hup_sum, hbp_sum, re_inner_bilinear_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hcross_term]
  have hup_sq : ‖up‖ ^ 2 =
      ∑ l : σM, ∑ m : σM, θM l p * θM m p *
        (star wTilde.ofLp ⬝ᵥ (offlineMatGram M_aff Φ l m *ᵥ wTilde.ofLp)).re := by
    rw [norm_sq_eq_re_inner_self up, hup_sum, re_inner_bilinear_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hmat_term]
  rw [romResidual_def]
  change ‖bp - up‖ ^ 2 = _
  rw [hsub_sq, hbp_sq, hcross, hup_sq, onlineResidualNormSq_def]

/-- **Explicit parameter-affine Gram formula for `‖romResidual‖ ^ 2`**: expands the squared
residual norm directly in terms of the offline inner products
`⟪WithLp.toLp 2 (b_aff i), WithLp.toLp 2 (b_aff j)⟫_ℂ`, the reduced cross-vectors
`(Φᴴ * (M_aff m)ᴴ) *ᵥ b_aff i`, and the reduced `ρ × ρ` Gram matrices
`Φᴴ * (M_aff l)ᴴ * M_aff m * Φ`. -/
theorem norm_romResidual_affine_sq_eq [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype σb]
    [Fintype σM] (θM : σM → param → ℝ) (M_aff : σM → Matrix ι ι ℂ) (θb : σb → param → ℝ)
    (b_aff : σb → (ι → ℂ)) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) (p : param) :
    ‖romResidual (LTI.affineParametricMatrix θM M_aff p)
        (WithLp.toLp 2 (LTI.affineParametricVec θb b_aff p)) Φ wTilde‖ ^ 2 =
      (∑ i : σb, ∑ j : σb, θb i p * θb j p *
          (⟪(WithLp.toLp 2 (b_aff i) : EuclideanSpace ℂ ι), WithLp.toLp 2 (b_aff j)⟫_ℂ).re) -
        2 * (∑ m : σM, ∑ i : σb, θM m p * θb i p *
          (star wTilde.ofLp ⬝ᵥ ((Φᴴ * (M_aff m)ᴴ) *ᵥ b_aff i)).re) +
        (∑ l : σM, ∑ m : σM, θM l p * θM m p *
          (star wTilde.ofLp ⬝ᵥ ((Φᴴ * (M_aff l)ᴴ * M_aff m * Φ) *ᵥ wTilde.ofLp)).re) := by
  rw [norm_romResidual_affine_sq_eq_onlineResidualNormSq, onlineResidualNormSq_def]
  simp only [offlineRhsGram_apply, offlineCrossVec_def, offlineMatGram_def]

/-- Frequency-domain specialization of the offline–online residual squared-norm decomposition to
`LTI.affineFreqMatrix θA A ω p` and `LTI.concatRhsVec θB B (ω, p, k)` via `Option σM` and `σb`. -/
theorem norm_romResidual_affineFreqMatrix_sq_eq {ιIn : Type*} [DecidableEq ι] [Fintype ρ]
    [DecidableEq ρ] [Fintype σb] [Fintype σM] (θA : σM → param → ℝ) (A : σM → Matrix ι ι ℂ)
    (θB : σb → param → ℝ) (B : σb → Matrix ι ιIn ℂ) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) (ω : ℝ) (p : param) (k : ιIn) :
    ‖romResidual (LTI.affineFreqMatrix θA A ω p)
        (WithLp.toLp 2 (LTI.concatRhsVec θB B (ω, p, k))) Φ wTilde‖ ^ 2 =
      onlineResidualNormSq (offlineRhsGram fun j ↦ (B j).col k)
        (offlineCrossVec (LTI.freqMats A) (fun j ↦ (B j).col k) Φ)
        (offlineMatGram (LTI.freqMats A) Φ) (fun j q ↦ θB j q.2) (LTI.freqTheta θA)
        (ω, p) wTilde := by
  rw [LTI.affineFreqMatrix_eq_affineParametricMatrix, LTI.concatRhsVec_eq_affineParametricVec_col]
  have hb_eq : LTI.affineParametricVec θB (fun j ↦ (B j).col k) p =
      LTI.affineParametricVec (fun j (q : ℝ × param) ↦ θB j q.2)
        (fun j ↦ (B j).col k) (ω, p) := rfl
  rw [hb_eq, norm_romResidual_affine_sq_eq_onlineResidualNormSq]

end OfflineQuantitiesAndExpansion

end OfflineOnlineResidual

/-! ### 3. Upper-Bound Error Estimator `Δ_Φ(P)` and Stability-Factor Surrogate -/

section UpperBoundEstimator

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- Residual-based a posteriori error estimator $\Delta_\Phi = \|r_\Phi\|_2 / \sigma_{\min}(M)$. -/
def errorEstimator (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) : ℝ :=
  ‖romResidual M b Φ wTilde‖ / (minSingularValue M)
theorem errorEstimator_def (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) :
    errorEstimator M b Φ wTilde = ‖romResidual M b Φ wTilde‖ / (minSingularValue M) := by rfl

/-- `RBM.errorEstimator` is unconditionally nonnegative. -/
theorem errorEstimator_nonneg (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ)
    (wTilde : EuclideanSpace ℂ ρ) : 0 ≤ errorEstimator M b Φ wTilde := by
  rw [errorEstimator_def]; exact div_nonneg (norm_nonneg _) (minSingularValue_nonneg M)

/-- On `[Nonempty ι]` for nonsingular `M`, `errorEstimator M b Φ wTilde` equals
`‖M⁻¹‖ * ‖romResidual M b Φ wTilde‖`. -/
theorem errorEstimator_eq_opNorm_inv_mul [Nonempty ι] {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    errorEstimator M b Φ wTilde = ‖M⁻¹‖ * ‖romResidual M b Φ wTilde‖ := by
  rw [errorEstimator_def, l2_opNorm_inv_eq_inv_minSingularValue hM, div_eq_inv_mul]

/-- **A posteriori state-error upper bound**: on `[Nonempty ι]` for nonsingular `M`,
`‖romError M b Φ wTilde‖ ≤ errorEstimator M b Φ wTilde`. -/
theorem norm_romError_le_errorEstimator [Nonempty ι] {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    ‖romError M b Φ wTilde‖ ≤ errorEstimator M b Φ wTilde := by
  rw [errorEstimator_eq_opNorm_inv_mul hM, romError_eq_inv_toEuclideanLin_romResidual hM,
    ← maxSingularValue_def]
  exact norm_toEuclideanLin_le_maxSingularValue M⁻¹ _

/-- On `[Nonempty ι]` for nonsingular `M`, `errorEstimator` vanishes if and only if `romError`
vanishes. -/
theorem errorEstimator_eq_zero_iff_romError_eq_zero [Nonempty ι] {M : Matrix ι ι ℂ} (hM : IsUnit M)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    errorEstimator M b Φ wTilde = 0 ↔ romError M b Φ wTilde = 0 := by
  have hσ : 0 < (minSingularValue M) := minSingularValue_pos_iff_isUnit.mpr hM
  rw [errorEstimator_def, div_eq_zero_iff, norm_eq_zero,
    romResidual_eq_zero_iff_romError_eq_zero hM]
  exact ⟨fun h ↦ h.resolve_right hσ.ne', Or.inl⟩

/-- Surrogate upper-bound error estimator $\|r_\Phi\|_2 / \sigma_{\mathrm{LB}}$ formed from a
computable lower-bound stability estimate $\sigma_{\mathrm{LB}}$ of $\sigma_{\min}(M)$. -/
def surrogateErrorEstimator (σLB : ℝ) (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) : ℝ :=
  ‖romResidual M b Φ wTilde‖ / σLB
theorem surrogateErrorEstimator_def (σLB : ℝ) (M : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    surrogateErrorEstimator σLB M b Φ wTilde = ‖romResidual M b Φ wTilde‖ / σLB := by rfl

/-- When `0 ≤ σLB`, `surrogateErrorEstimator σLB M b Φ wTilde` is nonnegative. -/
theorem surrogateErrorEstimator_nonneg_of_nonneg {σLB : ℝ} (hσLB : 0 ≤ σLB) (M : Matrix ι ι ℂ)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    0 ≤ surrogateErrorEstimator σLB M b Φ wTilde := by
  rw [surrogateErrorEstimator_def]; exact div_nonneg (norm_nonneg _) hσLB

/-- Whenever `0 < σLB` and `σLB ≤ (minSingularValue M)`, `errorEstimator` is bounded above by
`surrogateErrorEstimator σLB`. -/
theorem errorEstimator_le_surrogateErrorEstimator {σLB : ℝ} (hσ_pos : 0 < σLB)
    {M : Matrix ι ι ℂ} (hσ_le : σLB ≤ (minSingularValue M)) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    errorEstimator M b Φ wTilde ≤ surrogateErrorEstimator σLB M b Φ wTilde := by
  rw [errorEstimator_def, surrogateErrorEstimator_def]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hσ_pos hσ_le

/-- **Certified upper bound via a positive stability lower bound**: on `[Nonempty ι]`, whenever
`0 < σLB` and `σLB ≤ (minSingularValue M)`, `M` is automatically nonsingular and
`‖romError M b Φ wTilde‖ ≤ errorEstimator M b Φ wTilde` and
`errorEstimator M b Φ wTilde ≤ surrogateErrorEstimator σLB M b Φ wTilde`. -/
theorem norm_romError_le_surrogateErrorEstimator [Nonempty ι] {σLB : ℝ} (hσ_pos : 0 < σLB)
    {M : Matrix ι ι ℂ} (hσ_le : σLB ≤ (minSingularValue M)) (b : EuclideanSpace ℂ ι)
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    IsUnit M ∧
      ‖romError M b Φ wTilde‖ ≤ errorEstimator M b Φ wTilde ∧
      errorEstimator M b Φ wTilde ≤ surrogateErrorEstimator σLB M b Φ wTilde := by
  have hM : IsUnit M := minSingularValue_pos_iff_isUnit.mp (hσ_pos.trans_le hσ_le)
  exact ⟨hM, norm_romError_le_errorEstimator hM b Φ wTilde,
    errorEstimator_le_surrogateErrorEstimator hσ_pos hσ_le b Φ wTilde⟩

/-- Strict-dissipativity specialization: on `[Nonempty ι]`, if `∀ z ∈ A.numericalRange, z.re ≤ -α`
with `0 < α` and `0 ≤ s.re`, then `s • 1 - A` is nonsingular and `surrogateErrorEstimator α`
certifies `‖romError (s • 1 - A) b Φ wTilde‖`. -/
theorem norm_romError_smul_one_sub_le_surrogateErrorEstimator [Nonempty ι] {A : Matrix ι ι ℂ}
    {α : ℝ} (hα_pos : 0 < α) (hα : ∀ z ∈ A.numericalRange, z.re ≤ -α) {s : ℂ} (hs : 0 ≤ s.re)
    (b : EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    IsUnit (s • (1 : Matrix ι ι ℂ) - A) ∧
      ‖romError (s • (1 : Matrix ι ι ℂ) - A) b Φ wTilde‖ ≤
        errorEstimator (s • (1 : Matrix ι ι ℂ) - A) b Φ wTilde ∧
      errorEstimator (s • (1 : Matrix ι ι ℂ) - A) b Φ wTilde ≤
        surrogateErrorEstimator α (s • (1 : Matrix ι ι ℂ) - A) b Φ wTilde :=
  norm_romError_le_surrogateErrorEstimator hα_pos
    (le_minSingularValue_smul_one_sub_of_re_le hα hs) b Φ wTilde

end UpperBoundEstimator

/-! ### 4. Uniform Regularity and Norm-Equivalence Lower Bound -/

section UniformRegularity
section ExtremalConstants
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parameter-uniform infimum stability constant
$\sigma_{\inf} = \inf_{p \in S} \sigma_{\min}(M(p))$ over `S : Set param`. -/
def sigmaInf {param : Type*} (M : param → Matrix ι ι ℂ) (S : Set param) : ℝ :=
  sInf ((fun p ↦ (minSingularValue (M p))) '' S)
theorem sigmaInf_def {param : Type*} (M : param → Matrix ι ι ℂ) (S : Set param) :
    sigmaInf M S = sInf ((fun p ↦ (minSingularValue (M p))) '' S) := by rfl

/-- Parameter-uniform supremum continuity constant
$\sigma_{\sup} = \sup_{p \in S} \sigma_{\max}(M(p))$ over `S : Set param`. -/
def sigmaSup {param : Type*} (M : param → Matrix ι ι ℂ) (S : Set param) : ℝ :=
  sSup ((fun p ↦ (maxSingularValue (M p))) '' S)
theorem sigmaSup_def {param : Type*} (M : param → Matrix ι ι ℂ) (S : Set param) :
    sigmaSup M S = sSup ((fun p ↦ (maxSingularValue (M p))) '' S) := by rfl

/-- The image of `(minSingularValue (M ·))` on any set `S` is bounded below by `0`. -/
theorem bddBelow_image_minSingularValue {param : Type*} (M : param → Matrix ι ι ℂ)
    (S : Set param) : BddBelow ((fun p ↦ (minSingularValue (M p))) '' S) := by
  refine ⟨0, ?_⟩; rintro _ ⟨p, -, rfl⟩; exact (minSingularValue_nonneg (M p))

/-- `RBM.sigmaInf M S` is unconditionally nonnegative. -/
theorem sigmaInf_nonneg {param : Type*} (M : param → Matrix ι ι ℂ) (S : Set param) :
    0 ≤ sigmaInf M S := by
  rw [sigmaInf_def]; apply Real.sInf_nonneg; rintro _ ⟨p, -, rfl⟩
  exact (minSingularValue_nonneg (M p))

/-- For every `p ∈ S`, `sigmaInf M S ≤ (minSingularValue (M p))`. -/
theorem sigmaInf_le_minSingularValue {param : Type*} (M : param → Matrix ι ι ℂ)
    {S : Set param} {p : param} (hp : p ∈ S) : sigmaInf M S ≤ (minSingularValue (M p)) := by
  rw [sigmaInf_def]; exact csInf_le (bddBelow_image_minSingularValue M S) (mem_image_of_mem _ hp)

/-- Under `BddAbove`, `(maxSingularValue (M p)) ≤ sigmaSup M S` for every `p ∈ S`. -/
theorem maxSingularValue_le_sigmaSup {param : Type*} (M : param → Matrix ι ι ℂ)
    {S : Set param} (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S)) {p : param}
    (hp : p ∈ S) : (maxSingularValue (M p)) ≤ sigmaSup M S := by
  rw [sigmaSup_def]; exact le_csSup h_bdd (mem_image_of_mem _ hp)

/-- Over a nonempty set `S` with bounded maximum singular values, `sigmaInf M S ≤ sigmaSup M S`. -/
theorem sigmaInf_le_sigmaSup {param : Type*} (M : param → Matrix ι ι ℂ)
    {S : Set param} (hS : S.Nonempty) (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S)) :
    sigmaInf M S ≤ sigmaSup M S := by
  obtain ⟨p, hp⟩ := hS
  exact (sigmaInf_le_minSingularValue M hp).trans
    (((minSingularValue_le_maxSingularValue (M p))).trans (maxSingularValue_le_sigmaSup M h_bdd hp))

end ExtremalConstants

section NormEquivalenceChain
variable {param ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- **Two-sided parameter-uniform norm-equivalence chain**: on `[Nonempty ι]`, if `p ∈ S`,
`0 < sigmaInf M S`, and `(maxSingularValue (M ·))` is bounded above on `S`, then `M p` is
nonsingular with positive maximum singular value and positive `sigmaSup M S`, and
$$
\frac{\sigma_{\inf}}{\sigma_{\sup}} \Delta_\Phi(p)
  \le \frac{\|r_\Phi(p)\|_2}{\sigma_{\max}(M(p))}
  = \frac{\|r_\Phi(p)\|_2}{\|M(p)\|_2}
  \le \|e_\Phi(p)\|_2
  \le \Delta_\Phi(p).
$$ -/
theorem errorEstimator_norm_equivalence_chain [Nonempty ι] {M : param → Matrix ι ι ℂ}
    {b : param → EuclideanSpace ℂ ι} {S : Set param} {p : param} (hp : p ∈ S)
    (h_inf : 0 < sigmaInf M S) (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S))
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    (IsUnit (M p) ∧ 0 < (maxSingularValue (M p)) ∧ 0 < sigmaSup M S) ∧
      (sigmaInf M S / sigmaSup M S) * errorEstimator (M p) (b p) Φ wTilde ≤
        ‖romResidual (M p) (b p) Φ wTilde‖ / (maxSingularValue (M p)) ∧
      ‖romResidual (M p) (b p) Φ wTilde‖ / (maxSingularValue (M p)) =
        ‖romResidual (M p) (b p) Φ wTilde‖ / ‖M p‖ ∧
      ‖romResidual (M p) (b p) Φ wTilde‖ / ‖M p‖ ≤ ‖romError (M p) (b p) Φ wTilde‖ ∧
      ‖romError (M p) (b p) Φ wTilde‖ ≤ errorEstimator (M p) (b p) Φ wTilde := by
  have hmin_le : sigmaInf M S ≤ (minSingularValue (M p)) := sigmaInf_le_minSingularValue M hp
  have hmin_pos : 0 < (minSingularValue (M p)) := h_inf.trans_le hmin_le
  have hunit : IsUnit (M p) := minSingularValue_pos_iff_isUnit.mp hmin_pos
  have hmax_pos : 0 < (maxSingularValue (M p)) :=
    hmin_pos.trans_le (minSingularValue_le_maxSingularValue (M p))
  have hmax_le : (maxSingularValue (M p)) ≤ sigmaSup M S := maxSingularValue_le_sigmaSup M h_bdd hp
  have hsup_pos : 0 < sigmaSup M S := hmax_pos.trans_le hmax_le
  set r : EuclideanSpace ℂ ι := romResidual (M p) (b p) Φ wTilde
  refine ⟨⟨hunit, hmax_pos, hsup_pos⟩, ?_, ?_, ?_,
    norm_romError_le_errorEstimator hunit (b p) Φ wTilde⟩
  · rw [errorEstimator_def, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hsup_pos hmin_pos) hmax_pos]
    have hprod :
        sigmaInf M S * maxSingularValue (M p) ≤ minSingularValue (M p) * sigmaSup M S :=
      mul_le_mul hmin_le hmax_le hmax_pos.le hmin_pos.le
    calc
      sigmaInf M S * ‖r‖ * (maxSingularValue (M p))
        = ‖r‖ * (sigmaInf M S * (maxSingularValue (M p))) := by ring
      _ ≤ ‖r‖ * ((minSingularValue (M p)) * sigmaSup M S) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg r)
      _ = ‖r‖ * (sigmaSup M S * (minSingularValue (M p))) := by ring
  · rw [maxSingularValue_def]
  · have hnorm_pos : 0 < ‖M p‖ := (maxSingularValue_def (M p)) ▸ hmax_pos
    have hres_le : ‖r‖ ≤ ‖M p‖ * ‖romError (M p) (b p) Φ wTilde‖ := by
      have h1 := (norm_toEuclideanLin_le_maxSingularValue (M p)) (romError (M p) (b p) Φ wTilde)
      rwa [toEuclideanLin_romError_eq_romResidual hunit, maxSingularValue_def] at h1
    exact (div_le_iff₀ hnorm_pos).mpr (by simpa only [mul_comm] using hres_le)

/-- Under uniform regularity (`0 < sigmaInf M S` and `BddAbove`), the error estimator is bounded
above by `(sigmaSup M S / sigmaInf M S) * ‖romError (M p) (b p) Φ wTilde‖`. -/
theorem errorEstimator_le_div_mul_norm_romError [Nonempty ι] {M : param → Matrix ι ι ℂ}
    {b : param → EuclideanSpace ℂ ι} {S : Set param} {p : param} (hp : p ∈ S)
    (h_inf : 0 < sigmaInf M S) (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S))
    (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    errorEstimator (M p) (b p) Φ wTilde ≤
      (sigmaSup M S / sigmaInf M S) * ‖romError (M p) (b p) Φ wTilde‖ := by
  obtain ⟨⟨-, -, hsup_pos⟩, h1, h2, h3, -⟩ :=
    errorEstimator_norm_equivalence_chain (b := b) hp h_inf h_bdd Φ wTilde
  have hlow : (sigmaInf M S / sigmaSup M S) * errorEstimator (M p) (b p) Φ wTilde ≤
      ‖romError (M p) (b p) Φ wTilde‖ := (h1.trans_eq h2).trans h3
  have hratio_pos : 0 < sigmaInf M S / sigmaSup M S := div_pos h_inf hsup_pos
  have hdiv := (le_div_iff₀' hratio_pos).mpr hlow
  have hinf_ne : sigmaInf M S ≠ 0 := h_inf.ne'
  have hsup_ne : sigmaSup M S ≠ 0 := hsup_pos.ne'
  exact hdiv.trans_eq (by field_simp)

end NormEquivalenceChain

end UniformRegularity

/-! ### 5. Weak Greedy Selection Quasi-Optimality and Coupled `Fin 2` Witness -/

section WeakGreedyAndWitness
section WeakGreedy
variable {param ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- **Weak-greedy maximization quasi-optimality**: if `p_star ∈ S` maximizes `errorEstimator` over
`S` under uniform regularity (`0 < sigmaInf M S` and `BddAbove`), then for every `p ∈ S`,
`‖romError (M p) (b p) Φ (wTilde p)‖ ≤ (sigmaSup M S / sigmaInf M S) *
‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖`. -/
theorem weak_greedy_romError_bound_of_maximizer [Nonempty ι] {M : param → Matrix ι ι ℂ}
    {b : param → EuclideanSpace ℂ ι} {S : Set param} (h_inf : 0 < sigmaInf M S)
    (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S)) (Φ : Matrix ι ρ ℂ)
    (wTilde : param → EuclideanSpace ℂ ρ) {p_star : param} (hp_star : p_star ∈ S)
    (h_max : ∀ p ∈ S,
      errorEstimator (M p) (b p) Φ (wTilde p) ≤
        errorEstimator (M p_star) (b p_star) Φ (wTilde p_star)) :
    ∀ p ∈ S, ‖romError (M p) (b p) Φ (wTilde p)‖ ≤
      (sigmaSup M S / sigmaInf M S) *
        ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖ := by
  intro p hp
  have h_upper : ‖romError (M p) (b p) Φ (wTilde p)‖ ≤
      errorEstimator (M p) (b p) Φ (wTilde p) :=
    (errorEstimator_norm_equivalence_chain (b := b) hp h_inf h_bdd Φ (wTilde p)).2.2.2.2
  have h_star : errorEstimator (M p_star) (b p_star) Φ (wTilde p_star) ≤
      (sigmaSup M S / sigmaInf M S) *
        ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖ :=
    errorEstimator_le_div_mul_norm_romError (b := b) hp_star h_inf h_bdd Φ (wTilde p_star)
  exact (h_upper.trans (h_max p hp)).trans h_star

/-- **Surrogate weak-greedy maximization quasi-optimality**: if `p_star ∈ S` maximizes
`surrogateErrorEstimator (σLB ·)` over `S` where `σLB` is uniformly relative-tight
(`c * (minSingularValue (M p)) ≤ σLB p ≤ (minSingularValue (M p))` with `0 < c`), then for every
`p ∈ S`, `‖romError (M p) (b p) Φ (wTilde p)‖ ≤ ((sigmaSup M S / sigmaInf M S) / c) *
‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖`. -/
theorem weak_greedy_romError_bound_of_surrogate_maximizer [Nonempty ι] {M : param → Matrix ι ι ℂ}
    {b : param → EuclideanSpace ℂ ι} {S : Set param} (h_inf : 0 < sigmaInf M S)
    (h_bdd : BddAbove ((fun q ↦ (maxSingularValue (M q))) '' S)) {σLB : param → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hσLB : ∀ p ∈ S, c * (minSingularValue (M p)) ≤ σLB p ∧ σLB p ≤ (minSingularValue (M p)))
    (Φ : Matrix ι ρ ℂ) (wTilde : param → EuclideanSpace ℂ ρ) {p_star : param}
    (hp_star : p_star ∈ S)
    (h_max : ∀ p ∈ S,
      surrogateErrorEstimator (σLB p) (M p) (b p) Φ (wTilde p) ≤
        surrogateErrorEstimator (σLB p_star) (M p_star) (b p_star) Φ (wTilde p_star)) :
    ∀ p ∈ S, ‖romError (M p) (b p) Φ (wTilde p)‖ ≤
      ((sigmaSup M S / sigmaInf M S) / c) *
        ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖ := by
  intro p hp
  have hmin_p : 0 < (minSingularValue (M p)) :=
    h_inf.trans_le (sigmaInf_le_minSingularValue M hp)
  have hσ_p_pos : 0 < σLB p := (mul_pos hc hmin_p).trans_le (hσLB p hp).1
  obtain ⟨-, herr_p, hsurr_p⟩ :=
    norm_romError_le_surrogateErrorEstimator hσ_p_pos (hσLB p hp).2 (b p) Φ (wTilde p)
  have hmin_star : 0 < (minSingularValue (M p_star)) :=
    h_inf.trans_le (sigmaInf_le_minSingularValue M hp_star)
  have hsurr_star : surrogateErrorEstimator (σLB p_star) (M p_star) (b p_star) Φ (wTilde p_star) ≤
      errorEstimator (M p_star) (b p_star) Φ (wTilde p_star) / c := by
    rw [surrogateErrorEstimator_def, errorEstimator_def, div_div,
      mul_comm (minSingularValue (M p_star)) c]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc hmin_star) (hσLB p_star hp_star).1
  have h_star : errorEstimator (M p_star) (b p_star) Φ (wTilde p_star) ≤
      (sigmaSup M S / sigmaInf M S) *
        ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖ :=
    errorEstimator_le_div_mul_norm_romError (b := b) hp_star h_inf h_bdd Φ (wTilde p_star)
  calc
    ‖romError (M p) (b p) Φ (wTilde p)‖
      ≤ surrogateErrorEstimator (σLB p) (M p) (b p) Φ (wTilde p) := herr_p.trans hsurr_p
    _ ≤ surrogateErrorEstimator (σLB p_star) (M p_star) (b p_star) Φ (wTilde p_star) :=
        h_max p hp
    _ ≤ errorEstimator (M p_star) (b p_star) Φ (wTilde p_star) / c := hsurr_star
    _ ≤ ((sigmaSup M S / sigmaInf M S) *
          ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖) / c :=
        div_le_div_of_nonneg_right h_star hc.le
    _ = ((sigmaSup M S / sigmaInf M S) / c) *
          ‖romError (M p_star) (b p_star) Φ (wTilde p_star)‖ := mul_div_right_comm _ _ _

end WeakGreedy

/-- **Coupled non-diagonal strictly dissipative `Fin 2` witness on `Set.Icc (-1 : ℝ) 1`**:
exhibits a non-Hermitian coupled strictly dissipative `A : Matrix (Fin 2) (Fin 2) ℂ`, its
frequency-domain family `M ω = (I * ω) • 1 - A` on `S = Set.Icc (-1 : ℝ) 1`, a semiunitary basis
`Φ : Matrix (Fin 2) (Fin 1) ℂ`, right-hand side `b`, and exact Galerkin reduced solution
`wTilde ω` satisfying `0 < sigmaInf M S`, `BddAbove`, Galerkin residual orthogonality on `S`,
`0 < ‖romError (M 0) b Φ (wTilde 0)‖`, and `‖romError (M ω) b Φ (wTilde ω)‖ ≤
errorEstimator (M ω) b Φ (wTilde ω)` across `S`. -/
theorem coupled_fin2_errorEstimator_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Matrix (Fin 2) (Fin 1) ℂ)
      (b : EuclideanSpace ℂ (Fin 2)) (wTilde : ℝ → EuclideanSpace ℂ (Fin 1)),
      let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
        fun ω ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A
      let S : Set ℝ := Set.Icc (-1 : ℝ) 1
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ ¬ A.IsHermitian ∧ (IsStrictlyDissipative A) ∧ Φᴴ * Φ = 1 ∧
        0 < sigmaInf M S ∧ BddAbove ((fun ω ↦ (maxSingularValue (M ω))) '' S) ∧
        (∀ ω ∈ S, (Φᴴ * M ω * Φ) *ᵥ (wTilde ω).ofLp = Φᴴ *ᵥ b.ofLp ∧
          Φᴴ.toEuclideanLin (romResidual (M ω) b Φ (wTilde ω)) = 0 ∧
          ‖romError (M ω) b Φ (wTilde ω)‖ ≤ errorEstimator (M ω) b Φ (wTilde ω)) ∧
        (0 : ℝ) ∈ S ∧ wTilde 0 ≠ 0 ∧
        0 < ‖romError (M 0) b Φ (wTilde 0)‖ ∧
        ‖romError (M 0) b Φ (wTilde 0)‖ ≤ errorEstimator (M 0) b Φ (wTilde 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-((2 : ℝ) : ℂ), 1 + Complex.I], ![1 + Complex.I, -((2 : ℝ) : ℂ)]]
  obtain ⟨h01, h10, hnot_herm, -, hdiss, -, -, -⟩ :=
    coupled_fin2_dissipative_sectorial_singularValues_witness
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun ω ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let wTilde : ℝ → EuclideanSpace ℂ (Fin 1) :=
    fun ω ↦ WithLp.toLp 2 ![(2 + Complex.I * (ω : ℂ))⁻¹]
  have hΦ : Φᴴ * Φ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  obtain ⟨α, hα_pos, hα⟩ := hdiss.exists_re_le_neg
  have h_inf : 0 < sigmaInf M S := by
    refine hα_pos.trans_le ?_
    rw [sigmaInf_def]
    refine le_csInf ⟨(minSingularValue (M 0)), mem_image_of_mem _ h0S⟩ ?_
    rintro _ ⟨ω, -, rfl⟩
    have hs_re : 0 ≤ (Complex.I * (ω : ℂ)).re := by simp
    exact le_minSingularValue_smul_one_sub_of_re_le hα hs_re
  have h_bdd : BddAbove ((fun ω ↦ (maxSingularValue (M ω))) '' S) := by
    refine ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    dsimp only
    have hω_abs : |ω| ≤ 1 := abs_le.mpr ⟨hω.1, hω.2⟩
    have hnorm_Iω : ‖Complex.I * (ω : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hω_abs
    rw [maxSingularValue_def]
    calc
      ‖(Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A‖
        ≤ ‖(Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ := norm_sub_le _ _
      _ = ‖Complex.I * (ω : ℂ)‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ := by rw [norm_smul]
      _ ≤ 1 * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hnorm_Iω (norm_nonneg _)) le_rfl
      _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ := by rw [one_mul]
  have hgal (ω : ℝ) : (Φᴴ * M ω * Φ) *ᵥ (wTilde ω).ofLp = Φᴴ *ᵥ b.ofLp := by
    have hne : (2 : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    ext i; fin_cases i
    simp only [Φ, M, A, b, wTilde, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_ne_zero,
      star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (Complex.I * (ω : ℂ) - -((2 : ℝ) : ℂ)) * (2 + Complex.I * (ω : ℂ))⁻¹
        = (2 + Complex.I * (ω : ℂ)) * (2 + Complex.I * (ω : ℂ))⁻¹ := by push_cast; ring
      _ = 1 := mul_inv_cancel₀ hne
  have hS_props : ∀ ω ∈ S, (Φᴴ * M ω * Φ) *ᵥ (wTilde ω).ofLp = Φᴴ *ᵥ b.ofLp ∧
      Φᴴ.toEuclideanLin (romResidual (M ω) b Φ (wTilde ω)) = 0 ∧
      ‖romError (M ω) b Φ (wTilde ω)‖ ≤ errorEstimator (M ω) b Φ (wTilde ω) := by
    intro ω hω
    have hunit : IsUnit (M ω) :=
      minSingularValue_pos_iff_isUnit.mp (h_inf.trans_le (sigmaInf_le_minSingularValue M hω))
    exact ⟨hgal ω, conjTranspose_toEuclideanLin_romResidual_eq_zero (hgal ω),
      norm_romError_le_errorEstimator hunit b Φ (wTilde ω)⟩
  have hw0_ne : wTilde 0 ≠ 0 := fun h0 ↦ by
    have hc := congr_fun (congrArg (WithLp.ofLp (p := 2)) h0) 0
    norm_num [wTilde] at hc
  have hres0_ne : romResidual (M 0) b Φ (wTilde 0) ≠ 0 := fun h0 ↦ by
    have hc := congr_fun (congrArg (WithLp.ofLp (p := 2)) h0) 1
    simp only [ofLp_romResidual, Pi.sub_apply, b, M, A, Φ, wTilde, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc
    have him := congrArg Complex.im hc; norm_num at him
  have hunit0 : IsUnit (M 0) :=
    minSingularValue_pos_iff_isUnit.mp (h_inf.trans_le (sigmaInf_le_minSingularValue M h0S))
  have herr0_ne : romError (M 0) b Φ (wTilde 0) ≠ 0 :=
    mt (romResidual_eq_zero_iff_romError_eq_zero hunit0 b Φ (wTilde 0)).mpr hres0_ne
  exact ⟨A, Φ, b, wTilde, h01, h10, hnot_herm, hdiss, hΦ, h_inf, h_bdd, hS_props, h0S, hw0_ne,
    norm_pos_iff.mpr herr0_ne, (hS_props 0 h0S).2.2⟩
end WeakGreedyAndWitness
end RBM
end Papers.arxiv_2512_23814
end
