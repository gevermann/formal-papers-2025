module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bochner.MatrixSpectralDensity
public import PaperLib.Probability.StochasticProcess.StationaryField
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2504_13727.LinearDynamics

import PaperLib.Analysis.Matrix.DissipativeExponential
import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.ODE.GreenIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Causal Green Kernel, Stationary Cross-Spectral Transfer, and Quasi-Steady Covariance

Formalization of Appendix D (`\label{SStochasticAnalysis}`, lines 1073–1174, Eqs.
`\label{ECz1d}`, and `\label{EkR}`) of Yue
Wan and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional networks*
(`arXiv:2504.13727`).

## Main declarations

* **Causal Green kernel and stationary filter ODE**: `causalGreenKernelReal`,
  `causalGreenKernel`, `exists_exp_decay_causalGreenKernelReal`,
  `integrable_causalGreenKernelReal`, `integrable_causalGreenKernel`,
  `recurrentLinearGreenFilter`, `isRecurrentLinearSol_recurrentLinearGreenFilter`.
* **Frequency-domain transfer matrix**: `freqResolventFactor`, `freqTransferMatrix`,
  `isUnit_freqResolvent_sub`, `kernelFreqResponse_causalGreenKernel`,
  `norm_freqTransferMatrix_entry_le`, `continuous_freqTransferMatrix`.
* **Stationary cross-spectral transfer**: `causalResponseField`, `spectralTransferDensity`,
  `integrable_spectralTransferDensity`, `continuous_spectralTransferDensity`,
  `causalResponseField_cov_spectral`, `isWeaklyStationaryField_causalResponseField`,
  `paperCrossSpectrum`, `paperCrossSpectrum_spectralTransferDensity`,
  `causalResponseField_cov_zero_eq_paperIntegral`,
  `eq_spectralTransferDensity_of_spectralCovTransform_eq`.
* **Quasi-steady approximation & isotropic PC formula**: `freqTransferMatrix_sub_one_sub_inv`,
  `norm_freqTransferMatrix_le_of_lt`, `norm_freqTransferMatrix_sub_le_of_lt`,
  `tendsto_freqTransferMatrix_zero`, `norm_quasiSteady_zeroLag_cov_sub_le`,
  `quasiSteadyCov`, `quasiSteadyFactor`, `quasiSteadyFactor_mul_transpose`,
  `posSemidef_quasiSteadyCov`, `eigenvalues₀_quasiSteadyCov_eq_sq_singularValues`,
  `posSemidef_isotropic_quasiSteadyCov`, `eigenvalues₀_isotropic_quasiSteadyCov`.

## Source correspondence

* Appendix D (`\label{SStochasticAnalysis}`, L1073–1174), Eq. `\label{ECz1d}`,
  `\label{ECbar0}`: `causalGreenKernelReal`, `recurrentLinearGreenFilter`,
  `isRecurrentLinearSol_recurrentLinearGreenFilter`, `freqTransferMatrix`,
  `kernelFreqResponse_causalGreenKernel`, `causalResponseField_cov_spectral`,
  `paperCrossSpectrum_spectralTransferDensity`, `causalResponseField_cov_zero_eq_paperIntegral`.
* Appendix D, Eq. `\label{ECzbar}`, `\label{EkR}`:
  `norm_quasiSteady_zeroLag_cov_sub_le`, `quasiSteadyCov`, `quasiSteadyFactor_mul_transpose`,
  `eigenvalues₀_quasiSteadyCov_eq_sq_singularValues`, `eigenvalues₀_isotropic_quasiSteadyCov`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2504_13727

section Helpers
private noncomputable def matrixEntryCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨(· i j), fun _ _ ↦ rfl⟩, fun _ _ ↦ by simp [Complex.real_smul]⟩
private noncomputable def matrixConjMulCLM {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal
  ((ContinuousLinearMap.mul ℝ _).flip Hᴴ).comp (ContinuousLinearMap.mul ℝ _ H)
private lemma integral_compl_Ioi_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ u < 0, f u = 0) : (∫ u in (Set.Ioi (0 : ℝ))ᶜ, f u) = 0 :=
  integral_eq_zero_of_ae <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl, ae_restrict_of_ae (ae_iff.2 (by simp) :
      ∀ᵐ u : ℝ, u ≠ 0)] with u hu h0; exact hf u (lt_of_le_of_ne (not_lt.1 hu) h0)
private lemma l2_opNorm_le_card_mul_entry_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ (N : ℝ) * c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hx : (∑ j : Fin N, ‖x j‖) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ ‖x j‖)
  have hrow (i : Fin N) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x i‖ ≤ c * ∑ j : Fin N, ‖x j‖ := by
    rw [Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum]; exact (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ norm_mul (A i j) (x j) ▸
        mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin N, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x i‖ ^ 2
      ≤ ∑ _i : Fin N, (c * ∑ j : Fin N, ‖x j‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hrow i)
    _ = (N : ℝ) * c ^ 2 * (∑ j : Fin N, ‖x j‖) ^ 2 := by simp [mul_pow]; ring
    _ ≤ (N : ℝ) * c ^ 2 * ((N : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ((N : ℝ) * c * ‖x‖) ^ 2 := by ring
private lemma l2_opNorm_mul_mul_conjTranspose_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (C : Matrix (Fin N) (Fin N) ℂ) {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * C * Bᴴ‖ ≤ a * b * ‖C‖ := (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul
  ((Matrix.l2_opNorm_mul A C).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
  (Matrix.l2_opNorm_conjTranspose B ▸ hb) (norm_nonneg _)
  (mul_nonneg ((norm_nonneg A).trans ha) (norm_nonneg C))).trans_eq (by ring)
end Helpers

/-! ### 1. Causal Green Kernel and Stationary Filter ODE -/
section CausalGreenKernel
variable {N : ℕ}
/-- Real causal Green kernel `u ↦ 1_{u ≥ 0} τ⁻¹ exp ((u / τ) (W - 1))`. -/
noncomputable def causalGreenKernelReal (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := if 0 ≤ u then τ⁻¹ • NormedSpace.exp ((u / τ) • (W - 1)) else 0
/-- Evaluation of `causalGreenKernelReal` for nonnegative lags. -/
@[simp, grind =] theorem causalGreenKernelReal_of_nonneg (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    {u : ℝ} (hu : 0 ≤ u) : causalGreenKernelReal τ W u =
      τ⁻¹ • NormedSpace.exp ((u / τ) • (W - 1)) := by simp [causalGreenKernelReal, hu]
/-- Vanishing of `causalGreenKernelReal` at strictly negative lags. -/
@[simp, grind =] theorem causalGreenKernelReal_of_neg (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    {u : ℝ} (hu : u < 0) : causalGreenKernelReal τ W u = 0 := by
  simp [causalGreenKernelReal, hu.not_ge]
/-- Complexified causal Green kernel for stationary spectral analysis. -/
noncomputable def causalGreenKernel (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := (causalGreenKernelReal τ W u).map Complex.ofReal
/-- Entrywise evaluation of `causalGreenKernel`. -/
@[simp, grind =] theorem causalGreenKernel_apply (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (u : ℝ)
    (i j : Fin N) : causalGreenKernel τ W u i j = (causalGreenKernelReal τ W u i j : ℂ) := rfl
/-- Vanishing of `causalGreenKernel` at strictly negative lags. -/
@[simp] theorem causalGreenKernel_of_neg (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) {u : ℝ}
    (hu : u < 0) : causalGreenKernel τ W u = 0 := by ext i j; simp [causalGreenKernel_apply, hu]
private lemma isHurwitzStable_inv_smul_sub_one {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable) :
    (τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)).IsHurwitzStable := by
  rw [← map_smul, Matrix.isHurwitzStable_toEuclideanCLM_iff,
    Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector (W - 1)).1 hW ((τ : ℂ) * z) v hv (by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_left_comm,
      mul_comm, mul_assoc, hτ.ne'] using congrArg ((τ : ℂ) * ·) (congrFun hmv i))
  exact (mul_neg_iff.mp (by simpa using hre)).elim (·.2) (fun h ↦ absurd hτ h.1.not_gt)
/-- Exponential decay of `causalGreenKernelReal` in operator norm and entries. -/
theorem exists_exp_decay_causalGreenKernelReal {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      (∀ u : ℝ, 0 ≤ u → ‖causalGreenKernelReal τ W u‖ ≤ (K / τ) * Real.exp (-α * u)) ∧
      (∀ u : ℝ, 0 ≤ u → ∀ i j : Fin N,
        ‖causalGreenKernelReal τ W u i j‖ ≤ (K / τ) * Real.exp (-α * u)) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := (isHurwitzStable_inv_smul_sub_one hτ hW).exists_exp_decay
  have hb u (hu : 0 ≤ u) : ‖causalGreenKernelReal τ W u‖ ≤ (K / τ) * Real.exp (-α * u) := by
    rw [causalGreenKernelReal_of_nonneg τ W hu, ← l2_opNorm_toEuclideanCLM, map_smul,
      show (u / τ) • (W - 1) = u • (τ⁻¹ • (W - 1)) by rw [div_eq_mul_inv, smul_smul],
      Matrix.toEuclideanCLM_exp_smul, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hτ), div_eq_mul_inv, mul_comm K τ⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdecay u hu) (inv_pos.2 hτ).le
  exact ⟨K, α, hK, hα, hb, fun u hu i j ↦ (Matrix.norm_apply_le_l2_opNorm _ i j).trans (hb u hu)⟩
/-- Entrywise integrability of `causalGreenKernelReal`. -/
theorem integrable_causalGreenKernelReal {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) (i j : Fin N) :
    Integrable (fun u ↦ causalGreenKernelReal τ W u i j) volume := by
  obtain ⟨K, α, _, hα, _, hdec⟩ := exists_exp_decay_causalGreenKernelReal hτ hW
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hmeas : AEStronglyMeasurable (fun u ↦ causalGreenKernelReal τ W u i j) volume := by
    have heq : (fun u ↦ causalGreenKernelReal τ W u i j) =
        Set.indicator (Set.Ici 0) (fun u ↦ (τ⁻¹ • NormedSpace.exp ((u / τ) • (W - 1))) i j) :=
      funext fun u ↦ by by_cases hu : 0 ≤ u <;> simp [causalGreenKernelReal, hu]
    rw [heq]
    have hcont : Continuous fun u : ℝ ↦ (τ⁻¹ • NormedSpace.exp ((u / τ) • (W - 1))) i j :=
      (((differentiable_exp_smul_const ℝ (W - 1)).continuous.comp
        (continuous_id.div_const τ)).const_smul τ⁻¹).matrix_elem i j
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ici
  refine ((TauCeti.integrable_exp_neg_mul_abs hα).const_mul (K / τ)).mono' hmeas
    (Eventually.of_forall fun u ↦ ?_)
  rcases le_or_gt (0 : ℝ) u with hu | hu
  · simpa only [abs_of_nonneg hu, neg_mul] using hdec u hu i j
  · simp only [causalGreenKernelReal_of_neg τ W hu, Matrix.zero_apply, norm_zero]
    positivity
/-- Entrywise integrability of `causalGreenKernel`. -/
theorem integrable_causalGreenKernel {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) (i j : Fin N) : Integrable (fun u ↦
      causalGreenKernel τ W u i j) volume :=
  Complex.ofRealCLM.integrable_comp (integrable_causalGreenKernelReal hτ hW i j)
/-- Causal Green filter convolution `t ↦ ∫_{s ≤ t} K(t - s) x(s) ds`. -/
noncomputable def recurrentLinearGreenFilter (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∫ s in Set.Iic t, (causalGreenKernelReal τ W (t - s)).toEuclideanLin (x s)
/-- Stationary causal Green filter solves `τ z' = -z + W z + x` globally on `ℝ`. -/
theorem isRecurrentLinearSol_recurrentLinearGreenFilter {τ M : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx_cont : Continuous x) (hx_bdd : ∀ s : ℝ, ‖x s‖ ≤ M) :
    IsRecurrentLinearSol τ W x (recurrentLinearGreenFilter τ W x) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := (isHurwitzStable_inv_smul_sub_one hτ hW).exists_exp_decay
  let A := τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)
  let P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  have heq : recurrentLinearGreenFilter τ W x =
      ContinuousLinearMap.greenIntegral A P (fun s ↦ τ⁻¹ • x s) := by
    funext t; rw [recurrentLinearGreenFilter, ContinuousLinearMap.greenIntegral_def]
    simp only [P, ContinuousLinearMap.id_apply, sub_self, map_zero, integral_zero, sub_zero]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [causalGreenKernelReal_of_nonneg τ W (sub_nonneg.2 (Set.mem_Iic.1 hs)),
      show ((t - s) / τ) • (W - 1) = (t - s) • (τ⁻¹ • (W - 1)) by rw [div_eq_mul_inv, smul_smul],
      ← toEuclideanCLM_apply, map_smul, smul_apply, Matrix.toEuclideanCLM_exp_smul, map_smul,
      ← map_smul (NormedSpace.exp ((t - s) • A))]
  let K₀ : ℝ≥0 := ⟨K, hK.le⟩; let α₀ : ℝ≥0 := ⟨α, hα.le⟩
  have hs_bd s (hs : 0 ≤ s) v : ‖NormedSpace.exp (s • A) (P v)‖ ≤
      (K₀ : ℝ) * Real.exp (-(α₀ : ℝ) * s) * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hdecay s hs)
      (norm_nonneg v))
  have hu_bd s (_hs : s ≤ 0) v : ‖NormedSpace.exp (s • A) (v - P v)‖ ≤
      (K₀ : ℝ) * Real.exp ((α₀ : ℝ) * s) * ‖v‖ := by
    simp only [P, ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]; positivity
  have hg_bd s : ‖τ⁻¹ • x s‖ ≤ τ⁻¹ * M := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ).le]
    exact mul_le_mul_of_nonneg_left (hx_bdd s) (inv_pos.2 hτ).le
  rw [isRecurrentLinearSol_iff_isLinearSol hτ.ne' W x, ODE.isLinearSol_iff, heq]
  exact fun t ↦ ContinuousLinearMap.hasDerivAt_greenIntegral hs_bd hu_bd
    (NNReal.coe_lt_coe.1 (show ((0 : ℝ≥0) : ℝ) < (α₀ : ℝ) from hα)) (hx_cont.const_smul τ⁻¹)
    hg_bd t
end CausalGreenKernel

/-! ### 2. Frequency-Domain Transfer Matrix and Exact Fourier Transform -/
section FrequencyTransfer
variable {N : ℕ}
/-- Scalar resolvent factor `1 - 2 π τ f i`. -/
noncomputable def freqResolventFactor (τ f : ℝ) : ℂ :=
  1 - 2 * (Real.pi : ℂ) * (τ : ℂ) * (f : ℂ) * Complex.I
/-- Frequency-domain transfer matrix `H(f) = ((1 - 2 π τ f i) I - W)⁻¹`. -/
noncomputable def freqTransferMatrix (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (f : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal)⁻¹
/-- Invertibility of `(1 - 2 π τ f i) I - W` when `W - 1` is Hurwitz stable. -/
theorem isUnit_freqResolvent_sub {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    (τ f : ℝ) : IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal) := by
  rw [freqResolventFactor]; exact isUnit_complex_sub_of_isHurwitzStable hW τ f
private lemma exp_smul_transferExponent {τ f u : ℝ} (W : Matrix (Fin N) (Fin N) ℝ) :
    NormedSpace.exp ((u : ℂ) • ((((2 * Real.pi * f : ℂ) * Complex.I) • 1) +
      (τ⁻¹ : ℂ) • (W - 1).map Complex.ofReal)) = Complex.exp ((2 * Real.pi * f * u : ℂ) *
        Complex.I) • (NormedSpace.exp ((u / τ) • (W - 1))).map Complex.ofReal := by
  let c : ℂ := (2 * Real.pi * f * u : ℂ) * Complex.I
  have h1 : NormedSpace.exp (c • (1 : Matrix (Fin N) (Fin N) ℂ)) = Complex.exp c • 1 := by
    rw [show c • (1 : Matrix (Fin N) (Fin N) ℂ) = diagonal (fun _ ↦ c) from by
      ext a b; by_cases hab : a = b <;> simp [hab], Matrix.exp_diagonal, Pi.exp_def]
    ext a b; by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
  rw [show (u : ℂ) • ((((2 * Real.pi * f : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
      (τ⁻¹ : ℂ) • (W - 1).map Complex.ofReal) = c • 1 + ((u / τ : ℝ) • (W - 1)).map Complex.ofReal
      from by ext a b; by_cases hab : a = b <;> simp [c, hab] <;> ring,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), h1,
    ← Matrix.toComplex_real ((u / τ : ℝ) • (W - 1)), ← Matrix.toComplex_exp, Matrix.toComplex_real,
    Matrix.smul_mul, Matrix.one_mul]
/-- Exact Fourier transform of `causalGreenKernel` at angular frequency `-2 π f`. -/
theorem kernelFreqResponse_causalGreenKernel {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable) (f : ℝ) (i j : Fin N) :
    kernelFreqResponse (fun v ↦ causalGreenKernel τ W (-v) i j) (-2 * Real.pi * f) =
      freqTransferMatrix τ W f i j := by
  let K u := causalGreenKernel τ W u i j; let H := freqTransferMatrix τ W f
  let B : Matrix (Fin N) (Fin N) ℂ :=
    (((2 * Real.pi * f : ℂ) * Complex.I) • 1) + (τ⁻¹ : ℂ) • (W - 1).map Complex.ofReal
  let R := freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal
  have hHB : H * B = -(τ⁻¹ : ℂ) • 1 := by
    rw [show B = -(τ⁻¹ : ℂ) • R from by
        ext a b; by_cases hab : a = b <;> simp [B, R, freqResolventFactor, hab]
        field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']; ring,
      Matrix.mul_smul, show H * R = 1 from Matrix.nonsing_inv_mul R
        ((Matrix.isUnit_iff_isUnit_det R).1 (isUnit_freqResolvent_sub hW τ f))]
  let g u := Complex.exp (-((inner ℝ (-2 * Real.pi * f) u : ℂ) * Complex.I)) * K u
  have hexp_fac {u : ℝ} (hu : 0 ≤ u) : ((τ⁻¹ : ℂ) • NormedSpace.exp ((u : ℂ) • B)) i j = g u := by
    dsimp only [g]; rw [show B = _ from rfl, exp_smul_transferExponent W, smul_smul,
      mul_comm (τ⁻¹ : ℂ), show -((inner ℝ (-2 * Real.pi * f) u : ℂ) * Complex.I) =
        (2 * Real.pi * f * u : ℂ) * Complex.I by simp [RCLike.inner_apply]; ring,
      show K u = (causalGreenKernelReal τ W u i j : ℂ) from rfl, causalGreenKernelReal_of_nonneg
      τ W hu]; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; push_cast; ring
  let F : ℝ → ℂ := fun u ↦ (H * NormedSpace.exp ((u : ℂ) • B)) i j
  have hsm (t : ℝ) : (t : ℂ) • B = t • B := Matrix.ext fun _ _ ↦ by simp [Complex.real_smul]
  have hF_deriv (u : ℝ) (_hu : u ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt F (-((τ⁻¹ : ℂ) • NormedSpace.exp ((u : ℂ) • B)) i j) u := by
    let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal
    have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • B)) (B * NormedSpace.exp
        ((u : ℂ) • B)) u := by simpa only [hsm] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) B u
    refine ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt u
      ((ContinuousLinearMap.mul ℝ _ H).hasFDerivAt.comp_hasDerivAt u hexp)).congr_deriv ?_
    change (H * (B * NormedSpace.exp ((u : ℂ) • B))) i j = _
    rw [← Matrix.mul_assoc, hHB, Matrix.smul_mul, Matrix.one_mul, neg_smul, Matrix.neg_apply]
  obtain ⟨K_d, α, _, hα, hdec_exp⟩ := (isHurwitzStable_inv_smul_sub_one hτ hW).exists_exp_decay
  have hint : Integrable g volume := (integrable_causalGreenKernel hτ hW i j).bdd_mul (c := 1)
    (by fun_prop) (Eventually.of_forall fun u ↦ by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hF_bd : ∀ᶠ u in atTop, ‖F u‖ ≤ ‖H‖ * (K_d * Real.exp (-α * u)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine (Matrix.norm_apply_le_l2_opNorm _ i j).trans ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [show B = _ from rfl, exp_smul_transferExponent W, norm_smul, show (2 * Real.pi * f * u :
        ℂ) * Complex.I = ((2 * Real.pi * f * u : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← Matrix.toComplex_real, Matrix.l2_opNorm_toComplex,
      ← l2_opNorm_toEuclideanCLM, show (u / τ) • (W - 1) = u • (τ⁻¹ • (W - 1)) by
        rw [div_eq_mul_inv, smul_smul], Matrix.toEuclideanCLM_exp_smul, map_smul]
    exact hdec_exp u hu
  have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv ((hint.neg.integrableOn
    (s := Set.Ioi 0)).congr_fun (fun u hu ↦ by simp only [Pi.neg_apply,
      hexp_fac (Set.mem_Ioi.1 hu).le]) measurableSet_Ioi) (squeeze_zero_norm' hF_bd (by
        simpa using Tendsto.const_mul ‖H‖ (Tendsto.const_mul K_d
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))))))
  rw [show (∫ u in Set.Ioi (0 : ℝ), -((τ⁻¹ : ℂ) • NormedSpace.exp ((u : ℂ) • B)) i j) =
      -(∫ u in Set.Ioi (0 : ℝ), g u) from (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
        congrArg Neg.neg (hexp_fac (Set.mem_Ioi.1 hu).le)).trans (integral_neg _),
    show F 0 = H i j by simp [F], zero_sub] at hIoi
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [neg_inj.1 hIoi, integral_compl_Ioi_eq_zero (fun u hu ↦ by simp [g, K,
    causalGreenKernel_apply, hu]), add_zero] at hsplit
  exact (kernelFreqResponse_neg_kernel K _).trans hsplit.symm
/-- Entrywise bound on `freqTransferMatrix τ W f` by the integral of `‖causalGreenKernel‖`. -/
theorem norm_freqTransferMatrix_entry_le {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) (f : ℝ) (i j : Fin N) :
    ‖freqTransferMatrix τ W f i j‖ ≤ ∫ v : ℝ, ‖causalGreenKernel τ W v i j‖ :=
  (kernelFreqResponse_causalGreenKernel hτ hW f i j ▸ norm_kernelFreqResponse_le
    (fun v ↦ causalGreenKernel τ W (-v) i j) _).trans_eq
    (integral_neg_eq_self (fun v : ℝ ↦ ‖causalGreenKernel τ W v i j‖) volume)
/-- Continuity of `f ↦ freqTransferMatrix τ W f` when `W - 1` is Hurwitz stable. -/
theorem continuous_freqTransferMatrix (τ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) : Continuous (freqTransferMatrix τ W) := by
  rw [continuous_iff_continuousAt]; intro f; obtain ⟨u, hu⟩ := isUnit_freqResolvent_sub hW τ f
  have hcont : Continuous fun g : ℝ ↦ freqResolventFactor τ g • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal := ((by simp only [freqResolventFactor]; fun_prop :
    Continuous fun g ↦ freqResolventFactor τ g).smul continuous_const).sub continuous_const
  exact ((by simpa [hu] using NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse
      (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal)).comp_of_eq
    hcont.continuousAt rfl).congr (Eventually.of_forall fun g ↦
      (Matrix.nonsing_inv_eq_ringInverse _).symm)
end FrequencyTransfer

/-! ### 3. Weakly Stationary Stochastic Transfer -/
section StationaryStochasticTransfer
variable {N : ℕ}
/-- Stationary linear network response field convolving `causalGreenKernel` against `X`. -/
noncomputable def causalResponseField {Ω : Type*} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ → Ω → ℂ) (i : Fin N) (t : ℝ) (ω : Ω) : ℂ :=
  ∑ j : Fin N, spatialFilter (fun u ↦ causalGreenKernel τ W u i j) (X j) t ω
/-- Spectral density matrix transferred through `freqTransferMatrix`. -/
noncomputable def spectralTransferDensity (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S_x : ℝ → Matrix (Fin N) (Fin N) ℂ) (ω : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  freqTransferMatrix τ W (-ω / (2 * Real.pi)) * S_x ω *
    (freqTransferMatrix τ W (-ω / (2 * Real.pi)))ᴴ
/-- Entrywise expansion of `spectralTransferDensity`. -/
theorem spectralTransferDensity_apply (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S_x : ℝ → Matrix (Fin N) (Fin N) ℂ) (ω : ℝ) (i j : Fin N) :
    spectralTransferDensity τ W S_x ω i j = ∑ k : Fin N, ∑ l : Fin N, S_x ω k l *
      freqTransferMatrix τ W (-ω / (2 * Real.pi)) i k *
        conj (freqTransferMatrix τ W (-ω / (2 * Real.pi)) j l) := by
  simp only [spectralTransferDensity, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integrable_spectralTransferTerm {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) {g : ℝ → ℂ} (hg : Integrable g volume) (i k j l : Fin N) :
    Integrable (fun ω : ℝ ↦ g ω * freqTransferMatrix τ W (-ω / (2 * Real.pi)) i k *
      conj (freqTransferMatrix τ W (-ω / (2 * Real.pi)) j l)) volume := by
  have hH := (continuous_freqTransferMatrix τ hW).comp (continuous_neg.div_const (2 * Real.pi))
  refine ((hg.norm.mul_const (∫ v, ‖causalGreenKernel τ W v i k‖)).mul_const (∫ v,
    ‖causalGreenKernel τ W v j l‖)).mono' ((hg.aestronglyMeasurable.mul (hH.matrix_elem i
      k).aestronglyMeasurable).mul (Complex.continuous_conj.comp
        (hH.matrix_elem j l)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_conj]; exact mul_le_mul (mul_le_mul_of_nonneg_left
      (norm_freqTransferMatrix_entry_le hτ hW _ i k) (norm_nonneg _))
      (norm_freqTransferMatrix_entry_le hτ hW _ j l) (norm_nonneg _) (by positivity))
/-- Entrywise integrability of `spectralTransferDensity`. -/
theorem integrable_spectralTransferDensity {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) {S_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hSx_int : ∀ i j, Integrable (fun ω ↦ S_x ω i j)) (i j : Fin N) :
    Integrable (fun ω ↦ spectralTransferDensity τ W S_x ω i j) volume :=
  funext (spectralTransferDensity_apply τ W S_x · i j) ▸ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ integrable_spectralTransferTerm hτ hW (hSx_int k l) i k j l
/-- Entrywise continuity of `spectralTransferDensity`. -/
theorem continuous_spectralTransferDensity (τ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) {S_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hSx_cont : ∀ i j, Continuous (fun ω ↦ S_x ω i j)) (i j : Fin N) :
    Continuous (fun ω ↦ spectralTransferDensity τ W S_x ω i j) := by
  have hH := (continuous_freqTransferMatrix τ hW).comp (continuous_neg.div_const (2 * Real.pi))
  simp_rw [spectralTransferDensity_apply]; exact continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun l _ ↦ ((hSx_cont k l).mul (hH.matrix_elem i k)).mul
      (Complex.continuous_conj.comp (hH.matrix_elem j l))
private lemma isWeaklyStationaryField_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → ℝ → Ω → ℂ} {C_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hX : IsWeaklyStationaryField P X 0 C_x) (j : Fin N) :
    IsWeaklyStationaryField P (fun (_ : Unit) ↦ X j) 0 (fun h _ _ ↦ C_x h j j) :=
  ⟨fun _ s ↦ hX.memLp_two j s, fun _ s ↦ hX.integral_eq j s, fun _ _ s h ↦ hX.cov_eq j j s h⟩
/-- Cross-covariance and spectral transfer for `causalResponseField`. -/
theorem causalResponseField_cov_spectral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) {X : Fin N → ℝ → Ω → ℂ} {C_x S_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hX : IsWeaklyStationaryField P X 0 C_x) (hXm : ∀ i, AEStronglyMeasurable (Function.uncurry
      (X i)) (volume.prod P)) (hSx_int : ∀ i j, Integrable (fun ω ↦ S_x ω i j))
    (hrep : ∀ u i j, C_x u i j = Matrix.spectralCovTransform S_x u i j) (i j : Fin N) (t u : ℝ) :
    ∫ ω, causalResponseField τ W X i (t + u) ω * conj (causalResponseField τ W X j t ω) ∂P =
      Matrix.spectralCovTransform (spectralTransferDensity τ W S_x) u i j := by
  let F a b s ω := spatialFilterRev (fun v ↦ causalGreenKernel τ W (-v) a b) (X b) s ω
  have hF_eq a b s : F a b s = spatialFilter (fun v ↦ causalGreenKernel τ W v a b) (X b) s :=
    funext fun _ ↦ by dsimp [F]; rw [spatialFilterRev_eq_spatialFilter_neg]; simp
  have hint_kl k l : Integrable (fun ω ↦ F i k (t + u) ω * conj (F j l t ω)) P :=
    let hm a b s := hF_eq a b s ▸ (isWeaklyStationaryField_coord hX b).spatialFilter_memLp_two
      (hXm b) (integrable_causalGreenKernel hτ hW a b) s
    (hm i k (t + u)).integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hm j l t))
  let T k l ξ : ℂ := Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * (S_x ξ k l * freqTransferMatrix
    τ W (-ξ / (2 * Real.pi)) i k * conj (freqTransferMatrix τ W (-ξ / (2 * Real.pi)) j l))
  have hterm k l : (∫ ω, F i k (t + u) ω * conj (F j l t ω) ∂P) = ∫ ξ : ℝ, T k l ξ := by
    rw [hX.spatialFilterRev_pair_cov_spectral k l (hXm k) (hXm l) (hSx_int k l) (fun v ↦ by
        simpa [Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply] using
          hrep v k l) (integrable_causalGreenKernel hτ hW i k).comp_neg
      (integrable_causalGreenKernel hτ hW j l).comp_neg t u]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only [T]
    rw [← kernelFreqResponse_causalGreenKernel hτ hW (-ξ / (2 * Real.pi)) i k, ←
      kernelFreqResponse_causalGreenKernel hτ hW (-ξ / (2 * Real.pi)) j l,
      show -2 * Real.pi * (-ξ / (2 * Real.pi)) = ξ by field_simp [Real.pi_ne_zero]]
  have hint_T k l : Integrable (T k l) volume :=
    let h := integrable_spectralTransferTerm hτ hW (hSx_int k l) i k j l
    h.norm.mono' ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp ((inner ℝ ξ u : ℂ) *
      Complex.I)).aestronglyMeasurable.mul h.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ by
      simp only [T, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj]; rfl)
  rw [show (fun ω ↦ causalResponseField τ W X i (t + u) ω * conj (causalResponseField τ W X j t ω))
      = fun ω ↦ ∑ k : Fin N, ∑ l : Fin N, F i k (t + u) ω * conj (F j l t ω) from funext fun ω ↦
      by simp only [causalResponseField, ← hF_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
         rw [Finset.sum_comm],
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hint_kl _ l, hterm]
  rw [← Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hint_T k l,
    ← integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_T k l,
    Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    simp only [T, spectralTransferDensity_apply, Finset.mul_sum, mul_assoc])
/-- Weak stationarity of `causalResponseField τ W X`. -/
theorem isWeaklyStationaryField_causalResponseField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℝ} (hτ : 0 < τ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) {X : Fin N → ℝ → Ω → ℂ} {C_x S_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hX : IsWeaklyStationaryField P X 0 C_x) (hXm : ∀ i, AEStronglyMeasurable (Function.uncurry
      (X i)) (volume.prod P)) (hSx_int : ∀ i j, Integrable (fun ω ↦ S_x ω i j))
    (hrep : ∀ u i j, C_x u i j = Matrix.spectralCovTransform S_x u i j) :
    IsWeaklyStationaryField P (causalResponseField τ W X) 0
      (Matrix.spectralCovTransform (spectralTransferDensity τ W S_x)) :=
  have hm i s j := (isWeaklyStationaryField_coord hX j).spatialFilter_memLp_two (hXm j)
    (integrable_causalGreenKernel hτ hW i j) s
  ⟨fun i s ↦ memLp_finsetSum Finset.univ fun j _ ↦ hm i s j, fun i s ↦ by
    dsimp only [causalResponseField]; rw [integral_finsetSum _ fun j _ ↦ (hm i s j).integrable
      one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ (isWeaklyStationaryField_coord hX
      j).spatialFilter_integral_eq_zero (hXm j) (integrable_causalGreenKernel hτ hW i j) s,
    fun i j s h ↦ by simpa using causalResponseField_cov_spectral hτ hW hX hXm hSx_int hrep i j s h⟩
/-- Ordinary-frequency cross-spectral matrix `C̃(f) = 2 π S(-2 π f)`. -/
noncomputable def paperCrossSpectrum (S : ℝ → Matrix (Fin N) (Fin N) ℂ) (f : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := (2 * Real.pi) • S (-2 * Real.pi * f)
/-- Entrywise evaluation of `paperCrossSpectrum`. -/
@[simp, grind =] theorem paperCrossSpectrum_apply (S : ℝ → Matrix (Fin N) (Fin N) ℂ) (f : ℝ)
    (i j : Fin N) : paperCrossSpectrum S f i j = (2 * Real.pi : ℝ) • S (-2 * Real.pi * f) i j := rfl
/-- Ordinary-frequency cross-spectral transfer formula `C̃_z(f) = H(f) C̃_x(f) H(f)ᴴ`. -/
theorem paperCrossSpectrum_spectralTransferDensity (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S_x : ℝ → Matrix (Fin N) (Fin N) ℂ) (f : ℝ) :
    paperCrossSpectrum (spectralTransferDensity τ W S_x) f =
      freqTransferMatrix τ W f * paperCrossSpectrum S_x f * (freqTransferMatrix τ W f)ᴴ := by
  rw [paperCrossSpectrum, spectralTransferDensity, show -(-2 * Real.pi * f) / (2 * Real.pi) = f
    by field_simp [Real.pi_ne_zero], paperCrossSpectrum, Matrix.mul_smul, Matrix.smul_mul]
/-- Zero-lag covariance as an ordinary-frequency integral. -/
theorem causalResponseField_cov_zero_eq_paperIntegral (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S_x : ℝ → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Matrix.spectralCovTransform (spectralTransferDensity τ W S_x) 0 i j = ∫ f : ℝ,
      (freqTransferMatrix τ W f * paperCrossSpectrum S_x f * (freqTransferMatrix τ W f)ᴴ) i j := by
  have hsc := congrArg ((2 * Real.pi : ℝ) • ·) (Measure.integral_comp_mul_left (fun ω ↦
    spectralTransferDensity τ W S_x ω i j) (-(2 * Real.pi)))
  rw [abs_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul, ← integral_smul] at hsc
  rw [Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, ← hsc]
  exact integral_congr_ae (Eventually.of_forall fun f ↦ by
    dsimp only; rw [show -(2 * Real.pi) * f = -2 * Real.pi * f by ring,
      ← paperCrossSpectrum_apply, paperCrossSpectrum_spectralTransferDensity])
/-- Uniqueness of the transferred cross-spectral density among continuous integrable densities. -/
theorem eq_spectralTransferDensity_of_spectralCovTransform_eq {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {S_x S_z' : ℝ → Matrix (Fin N) (Fin N) ℂ} (hSx_int : ∀ i j, Integrable (fun ω ↦ S_x ω i j))
    (hSx_cont : ∀ i j, Continuous (fun ω ↦ S_x ω i j)) (hSz'_int : ∀ i j, Integrable fun ω ↦
      S_z' ω i j) (hSz'_cont : ∀ i j, Continuous fun ω ↦ S_z' ω i j) (heq : ∀ u : ℝ,
      Matrix.spectralCovTransform S_z' u = Matrix.spectralCovTransform (spectralTransferDensity τ W
        S_x) u) : S_z' = spectralTransferDensity τ W S_x := funext fun ω ↦ Matrix.ext fun i j ↦
  congrFun (MeasureTheory.eq_of_spectralCovTransform_eq (hSz'_int i j)
    (integrable_spectralTransferDensity hτ hW hSx_int i j) (hSz'_cont i j)
    (continuous_spectralTransferDensity τ hW hSx_cont i j) fun h ↦ by
      simpa only [Matrix.spectralCovTransform_apply] using congrArg (· i j) (heq h)) ω
end StationaryStochasticTransfer

/-! ### 4. Quasi-Steady Approximation, Matrix Square Root, and Isotropic PC Formula -/
section QuasiSteadyAndPC
variable {N : ℕ}
private lemma map_ofReal_nonsing_inv {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A) :
    (A⁻¹).map Complex.ofReal = (A.map Complex.ofReal)⁻¹ :=
  (Matrix.inv_eq_right_inv (A := A.map Complex.ofReal) (B := (A⁻¹).map Complex.ofReal) <| by
    change RingHom.mapMatrix Complex.ofRealHom A * RingHom.mapMatrix Complex.ofRealHom A⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one]).symm
/-- Resolvent identity: `H(f) - (1 - W)⁻¹ = H(f) * ((2 π τ f i) • (1 - W)⁻¹)`. -/
theorem freqTransferMatrix_sub_one_sub_inv {τ f : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (h1 : IsUnit (1 - W)) (hf : IsUnit (freqResolventFactor τ f •
      (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal)) : freqTransferMatrix τ W f -
      ((1 - W)⁻¹).map Complex.ofReal = freqTransferMatrix τ W f * (((2 * Real.pi * τ * f : ℂ) *
      Complex.I) • ((1 - W)⁻¹).map Complex.ofReal) := by
  let A := freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal
  let B := (1 - W).map Complex.ofReal
  have hBA : B - A = ((2 * Real.pi * τ * f : ℂ) * Complex.I) • 1 := by
    ext a b; by_cases hab : a = b <;> simp [B, A, freqResolventFactor, hab]
  rw [freqTransferMatrix, map_ofReal_nonsing_inv h1, show A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ from
    Eq.symm <| by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).1 ((RingHom.mapMatrix Complex.ofRealHom).isUnit_map h1)),
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hf), Matrix.mul_one,
      Matrix.one_mul], hBA, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
private lemma norm_freqTransferMatrix_sub_le_mul {τ f : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (h1 : IsUnit (1 - W)) (hf : IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal)) : ‖freqTransferMatrix τ W f - ((1 - W)⁻¹).map Complex.ofReal‖ ≤
      ‖freqTransferMatrix τ W f‖ * (2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖) := by
  rw [freqTransferMatrix_sub_one_sub_inv h1 hf]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, show (2 * Real.pi * τ * f : ℂ) = ((2 * Real.pi
    * (τ * f) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (Matrix.toComplex_real _ ▸ Matrix.l2_opNorm_toComplex _).le
    (by positivity)
/-- Quantitative operator-norm bound on `freqTransferMatrix τ W f`. -/
theorem norm_freqTransferMatrix_le_of_lt {τ f : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (h1 : IsUnit (1 - W)) (hf : IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal)) (hq : 2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖ < 1) :
    ‖freqTransferMatrix τ W f‖ ≤ ‖(1 - W)⁻¹‖ / (1 - 2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖) :=
  (le_div_iff₀ (sub_pos.2 hq)).2 <| by
    have hadd := norm_add_le (((1 - W)⁻¹).map Complex.ofReal)
      (freqTransferMatrix τ W f - ((1 - W)⁻¹).map Complex.ofReal)
    rw [add_sub_cancel] at hadd; have := hadd.trans (add_le_add (Matrix.toComplex_real (1 - W)⁻¹ ▸
      Matrix.l2_opNorm_toComplex (1 - W)⁻¹).le (norm_freqTransferMatrix_sub_le_mul h1 hf)); linarith
/-- Quantitative error bound on `freqTransferMatrix τ W f - (1 - W)⁻¹`. -/
theorem norm_freqTransferMatrix_sub_le_of_lt {τ f : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (h1 : IsUnit (1 - W)) (hf : IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal)) (hq : 2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖ < 1) :
    ‖freqTransferMatrix τ W f - ((1 - W)⁻¹).map Complex.ofReal‖ ≤ (2 * Real.pi * |τ * f| *
      ‖(1 - W)⁻¹‖ / (1 - 2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖)) * ‖(1 - W)⁻¹‖ :=
  (norm_freqTransferMatrix_sub_le_mul h1 hf).trans <| (mul_le_mul_of_nonneg_right
    (norm_freqTransferMatrix_le_of_lt h1 hf hq) (by positivity)).trans_eq (by ring)
/-- Low-frequency limit: `freqTransferMatrix τ W f → (1 - W)⁻¹` as `f → 0`. -/
theorem tendsto_freqTransferMatrix_zero (τ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) :
    Tendsto (fun f : ℝ ↦ freqTransferMatrix τ W f) (𝓝 0) (𝓝 (((1 - W)⁻¹).map Complex.ofReal)) :=
  (show freqTransferMatrix τ W 0 = ((1 - W)⁻¹).map Complex.ofReal by
    rw [freqTransferMatrix, show freqResolventFactor τ 0 • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map
      Complex.ofReal = (1 - W).map Complex.ofReal by ext a b; by_cases hab : a = b <;>
        simp [freqResolventFactor, hab], map_ofReal_nonsing_inv
      (isUnit_one_sub_of_isHurwitzStable hW)]) ▸ (continuous_freqTransferMatrix τ
    hW).continuousAt.tendsto
/-- Quasi-steady zero-lag covariance approximation bound for `|f| ≤ f₀` and `|f| > f₀`. -/
theorem norm_quasiSteady_zeroLag_cov_sub_le {τ f₀ : ℝ} (hτ : 0 < τ) (hf₀ : 0 ≤ f₀)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    (hq₀ : 2 * Real.pi * τ * f₀ * ‖(1 - W)⁻¹‖ < 1) {C_tilde_x : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hCx_int : ∀ i j, Integrable (fun f ↦ C_tilde_x f i j)) :
    ∃ M_H : ℝ, 0 < M_H ∧ (∀ f : ℝ, ‖freqTransferMatrix τ W f‖ ≤ M_H) ∧
      ‖(Matrix.of fun i j ↦ ∫ f : ℝ, (freqTransferMatrix τ W f * C_tilde_x f *
          (freqTransferMatrix τ W f)ᴴ) i j) - ((1 - W)⁻¹).map Complex.ofReal *
        (Matrix.of fun i j ↦ ∫ f : ℝ, C_tilde_x f i j) * (((1 - W)⁻¹).map Complex.ofReal)ᴴ‖ ≤
      (2 * Real.pi * τ * f₀ * ‖(1 - W)⁻¹‖ * (2 - 2 * Real.pi * τ * f₀ * ‖(1 - W)⁻¹‖) /
          (1 - 2 * Real.pi * τ * f₀ * ‖(1 - W)⁻¹‖) ^ 2 * ‖(1 - W)⁻¹‖ ^ 2) *
          (∫ f in Set.Icc (-f₀) f₀, ‖C_tilde_x f‖) +
        (M_H ^ 2 + ‖(1 - W)⁻¹‖ ^ 2) * (∫ f in (Set.Icc (-f₀) f₀)ᶜ, ‖C_tilde_x f‖) := by
  obtain ⟨K_d, α, hKd, hα, _, hdec⟩ := exists_exp_decay_causalGreenKernelReal hτ hW
  let M_H := (N : ℝ) * (K_d / (τ * α)) + 1
  have hH_le (f : ℝ) : ‖freqTransferMatrix τ W f‖ ≤ M_H := by
    refine (l2_opNorm_le_card_mul_entry_le (c := K_d / (τ * α)) (by positivity) fun i j ↦
      (norm_freqTransferMatrix_entry_le hτ hW f i j).trans ?_).trans (by linarith)
    rw [← integral_add_compl measurableSet_Ioi (integrable_causalGreenKernel hτ hW i j).norm,
      integral_compl_Ioi_eq_zero (fun v hv ↦ by simp [hv]), add_zero]
    refine (setIntegral_mono_on (integrable_causalGreenKernel hτ hW i j).norm.integrableOn
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 0).const_mul (K_d / τ)) measurableSet_Ioi
      fun v hv ↦ ?_).trans_eq (by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα)]; simp; ring)
    simpa [causalGreenKernel_apply] using hdec v (Set.mem_Ioi.1 hv).le i j
  refine ⟨M_H, by positivity, hH_le, ?_⟩
  let H := freqTransferMatrix τ W; let H₀ := ((1 - W)⁻¹).map Complex.ofReal
  let Δ f := H f * C_tilde_x f * (H f)ᴴ - H₀ * C_tilde_x f * H₀ᴴ
  have hCx_mat_int : Integrable C_tilde_x volume := (show C_tilde_x = fun f ↦ ∑ a, ∑ b, C_tilde_x f
    a b • Matrix.single a b 1 from by ext f a b; simp [Matrix.sum_apply, Matrix.single_apply,
    ite_and]) ▸ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (hCx_int a b).smul_const _
  have hHC_int : Integrable (fun f ↦ H f * C_tilde_x f * (H f)ᴴ) volume := by
    have hHc : Continuous H := continuous_freqTransferMatrix τ hW
    exact (hCx_mat_int.norm.const_mul (M_H ^ 2)).mono'
      ((hHc.aestronglyMeasurable.mul hCx_mat_int.aestronglyMeasurable).mul
        hHc.matrix_conjTranspose.aestronglyMeasurable)
      (Eventually.of_forall fun f ↦
        (l2_opNorm_mul_mul_conjTranspose_le _ (hH_le f) (hH_le f)).trans_eq (by ring))
  have hM {g : ℝ → Matrix (Fin N) (Fin N) ℂ} (hg : Integrable g volume) : (Matrix.of fun i j ↦
      ∫ f : ℝ, g f i j) = ∫ f : ℝ, g f := Matrix.ext fun i j ↦
    (matrixEntryCLM i j).integral_comp_comm hg
  have hΔ_int := hHC_int.sub ((matrixConjMulCLM H₀).integrable_comp hCx_mat_int)
  rw [hM hHC_int, hM hCx_mat_int, show H₀ * (∫ f, C_tilde_x f) * H₀ᴴ = matrixConjMulCLM H₀
    (∫ f, C_tilde_x f) from rfl, ← (matrixConjMulCLM H₀).integral_comp_comm hCx_mat_int,
    ← integral_sub hHC_int ((matrixConjMulCLM H₀).integrable_comp hCx_mat_int)]
  have h1u := isUnit_one_sub_of_isHurwitzStable hW; let q₀ := 2 * Real.pi * τ * f₀ * ‖(1 - W)⁻¹‖
  have hH₀ : ‖H₀‖ ≤ ‖(1 - W)⁻¹‖ := (Matrix.toComplex_real _ ▸ Matrix.l2_opNorm_toComplex _).le
  have hpart {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : ∀ f ∈ s, ‖Δ f‖ ≤ c * ‖C_tilde_x f‖)
      : ‖∫ f in s, Δ f‖ ≤ c * ∫ f in s, ‖C_tilde_x f‖ := (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hΔ_int.norm.integrableOn (hCx_mat_int.norm.const_mul c).integrableOn hs
      hc).trans_eq (integral_const_mul _ _))
  refine ((integral_add_compl (s := Set.Icc (-f₀) f₀) measurableSet_Icc hΔ_int) ▸ norm_add_le _
    _).trans (add_le_add (hpart measurableSet_Icc fun f hf ↦ ?_) (hpart measurableSet_Icc.compl
    fun f _ ↦ (norm_sub_le _ _).trans <| (add_le_add (l2_opNorm_mul_mul_conjTranspose_le _
    (hH_le f) (hH_le f)) (l2_opNorm_mul_mul_conjTranspose_le _ hH₀ hH₀)).trans_eq (by ring)))
  have hq_le : 2 * Real.pi * |τ * f| * ‖(1 - W)⁻¹‖ ≤ q₀ := by
    rw [abs_mul, abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_le.2 hf) hτ.le) (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  have hq_lt := hq_le.trans_lt hq₀; have hHf := isUnit_freqResolvent_sub hW τ f
  have hsub : ‖H f - H₀‖ ≤ (q₀ / (1 - q₀)) * ‖(1 - W)⁻¹‖ := (norm_freqTransferMatrix_sub_le_of_lt
    h1u hHf hq_lt).trans (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hq_le
      (sub_pos.2 hq₀) (by linarith)) (norm_nonneg _))
  have h_alg : q₀ / (1 - q₀) * ‖(1 - W)⁻¹‖ * (‖(1 - W)⁻¹‖ / (1 - q₀)) + ‖(1 - W)⁻¹‖ *
      (q₀ / (1 - q₀) * ‖(1 - W)⁻¹‖) = q₀ * (2 - q₀) / (1 - q₀) ^ 2 * ‖(1 - W)⁻¹‖ ^ 2 := by
    have h1q : 1 - q₀ ≠ 0 := (sub_pos.2 hq₀).ne'; dsimp only [q₀] at h1q ⊢; field_simp [h1q]; ring
  exact ((show Δ f = (H f - H₀) * C_tilde_x f * (H f)ᴴ + H₀ * C_tilde_x f * (H f - H₀)ᴴ by
      simp only [Δ, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel) ▸
    norm_add_le _ _).trans ((add_le_add (l2_opNorm_mul_mul_conjTranspose_le _ hsub
      ((norm_freqTransferMatrix_le_of_lt h1u hHf hq_lt).trans (div_le_div₀ (norm_nonneg _) le_rfl
        (sub_pos.2 hq₀) (by linarith))))
      (l2_opNorm_mul_mul_conjTranspose_le _ hH₀ hsub)).trans_eq (by rw [← add_mul, h_alg]))
/-- Quasi-steady covariance matrix `(1 - W)⁻¹ C_x ((1 - W)⁻¹)ᵀ`. -/
noncomputable def quasiSteadyCov (W C_x : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - W)⁻¹ * C_x * ((1 - W)⁻¹)ᵀ
/-- Quasi-steady square-root factor `(1 - W)⁻¹ √C_x`. -/
noncomputable def quasiSteadyFactor (W C_x : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (1 - W)⁻¹ * CFC.sqrt C_x
/-- Factor identity `R * Rᵀ = quasiSteadyCov W C_x` for positive semidefinite `C_x`. -/
theorem quasiSteadyFactor_mul_transpose (W : Matrix (Fin N) (Fin N) ℝ) {C_x : Matrix (Fin N) (Fin N)
    ℝ} (hCx : C_x.PosSemidef) : quasiSteadyFactor W C_x * (quasiSteadyFactor W C_x)ᵀ =
    quasiSteadyCov W C_x := by rw [quasiSteadyFactor, quasiSteadyCov, Matrix.transpose_mul,
  Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt C_x), hCx.sqrt_mul_transpose_sqrt,
  ← Matrix.mul_assoc]
/-- Positive semidefiniteness of `quasiSteadyCov W C_x`. -/
theorem posSemidef_quasiSteadyCov (W : Matrix (Fin N) (Fin N) ℝ) {C_x : Matrix (Fin N) (Fin N) ℝ}
    (hCx : C_x.PosSemidef) : (quasiSteadyCov W C_x).PosSemidef := by
  rw [quasiSteadyCov, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hCx.mul_mul_conjTranspose_same _
private lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace
    ℝ E] [FiniteDimensional ℝ E] {T₁ T₂ : E →ₗ[ℝ] E} (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric)
    (heq : T₁ = T₂) {n : ℕ} (hn : Module.finrank ℝ E = n) (k : Fin n) :
    h₁.eigenvalues hn k = h₂.eigenvalues hn k := by subst heq; rfl
/-- Eigenvalue–singular value identity for `quasiSteadyCov`. -/
theorem eigenvalues₀_quasiSteadyCov_eq_sq_singularValues (W : Matrix (Fin N) (Fin N) ℝ)
    {C_x : Matrix (Fin N) (Fin N) ℝ} (hCx : C_x.PosSemidef) (k : Fin (Fintype.card (Fin N))) :
    (posSemidef_quasiSteadyCov W hCx).isHermitian.eigenvalues₀ k =
      ((quasiSteadyFactor W C_x).toEuclideanLin.singularValues k) ^ 2 := by
  rw [LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (quasiSteadyFactor W C_x).toEuclideanLin finrank_euclideanSpace k.isLt]
  refine isSymmetric_eigenvalues_congr _ _ (Eq.symm ?_) finrank_euclideanSpace k
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp only [Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact congrArg _ (quasiSteadyFactor_mul_transpose W hCx)
private lemma posSemidef_smul_one {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := (show (Real.sqrt v • (1 : Matrix (Fin N)
    (Fin N) ℝ)) * (Real.sqrt v • 1)ᴴ = v • 1 by simp [smul_smul, Real.mul_self_sqrt hv]) ▸
  Matrix.posSemidef_self_mul_conjTranspose _
/-- Positive semidefiniteness of `v • ((1 - W)⁻¹ * ((1 - W)⁻¹)ᵀ)`. -/
theorem posSemidef_isotropic_quasiSteadyCov (W : Matrix (Fin N) (Fin N) ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (v • ((1 - W)⁻¹ * ((1 - W)⁻¹)ᵀ)).PosSemidef := (show quasiSteadyCov W (v • (1 : Matrix (Fin N)
    (Fin N) ℝ)) = v • ((1 - W)⁻¹ * ((1 - W)⁻¹)ᵀ) by rw [quasiSteadyCov, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]) ▸ posSemidef_quasiSteadyCov W (posSemidef_smul_one hv)
/-- Isotropic PC variance formula: `k`-th eigenvalue equals `v / σ_{N - 1 - k}(1 - W)²`. -/
theorem eigenvalues₀_isotropic_quasiSteadyCov (W : Matrix (Fin N) (Fin N) ℝ)
    (hW : IsUnit (1 - W)) {v : ℝ} (hv : 0 ≤ v) (k : Fin (Fintype.card (Fin N))) :
    (posSemidef_isotropic_quasiSteadyCov W hv).isHermitian.eigenvalues₀ k =
      v / ((1 - W).toEuclideanLin.singularValues (N - 1 - k)) ^ 2 := by
  have hsqrt : CFC.sqrt (v • (1 : Matrix (Fin N) (Fin N) ℝ)) = Real.sqrt v • 1 := CFC.sqrt_unique
    (a := v • 1) (b := Real.sqrt v • 1) (by simp [smul_smul, Real.mul_self_sqrt hv])
    (hb := Matrix.nonneg_iff_posSemidef.2 (posSemidef_smul_one (Real.sqrt_nonneg v)))
  have heig : (posSemidef_isotropic_quasiSteadyCov W hv).isHermitian.eigenvalues₀ k =
      (posSemidef_quasiSteadyCov W (posSemidef_smul_one hv)).isHermitian.eigenvalues₀ k :=
    isSymmetric_eigenvalues_congr _ _ (congrArg Matrix.toEuclideanLin (by rw [quasiSteadyCov,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one])) finrank_euclideanSpace k
  have hinv := Matrix.singularValues_inv_apply hW (k.cast (Fintype.card_fin N))
  simp only [Fin.val_rev, Fin.val_cast] at hinv
  rw [heig, eigenvalues₀_quasiSteadyCov_eq_sq_singularValues W (posSemidef_smul_one hv) k,
    show quasiSteadyFactor W (v • (1 : Matrix (Fin N) (Fin N) ℝ)) = Real.sqrt v • (1 - W)⁻¹ by
      rw [quasiSteadyFactor, hsqrt, Matrix.mul_smul, Matrix.mul_one], map_smul,
    LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Real.norm_of_nonneg
    (Real.sqrt_nonneg v), mul_pow, Real.sq_sqrt hv, hinv, inv_pow, ← div_eq_mul_inv,
    show N - (↑k + 1) = N - 1 - ↑k by omega]
end QuasiSteadyAndPC

end Papers.arxiv_2504_13727
