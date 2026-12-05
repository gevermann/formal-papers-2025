module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.CounterexampleModels
public import Papers.arxiv_2512_22697.RemainingAndComparison
public import Papers.arxiv_2512_22697.GaussianIVModel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples for Weight Conditioning, Cross-Conditioning Phase Diagram, and Minimax Scale

This module establishes Counterexamples 4--6 on canonical matrix, compact-SVD, Gaussian
observation-kernel, and minimax-risk carriers (satisfying all standing and stated local
assumptions of `arXiv:2512.22697v1`) under standard Lean axioms:

4. `Papers.arxiv_2512_22697.counterexample_well_conditioned_weights_upper_vs_lower`: upper-order
   `HasWellConditionedWeights` refuting both inequalities of
   Corollary A.1 as $\kappa(W) \to \infty$.
5. `Papers.arxiv_2512_22697.counterexample_bias_var_kappa_without_cca_scale`: PCA-2SLS family
   satisfying Assumptions 6--8 yet refuting both $\kappa(X, W)^2$ regions of Corollary 1.
6. `Papers.arxiv_2512_22697.counterexample_minimax_lb_printed_scale_and_cap`: Gaussian product
   observation kernel refuting both the missing $B^2$ cap ($r_* = 8$) and the numerator
   $\sigma_{\min}(W)^2$ factor ($r \ge 1$) in Theorem 3.

## Source correspondence

Backs Errata entries 4--6 in `README.md#formalization-notes` against `arXiv:2512.22697v1`.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### Private Integral and Identity Singular-Value Helpers -/

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

private theorem singularValue_one_matrix {r : ℕ} (i : Fin r) :
    (1 : Matrix (Fin r) (Fin r) ℝ).singularValue i.1 = 1 := by
  simpa [Matrix.diagonal_one] using
    singularValue_diagonal_of_antitone (r := r) (d := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      antitone_const i

private theorem singularValue_one_zero {r : ℕ} (hr : 1 ≤ r) :
    (1 : Matrix (Fin r) (Fin r) ℝ).singularValue 0 = 1 :=
  singularValue_one_matrix ⟨0, hr⟩

/-! ### 1. Upper-Order vs. Lower-Order Weight Conditioning (Corollary A.1) -/

/-- **Counterexample 4 (`\label{ass:tilting-spectrum}` and `\label{cor:projected-dominated}`)**:
For every universal constant $C > 0$, there exists an explicit system ($n = 4, p = 2, q = 2,
k = 1, \ell = 2$) with weights $A_L = I_2$ and $A_R = \frac{1}{2} \Sigma_* = I_1$ satisfying all
standing assumptions and `HasWellConditionedWeights X W A_L A_R 1` (hence also with constant $2$),
yet violating both dominance inequalities of Corollary A.1. -/
theorem counterexample_well_conditioned_weights_upper_vs_lower (C : ℝ) (hC : 0 < C) :
    ∃ (X H_X W H_W : Matrix (Fin 4) (Fin 2) ℝ) (DX DXhat : Matrix.CompactSVD 4 2 1)
      (DW DWhat : Matrix.CompactSVD 4 2 2) (A_L : Matrix (Fin 2) (Fin 2) ℝ)
      (A_R : Matrix (Fin 1) (Fin 1) ℝ),
      IsLowRankIVPair X W 1 2 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
      HasFullSubspaceOverlap DW.U DX.U ∧
      HasLowNoiseToSignal X H_X W H_W 1 2 (1 / 10) ∧ 0 < nsr X H_X 1 ∧
      (DW.Uᵀ * DX.U).singularValue 0 = 1 ∧ (DWhat.Uᵀ * DXhat.U).singularValue 0 = 1 ∧
      A_L = 1 ∧ A_R = (1 / 2 : ℝ) • Matrix.diagonal DX.s ∧ IsPosDiagWeights A_L A_R ∧
      HasWellConditionedWeights X W A_L A_R 1 ∧ HasWellConditionedWeights X W A_L A_R 2 ∧
      C * weightingBiasMismatchTerm X DX DWhat.U DXhat.U A_L A_R 1 <
        remainingMismatchTerm X W DX DW A_R ∧
      C * weightingBiasNoiseTerm X H_X W H_W DWhat.U DXhat.U A_L A_R 1 <
        remainingNoiseTerm X H_X W H_W DX DW := by
  let M : ℝ := max 2 (10 * Real.sqrt C + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMC : 100 * C < M ^ 2 := by
    have h1 : 10 * Real.sqrt C + 1 ≤ M := le_max_right _ _
    have h2 : (10 * Real.sqrt C) ^ 2 = 100 * C := by rw [mul_pow, Real.sq_sqrt hC.le]; ring
    nlinarith [Real.sqrt_nonneg C]
  let sX : Fin (min 4 2) → ℝ := ![2, 0]
  let sZX : Fin (min 4 2) → ℝ := ![11 / 5, 0]
  let sW : Fin (min 4 2) → ℝ := ![M, 1]
  have hsX_ant : Antitone sX := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [sX] at h ⊢
  have hsZX_ant : Antitone sZX := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [sZX] at h ⊢; norm_num
  have hsW_ant : Antitone sW := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [sW] at h ⊢; linarith
  have hsZX_nn : ∀ i, 0 ≤ sZX i := fun i ↦ by fin_cases i <;> norm_num [sZX]
  have hsW_nn : ∀ i, 0 ≤ sW i := fun i ↦ by fin_cases i <;> simp [sW]; linarith
  let X : Matrix (Fin 4) (Fin 2) ℝ := (diagFullSVD 4 2 sX).eval
  let H_X : Matrix (Fin 4) (Fin 2) ℝ := coordDiagMat 4 2 (fun t ↦ if t = 0 then 1 / 5 else 0)
  let W : Matrix (Fin 4) (Fin 2) ℝ := (diagFullSVD 4 2 sW).eval
  have hZX_eq : X + H_X = (diagFullSVD 4 2 sZX).eval := by
    rw [show X = _ from eval_diagFullSVD 4 2 sX, eval_diagFullSVD, coordDiagMat_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sX, sZX]; norm_num
  let DX : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) sX
  let DXhat : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) sZX
  let DW : Matrix.CompactSVD 4 2 2 := truncDiagSVD 4 2 2 (by decide) sW
  have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD (by decide) hsX_ant
    (fun i ↦ by fin_cases i; norm_num [sX]) (fun j hj ↦ by fin_cases j <;> simp [sX] at hj ⊢)
  have hDW : IsRankCompactSVD DW W := isRankCompactSVD_truncDiagSVD (by decide) hsW_ant
    (fun i ↦ by fin_cases i <;> simp [sW]; linarith) (fun _ hj ↦ by omega)
  have hHX_norm : Matrix.spectralNorm H_X = 1 / 5 := spectralNorm_coordDiagMat_eq (by norm_num)
    (fun t _ ↦ by split_ifs <;> norm_num) (t₀ := 0) (by decide) (by decide) (by norm_num)
  have hX_sv0 : X.singularValue 0 = 2 := by
    simpa [DX, sX] using (hDX.s_eq_singularValue 0).symm
  have hW_sv0 : W.singularValue 0 = M := by
    simpa [DW, sW] using (hDW.s_eq_singularValue 0).symm
  have hW_sv1 : W.singularValue 1 = 1 := by
    simpa [DW, sW] using (hDW.s_eq_singularValue 1).symm
  have hover_mat : DW.Uᵀ * DX.U = coordBasis 2 1 (by decide) := by
    simp only [DW, DX, truncDiagSVD_U]
    exact coordBasis_overlap (by decide) (by decide) (by decide)
  have hover_hat : DW.Uᵀ * DXhat.U = coordBasis 2 1 (by decide) := by
    simp only [DW, DXhat, truncDiagSVD_U]
    exact coordBasis_overlap (by decide) (by decide) (by decide)
  obtain ⟨hrk_cb, hsv_cb⟩ := coordBasis_rank_and_sv (by decide : 1 ≤ 2)
  have hsv_cb0 : (coordBasis 2 1 (by decide)).singularValue 0 = 1 := hsv_cb 0
  let A_L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A_R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • Matrix.diagonal DX.s
  have hAR_one : A_R = 1 := by ext i j; fin_cases i; fin_cases j; simp [A_R, DX, sX]
  have hAL_sv0 : A_L.singularValue 0 = 1 := singularValue_one_matrix (0 : Fin 2)
  have hAL_sv1 : A_L.singularValue 1 = 1 := singularValue_one_matrix (1 : Fin 2)
  have hAR_sv0 : A_R.singularValue 0 = 1 := hAR_one ▸ singularValue_one_matrix (0 : Fin 1)
  have hAL_norm : Matrix.spectralNorm A_L = 1 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, hAL_sv0]
  have hdiff_norm : Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) = 1 := by
    have heq : Matrix.diagonal DX.s - A_R = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [hAR_one, DX, sX]; ring
    rw [heq, ← Matrix.singularValue_zero_eq_spectralNorm, singularValue_one_zero (le_refl 1)]
  have hnsrX : nsr X H_X 1 = 1 / 100 := by rw [nsr_def, hHX_norm, hX_sv0]; norm_num
  have hnsrW : nsr W 0 2 = 0 := by
    rw [nsr_def, Matrix.spectralNorm_zero, zero_div, zero_pow two_ne_zero]
  have hw_mis : weightingBiasMismatchTerm X DX DW.U DXhat.U A_L A_R 1 = 1 := by
    rw [weightingBiasMismatchTerm_def]
    change (Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
      (1 ^ 2 * (DW.Uᵀ * DXhat.U).singularValue 0 ^ 2 * A_L.singularValue 1 ^ 2 *
        A_R.singularValue 0 ^ 2) = 1
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - A_L = 0 from sub_self 1, Matrix.spectralNorm_zero,
      hAL_norm, hdiff_norm, hover_hat, hsv_cb0, hAL_sv1, hAR_sv0]; norm_num
  have hr_mis : remainingMismatchTerm X W DX DW A_R = M ^ 2 / 4 := by
    rw [remainingMismatchTerm_def, genCondNum_def, hW_sv0, hX_sv0, hdiff_norm, hW_sv1, hover_mat]
    simp only [Nat.sub_self, hsv_cb0]; ring
  have hw_noise : weightingBiasNoiseTerm X H_X W 0 DW.U DXhat.U A_L A_R 1 = 1 / 25 := by
    rw [weightingBiasNoiseTerm_def]
    change (Matrix.spectralNorm A_L ^ 2 * (nsr X H_X 1 + nsr W 0 2) * X.singularValue 0 ^ 2) /
      (1 ^ 2 * (DW.Uᵀ * DXhat.U).singularValue 0 ^ 2 * A_L.singularValue 1 ^ 2 *
        A_R.singularValue 0 ^ 2) = 1 / 25
    rw [hAL_norm, hnsrX, hnsrW, hX_sv0, hover_hat, hsv_cb0, hAL_sv1, hAR_sv0]; norm_num
  have hr_noise : remainingNoiseTerm X H_X W 0 DX DW = M ^ 2 / 100 := by
    rw [remainingNoiseTerm_def, condNum_def, condNum_def, hW_sv0, hW_sv1, hX_sv0, hover_mat,
      hnsrW, hnsrX]
    simp only [Nat.sub_self, hsv_cb0]; ring
  refine ⟨X, H_X, W, 0, DX, DXhat, DW, DW, A_L, A_R,
    isLowRankIVPair_iff.mpr ⟨le_refl 1, by decide, by decide, by decide, hDX.rank_eq, hDW.rank_eq⟩,
    hDX, hDW, hZX_eq ▸ isTruncatedCompactSVD_truncDiagSVD (by decide) hsZX_nn hsZX_ant,
    (add_zero W).symm ▸ isTruncatedCompactSVD_truncDiagSVD (m := 4) (d := 2) (r := 2) (by decide)
      hsW_nn hsW_ant,
    hasFullSubspaceOverlap_iff.mpr (hover_mat ▸ hrk_cb),
    by rw [hasLowNoiseToSignal_iff, hHX_norm, Matrix.spectralNorm_zero, hX_sv0, hW_sv1]; norm_num,
    by rw [hnsrX]; norm_num, by rw [hover_mat, hsv_cb0],
    by rw [hover_hat, hsv_cb0], rfl, rfl,
    isPosDiagWeights_iff.mpr ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Matrix.diagonal_one.symm⟩,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, hAR_one.trans Matrix.diagonal_one.symm⟩⟩,
    by rw [hasWellConditionedWeights_iff, condNum_def, condNum_def, hAL_sv0, hAL_sv1, hAR_sv0,
         hW_sv0, hW_sv1, hX_sv0]; exact ⟨zero_lt_one, by linarith⟩,
    by rw [hasWellConditionedWeights_iff, condNum_def, condNum_def, hAL_sv0, hAL_sv1, hAR_sv0,
         hW_sv0, hW_sv1, hX_sv0]; exact ⟨by norm_num, by linarith⟩,
    by rw [hw_mis, hr_mis]; linarith, by rw [hw_noise, hr_noise]; linarith⟩

/-! ### 2. Cross-Conditioning Scale Without CCA Weight Normalization (Corollary 1) -/

private theorem pca_scale_family_props {sX sW : ℝ} (hsX : 0 < sX) (hsW : 0 < sW) :
    let sXv : Fin (min 4 2) → ℝ := ![sX, 0]
    let sZXv : Fin (min 4 2) → ℝ := ![sX, sX / 4]
    let sWv : Fin (min 4 2) → ℝ := ![sW, 0]
    let X : Matrix (Fin 4) (Fin 2) ℝ := (diagFullSVD 4 2 sXv).eval
    let H_X : Matrix (Fin 4) (Fin 2) ℝ := coordDiagMat 4 2 (fun t ↦ if t = 1 then sX / 4 else 0)
    let W : Matrix (Fin 4) (Fin 2) ℝ := (diagFullSVD 4 2 sWv).eval
    let DX : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) sXv
    let DXhat : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) sZXv
    let DW : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) sWv
    let A_L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal DXhat.s
    IsLowRankIVPair X W 1 1 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DW (W + 0) ∧
      HasFullSubspaceOverlap DW.U DX.U ∧ HasLowNoiseToSignal X H_X W 0 1 1 (1 / 4) ∧
      IsPosDiagWeights A_L A_R ∧ HasWellConditionedWeights X W A_L A_R 1 ∧
      HasDominantWeightConditioning X W A_L A_R 1 1 ∧
      HasLowCovariateNoiseRatio X H_X W 0 A_R 1 1 ∧
      HasLimitedWeightingBias X DX A_L A_R 0 ∧
      (weightedCorr DW.U DXhat.U A_L A_R).rank = 1 ∧
      nsr X H_X 1 + nsr W 0 1 = 1 / 16 ∧
      genCondNum X W 1 ^ 2 = (sX / sW) ^ 2 ∧
      weightingBiasTerm X H_X W 0 DX DW.U DXhat.U A_L A_R 1 = 1 / 16 ∧
      varianceBoundTerm DW.U DXhat.U A_L A_R 2 1 1 = 4 / sX ^ 2 := by
  intro sXv sZXv sWv X H_X W DX DXhat DW A_L A_R
  have hsX_ant : Antitone sXv := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [sXv] at h ⊢; linarith
  have hsZX_ant : Antitone sZXv := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [sZXv] at h ⊢; linarith
  have hsW_ant : Antitone sWv := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [sWv] at h ⊢; linarith
  have hsZX_nn : ∀ i, 0 ≤ sZXv i := fun i ↦ by fin_cases i <;> dsimp [sZXv] <;> positivity
  have hsW_nn : ∀ i, 0 ≤ sWv i := fun i ↦ by fin_cases i <;> dsimp [sWv] <;> positivity
  have hZX_eq : X + H_X = (diagFullSVD 4 2 sZXv).eval := by
    rw [show X = _ from eval_diagFullSVD 4 2 sXv, eval_diagFullSVD, coordDiagMat_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sXv, sZXv]
  have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD (by decide) hsX_ant
    (fun i ↦ by fin_cases i; simpa [sXv] using hsX)
    (fun j hj ↦ by fin_cases j <;> simp [sXv] at hj ⊢)
  have hDW : IsRankCompactSVD DW W := isRankCompactSVD_truncDiagSVD (by decide) hsW_ant
    (fun i ↦ by fin_cases i; simpa [sWv] using hsW)
    (fun j hj ↦ by fin_cases j <;> simp [sWv] at hj ⊢)
  have hHX_norm : Matrix.spectralNorm H_X = sX / 4 :=
    spectralNorm_coordDiagMat_eq (by positivity)
      (fun t _ ↦ by
        split_ifs
        · rw [abs_of_pos (by positivity : (0 : ℝ) < sX / 4)]
        · rw [abs_zero]; positivity)
      (t₀ := 1) (by decide) (by decide) (by simp [abs_of_pos (show (0 : ℝ) < sX / 4 by positivity)])
  have hX_sv0 : X.singularValue 0 = sX := by
    simpa [DX, sXv] using (hDX.s_eq_singularValue 0).symm
  have hW_sv0 : W.singularValue 0 = sW := by
    simpa [DW, sWv] using (hDW.s_eq_singularValue 0).symm
  have hUtU : DW.Uᵀ * DX.U = 1 := by
    simp only [DW, DX, truncDiagSVD_U]
    exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
  have hUtU_hat : DW.Uᵀ * DXhat.U = 1 := by
    simp only [DW, DXhat, truncDiagSVD_U]
    exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
  have hDXhat_s : DXhat.s = DX.s := by ext i; fin_cases i; simp [DXhat, DX, sZXv, sXv]
  have hAR_sv0 : A_R.singularValue 0 = sX := by
    simpa [A_R, DXhat, sZXv] using
      singularValue_diagonal_of_antitone (r := 1) (d := DXhat.s)
        (fun i ↦ by fin_cases i; simp [DXhat, sZXv, hsX.le])
        (fun a b _ ↦ by fin_cases a; fin_cases b; simp [DXhat, sZXv]) 0
  have hAL_sv0 : A_L.singularValue 0 = 1 := singularValue_one_matrix (0 : Fin 1)
  have hAL_norm : Matrix.spectralNorm A_L = 1 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, hAL_sv0]
  have hnsrX : nsr X H_X 1 = 1 / 16 := by
    rw [nsr_def, hHX_norm, hX_sv0]; field_simp [hsX.ne']; ring
  have hnsrW : nsr W 0 1 = 0 := by
    rw [nsr_def, Matrix.spectralNorm_zero, zero_div, zero_pow two_ne_zero]
  have hΔ : weightedCorr DW.U DXhat.U A_L A_R = Matrix.diagonal (fun _ : Fin 1 ↦ sX) := by
    rw [weightedCorr_def, Matrix.one_mul, hUtU_hat, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp [A_R, DXhat, sZXv]
  have hdiff_zero : Matrix.diagonal DX.s - A_R = 0 := by dsimp only [A_R]; rw [hDXhat_s, sub_self]
  refine ⟨isLowRankIVPair_iff.mpr ⟨le_refl 1, le_refl 1, by decide, by decide,
      hDX.rank_eq, hDW.rank_eq⟩,
    hDX, hDW, hZX_eq ▸ isTruncatedCompactSVD_truncDiagSVD (by decide) hsZX_nn hsZX_ant,
    (add_zero W).symm ▸ isTruncatedCompactSVD_truncDiagSVD (m := 4) (d := 2) (r := 1) (by decide)
      hsW_nn hsW_ant,
    by rw [hasFullSubspaceOverlap_iff, hUtU, Matrix.rank_one, Fintype.card_fin],
    by rw [hasLowNoiseToSignal_iff, hHX_norm, Matrix.spectralNorm_zero, hX_sv0, hW_sv0]
       exact ⟨by norm_num, by linarith, by positivity⟩,
    isPosDiagWeights_iff.mpr ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Matrix.diagonal_one.symm⟩,
      ⟨DXhat.s, fun i ↦ by fin_cases i; simp [DXhat, sZXv, hsX], rfl⟩⟩,
    by rw [hasWellConditionedWeights_iff, condNum_def, condNum_def, hAL_sv0, hAR_sv0,
         hW_sv0, hX_sv0]
       exact ⟨zero_lt_one, by rw [div_self hsW.ne']; linarith⟩,
    by rw [hasDominantWeightConditioning_iff, condNum_def, condNum_def, hAL_sv0, hAR_sv0, hW_sv0,
         hX_sv0]
       exact ⟨zero_lt_one, zero_lt_one, by rw [div_self hsW.ne']; field_simp [hsX.ne']; linarith⟩,
    by rw [hasLowCovariateNoiseRatio_iff, hnsrX, hnsrW, hAR_sv0, hX_sv0, div_self hsX.ne']
       exact ⟨zero_lt_one, by norm_num, by norm_num⟩,
    by rw [hasLimitedWeightingBias_iff, hdiff_zero]; dsimp only [A_L]; simp,
    hΔ ▸ rank_diagonal_one_pos hsX,
    by rw [hnsrX, hnsrW, add_zero],
    by rw [genCondNum_def, hX_sv0, hW_sv0],
    by rw [weightingBiasTerm_eq_div, hdiff_zero, hUtU_hat, hAL_norm, hnsrX, hnsrW, hX_sv0]
       have hAL1 : 1 - A_L = 0 := sub_self 1
       rw [hAL1, Matrix.spectralNorm_zero]
       simp only [Nat.sub_self, singularValue_one_zero (le_refl 1), hAL_sv0, hAR_sv0]
       field_simp [hsX.ne']; ring,
    by rw [varianceBoundTerm_def, hUtU_hat]
       simp only [Nat.sub_self, Nat.cast_one, singularValue_one_zero (le_refl 1), hAL_sv0, hAR_sv0]
       ring⟩

/-- **Counterexample 5**:
For every pair of candidate universal constants $C_{\mathrm{reg}}, C_{\mathrm{dom}} > 0$, there
exist PCA-2SLS instances ($A_L = I_1$, $A_R = \Sigma_1$, $\bar\sigma = 2$, $r = 1$) satisfying all
standing assumptions and Assumptions 6--8 (`HasWellConditionedWeights`,
`HasDominantWeightConditioning`, `HasLowCovariateNoiseRatio`, `HasLimitedWeightingBias`) that
refute both the printed bias-dominated region and the printed variance-dominated region of
Corollary 1 when stated via $\kappa(X, W)^2$. -/
theorem counterexample_bias_var_kappa_without_cca_scale (C_reg C_dom : ℝ)
    (hC_reg : 0 < C_reg) (hC_dom : 0 < C_dom) :
    (∃ (X H_X W H_W : Matrix (Fin 4) (Fin 2) ℝ) (DX DW DXhat DWhat : Matrix.CompactSVD 4 2 1)
        (A_L A_R : Matrix (Fin 1) (Fin 1) ℝ),
        IsLowRankIVPair X W 1 1 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
        IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
        HasFullSubspaceOverlap DW.U DX.U ∧ HasLowNoiseToSignal X H_X W H_W 1 1 (1 / 4) ∧
        A_L = 1 ∧ A_R = Matrix.diagonal DXhat.s ∧ IsPosDiagWeights A_L A_R ∧
        HasWellConditionedWeights X W A_L A_R 1 ∧ HasDominantWeightConditioning X W A_L A_R 1 1 ∧
        HasLowCovariateNoiseRatio X H_X W H_W A_R 1 1 ∧ HasLimitedWeightingBias X DX A_L A_R 0 ∧
        (weightedCorr DWhat.U DXhat.U A_L A_R).rank = 1 ∧
        C_reg * (2 ^ 2 * 1 / genCondNum X W 1 ^ 2) ≤ nsr X H_X 1 + nsr W H_W 1 ∧
        C_dom * weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R 1 <
          varianceBoundTerm DWhat.U DXhat.U A_L A_R 2 1 1) ∧
    (∃ (X H_X W H_W : Matrix (Fin 4) (Fin 2) ℝ) (DX DW DXhat DWhat : Matrix.CompactSVD 4 2 1)
        (A_L A_R : Matrix (Fin 1) (Fin 1) ℝ),
        IsLowRankIVPair X W 1 1 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
        IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
        HasFullSubspaceOverlap DW.U DX.U ∧ HasLowNoiseToSignal X H_X W H_W 1 1 (1 / 4) ∧
        A_L = 1 ∧ A_R = Matrix.diagonal DXhat.s ∧ IsPosDiagWeights A_L A_R ∧
        HasWellConditionedWeights X W A_L A_R 1 ∧ HasDominantWeightConditioning X W A_L A_R 1 1 ∧
        HasLowCovariateNoiseRatio X H_X W H_W A_R 1 1 ∧ HasLimitedWeightingBias X DX A_L A_R 0 ∧
        (weightedCorr DWhat.U DXhat.U A_L A_R).rank = 1 ∧
        nsr X H_X 1 + nsr W H_W 1 ≤ C_reg * ((2 ^ 2 * 1 - 1) / genCondNum X W 1 ^ 2) ∧
        C_dom * varianceBoundTerm DWhat.U DXhat.U A_L A_R 2 1 1 <
          weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R 1) := by
  constructor
  · let d1 : ℝ := Real.sqrt C_dom + 1
    let r1 : ℝ := 8 * Real.sqrt C_reg + 1
    have hd1 : 0 < d1 := by positivity
    have hr1 : 0 < r1 := by positivity
    let sX : ℝ := 1 / d1
    let sW : ℝ := sX / r1
    have hsX : 0 < sX := by positivity
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hnsr, hkap, hwb, hvb⟩ :=
      pca_scale_family_props hsX (by positivity : 0 < sW)
    refine ⟨_, _, _, 0, _, _, _, _, 1, _, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, h8, h9, h10,
      h11, h12, h13, ?_, ?_⟩
    · rw [hnsr, hkap, show sX / sW = r1 by dsimp [sW]; field_simp [hsX.ne', hr1.ne']]
      have hr_sq : 64 * C_reg < r1 ^ 2 := by
        dsimp [r1]
        have hsq : (8 * Real.sqrt C_reg) ^ 2 = 64 * C_reg := by
          rw [mul_pow, Real.sq_sqrt hC_reg.le]; ring
        nlinarith [Real.sqrt_nonneg C_reg]
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hr1)]; linarith
    · rw [hwb, hvb, show 4 / sX ^ 2 = 4 * d1 ^ 2 by dsimp [sX]; field_simp [hd1.ne']]
      have hd_sq : C_dom < d1 ^ 2 := by
        dsimp [d1]; linarith [Real.sq_sqrt hC_dom.le, Real.sqrt_nonneg C_dom]
      linarith
  · let sX : ℝ := 8 * Real.sqrt C_dom + 8
    let r2 : ℝ := 1 / Real.sqrt C_reg + 1
    have hsX : 0 < sX := by positivity
    have hr2 : 0 < r2 := by positivity
    let sW : ℝ := sX * r2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hnsr, hkap, hwb, hvb⟩ :=
      pca_scale_family_props hsX (by positivity : 0 < sW)
    refine ⟨_, _, _, 0, _, _, _, _, 1, _, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, h8, h9, h10,
      h11, h12, h13, ?_, ?_⟩
    · rw [hnsr, hkap, show (2 ^ 2 * 1 - 1) / (sX / sW) ^ 2 = 3 * r2 ^ 2 by
        dsimp [sW]; field_simp [hsX.ne', hr2.ne']; ring]
      have hprod : 1 ≤ C_reg * r2 ^ 2 := by
        have hge : 1 / Real.sqrt C_reg ≤ r2 := by dsimp [r2]; linarith
        have hsq := pow_le_pow_left₀ (by positivity) hge 2
        rw [div_pow, one_pow, Real.sq_sqrt hC_reg.le] at hsq
        have hm := mul_le_mul_of_nonneg_left hsq hC_reg.le
        rwa [mul_div_cancel₀ _ hC_reg.ne'] at hm
      linarith
    · rw [hwb, hvb]
      have hsX_sq : 64 * C_dom < sX ^ 2 := by
        dsimp [sX]
        have hsq : (8 * Real.sqrt C_dom) ^ 2 = 64 * C_dom := by
          rw [mul_pow, Real.sq_sqrt hC_dom.le]; ring
        nlinarith [Real.sqrt_nonneg C_dom]
      rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hsX)]; linarith

/-! ### 3. Gaussian Minimax Risk Cap and Covariate-vs.-Instrument Scale (Theorem 3) -/

/-- **Counterexample 6 (Theorem `\label{thm:minimax-lb}`, `5_lower.tex:20-36`)**:
On the Gaussian product observation model $(Y, Z_X, Z_W)$ (`A_proofs.tex:467-472`), for every
universal constant $C > 0$:
1. Over the bounded parameter ball $\{\beta \in \mathbb{R}^8 : \|\beta\|_2 \le B\}$ ($r_* = 8$,
   satisfying `HasRankAtLeastEight` and Remark 1's low-rank condition), `minimaxRisk` is at most
   $B^2$, whereas $C$ times the printed lower bound exceeds $B^2$ as $\sigma_\varepsilon$ grows.
2. Over unbounded $\beta \in \mathbb{R}^r$ ($r \ge 1$, $n = 2r, p = q = k = \ell = r$),
   `minimaxRisk` is at most $r \sigma_\varepsilon^2 / \sigma_1(X)^2$, whereas rescaling $W$ makes
   $C$ times the printed lower bound strictly exceed $r \sigma_\varepsilon^2 / \sigma_1(X)^2$. -/
theorem counterexample_minimax_lb_printed_scale_and_cap (C : ℝ) (hC : 0 < C) :
    (∀ (B : ℝ), 0 < B →
      ∃ (X W : Matrix (Fin 16) (Fin 8) ℝ) (DX DW : Matrix.CompactSVD 16 8 8) (σ_ε σ_X σ_W : ℝ)
        (P : Kernel {β : EuclideanSpace ℝ (Fin 8) // ‖β‖ ≤ B}
          ((Fin 16 ⊕ (Fin 16 × Fin 8) ⊕ (Fin 16 × Fin 8)) → ℝ)) (_ : IsMarkovKernel P),
        0 < σ_ε ∧ 0 < σ_X ∧ 0 < σ_W ∧
        (∀ θ, P θ = Measure.pi fun idx ↦ match idx with
          | Sum.inl i => gaussianReal ((X.toEuclideanLin θ.1).ofLp i) (Real.toNNReal (σ_ε ^ 2))
          | Sum.inr (Sum.inl (i, j)) => gaussianReal (X i j) (Real.toNNReal (σ_X ^ 2))
          | Sum.inr (Sum.inr (i, l)) => gaussianReal (W i l) (Real.toNNReal (σ_W ^ 2))) ∧
        IsLowRankIVPair X W 8 8 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
        HasFullSubspaceOverlap DW.U DX.U ∧ HasRankAtLeastEight DX DW ∧
        (∀ θ : {β : EuclideanSpace ℝ (Fin 8) // ‖β‖ ≤ B},
          IsBoundedMinNormTarget X θ.1 θ.1 B) ∧
        0 < (DW.Uᵀ * DX.U).singularValue 0 ^ 2 - 8 * σ_X ^ 2 * W.singularValue 7 ^ 2 / 8 ∧
        minimaxRisk (fun θ (y : EuclideanSpace ℝ (Fin 8)) ↦ ENNReal.ofReal (‖y - θ.1‖ ^ 2)) P ≤
          ENNReal.ofReal (B ^ 2) ∧
        ENNReal.ofReal (B ^ 2) <
          ENNReal.ofReal (C * max
            ((σ_ε ^ 2 * 8 * W.singularValue 7 ^ 2) /
              ((DW.Uᵀ * DX.U).singularValue 0 ^ 2 - 8 * σ_X ^ 2 * W.singularValue 7 ^ 2 / 8))
            ((σ_ε ^ 2 * 8 * W.singularValue 7 ^ 2) / (DW.Uᵀ * DX.U).singularValue 0 ^ 2))) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (σ_ε : ℝ), 0 < σ_ε →
      ∃ (X W : Matrix (Fin (2 * r)) (Fin r) ℝ) (DX DW : Matrix.CompactSVD (2 * r) r r)
        (σ_X σ_W : ℝ) (P : Kernel (EuclideanSpace ℝ (Fin r))
          ((Fin (2 * r) ⊕ (Fin (2 * r) × Fin r) ⊕ (Fin (2 * r) × Fin r)) → ℝ))
        (_ : IsMarkovKernel P),
        0 < σ_X ∧ 0 < σ_W ∧
        (∀ β, P β = Measure.pi fun idx ↦ match idx with
          | Sum.inl i => gaussianReal ((X.toEuclideanLin β).ofLp i) (Real.toNNReal (σ_ε ^ 2))
          | Sum.inr (Sum.inl (i, j)) => gaussianReal (X i j) (Real.toNNReal (σ_X ^ 2))
          | Sum.inr (Sum.inr (i, l)) => gaussianReal (W i l) (Real.toNNReal (σ_W ^ 2))) ∧
        IsLowRankIVPair X W r r ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
        HasFullSubspaceOverlap DW.U DX.U ∧ (oracleWeightedCorr DX DW).rank = r ∧
        (8 ≤ r → HasRankAtLeastEight DX DW) ∧
        0 < (DW.Uᵀ * DX.U).singularValue 0 ^ 2 -
            (r : ℝ) * σ_X ^ 2 * W.singularValue (r - 1) ^ 2 / 8 ∧
        minimaxRisk (fun β (y : EuclideanSpace ℝ (Fin r)) ↦ ENNReal.ofReal (‖y - β‖ ^ 2)) P ≤
          ENNReal.ofReal ((r : ℝ) * σ_ε ^ 2 / X.singularValue 0 ^ 2) ∧
        ENNReal.ofReal ((r : ℝ) * σ_ε ^ 2 / X.singularValue 0 ^ 2) <
          ENNReal.ofReal (C * max
            ((σ_ε ^ 2 * (r : ℝ) * W.singularValue (r - 1) ^ 2) /
              ((DW.Uᵀ * DX.U).singularValue 0 ^ 2 -
                (r : ℝ) * σ_X ^ 2 * W.singularValue (r - 1) ^ 2 / 8))
            ((σ_ε ^ 2 * (r : ℝ) * W.singularValue (r - 1) ^ 2) /
              (DW.Uᵀ * DX.U).singularValue 0 ^ 2))) := by
  constructor
  · intro B hB
    let s1 : Fin (min 16 8) → ℝ := fun _ ↦ 1
    let X : Matrix (Fin 16) (Fin 8) ℝ := (diagFullSVD 16 8 s1).eval
    let DX : Matrix.CompactSVD 16 8 8 := truncDiagSVD 16 8 8 (by decide) s1
    have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD (by decide) antitone_const
      (fun _ ↦ zero_lt_one) (fun _ hj ↦ by omega)
    have hUtU : DX.Uᵀ * DX.U = 1 := by
      simp only [DX, truncDiagSVD_U]
      exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
    have hover : HasFullSubspaceOverlap DX.U DX.U := by
      rw [hasFullSubspaceOverlap_iff, hUtU, Matrix.rank_one, Fintype.card_fin]
    have hor_rk : (oracleWeightedCorr DX DX).rank = 8 := oracleWeightedCorr_rank_eq DX hDX hover
    have hW_sv7 : X.singularValue 7 = 1 := by
      simpa [DX, s1] using (hDX.s_eq_singularValue 7).symm
    have hov_sv0 : (DX.Uᵀ * DX.U).singularValue 0 = 1 :=
      hUtU ▸ singularValue_one_matrix (0 : Fin 8)
    let σ_ε : ℝ := Real.sqrt (B ^ 2 / C + 1)
    have hσ_ε : 0 < σ_ε := Real.sqrt_pos.mpr (by positivity)
    let f1 : {β : EuclideanSpace ℝ (Fin 8) // ‖β‖ ≤ B} →
        Matrix (Fin 16) (Fin 8) ℝ × EuclideanSpace ℝ (Fin 8) := fun θ ↦ (X, θ.1)
    let P := (exogenousGaussianIVKernel X σ_ε (1 / 2) 1).comap f1
      (measurable_const.prodMk measurable_subtype_coe)
    let ℓ : {β : EuclideanSpace ℝ (Fin 8) // ‖β‖ ≤ B} → EuclideanSpace ℝ (Fin 8) → ℝ≥0∞ :=
      fun θ y ↦ ENNReal.ofReal (‖y - θ.1‖ ^ 2)
    let κ₀ : Kernel (ObsIdx 16 8 8 → ℝ) (EuclideanSpace ℝ (Fin 8)) :=
      Kernel.const _ (Measure.dirac 0)
    have hrisk : minimaxRisk ℓ P ≤ ENNReal.ofReal (B ^ 2) := by
      refine (minimaxRisk_le_iSup_estimatorRisk ℓ P κ₀).trans (iSup_le fun θ ↦ ?_)
      rw [estimatorRisk_def, Kernel.const_comp', Kernel.const_apply, lintegral_dirac]
      simp only [ℓ, zero_sub, norm_neg]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) θ.2 2)
    have hmin_norm : ∀ θ : {β : EuclideanSpace ℝ (Fin 8) // ‖β‖ ≤ B},
        IsBoundedMinNormTarget X θ.1 θ.1 B := fun θ ↦ by
      rw [isBoundedMinNormTarget_iff]
      refine ⟨rfl, fun β hXβ ↦ ?_, hB, θ.2⟩
      have heq : β = θ.1 := by
        ext j
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 16) ↦ v.ofLp ⟨j.1, by omega⟩) hXβ
        change (X *ᵥ β.ofLp) ⟨j.1, by omega⟩ = (X *ᵥ θ.1.ofLp) ⟨j.1, by omega⟩ at hj
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single j] at hj
        · simpa [X, eval_diagFullSVD, s1, j.2] using hj
        · intro a _ ha; simp [X, eval_diagFullSVD, Fin.ext_iff.not.mp ha.symm]
        · simp
        · intro a _ ha; simp [X, eval_diagFullSVD, Fin.ext_iff.not.mp ha.symm]
        · simp
      rw [heq]
    refine ⟨X, X, DX, DX, σ_ε, 1 / 2, 1, P, inferInstance, hσ_ε, by norm_num, zero_lt_one,
      fun θ ↦ by
        rw [Kernel.comap_apply, exogenousGaussianIVKernel_apply, exogenousGaussianIVMeasure_def,
          gaussianIVMeasure_def]
        dsimp only [f1]
        congr 1; ext idx; rcases idx with i | ⟨i, j⟩ | ⟨i, l⟩ <;> simp,
      isLowRankIVPair_iff.mpr ⟨by decide, le_refl 8, by decide, by decide,
        hDX.rank_eq, hDX.rank_eq⟩,
      hDX, hDX, hover, hasRankAtLeastEight_iff.mpr hor_rk.ge, hmin_norm,
      by rw [hov_sv0, hW_sv7]; norm_num, hrisk, ?_⟩
    refine ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr ?_
    rw [hov_sv0, hW_sv7]
    have hσε_sq : σ_ε ^ 2 = B ^ 2 / C + 1 := Real.sq_sqrt (by positivity)
    have hle_max : σ_ε ^ 2 * 8 ≤ max ((σ_ε ^ 2 * 8 * 1 ^ 2) / (1 ^ 2 - 8 * (1 / 2) ^ 2 * 1 ^ 2 / 8))
        ((σ_ε ^ 2 * 8 * 1 ^ 2) / 1 ^ 2) := le_trans (by norm_num) (le_max_right _ _)
    have h1 : B ^ 2 < C * (σ_ε ^ 2 * 8) := by
      have hmul : C * (σ_ε ^ 2 * 8) = 8 * B ^ 2 + 8 * C := by
        rw [hσε_sq]; field_simp [hC.ne']
      nlinarith [sq_nonneg B]
    exact h1.trans_le (mul_le_mul_of_nonneg_left hle_max hC.le)
  · intro r hr σ_ε hσ_ε
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hmin_eq : min (2 * r) r = r := min_eq_right (by omega)
    have hr_min : r ≤ min (2 * r) r := hmin_eq.ge
    let M : ℝ := Real.sqrt (1 / C) + 1
    have hM_pos : 0 < M := by positivity
    let s1 : Fin (min (2 * r) r) → ℝ := fun _ ↦ 1
    let sM : Fin (min (2 * r) r) → ℝ := fun _ ↦ M
    let X : Matrix (Fin (2 * r)) (Fin r) ℝ := (diagFullSVD (2 * r) r s1).eval
    let W : Matrix (Fin (2 * r)) (Fin r) ℝ := (diagFullSVD (2 * r) r sM).eval
    let DX : Matrix.CompactSVD (2 * r) r r := truncDiagSVD (2 * r) r r hr_min s1
    let DW : Matrix.CompactSVD (2 * r) r r := truncDiagSVD (2 * r) r r hr_min sM
    have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD hr_min antitone_const
      (fun _ ↦ zero_lt_one) (fun _ hj ↦ by omega)
    have hDW : IsRankCompactSVD DW W := isRankCompactSVD_truncDiagSVD hr_min antitone_const
      (fun _ ↦ hM_pos) (fun _ hj ↦ by omega)
    have hUtU : DW.Uᵀ * DX.U = 1 := by
      simp only [DW, DX, truncDiagSVD_U]
      exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
    have hover : HasFullSubspaceOverlap DW.U DX.U := by
      rw [hasFullSubspaceOverlap_iff, hUtU, Matrix.rank_one, Fintype.card_fin]
    have hor_rk : (oracleWeightedCorr DX DW).rank = r := oracleWeightedCorr_rank_eq DW hDX hover
    have hX_sv0 : X.singularValue 0 = 1 := by
      simpa [DX, s1] using (hDX.s_eq_singularValue ⟨0, by omega⟩).symm
    have hW_svr : W.singularValue (r - 1) = M := by
      simpa [DW, sM] using (hDW.s_eq_singularValue ⟨r - 1, by omega⟩).symm
    have hov_sv0 : (DW.Uᵀ * DX.U).singularValue 0 = 1 := hUtU ▸ singularValue_one_zero hr
    let σ_X : ℝ := 1 / (2 * M * Real.sqrt r)
    have hσ_X : 0 < σ_X := by positivity
    let f2 : EuclideanSpace ℝ (Fin r) →
        Matrix (Fin (2 * r)) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) := fun β ↦ (X, β)
    let P := (exogenousGaussianIVKernel W σ_ε σ_X 1).comap f2
      (measurable_const.prodMk measurable_id)
    let f_est : (ObsIdx (2 * r) r r → ℝ) → EuclideanSpace ℝ (Fin r) :=
      fun ω ↦ WithLp.toLp 2 (fun j : Fin r ↦ ω (Sum.inl ⟨j.1, by omega⟩))
    have hf_meas : Measurable f_est :=
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp
        (continuous_pi fun j ↦
          continuous_apply (Sum.inl (⟨j.1, by omega⟩ : Fin (2 * r)))).measurable
    let κ_ols : Kernel (ObsIdx (2 * r) r r → ℝ) (EuclideanSpace ℝ (Fin r)) :=
      Kernel.deterministic f_est hf_meas
    let ℓ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) → ℝ≥0∞ :=
      fun β y ↦ ENNReal.ofReal (‖y - β‖ ^ 2)
    have hrisk : minimaxRisk ℓ P ≤ ENNReal.ofReal ((r : ℝ) * σ_ε ^ 2 / X.singularValue 0 ^ 2) := by
      rw [hX_sv0, one_pow, div_one]
      refine (minimaxRisk_le_iSup_estimatorRisk ℓ P κ_ols).trans (iSup_le fun β ↦ ?_)
      have hmeas_ℓ : Measurable (ℓ β) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_id.sub continuous_const).norm).pow 2).measurable
      rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf_meas,
        lintegral_map hmeas_ℓ hf_meas, Kernel.comap_apply, exogenousGaussianIVKernel_apply,
        exogenousGaussianIVMeasure_def, gaussianIVMeasure_def]
      dsimp only [f2]
      let μ := fun idx : ObsIdx (2 * r) r r ↦
        gaussianReal (gaussianIVMean X W (X.toEuclideanLin β) idx) (gaussianIVVar σ_ε σ_X 1 idx)
      have hnorm_eq : ∀ ω : ObsIdx (2 * r) r r → ℝ,
          ‖f_est ω - β‖ ^ 2 = ∑ j : Fin r, (ω (Sum.inl ⟨j.1, by omega⟩) - β.ofLp j) ^ 2 :=
        fun ω ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [f_est, Real.norm_eq_abs, sq_abs]
      have hmean_j : ∀ j : Fin r,
          gaussianIVMean X W (X.toEuclideanLin β) (Sum.inl ⟨j.1, by omega⟩) = β.ofLp j :=
        fun j ↦ by
          rw [gaussianIVMean_inl]
          change (X *ᵥ β.ofLp) ⟨j.1, by omega⟩ = β.ofLp j
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
          · simp [X, eval_diagFullSVD, s1, hmin_eq, j.2]
          · intro a _ ha; simp [X, eval_diagFullSVD, Fin.ext_iff.not.mp ha.symm]
          · simp
      have hint_j : ∀ j : Fin r,
          Integrable (fun ω : ObsIdx (2 * r) r r → ℝ ↦
            (ω (Sum.inl ⟨j.1, by omega⟩) - β.ofLp j) ^ 2) (Measure.pi μ) := fun j ↦ by
        let i₀ : ObsIdx (2 * r) r r := Sum.inl ⟨j.1, by omega⟩
        have hmp := measurePreserving_eval μ i₀
        have hbase : Integrable (fun x : ℝ ↦ (x - β.ofLp j) ^ 2) (μ i₀) :=
          ((memLp_id_gaussianReal' (μ := gaussianIVMean X W (X.toEuclideanLin β) i₀)
            (v := gaussianIVVar σ_ε σ_X 1 i₀) 2 ENNReal.ofNat_ne_top).sub
            (memLp_const (β.ofLp j))).integrable_sq
        exact (hmp.integrable_comp hbase.aestronglyMeasurable).mpr hbase
      obtain ⟨hsum_int, hsum_eq⟩ :=
        integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hint_j j
      have hl_eq : (∫⁻ ω, ℓ β (f_est ω) ∂Measure.pi μ) =
          ∫⁻ ω, ENNReal.ofReal (∑ j : Fin r, (ω (Sum.inl ⟨j.1, by omega⟩) - β.ofLp j) ^ 2)
            ∂Measure.pi μ := lintegral_congr fun ω ↦ by dsimp [ℓ]; rw [hnorm_eq ω]
      rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal hsum_int
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsum_eq]
      have hterm : ∀ j : Fin r,
          (∫ ω, (ω (Sum.inl ⟨j.1, by omega⟩) - β.ofLp j) ^ 2 ∂Measure.pi μ) = σ_ε ^ 2 :=
        fun j ↦ by
          let i₀ : ObsIdx (2 * r) r r := Sum.inl ⟨j.1, by omega⟩
          have hmp := measurePreserving_eval μ i₀
          have h1 : ∫ x, (x - β.ofLp j) ^ 2 ∂μ i₀ =
              ∫ ω, (Function.eval i₀ ω - β.ofLp j) ^ 2 ∂Measure.pi μ := by
            conv_lhs => rw [← hmp.map_eq]
            exact integral_map (measurable_pi_apply i₀).aemeasurable
              (((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable)
          change ∫ ω, (Function.eval i₀ ω - β.ofLp j) ^ 2 ∂Measure.pi μ = σ_ε ^ 2
          rw [← h1]
          dsimp [μ, i₀]; rw [gaussianIVVar_inl, hmean_j j]
          have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
            (β.ofLp j) (Real.toNNReal (σ_ε ^ 2)) 1
          rw [pow_one, Real.coe_toNNReal _ (sq_nonneg σ_ε)] at hmom
          simpa [Nat.doubleFactorial] using hmom
      simp_rw [hterm]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hden_eq : (DW.Uᵀ * DX.U).singularValue 0 ^ 2 -
        (r : ℝ) * σ_X ^ 2 * W.singularValue (r - 1) ^ 2 / 8 = 31 / 32 := by
      rw [hov_sv0, hW_svr]; dsimp [σ_X]
      have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      field_simp [hM_pos.ne', hsqrt_ne]; rw [Real.sq_sqrt hr_pos.le]; ring
    refine ⟨X, W, DX, DW, σ_X, 1, P, inferInstance, hσ_X, zero_lt_one,
      fun β ↦ by
        rw [Kernel.comap_apply, exogenousGaussianIVKernel_apply, exogenousGaussianIVMeasure_def,
          gaussianIVMeasure_def]
        dsimp only [f2]
        congr 1; ext idx; rcases idx with i | ⟨i, j⟩ | ⟨i, l⟩ <;> simp,
      isLowRankIVPair_iff.mpr ⟨hr, le_refl r, hr_min, hr_min, hDX.rank_eq, hDW.rank_eq⟩,
      hDX, hDW, hover, hor_rk, fun h8 ↦ hasRankAtLeastEight_iff.mpr (hor_rk.symm ▸ h8),
      by rw [hden_eq]; norm_num, hrisk, ?_⟩
    refine ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr ?_
    rw [hX_sv0, hov_sv0, hW_svr, one_pow, div_one, div_one]
    have hCM : 1 < C * M ^ 2 := by
      have hgt : Real.sqrt (1 / C) < M := by dsimp [M]; linarith
      have hsq : 1 / C < M ^ 2 := by
        have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hm := mul_lt_mul_of_pos_left hsq hC
      rwa [mul_div_cancel₀ _ hC.ne'] at hm
    have h1 : (r : ℝ) * σ_ε ^ 2 < C * (σ_ε ^ 2 * (r : ℝ) * M ^ 2) := by
      calc (r : ℝ) * σ_ε ^ 2 = 1 * ((r : ℝ) * σ_ε ^ 2) := (one_mul _).symm
        _ < (C * M ^ 2) * ((r : ℝ) * σ_ε ^ 2) := mul_lt_mul_of_pos_right hCM (by positivity)
        _ = C * (σ_ε ^ 2 * (r : ℝ) * M ^ 2) := by ring
    exact h1.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le)

end Papers.arxiv_2512_22697
