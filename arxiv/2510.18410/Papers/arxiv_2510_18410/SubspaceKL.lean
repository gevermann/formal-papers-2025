module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Safder, Bum Jun Kim, "MAGDrop:
   Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees", arXiv:2510.18410
   (v3), https://arxiv.org/abs/2510.18410. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18410.Defs
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Head and Subspace Kullback–Leibler Divergences

This module formalizes the KL-divergence theory for full-head and affine-subspace Gaussian
posteriors and priors from `arXiv:2510.18410v3`, covering:

1. Row-stacking vectorization (`vecMatrix` / `reshapeVec`) equivalence and measurability.
2. Affine subspace embedding `subspaceMap` and left-inverse projection `subspaceProj` for
   orthonormal bases, Euclidean norm preservation, pushforward KL invariance, and probability
   measure instances.
3. Closed-form full-head KL divergence (`eq:kl`) and latent-coordinate subspace KL divergence
   (`eq:subspace_kl`).
4. Initial subspace KL specialization (`eq:kl_init`) and numerical bounds, plus the CIFAR-10
   full-head variance-mismatch check.
5. Second-order expected cross-entropy noise cost trace identity (`eq:qual_noise_cost`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 1: Vectorization Equivalence and Measurability -/

/-- Inverse property `reshape (vec W) = W`. -/
@[simp] theorem reshapeVec_vecMatrix {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ) :
    reshapeVec (vecMatrix W) = W := by
  ext j i
  simp

/-- Inverse property `vec (reshape w) = w`. -/
@[simp] theorem vecMatrix_reshapeVec {K d : ℕ} (w : Fin (K * d) → ℝ) :
    vecMatrix (reshapeVec w) = w := by
  ext idx
  rw [vecMatrix_apply, reshapeVec_apply, finProdFinEquiv.apply_symm_apply]

/-- Vectorization `vecMatrix` is injective. -/
theorem vecMatrix_injective {K d : ℕ} : Function.Injective (@vecMatrix K d) :=
  Function.LeftInverse.injective reshapeVec_vecMatrix

/-- Vectorization `vecMatrix` preserves matrix addition. -/
@[simp] theorem vecMatrix_add {K d : ℕ} (W₁ W₂ : Matrix (Fin K) (Fin d) ℝ) :
    vecMatrix (W₁ + W₂) = vecMatrix W₁ + vecMatrix W₂ := by
  ext idx
  simp

/-- Vectorization `vecMatrix` preserves scalar multiplication. -/
@[simp] theorem vecMatrix_smul {K d : ℕ} (c : ℝ) (W : Matrix (Fin K) (Fin d) ℝ) :
    vecMatrix (c • W) = c • vecMatrix W := by
  ext idx
  simp

/-- Vectorization `vecMatrix` is measurable. -/
theorem measurable_vecMatrix {K d : ℕ} : Measurable (@vecMatrix K d) := by
  have h : @vecMatrix K d =
      fun W idx ↦ W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
    ext W idx
    exact vecMatrix_apply W idx
  rw [h]
  exact Measurable.of_eval fun _idx ↦ Matrix.measurable_apply

/-- Reshaping `reshapeVec` is measurable. -/
theorem measurable_reshapeVec {K d : ℕ} : Measurable (@reshapeVec K d) := by
  have h : @reshapeVec K d = fun w j i ↦ w (finProdFinEquiv (j, i)) := by
    ext w j i
    exact reshapeVec_apply w j i
  rw [h]
  exact Measurable.of_eval_matrix _ fun j i ↦ measurable_pi_apply _

/-! ### Section 2: Affine Subspace Embedding, Norm Preservation, and KL Invariance -/

/-- Orthogonal affine projection $w \mapsto U^\top (w - \mathrm{vec}(W_0))$ inverting
`subspaceMap W₀ U` when $U^\top U = I_r$. -/
def subspaceProj {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (w : Fin (K * d) → ℝ) : Fin r → ℝ :=
  Uᵀ *ᵥ (w - vecMatrix W₀)

/-- Definitional unfolding of `subspaceProj`. -/
@[simp] theorem subspaceProj_def {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (w : Fin (K * d) → ℝ) :
    subspaceProj W₀ U w = Uᵀ *ᵥ (w - vecMatrix W₀) := by rfl

/-- Left-inverse property `subspaceProj W₀ U (subspaceMap W₀ U z) = z` for orthonormal `U`. -/
theorem subspaceProj_subspaceMap {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1) (z : Fin r → ℝ) :
    subspaceProj W₀ U (subspaceMap W₀ U z) = z := by
  rw [subspaceProj_def, subspaceMap_def, add_sub_cancel_left, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- For orthonormal `U` (`Uᵀ * U = 1`), `subspaceMap W₀ U` is injective. -/
theorem injective_subspaceMap {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    Function.Injective (subspaceMap W₀ U) :=
  Function.LeftInverse.injective (subspaceProj_subspaceMap W₀ hU)

/-- The affine embedding `subspaceMap W₀ U` is continuous. -/
theorem continuous_subspaceMap {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    Continuous (subspaceMap W₀ U) := by
  have h : subspaceMap W₀ U = fun z idx ↦ vecMatrix W₀ idx + ∑ i : Fin r, U idx i * z i := by
    ext z idx
    simp [subspaceMap_def, Matrix.mulVec, dotProduct]
  rw [h]
  exact continuous_pi fun idx ↦
    continuous_const.add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))

/-- The affine embedding `subspaceMap W₀ U` is measurable. -/
theorem measurable_subspaceMap {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    Measurable (subspaceMap W₀ U) :=
  (continuous_subspaceMap W₀ U).measurable

/-- The affine projection `subspaceProj W₀ U` is continuous. -/
theorem continuous_subspaceProj {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    Continuous (subspaceProj W₀ U) := by
  have h : subspaceProj W₀ U =
      fun w i ↦ ∑ idx : Fin (K * d), U idx i * (w idx - vecMatrix W₀ idx) := by
    ext w i
    simp [subspaceProj_def, Matrix.mulVec, dotProduct]
  rw [h]
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun idx _ ↦
      continuous_const.mul ((continuous_apply idx).sub continuous_const)

/-- The affine projection `subspaceProj W₀ U` is measurable. -/
theorem measurable_subspaceProj {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    Measurable (subspaceProj W₀ U) :=
  (continuous_subspaceProj W₀ U).measurable

/-- Euclidean distance preservation under the orthonormal affine embedding `subspaceMap`. -/
theorem sum_sq_subspaceMap_sub_eq {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1) (z₁ z₂ : Fin r → ℝ) :
    ∑ idx : Fin (K * d), (subspaceMap W₀ U z₁ idx - subspaceMap W₀ U z₂ idx) ^ 2 =
      ∑ i : Fin r, (z₁ i - z₂ i) ^ 2 := by
  have hsub : subspaceMap W₀ U z₁ - subspaceMap W₀ U z₂ = U *ᵥ (z₁ - z₂) := by
    rw [subspaceMap_def, subspaceMap_def, add_sub_add_left_eq_sub, Matrix.mulVec_sub]
  have hsq : ∀ {n : ℕ} (v : Fin n → ℝ), ∑ a : Fin n, v a ^ 2 = dotProduct v v := by
    intro n v
    simp [dotProduct, sq]
  calc
    ∑ idx : Fin (K * d), (subspaceMap W₀ U z₁ idx - subspaceMap W₀ U z₂ idx) ^ 2
        = dotProduct (subspaceMap W₀ U z₁ - subspaceMap W₀ U z₂)
            (subspaceMap W₀ U z₁ - subspaceMap W₀ U z₂) := hsq _
    _ = dotProduct (U *ᵥ (z₁ - z₂)) (U *ᵥ (z₁ - z₂)) := by rw [hsub]
    _ = dotProduct (z₁ - z₂) (Uᵀ *ᵥ (U *ᵥ (z₁ - z₂))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = dotProduct (z₁ - z₂) (z₁ - z₂) := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    _ = ∑ i : Fin r, (z₁ i - z₂ i) ^ 2 := (hsq _).symm

/-- Pushforward KL invariance along `subspaceMap W₀ U` for orthonormal `U`. -/
theorem klDiv_subspaceMap_eq {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q P : Measure (Fin r → ℝ)) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    klDiv (Q.map (subspaceMap W₀ U)) (P.map (subspaceMap W₀ U)) = klDiv Q P := by
  refine le_antisymm (klDiv_map_le Q P (measurable_subspaceMap W₀ U)) ?_
  have hcomp : subspaceProj W₀ U ∘ subspaceMap W₀ U = id :=
    funext (subspaceProj_subspaceMap W₀ hU)
  have hle := klDiv_map_le (Q.map (subspaceMap W₀ U)) (P.map (subspaceMap W₀ U))
    (measurable_subspaceProj W₀ U)
  rwa [Measure.map_map (measurable_subspaceProj W₀ U) (measurable_subspaceMap W₀ U),
    Measure.map_map (measurable_subspaceProj W₀ U) (measurable_subspaceMap W₀ U),
    hcomp, Measure.map_id, Measure.map_id] at hle

/-- `fullHeadPrior` is a probability measure. -/
instance instIsProbabilityMeasureFullHeadPrior {K d : ℕ} (μ₀ : Matrix (Fin K) (Fin d) ℝ)
    (σPriorSq : ℝ≥0) :
    IsProbabilityMeasure (fullHeadPrior μ₀ σPriorSq) := by
  rw [fullHeadPrior_def]
  infer_instance

/-- `fullHeadPosterior` is a probability measure. -/
instance instIsProbabilityMeasureFullHeadPosterior {K d : ℕ} (μ : Matrix (Fin K) (Fin d) ℝ)
    (σSq : Fin K → ℝ≥0) :
    IsProbabilityMeasure (fullHeadPosterior μ σSq) := by
  rw [fullHeadPosterior_def]
  infer_instance

/-- `subspaceLatentPrior` is a probability measure. -/
instance instIsProbabilityMeasureSubspaceLatentPrior (r : ℕ) (τSq : ℝ≥0) :
    IsProbabilityMeasure (subspaceLatentPrior r τSq) := by
  rw [subspaceLatentPrior_def]
  infer_instance

/-- `subspaceLatentPosterior` is a probability measure. -/
instance instIsProbabilityMeasureSubspaceLatentPosterior {r : ℕ} (μz : Fin r → ℝ)
    (σzSq : Fin r → ℝ≥0) :
    IsProbabilityMeasure (subspaceLatentPosterior μz σzSq) := by
  rw [subspaceLatentPosterior_def]
  infer_instance

/-- `subspacePrior` is a probability measure. -/
instance instIsProbabilityMeasureSubspacePrior {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (τSq : ℝ≥0) :
    IsProbabilityMeasure (subspacePrior W₀ U τSq) := by
  rw [subspacePrior_def]
  infer_instance

/-- `subspacePosterior` is a probability measure. -/
instance instIsProbabilityMeasureSubspacePosterior {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (μz : Fin r → ℝ) (σzSq : Fin r → ℝ≥0) :
    IsProbabilityMeasure (subspacePosterior W₀ U μz σzSq) := by
  rw [subspacePosterior_def]
  infer_instance

/-! ### Section 3: Full-Head and Subspace KL Identities -/

private lemma two_inv_mul_gaussian_eq_gaussianKLTerm {σSq μ μ₀ σPriorSq : ℝ}
    (hσ : 0 < σSq) (hσ₀ : 0 < σPriorSq) :
    2⁻¹ * (Real.log (σPriorSq / σSq) + (σSq + (μ - μ₀) ^ 2) / σPriorSq - 1) =
      gaussianKLTerm σSq μ μ₀ σPriorSq := by
  rw [gaussianKLTerm_def, Real.log_div hσ₀.ne' hσ.ne', Real.log_div hσ.ne' hσ₀.ne']
  ring

/-- Finiteness of full-head KL divergence when all unit and prior variances are nonzero. -/
theorem klDiv_fullHead_ne_top {K d : ℕ} (μ μ₀ : Matrix (Fin K) (Fin d) ℝ)
    {σSq : Fin K → ℝ≥0} {σPriorSq : ℝ≥0} (hσ : ∀ j, σSq j ≠ 0) (hσ₀ : σPriorSq ≠ 0) :
    klDiv (fullHeadPosterior μ σSq) (fullHeadPrior μ₀ σPriorSq) ≠ ⊤ := by
  rw [fullHeadPosterior_def, fullHeadPrior_def]
  exact klDiv_pi_gaussianReal_ne_top _ _ (fun idx ↦ hσ _) (fun _ ↦ hσ₀)

/-- Exact closed-form full-head KL divergence (`eq:kl`). -/
theorem toReal_klDiv_fullHead_eq {K d : ℕ} (μ μ₀ : Matrix (Fin K) (Fin d) ℝ)
    {σSq : Fin K → ℝ≥0} {σPriorSq : ℝ≥0} (hσ : ∀ j, σSq j ≠ 0) (hσ₀ : σPriorSq ≠ 0) :
    (klDiv (fullHeadPosterior μ σSq) (fullHeadPrior μ₀ σPriorSq)).toReal =
      ∑ j : Fin K, ∑ i : Fin d,
        gaussianKLTerm (σSq j : ℝ) (μ j i) (μ₀ j i) (σPriorSq : ℝ) := by
  rw [fullHeadPosterior_def, fullHeadPrior_def,
    toReal_klDiv_pi_gaussianReal _ _ (fun idx ↦ hσ _) (fun _ ↦ hσ₀), Finset.mul_sum]
  have hterm : ∀ idx : Fin (K * d),
      2⁻¹ * (Real.log ((σPriorSq : ℝ) / (σSq (finProdFinEquiv.symm idx).1 : ℝ)) +
        ((σSq (finProdFinEquiv.symm idx).1 : ℝ) +
          (vecMatrix μ idx - vecMatrix μ₀ idx) ^ 2) / (σPriorSq : ℝ) - 1) =
        gaussianKLTerm (σSq (finProdFinEquiv.symm idx).1 : ℝ)
          (μ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
          (μ₀ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) (σPriorSq : ℝ) := by
    intro idx
    rw [vecMatrix_apply, vecMatrix_apply]
    exact two_inv_mul_gaussian_eq_gaussianKLTerm
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hσ _)))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ₀))
  simp_rw [hterm]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin K × Fin d ↦
      gaussianKLTerm (σSq p.1 : ℝ) (μ p.1 p.2) (μ₀ p.1 p.2) (σPriorSq : ℝ)),
    Fintype.sum_prod_type]

/-- Finiteness of subspace KL divergence when `Uᵀ U = 1` and all variances are nonzero. -/
theorem klDiv_subspace_ne_top {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (μz : Fin r → ℝ) {σzSq : Fin r → ℝ≥0} {τSq : ℝ≥0}
    (hσ : ∀ i, σzSq i ≠ 0) (hτ : τSq ≠ 0) :
    klDiv (subspacePosterior W₀ U μz σzSq) (subspacePrior W₀ U τSq) ≠ ⊤ := by
  rw [subspacePosterior_def, subspacePrior_def, klDiv_subspaceMap_eq W₀ hU,
    subspaceLatentPosterior_def, subspaceLatentPrior_def]
  exact klDiv_pi_gaussianReal_ne_top _ _ hσ (fun _ ↦ hτ)

/-- Exact closed-form subspace KL divergence in $r$ latent dimensions (`eq:subspace_kl`). -/
theorem toReal_klDiv_subspace_eq {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (μz : Fin r → ℝ) {σzSq : Fin r → ℝ≥0} {τSq : ℝ≥0}
    (hσ : ∀ i, σzSq i ≠ 0) (hτ : τSq ≠ 0) :
    (klDiv (subspacePosterior W₀ U μz σzSq) (subspacePrior W₀ U τSq)).toReal =
      ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (τSq : ℝ) := by
  rw [subspacePosterior_def, subspacePrior_def, klDiv_subspaceMap_eq W₀ hU,
    subspaceLatentPosterior_def, subspaceLatentPrior_def,
    toReal_klDiv_pi_gaussianReal _ _ hσ (fun _ ↦ hτ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact two_inv_mul_gaussian_eq_gaussianKLTerm
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hσ i)))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ))

/-! ### Section 4: Initial Subspace KL and CIFAR-10 Variance-Mismatch Bounds -/

private lemma log_two_gt_693 : (693 / 1000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (693 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 7)
    (by positivity)
  have hnum : (∑ m ∈ Finset.range 7, (693 / 1000 : ℝ) ^ m / m.factorial) +
      (693 / 1000 : ℝ) ^ 7 * (7 + 1) / (Nat.factorial 7 * 7) < 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_two_lt_6933 : Real.log 2 < (6933 / 10000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (x := (6933 / 10000 : ℝ)) (by norm_num) 7
  have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 7, (6933 / 10000 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Exact initial subspace KL divergence at $\mu_z = 0$ and $\sigma_{z,i}^2 = \tau^2 / 2$
(`eq:kl_init`). -/
theorem toReal_klDiv_subspace_init {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {τSq : ℝ≥0} (hτ : τSq ≠ 0) :
    (klDiv (subspacePosterior W₀ U 0 (fun _ ↦ τSq / 2)) (subspacePrior W₀ U τSq)).toReal =
      ((r : ℝ) / 2) * (Real.log 2 - 1 / 2) := by
  have hhalf : ∀ _ : Fin r, τSq / 2 ≠ 0 := fun _ ↦ div_ne_zero hτ two_ne_zero
  rw [toReal_klDiv_subspace_eq W₀ hU 0 hhalf hτ]
  have hτpos : (0 : ℝ) < (τSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ)
  have hterm : ∀ i : Fin r,
      gaussianKLTerm ((τSq / 2 : ℝ≥0) : ℝ) ((0 : Fin r → ℝ) i) 0 (τSq : ℝ) =
        2⁻¹ * (Real.log 2 - 1 / 2) := fun i ↦ by
    rw [gaussianKLTerm_def, NNReal.coe_div, NNReal.coe_ofNat, Pi.zero_apply, sub_self]
    have h1 : (((τSq : ℝ) / 2 + 0 ^ 2) / (τSq : ℝ)) = 1 / 2 := by
      field_simp [hτpos.ne']
      norm_num
    have h2 : ((τSq : ℝ) / 2) / (τSq : ℝ) = (2 : ℝ)⁻¹ := by
      field_simp [hτpos.ne']
    rw [h1, h2, Real.log_inv]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Numerical bounds on the initial subspace KL (`0.0965 * r < KL_init < 0.0967 * r`). -/
theorem klInit_approx_bounds {r : ℕ} (hr : 0 < r) :
    ((r : ℝ) / 2) * (Real.log 2 - 1 / 2) ∈
      Set.Ioo ((r : ℝ) * (965 / 10000)) ((r : ℝ) * (967 / 10000)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlo := log_two_gt_693
  have hhi := log_two_lt_6933
  exact ⟨by nlinarith, by nlinarith⟩

/-- Specialization of `klInit_approx_bounds` at `r = 50`, yielding `(4.82, 4.84)`. -/
theorem klInit_approx_fifty_bounds :
    ((50 : ℝ) / 2) * (Real.log 2 - 1 / 2) ∈ Set.Ioo (482 / 100) (484 / 100) := by
  have h := klInit_approx_bounds (r := 50) (by decide)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- CIFAR-10 full-head variance-mismatch check: for `K = 10`, `d = 600`,
$\sigma_{\mathrm{base}}^2 = 10^{-4}$, and $\sigma_{\mathrm{prior}}^2 = 1/600$, the total
variance-mismatch KL lies in `(5615, 5625)`. -/
theorem cifar10_fullHead_variance_mismatch_bounds :
    ∑ _j : Fin 10, ∑ _i : Fin 600, gaussianKLTerm (1 / 10000) 0 0 (1 / 600) ∈
      Set.Ioo 5615 5625 := by
  have hlog : Real.log ((1 / 10000 : ℝ) / (1 / 600)) =
      -(4 * Real.log 2 + Real.log (25 / 24)) := by
    have hdiv : (1 / 10000 : ℝ) / (1 / 600) = ((2 : ℝ) ^ 4 * (25 / 24))⁻¹ := by norm_num
    rw [hdiv, Real.log_inv, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have hsum :
      ∑ _j : Fin 10, ∑ _i : Fin 600, gaussianKLTerm (1 / 10000) 0 0 (1 / 600) =
        3000 * (4 * Real.log 2 + Real.log (25 / 24) - 47 / 50) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      gaussianKLTerm_def, sub_self, hlog]
    ring
  rw [hsum]
  have h2lo := log_two_gt_693
  have h2hi := log_two_lt_6933
  have hrlo : (1 / 25 : ℝ) ≤ Real.log (25 / 24) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (25 / 24 : ℝ)) (by norm_num)
    linarith
  have hrhi : Real.log (25 / 24) ≤ (1 / 24 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (25 / 24 : ℝ)) (by norm_num)
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Section 5: Second-Order Cross-Entropy Noise Cost (`eq:qual_noise_cost`) -/

/-- Initial weight-space covariance matrix $\Sigma = U U^\top / (2 r)$. -/
def subspaceInitCov {K d r : ℕ} (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    Matrix (Fin (K * d)) (Fin (K * d)) ℝ :=
  (1 / (2 * (r : ℝ))) • (U * Uᵀ)

/-- Definitional unfolding of `subspaceInitCov`. -/
@[simp] theorem subspaceInitCov_def {K d r : ℕ} (U : Matrix (Fin (K * d)) (Fin r) ℝ) :
    subspaceInitCov U = (1 / (2 * (r : ℝ))) • (U * Uᵀ) := by rfl

/-- Total initial posterior variance trace identity $\mathrm{tr}(\Sigma) = 1 / 2$. -/
theorem trace_subspaceInitCov {K d r : ℕ} (hr : 0 < r)
    {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    Matrix.trace (subspaceInitCov U) = 1 / 2 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [subspaceInitCov_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, hU,
    Matrix.trace_one, Fintype.card_fin]
  field_simp [hrne]

/-- Second-order expected cross-entropy noise cost identity (`eq:qual_noise_cost`):
$\frac{1}{2}\mathrm{tr}(\Sigma G) = \frac{1}{4r}\sum_{i=1}^r u_i^\top G u_i$. -/
theorem half_trace_subspaceInitCov_mul {K d r : ℕ}
    (U : Matrix (Fin (K * d)) (Fin r) ℝ)
    (G : Matrix (Fin (K * d)) (Fin (K * d)) ℝ) :
    (1 / 2 : ℝ) * Matrix.trace (subspaceInitCov U * G) =
      (1 / (4 * (r : ℝ))) *
        ∑ i : Fin r, dotProduct (fun a ↦ U a i) (G *ᵥ (fun a ↦ U a i)) := by
  have htr : Matrix.trace (U * Uᵀ * G) =
      ∑ i : Fin r, dotProduct (fun a ↦ U a i) (G *ᵥ (fun a ↦ U a i)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm U (Uᵀ * G), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [subspaceInitCov_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr]
  ring

end Papers.arxiv_2510_18410
