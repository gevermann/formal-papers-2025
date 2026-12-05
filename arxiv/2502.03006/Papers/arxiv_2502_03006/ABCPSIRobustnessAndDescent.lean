module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kusch, Steffen Schotthöfer, Alexandra
   Walter, "An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
   Low-Rank Training", arXiv:2502.03006, https://arxiv.org/abs/2502.03006, DOI:
   https://doi.org/10.1137/25m1730673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03006.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.LadyWindermere
public import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Robustness and Loss Descent of the Augmented Backward-Corrected PSI (`arXiv:2502.03006`)

This module formalizes Section 5.5 (Remark 2 and Theorem 5.4), Section 5.6 (Lemma 5.5 and
Theorem 5.6), and Appendix A (`\label{app:lemma4}`) of Jonas Kusch, Steffen Schotthöfer, and
Alexandra Walter, *"An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
Low-Rank Training"* (`arXiv:2502.03006`,
`Augmented_backward_corr_PSI.tex`):

* **Remark 2 (`\label{remark:projectionIsYero,eq:55}`)**: Projector absorption identities
  for the augmented left basis (`basisProj_aug_mul_self`, `basisProj_aug_mul_prev`,
  `one_sub_basisProj_aug_mul_self`, `one_sub_basisProj_aug_mul_prev_core`,
  `one_sub_basisProj_aug_mul_eval`, `basisProj_sub_one_aug_mul_prev_core`,
  `basisProj_sub_one_aug_mul_eval`) together with an explicit continuous abc-PSI step witness
  (`exists_not_one_sub_basisProj_right_mul_initL`) demonstrating the asymmetry
  `(1 - P_{\widehat V_1}) L_1 = 0` while `(1 - P_{\widehat V_1}) L_0 ≠ 0`.
* **Theorem 5.4 (`\label{theorem:Robust_aB_PSI}`)**: Singular-value-independent pre-truncation
  (`norm_preTrunc_abcPSIStep_sub_gradFlow_le`) and post-truncation
  (`norm_abcPSIStep_sub_gradFlow_le`, fixing the paper's `ϑ / h` typo to `ϑ`) one-step local
  error bounds, the repaired horizon-uniform global error bound via Lady Windermere's fan
  (`norm_abcPSIStep_traj_sub_gradFlow_le_horizon`), and existence of continuous abc-PSI steps
  (`exists_contABCPSIStep`).
* **Lemma 5.5 (`\label{lemma:loss}`) & Appendix A (`\label{app:lemma4}`)**: Direct FTC and
  Cauchy–Schwarz proof of the quadratic smoothness upper bound
  (`loss_le_add_inner_add_half_mul_norm_sq`), with the repaired `+ ⟪g Z₂, Z₁ - Z₂⟫` sign.
* **Theorem 5.6 (`\label{theorem:decent_aB_PSI,eq:lossdescent_abc_PSI}`)**: Exact pre-truncation
  discrete loss-descent inequality for Algorithm 1 (`loss_abcPSIStep_preTrunc_le`) and monotonic
  descent for step sizes `0 ≤ h` with `h * c_l ≤ 2` (`loss_abcPSIStep_preTrunc_le_eval`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_03006

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Remark 2: Augmented Projector Absorption & Right-Basis Asymmetry -/

section Remark55

variable {m n r₁ r₂ r_hat : ℕ}
  {U₀ : Matrix (Fin m) (Fin r₁) ℝ} {B : Matrix (Fin m) (Fin r₂) ℝ}
  {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}

/-- The orthogonal projector onto an augmented orthonormal basis fixes `U_hat` on the left. -/
theorem basisProj_aug_mul_self (haug : IsOrthoAugmentation U₀ B U_hat) :
    basisProj U_hat * U_hat = U_hat :=
  basisProj_mul_self_of_orthonormal (isOrthoAugmentation_iff.mp haug).1

/-- The orthogonal projector onto an augmented basis of `[U₀, B]` fixes `U₀` on the left. -/
theorem basisProj_aug_mul_prev (haug : IsOrthoAugmentation U₀ B U_hat) :
    basisProj U_hat * U₀ = U₀ :=
  haug.basisProj_mul_left

/-- The complementary projector `1 - basisProj U_hat` annihilates `U_hat` on the right. -/
theorem one_sub_basisProj_aug_mul_self (haug : IsOrthoAugmentation U₀ B U_hat) :
    (1 - basisProj U_hat) * U_hat = 0 :=
  one_sub_basisProj_mul_self_of_orthonormal (isOrthoAugmentation_iff.mp haug).1

/-- The complementary projector `1 - basisProj U_hat` annihilates the second augmented block `B`. -/
theorem one_sub_basisProj_aug_mul_next (haug : IsOrthoAugmentation U₀ B U_hat) :
    (1 - basisProj U_hat) * B = 0 :=
  (isOrthoAugmentation_iff.mp haug).2.2

/-- The complementary projector `1 - basisProj U_hat` annihilates any factored matrix `U₀ * S₀`. -/
theorem one_sub_basisProj_aug_mul_prev_core (haug : IsOrthoAugmentation U₀ B U_hat)
    (S₀ : Matrix (Fin r₁) (Fin r₁) ℝ) :
    (1 - basisProj U_hat) * (U₀ * S₀) = 0 := by
  rw [← Matrix.mul_assoc, (isOrthoAugmentation_iff.mp haug).2.1, Matrix.zero_mul]

/-- The negated complementary projector `basisProj U_hat - 1` annihilates `U₀ * S₀`. -/
theorem basisProj_sub_one_aug_mul_prev_core (haug : IsOrthoAugmentation U₀ B U_hat)
    (S₀ : Matrix (Fin r₁) (Fin r₁) ℝ) :
    (basisProj U_hat - 1) * (U₀ * S₀) = 0 := by
  have h0 := one_sub_basisProj_aug_mul_prev_core haug S₀
  rw [← neg_sub (basisProj U_hat) 1, Matrix.neg_mul, neg_eq_zero] at h0
  exact h0

/-- The complementary projector `1 - basisProj U_hat` annihilates `U₀ * S₀ * V₀ᵀ`. -/
theorem one_sub_basisProj_aug_mul_eval (haug : IsOrthoAugmentation U₀ B U_hat)
    (S₀ : Matrix (Fin r₁) (Fin r₁) ℝ) (V₀ : Matrix (Fin n) (Fin r₁) ℝ) :
    (1 - basisProj U_hat) * (U₀ * S₀ * V₀ᵀ) = 0 := by
  rw [← Matrix.mul_assoc, one_sub_basisProj_aug_mul_prev_core haug S₀, Matrix.zero_mul]

/-- The negated complementary projector `basisProj U_hat - 1` annihilates `U₀ * S₀ * V₀ᵀ`. -/
theorem basisProj_sub_one_aug_mul_eval (haug : IsOrthoAugmentation U₀ B U_hat)
    (S₀ : Matrix (Fin r₁) (Fin r₁) ℝ) (V₀ : Matrix (Fin n) (Fin r₁) ℝ) :
    (basisProj U_hat - 1) * (U₀ * S₀ * V₀ᵀ) = 0 := by
  have h0 := one_sub_basisProj_aug_mul_eval haug S₀ V₀
  rw [← neg_sub (basisProj U_hat) 1, Matrix.neg_mul, neg_eq_zero] at h0
  exact h0

end Remark55

private theorem isOrthonormalCols_fin1_single :
    (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private theorem isOrthonormalCols_fin2_e0 :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private theorem hasLipschitzGrad_inner_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E) :
    TauCeti.HasLipschitzGrad 1 (fun W ↦ ⟪G, W⟫) (fun _ ↦ G) := by
  refine ⟨zero_le_one, fun _ ↦ (innerSL ℝ G).hasFDerivAt, fun _ _ ↦ ?_⟩
  simp

private theorem hasDerivAt_matrix_of_frobenius {m n : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hf : @HasDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      f f' t) :
    HasDerivAt f f' t := by
  have htend : Tendsto (slope f t) (𝓝[≠] t) (𝓝 f') :=
    (@hasDerivAt_iff_tendsto_slope ℝ _ (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace f f' t).mp hf
  have hpi : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := fun i j ↦ by
    have hcont : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    refine hasDerivAt_iff_tendsto_slope.mpr ?_
    convert hcont.continuousAt.tendsto.comp htend using 1
    ext y
    change slope (fun s ↦ f s i j) t y = (slope f t y) i j
    simp [slope_def_module, smul_eq_mul]
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hpi i j

/-- Explicit continuous abc-PSI witness showing that for the canonical orthonormal column basis
`V_hat` of `L 1`, `(1 - basisProj V_hat) * L 1 = 0` holds whereas
`(1 - basisProj V_hat) * L 0 ≠ 0`. -/
theorem exists_not_one_sub_basisProj_right_mul_initL :
    ∃ (c_l B : ℝ) (ℓ : Matrix (Fin 1) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ)
      (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 1) (Fin 1) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (Y_hat₁ Y₁ : Matrix (Fin 1) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ TauCeti.HasLipschitzGrad c_l ℓ g ∧ (∀ W, ‖g W‖ ≤ B) ∧
        IsContABCPSIStep g 0 1 0 U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ ∧
        let V_hat := (Matrix.canonicalThinSVD (L 1)).U
        V_hat.IsOrthonormalCols ∧ (1 - basisProj V_hat) * L 1 = 0 ∧
          (1 - basisProj V_hat) * L 0 ≠ 0 := by
  let G : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  let ℓ : Matrix (Fin 1) (Fin 2) ℝ → ℝ := fun W ↦ ⟪G, W⟫
  let g : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ G
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let V₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let K : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  let U_hat : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ !![1; -t]
  let Y_hat₁ : Matrix (Fin 1) (Fin 2) ℝ := U_hat * (L 1)ᵀ
  refine ⟨1, 1, ℓ, g, U₀, S₀, V₀, K, U_hat, L, Y_hat₁, Y_hat₁, zero_lt_one, zero_lt_one,
    hasLipschitzGrad_inner_one G, ?_, ?_, ?_⟩
  · intro _
    have hnorm : ‖G‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      norm_num [G]
    simp [g, hnorm]
  · rw [isContABCPSIStep_iff]
    have hK_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (0 + 1), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t := by
      intro t _
      have h0 : -g (K t * V₀ᵀ) * V₀ = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [g, G, V₀, Matrix.mul_apply]
      rw [h0]
      exact hasDerivAt_const t (!![1] : Matrix (Fin 1) (Fin 1) ℝ)
    have haug : IsOrthoAugmentation U₀ (K (0 + 1)) U_hat := by
      rw [isOrthoAugmentation_iff]
      refine ⟨isOrthonormalCols_fin1_single, ?_, ?_⟩
      · rw [one_sub_basisProj_mul_self_of_orthonormal isOrthonormalCols_fin1_single]
      · simpa [K, U₀] using one_sub_basisProj_mul_self_of_orthonormal isOrthonormalCols_fin1_single
    have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (0 + 1),
        HasDerivAt L (-(g (U_hat * (L t)ᵀ))ᵀ * U_hat) t := by
      intro t _
      have hvec : -(g (U_hat * (L t)ᵀ))ᵀ * U_hat = !![0; -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [g, G, U_hat, Matrix.mul_apply]
      rw [hvec]
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa [L] using hasDerivAt_const t (1 : ℝ)
      · simpa [L] using (hasDerivAt_id t).fun_neg
    refine ⟨zero_le_one, isOrthonormalCols_fin1_single, isOrthonormalCols_fin2_e0, ?_, hK_deriv,
      haug, ?_, hL_deriv, ?_, by simp⟩
    · ext i j; fin_cases i; fin_cases j; simp [K, U₀, S₀, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L, V₀, U_hat, U₀, S₀, Matrix.mul_apply]
    · simp [Y_hat₁]
  · dsimp only
    set D := Matrix.canonicalThinSVD (L 1)
    have hD := (Matrix.CompactSVD.isOrderedThinSVD_def D (L 1)).mp
      (Matrix.isOrderedThinSVD_canonicalThinSVD (L 1))
    rcases (Matrix.CompactSVD.isCompactSVD_def D (L 1)).mp hD.1 with ⟨hDU, _, _, hL1_eq⟩
    have hL1_ann : (1 - basisProj D.U) * L 1 = 0 := by
      rw [hL1_eq, Matrix.CompactSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        one_sub_basisProj_mul_self_of_orthonormal hDU, Matrix.zero_mul, Matrix.zero_mul]
    refine ⟨hDU, hL1_ann, ?_⟩
    intro hL0_ann
    obtain ⟨A, hA⟩ := (one_sub_basisProj_mul_eq_zero_iff_exists_mul hDU (L 0)).mp hL0_ann
    obtain ⟨B, hB⟩ := (one_sub_basisProj_mul_eq_zero_iff_exists_mul hDU (L 1)).mp hL1_ann
    let k0 : Fin (min 2 1) := ⟨0, by decide⟩
    have hk_eq : ∀ k : Fin (min 2 1), k = k0 := fun k ↦ Fin.ext (by omega)
    have hsum : ∀ f : Fin (min 2 1) → ℝ, (∑ k : Fin (min 2 1), f k) = f k0 := fun f ↦
      Finset.sum_eq_single k0 (fun k _ hk ↦ absurd (hk_eq k) hk) (by simp)
    have h00 : L 0 0 0 = D.U 0 k0 * A k0 0 := by
      have h := congr_fun (congr_fun hA 0) 0
      simpa only [Matrix.mul_apply, hsum] using h
    have h01 : L 0 1 0 = D.U 1 k0 * A k0 0 := by
      have h := congr_fun (congr_fun hA 1) 0
      simpa only [Matrix.mul_apply, hsum] using h
    have h11 : L 1 1 0 = D.U 1 k0 * B k0 0 := by
      have h := congr_fun (congr_fun hB 1) 0
      simpa only [Matrix.mul_apply, hsum] using h
    have hL00 : L 0 0 0 = 1 := by simp [L]
    have hL01 : L 0 1 0 = 0 := by simp [L]
    have hL11 : L 1 1 0 = -1 := by simp [L]
    have hA_ne : A k0 0 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h00
      linarith
    have hU10 : D.U 1 k0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hA_ne
    rw [hU10, zero_mul] at h11
    linarith

/-! ### 2. Theorem 5.4: Singular-Value-Independent Error Bounds & Non-Vacuity -/

private theorem gradFlow_eq_sub_shifted_integral {m n : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t₀ h : ℝ) (Y₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth h Y₀ =
      Y₀ - ∫ τ in t₀..(t₀ + h), g (gradFlow hsmooth (τ - t₀) Y₀) := by
  rw [gradFlow_eq_sub_integral hsmooth h Y₀]
  congr 1
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun s ↦ g (gradFlow hsmooth s Y₀)) t₀ (a := t₀) (b := t₀ + h)
  simpa only [sub_self, add_sub_cancel_left] using hshift.symm

private theorem norm_gradFlow_shifted_sub_self_le {m n : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    {t₀ h τ : ℝ} (hτ : τ ∈ Set.Icc t₀ (t₀ + h)) (Y₀ : Matrix (Fin m) (Fin n) ℝ) :
    ‖Y₀ - gradFlow hsmooth (τ - t₀) Y₀‖ ≤ B * h := by
  rw [norm_sub_rev]
  refine (norm_gradFlow_sub_self_le hsmooth hB (τ - t₀) Y₀).trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have habs : |τ - t₀| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith [hτ.2]
  exact mul_le_mul_of_nonneg_left habs hB0

private theorem continuousOn_of_hasDerivAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b : ℝ} (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) :
    ContinuousOn f (Set.Icc a b) :=
  fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt

private theorem norm_sub_integral_le_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b τ C : ℝ}
    (hτ : τ ∈ Set.Icc a b) (hd : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Set.Icc a b)) (hC : ∀ s ∈ Set.Icc a b, ‖f' s‖ ≤ C) :
    ‖f a - f τ‖ ≤ C * (b - a) := by
  have hs_sub : Set.uIcc a τ ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hτ.1]
    exact Set.Icc_subset_Icc le_rfl hτ.2
  have hftc : f τ - f a = ∫ s in a..τ, f' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd s (hs_sub hs))
      ((hf'.mono hs_sub).intervalIntegrable)).symm
  rw [norm_sub_rev, hftc]
  have hbound : ‖∫ s in a..τ, f' s‖ ≤ C * |τ - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hC s (hs_sub ⟨hs.1.le, hs.2⟩)
  have hC0 : 0 ≤ C := (norm_nonneg (f' a)).trans (hC a ⟨le_rfl, hτ.1.trans hτ.2⟩)
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
  linarith [hτ.2]

private theorem continuous_matrix_mul_const {m n r : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    Continuous (fun A : Matrix (Fin m) (Fin r) ℝ ↦ A * B) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous (fun A : Matrix (Fin m) (Fin r) ℝ ↦ ∑ k : Fin r, A i k * B k j)
    fun_prop

private theorem continuous_const_matrix_mul {m n r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    Continuous (fun B : Matrix (Fin r) (Fin n) ℝ ↦ A * B) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous (fun B : Matrix (Fin r) (Fin n) ℝ ↦ ∑ k : Fin r, A i k * B k j)
    fun_prop

private theorem continuous_const_matrix_mul_transpose {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) :
    Continuous (fun L : Matrix (Fin n) (Fin r) ℝ ↦ U * Lᵀ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous (fun L : Matrix (Fin n) (Fin r) ℝ ↦ ∑ k : Fin r, U i k * L j k)
    fun_prop

private theorem frobenius_inner_smul_right_matrix {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪A, c • B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

private theorem norm_smul_matrix {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
    Matrix.matrixFrobNorm_smul, Real.norm_eq_abs]

/-- **Pre-truncation local error bound of continuous abc-PSI**: under Lipschitz gradient `(A2)`,
bounded gradient `(A3)`, and rank-`r` tangent residual bound `(A4)`, one continuous abc-PSI step
satisfies `‖Y_hat₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2` with
constants completely independent of singular values of `S₀`. -/
theorem norm_preTrunc_abcPSIStep_sub_gradFlow_le {m n r r_hat : ℕ}
    {c_l B ε t₀ h ϑ : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ} {Y_hat₁ Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁) :
    ‖Y_hat₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2 := by
  rw [isContABCPSIStep_iff] at hstep
  rcases hstep with ⟨hh, hU₀, hV₀, hK₀, hdK, haug, hL₀, hdL, hY_hat₁, _⟩
  rcases isOrthoAugmentation_iff.mp haug with ⟨hU_hat, hU_hat_U₀, hU_hat_K⟩
  set Y₀ : Matrix (Fin m) (Fin n) ℝ := U₀ * S₀ * V₀ᵀ
  let Y_K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun τ ↦ K τ * V₀ᵀ
  let Y_L : ℝ → Matrix (Fin m) (Fin n) ℝ := fun τ ↦ U_hat * (L τ)ᵀ
  let W : ℝ → Matrix (Fin m) (Fin n) ℝ := fun τ ↦ gradFlow hsmooth (τ - t₀) Y₀
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le (by linarith)
  have hY₀_K : Y_K t₀ = Y₀ := by simp only [Y_K, hK₀, Y₀]
  have hY₀_L : Y_L t₀ = Y₀ := by
    calc Y_L t₀ = U_hat * (V₀ * (U_hatᵀ * U₀ * S₀)ᵀ)ᵀ := by simp only [Y_L, hL₀]
      _ = (U_hat * U_hatᵀ) * U₀ * S₀ * V₀ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Y₀ := by rw [← basisProj_def, basisProj_aug_mul_prev haug]
  have hdYK : ∀ τ ∈ Set.Icc t₀ (t₀ + h), HasDerivAt Y_K (-g (Y_K τ) * basisProj V₀) τ := by
    intro τ hτ
    simpa only [Y_K, basisProj_def, Matrix.mul_assoc] using hasDerivAt_mul_const (hdK τ hτ) V₀ᵀ
  have hdYL : ∀ τ ∈ Set.Icc t₀ (t₀ + h), HasDerivAt Y_L (-(basisProj U_hat * g (Y_L τ))) τ := by
    intro τ hτ
    have hd := hasDerivAt_const_mul_transpose U_hat (hdL τ hτ)
    convert hd using 1
    simp only [Y_L, basisProj_def, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hK_cont : ContinuousOn K (Set.Icc t₀ (t₀ + h)) := continuousOn_of_hasDerivAt_Icc hdK
  have hL_cont : ContinuousOn L (Set.Icc t₀ (t₀ + h)) := continuousOn_of_hasDerivAt_Icc hdL
  have hYK_cont : ContinuousOn Y_K (Set.Icc t₀ (t₀ + h)) :=
    (continuous_matrix_mul_const V₀ᵀ).comp_continuousOn hK_cont
  have hYL_cont : ContinuousOn Y_L (Set.Icc t₀ (t₀ + h)) :=
    (continuous_const_matrix_mul_transpose U_hat).comp_continuousOn hL_cont
  have hW_cont : Continuous W :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_gradFlow hsmooth s Y₀).continuousAt).comp
      (continuous_id.sub continuous_const)
  have hgW_cont : Continuous fun τ ↦ g (W τ) := hsmooth.continuous_grad.comp hW_cont
  have hgYL_mul_cont : ContinuousOn (fun τ ↦ basisProj U_hat * g (Y_L τ)) (Set.Icc t₀ (t₀ + h)) :=
    (continuous_const_matrix_mul (basisProj U_hat)).comp_continuousOn
      (hsmooth.continuous_grad.comp_continuousOn hYL_cont)
  have hgYL_cont : ContinuousOn (fun τ ↦ -(basisProj U_hat * g (Y_L τ))) (Set.Icc t₀ (t₀ + h)) :=
    hgYL_mul_cont.neg
  have hgYK_mul_cont : ContinuousOn (fun τ ↦ g (Y_K τ) * basisProj V₀) (Set.Icc t₀ (t₀ + h)) :=
    (continuous_matrix_mul_const (basisProj V₀)).comp_continuousOn
      (hsmooth.continuous_grad.comp_continuousOn hYK_cont)
  have hgYK_cont : ContinuousOn (fun τ ↦ -g (Y_K τ) * basisProj V₀) (Set.Icc t₀ (t₀ + h)) := by
    have hneg : ContinuousOn (fun τ ↦ -(g (Y_K τ) * basisProj V₀)) (Set.Icc t₀ (t₀ + h)) :=
      hgYK_mul_cont.neg
    simpa only [Matrix.neg_mul] using hneg
  have hY_hat₁_int : Y_hat₁ = Y₀ - ∫ τ in t₀..(t₀ + h), basisProj U_hat * g (Y_L τ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hdYL τ (hIcc ▸ hτ)) (hgYL_cont.mono (by rw [hIcc])).intervalIntegrable
    rw [intervalIntegral.integral_neg, hY₀_L] at hftc
    calc Y_hat₁ = Y_L (t₀ + h) := hY_hat₁
      _ = Y₀ + (Y_L (t₀ + h) - Y₀) := by abel
      _ = Y₀ - ∫ τ in t₀..(t₀ + h), basisProj U_hat * g (Y_L τ) := by
            rw [← hftc]; abel
  have hgrad_int : gradFlow hsmooth h Y₀ = Y₀ - ∫ τ in t₀..(t₀ + h), g (W τ) :=
    gradFlow_eq_sub_shifted_integral hsmooth t₀ h Y₀
  have hint_diff : Y_hat₁ - gradFlow hsmooth h Y₀ =
      ∫ τ in t₀..(t₀ + h), (g (W τ) - basisProj U_hat * g (Y_L τ)) := by
    rw [hY_hat₁_int, hgrad_int]
    have h1 := hgW_cont.intervalIntegrable (μ := volume) t₀ (t₀ + h)
    have h2 := (hgYL_mul_cont.mono (by rw [hIcc])).intervalIntegrable (μ := volume)
    rw [show (Y₀ - ∫ τ in t₀..(t₀ + h), basisProj U_hat * g (Y_L τ)) -
        (Y₀ - ∫ τ in t₀..(t₀ + h), g (W τ)) =
        (∫ τ in t₀..(t₀ + h), g (W τ)) -
          ∫ τ in t₀..(t₀ + h), basisProj U_hat * g (Y_L τ) by abel,
      ← intervalIntegral.integral_sub h1 h2]
  have hpoint : ∀ τ ∈ Set.Icc t₀ (t₀ + h),
      ‖g (W τ) - basisProj U_hat * g (Y_L τ)‖ ≤
        ‖(1 - basisProj U_hat) * g Y₀‖ + 2 * c_l * B * h := by
    intro τ hτ
    have hsplit : g (W τ) - basisProj U_hat * g (Y_L τ) =
        (basisProj U_hat * (g Y₀ - g (Y_L τ))) +
          (g (W τ) - g Y₀) + (1 - basisProj U_hat) * g Y₀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    have hterm1 : ‖basisProj U_hat * (g Y₀ - g (Y_L τ))‖ ≤ c_l * B * h := by
      have hYL_dist : ‖Y₀ - Y_L τ‖ ≤ B * h := by
        rw [← hY₀_L]
        have := norm_sub_integral_le_of_norm_deriv_le hτ hdYL hgYL_cont (fun s _ ↦ by
          rw [norm_neg]
          exact (norm_basisProj_mul_le hU_hat _).trans (hB _))
        simpa only [add_sub_cancel_left] using this
      calc ‖basisProj U_hat * (g Y₀ - g (Y_L τ))‖
          ≤ ‖g Y₀ - g (Y_L τ)‖ := norm_basisProj_mul_le hU_hat _
        _ ≤ c_l * ‖Y₀ - Y_L τ‖ := hsmooth.lipschitz _ _
        _ ≤ c_l * (B * h) := mul_le_mul_of_nonneg_left hYL_dist hsmooth.nonneg
        _ = c_l * B * h := by ring
    have hterm2 : ‖g (W τ) - g Y₀‖ ≤ c_l * B * h := by
      have hW_dist : ‖W τ - Y₀‖ ≤ B * h := by
        rw [norm_sub_rev]
        exact norm_gradFlow_shifted_sub_self_le hsmooth hB hτ Y₀
      calc ‖g (W τ) - g Y₀‖ ≤ c_l * ‖W τ - Y₀‖ := hsmooth.lipschitz _ _
        _ ≤ c_l * (B * h) := mul_le_mul_of_nonneg_left hW_dist hsmooth.nonneg
        _ = c_l * B * h := by ring
    calc ‖g (W τ) - basisProj U_hat * g (Y_L τ)‖
        ≤ ‖basisProj U_hat * (g Y₀ - g (Y_L τ)) + (g (W τ) - g Y₀)‖ +
            ‖(1 - basisProj U_hat) * g Y₀‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (‖basisProj U_hat * (g Y₀ - g (Y_L τ))‖ + ‖g (W τ) - g Y₀‖) +
            ‖(1 - basisProj U_hat) * g Y₀‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖(1 - basisProj U_hat) * g Y₀‖ + 2 * c_l * B * h := by linarith
  have hstep1 : ‖Y_hat₁ - gradFlow hsmooth h Y₀‖ ≤
      h * ‖(1 - basisProj U_hat) * g Y₀‖ + 2 * c_l * B * h ^ 2 := by
    rw [hint_diff]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
      (C := ‖(1 - basisProj U_hat) * g Y₀‖ + 2 * c_l * B * h)
      fun τ hτ ↦ hpoint τ (by
        have hu : Set.uIoc t₀ (t₀ + h) = Set.Ioc t₀ (t₀ + h) := Set.uIoc_of_le (by linarith)
        rw [hu] at hτ
        exact Set.Ioc_subset_Icc_self hτ)
    have habs : |t₀ + h - t₀| = h := by
      rw [add_sub_cancel_left, abs_of_nonneg hh]
    rw [habs] at hbound
    linarith
  have hdecomp : (1 - basisProj U_hat) * g Y₀ =
      (1 - basisProj U_hat) * (g Y₀ * basisProj V₀) +
        (1 - basisProj U_hat) * ((1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀)) := by
    have hsplit_g : g Y₀ = factoredTangentProj U₀ V₀ (g Y₀) +
        (1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀) := by
      rw [← sub_factoredTangentProj_eq]; abel
    have htan : (1 - basisProj U_hat) * factoredTangentProj U₀ V₀ (g Y₀) =
        (1 - basisProj U_hat) * (g Y₀ * basisProj V₀) := by
      have h1 : (1 - basisProj U_hat) * (basisProj U₀ * g Y₀) = 0 := by
        rw [basisProj_def U₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_hat_U₀,
          Matrix.zero_mul, Matrix.zero_mul]
      have h2 : (1 - basisProj U_hat) * (basisProj U₀ * g Y₀ * basisProj V₀) = 0 := by
        rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
      rw [factoredTangentProj_apply, Matrix.mul_add, Matrix.mul_sub, h1, h2, sub_zero, zero_add]
    calc (1 - basisProj U_hat) * g Y₀
        = (1 - basisProj U_hat) * factoredTangentProj U₀ V₀ (g Y₀) +
            (1 - basisProj U_hat) * ((1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀)) := by
          conv_lhs => rw [hsplit_g, Matrix.mul_add]
      _ = _ := by rw [htan]
  have hres_term : h * ‖(1 - basisProj U_hat) * ((1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀))‖ ≤
      h * ε := by
    refine mul_le_mul_of_nonneg_left ?_ hh
    refine (norm_one_sub_basisProj_mul_le hU_hat _).trans ?_
    exact norm_compl_basisProj_mul_le_of_rank_residual hsmooth.continuous_grad hres hU₀ hV₀ S₀
  have htan_term : h * ‖(1 - basisProj U_hat) * (g Y₀ * basisProj V₀)‖ ≤ c_l * B * h ^ 2 := by
    have hann_diff : (1 - basisProj U_hat) * (Y_K (t₀ + h) - Y₀) = 0 := by
      rw [Matrix.mul_sub, one_sub_basisProj_aug_mul_eval haug S₀ V₀, sub_zero]
      dsimp only [Y_K]
      rw [← Matrix.mul_assoc, hU_hat_K, Matrix.zero_mul]
    have hsmul_eq : h • ((1 - basisProj U_hat) * (g Y₀ * basisProj V₀)) =
        (1 - basisProj U_hat) * (h • (g Y₀ * basisProj V₀) + (Y_K (t₀ + h) - Y₀)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, hann_diff, add_zero]
    have hYK_int : Y_K (t₀ + h) - Y₀ = -∫ τ in t₀..(t₀ + h), g (Y_K τ) * basisProj V₀ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hdYK τ (hIcc ▸ hτ)) (hgYK_cont.mono (by rw [hIcc])).intervalIntegrable
      have hneg_fn : (fun τ ↦ -g (Y_K τ) * basisProj V₀) =
          fun τ ↦ -(g (Y_K τ) * basisProj V₀) := funext fun τ ↦ Matrix.neg_mul _ _
      rw [hneg_fn, intervalIntegral.integral_neg, hY₀_K] at hftc
      exact hftc.symm
    have hconst_int : h • (g Y₀ * basisProj V₀) =
        ∫ _τ in t₀..(t₀ + h), g Y₀ * basisProj V₀ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    have hcomb_int : h • (g Y₀ * basisProj V₀) + (Y_K (t₀ + h) - Y₀) =
        ∫ τ in t₀..(t₀ + h), (g Y₀ - g (Y_K τ)) * basisProj V₀ := by
      have hi1 := (continuousOn_const :
        ContinuousOn (fun _τ ↦ g Y₀ * basisProj V₀)
          (Set.uIcc t₀ (t₀ + h))).intervalIntegrable (μ := volume)
      have hi2 := (hgYK_mul_cont.mono (by rw [hIcc])).intervalIntegrable (μ := volume)
      rw [hconst_int, hYK_int, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [Matrix.sub_mul]
    have h_norm_int : ‖∫ τ in t₀..(t₀ + h), (g Y₀ - g (Y_K τ)) * basisProj V₀‖ ≤
        c_l * B * h ^ 2 := by
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
        (f := fun τ ↦ (g Y₀ - g (Y_K τ)) * basisProj V₀) (C := c_l * B * h) fun τ hτ ↦ by
        have hτ' : τ ∈ Set.Icc t₀ (t₀ + h) := by
          have hu : Set.uIoc t₀ (t₀ + h) = Set.Ioc t₀ (t₀ + h) := Set.uIoc_of_le (by linarith)
          rw [hu] at hτ
          exact Set.Ioc_subset_Icc_self hτ
        have hYK_dist : ‖Y₀ - Y_K τ‖ ≤ B * h := by
          rw [← hY₀_K]
          have := norm_sub_integral_le_of_norm_deriv_le hτ' hdYK hgYK_cont (fun s _ ↦ by
            rw [Matrix.neg_mul, norm_neg]
            exact (norm_mul_basisProj_le hV₀ _).trans (hB _))
          simpa only [add_sub_cancel_left] using this
        calc ‖(g Y₀ - g (Y_K τ)) * basisProj V₀‖
            ≤ ‖g Y₀ - g (Y_K τ)‖ := norm_mul_basisProj_le hV₀ _
          _ ≤ c_l * ‖Y₀ - Y_K τ‖ := hsmooth.lipschitz _ _
          _ ≤ c_l * (B * h) := mul_le_mul_of_nonneg_left hYK_dist hsmooth.nonneg
          _ = c_l * B * h := by ring
      have habs : |t₀ + h - t₀| = h := by
        rw [add_sub_cancel_left, abs_of_nonneg hh]
      rw [habs] at hbound
      linarith
    calc h * ‖(1 - basisProj U_hat) * (g Y₀ * basisProj V₀)‖
        = ‖h • ((1 - basisProj U_hat) * (g Y₀ * basisProj V₀))‖ := by
          rw [norm_smul_matrix, abs_of_nonneg hh]
      _ = ‖(1 - basisProj U_hat) * (h • (g Y₀ * basisProj V₀) + (Y_K (t₀ + h) - Y₀))‖ := by
          rw [hsmul_eq]
      _ ≤ ‖h • (g Y₀ * basisProj V₀) + (Y_K (t₀ + h) - Y₀)‖ :=
          norm_one_sub_basisProj_mul_le hU_hat _
      _ = ‖∫ τ in t₀..(t₀ + h), (g Y₀ - g (Y_K τ)) * basisProj V₀‖ := by rw [hcomb_int]
      _ ≤ c_l * B * h ^ 2 := h_norm_int
  have hproj_norm : h * ‖(1 - basisProj U_hat) * g Y₀‖ ≤ h * ε + c_l * B * h ^ 2 := by
    calc h * ‖(1 - basisProj U_hat) * g Y₀‖
        ≤ h * (‖(1 - basisProj U_hat) * (g Y₀ * basisProj V₀)‖ +
            ‖(1 - basisProj U_hat) * ((1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀))‖) :=
          mul_le_mul_of_nonneg_left (hdecomp ▸ norm_add_le _ _) hh
      _ = h * ‖(1 - basisProj U_hat) * (g Y₀ * basisProj V₀)‖ +
            h * ‖(1 - basisProj U_hat) * ((1 - basisProj U₀) * g Y₀ * (1 - basisProj V₀))‖ := by
          ring
      _ ≤ c_l * B * h ^ 2 + h * ε := add_le_add htan_term hres_term
      _ = h * ε + c_l * B * h ^ 2 := by ring
  linarith

/-- **Post-truncation local error bound of continuous abc-PSI**: adding the truncation defect
`‖Y_hat₁ - Y₁‖ ≤ ϑ` yields
`‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2 + ϑ`,
repairing the `ϑ / h` typo in the one-step bound. -/
theorem norm_abcPSIStep_sub_gradFlow_le {m n r r_hat : ℕ}
    {c_l B ε t₀ h ϑ : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ} {Y_hat₁ Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁) :
    ‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2 + ϑ := by
  have hpre := norm_preTrunc_abcPSIStep_sub_gradFlow_le hsmooth hB hres hstep
  have htrunc : ‖Y_hat₁ - Y₁‖ ≤ ϑ := (isContABCPSIStep_iff.mp hstep).2.2.2.2.2.2.2.2.2
  have hsplit : Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ) =
      (Y_hat₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)) - (Y_hat₁ - Y₁) := by abel
  calc ‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖
      ≤ ‖Y_hat₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ + ‖Y_hat₁ - Y₁‖ :=
        hsplit ▸ norm_sub_le _ _
    _ ≤ (h * ε + 3 * c_l * B * h ^ 2) + ϑ := add_le_add hpre htrunc

/-- **Repaired horizon-uniform global error bound for continuous abc-PSI**: combining the one-step
local defect bound with exact-flow Lady Windermere error transport
(`NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon`) on `[0, T]` gives the global bound
`(3 * c_l * B * gronwallEnvelope c_l T) * h + gronwallEnvelope c_l T * ε + exp (c_l * T) * δ +
gronwallEnvelope c_l T * (ϑ / h)`. Note that the paper's unamplified `ε + c₁ h + c₂ δ + ϑ / h`
statement omits the necessary `gronwallEnvelope c_l T` amplification factor on `ε` and `ϑ / h`
(which is refuted in `Errata.lean`). -/
theorem norm_abcPSIStep_traj_sub_gradFlow_le_horizon {m n r : ℕ}
    {c_l B ε δ ϑ h T : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {Y : ℕ → Matrix (Fin m) (Fin n) ℝ} {W₀ : Matrix (Fin m) (Fin n) ℝ} {n_steps : ℕ}
    (hh : 0 < h) (hnT : (n_steps : ℝ) * h ≤ T) (hε : 0 ≤ ε) (hϑ : 0 ≤ ϑ)
    (hinit : ‖Y 0 - W₀‖ ≤ δ)
    (hsteps : ∀ k < n_steps, ∃ (r_hat : ℕ) (t₀ : ℝ)
      (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
      (V₀ : Matrix (Fin n) (Fin r) ℝ) (K : ℝ → Matrix (Fin m) (Fin r) ℝ)
      (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) (L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ)
      (Y_hat₁ : Matrix (Fin m) (Fin n) ℝ),
      Y k = U₀ * S₀ * V₀ᵀ ∧
        IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ (Y (k + 1))) :
    ‖Y n_steps - gradFlow hsmooth ((n_steps : ℝ) * h) W₀‖ ≤
      (3 * c_l * B * gronwallEnvelope c_l T) * h +
        gronwallEnvelope c_l T * ε +
        Real.exp (c_l * T) * δ + gronwallEnvelope c_l T * (ϑ / h) := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hc₁ : 0 ≤ 3 * c_l * B := mul_nonneg (mul_nonneg (by norm_num) hsmooth.nonneg) hB0
  have hloc : ∀ k < n_steps,
      ‖Y (k + 1) - TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth) h (Y k)‖ ≤
        (3 * c_l * B) * h ^ 2 + 1 * h * ε + ϑ := by
    intro k hk
    rcases hsteps k hk with ⟨_, t₀, U₀, S₀, V₀, K, U_hat, L, Y_hat₁, hYk, hstep⟩
    rw [← gradFlow_def, hYk]
    exact (norm_abcPSIStep_sub_gradFlow_le hsmooth hB hres hstep).trans_eq (by ring)
  have hglob := NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon
    (lipschitzWith_neg_grad hsmooth) hh hnT hc₁ zero_le_one hε hϑ hinit hloc
  rw [← gradFlow_def, Real.coe_toNNReal c_l hsmooth.nonneg, one_mul] at hglob
  exact hglob.trans_eq (by ring)

/-- Existence of a continuous abc-PSI step from any orthonormal factor tuple `(U₀, S₀, V₀)`
under `TauCeti.HasLipschitzGrad`, constructed via `TauCeti.flowOfLipschitz` and
`canonicalOrthoAug`. -/
theorem exists_contABCPSIStep {m n r : ℕ} {c_l : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t₀ : ℝ) {h ϑ : ℝ}
    (hh : 0 ≤ h) (hϑ : 0 ≤ ϑ) {U₀ : Matrix (Fin m) (Fin r) ℝ}
    (hU₀ : U₀.IsOrthonormalCols) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ} (hV₀ : V₀.IsOrthonormalCols) :
    ∃ (r_hat : ℕ) (K : ℝ → Matrix (Fin m) (Fin r) ℝ)
      (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) (L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ)
      (Y_hat₁ Y₁ : Matrix (Fin m) (Fin n) ℝ),
      IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ := by
  let vK : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin m) (Fin r) ℝ := fun K' ↦ -g (K' * V₀ᵀ) * V₀
  have hvK : LipschitzWith c_l.toNNReal vK := by
    refine LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c_l hsmooth.nonneg]
    have hdiff : vK K₁ - vK K₂ = (g (K₂ * V₀ᵀ) - g (K₁ * V₀ᵀ)) * V₀ := by
      dsimp only [vK]
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.sub_mul]
      abel
    calc ‖vK K₁ - vK K₂‖
        ≤ ‖g (K₂ * V₀ᵀ) - g (K₁ * V₀ᵀ)‖ := hdiff ▸ norm_mul_of_orthonormal hV₀ _
      _ ≤ c_l * ‖K₂ * V₀ᵀ - K₁ * V₀ᵀ‖ := hsmooth.lipschitz _ _
      _ = c_l * ‖K₁ - K₂‖ := by
          rw [← Matrix.sub_mul, norm_right_mul_transpose_of_orthonormal hV₀, norm_sub_rev]
  let K : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vK hvK (t - t₀) (U₀ * S₀)
  let U_hat := canonicalOrthoAug U₀ (K (t₀ + h))
  have haug : IsOrthoAugmentation U₀ (K (t₀ + h)) U_hat :=
    isOrthoAugmentation_canonicalOrthoAug U₀ (K (t₀ + h))
  have hU_hat : U_hat.IsOrthonormalCols := (isOrthoAugmentation_iff.mp haug).1
  let vL : Matrix (Fin n) (Fin (min m (r + r))) ℝ →
      Matrix (Fin n) (Fin (min m (r + r))) ℝ := fun L' ↦ -(g (U_hat * L'ᵀ))ᵀ * U_hat
  have hvL : LipschitzWith c_l.toNNReal vL := by
    refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c_l hsmooth.nonneg]
    have hdiff : vL L₁ - vL L₂ = (g (U_hat * L₂ᵀ) - g (U_hat * L₁ᵀ))ᵀ * U_hat := by
      dsimp only [vL]
      rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.sub_mul,
        ← Matrix.transpose_sub]
    calc ‖vL L₁ - vL L₂‖
        ≤ ‖(g (U_hat * L₂ᵀ) - g (U_hat * L₁ᵀ))ᵀ‖ := hdiff ▸ norm_mul_of_orthonormal hU_hat _
      _ = ‖g (U_hat * L₂ᵀ) - g (U_hat * L₁ᵀ)‖ := Matrix.frobenius_norm_transpose _
      _ ≤ c_l * ‖U_hat * L₂ᵀ - U_hat * L₁ᵀ‖ := hsmooth.lipschitz _ _
      _ = c_l * ‖L₁ - L₂‖ := by
          rw [← Matrix.mul_sub, ← Matrix.transpose_sub, norm_left_mul_of_orthonormal hU_hat,
            Matrix.frobenius_norm_transpose, norm_sub_rev]
  let L : ℝ → Matrix (Fin n) (Fin (min m (r + r))) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vL hvL (t - t₀) (V₀ * (U_hatᵀ * U₀ * S₀)ᵀ)
  let Y_hat₁ : Matrix (Fin m) (Fin n) ℝ := U_hat * (L (t₀ + h))ᵀ
  refine ⟨min m (r + r), K, U_hat, L, Y_hat₁, Y_hat₁, ?_⟩
  rw [isContABCPSIStep_iff]
  refine ⟨hh, hU₀, hV₀, ?_, ?_, haug, ?_, ?_, rfl, ?_⟩
  · simp [K]
  · intro t _
    exact hasDerivAt_matrix_of_frobenius (by
      have ht_sub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t₀
      simpa only [Function.comp_def, K, one_smul] using
        (TauCeti.hasDerivAt_flowOfLipschitz hvK (U₀ * S₀) (t - t₀)).scomp t ht_sub)
  · simp [L]
  · intro t _
    exact hasDerivAt_matrix_of_frobenius (by
      have ht_sub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t₀
      simpa only [Function.comp_def, L, one_smul] using
        (TauCeti.hasDerivAt_flowOfLipschitz hvL
          (V₀ * (U_hatᵀ * U₀ * S₀)ᵀ) (t - t₀)).scomp t ht_sub)
  · simpa only [sub_self, norm_zero] using hϑ

/-! ### 3. Lemma 5.5 & Appendix A: Quadratic Smoothness Upper Bound -/

/-- Quadratic smoothness upper bound proved directly via the Fundamental Theorem of Calculus along
the line segment `t ↦ Z₂ + t • (Z₁ - Z₂)` and Cauchy–Schwarz, matching
`TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq` and correcting the negated
inner-product sign slip in the paper (refuted in `Errata.lean`). -/
theorem loss_le_add_inner_add_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c_l : ℝ} {ℓ : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (Z₁ Z₂ : E) :
    ℓ Z₁ ≤ ℓ Z₂ + ⟪g Z₂, Z₁ - Z₂⟫ + (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2 := by
  let Z : ℝ → E := fun t ↦ Z₂ + t • (Z₁ - Z₂)
  have hZ : ∀ t : ℝ, HasDerivAt Z (Z₁ - Z₂) t := fun t ↦ by
    simpa only [Z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (Z₁ - Z₂)).const_add Z₂
  have hℓ : ∀ t : ℝ, HasDerivAt (fun s ↦ ℓ (Z s)) ⟪g (Z t), Z₁ - Z₂⟫ t := fun t ↦
    (hsmooth.hasFDerivAt (Z t)).comp_hasDerivAt t (hZ t)
  have hZ_cont : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Continuous fun t ↦ ⟪g (Z t), Z₁ - Z₂⟫ :=
    (hsmooth.continuous_grad.comp hZ_cont).inner continuous_const
  have hftc : ℓ Z₁ - ℓ Z₂ = ∫ t in (0 : ℝ)..1, ⟪g (Z t), Z₁ - Z₂⟫ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hℓ t)
      (hcont.intervalIntegrable 0 1)
    simpa [Z] using h.symm
  have hconst : ⟪g Z₂, Z₁ - Z₂⟫ = ∫ _t in (0 : ℝ)..1, ⟪g Z₂, Z₁ - Z₂⟫ := by
    simp
  have hdiff_int : ℓ Z₁ - (ℓ Z₂ + ⟪g Z₂, Z₁ - Z₂⟫) =
      ∫ t in (0 : ℝ)..1, ⟪g (Z t) - g Z₂, Z₁ - Z₂⟫ := by
    have hsub : ℓ Z₁ - (ℓ Z₂ + ⟪g Z₂, Z₁ - Z₂⟫) =
        (∫ t in (0 : ℝ)..1, ⟪g (Z t), Z₁ - Z₂⟫) -
          ∫ _t in (0 : ℝ)..1, ⟪g Z₂, Z₁ - Z₂⟫ := by
      rw [← hftc, ← hconst]; abel
    rw [hsub, ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]
  have hmono : ∫ t in (0 : ℝ)..1, ⟪g (Z t) - g Z₂, Z₁ - Z₂⟫ ≤
      ∫ t in (0 : ℝ)..1, (c_l * ‖Z₁ - Z₂‖ ^ 2) * t := by
    have hint_left : Continuous fun t ↦ ⟪g (Z t) - g Z₂, Z₁ - Z₂⟫ :=
      ((hsmooth.continuous_grad.comp hZ_cont).sub continuous_const).inner continuous_const
    refine intervalIntegral.integral_mono_on zero_le_one
      (hint_left.intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    calc ⟪g (Z t) - g Z₂, Z₁ - Z₂⟫
        ≤ ‖g (Z t) - g Z₂‖ * ‖Z₁ - Z₂‖ := real_inner_le_norm _ _
      _ ≤ (c_l * ‖Z t - Z₂‖) * ‖Z₁ - Z₂‖ :=
          mul_le_mul_of_nonneg_right (hsmooth.lipschitz _ _) (norm_nonneg _)
      _ = (c_l * ‖Z₁ - Z₂‖ ^ 2) * t := by
          simp only [Z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have heval : ∫ t in (0 : ℝ)..1, (c_l * ‖Z₁ - Z₂‖ ^ 2) * t = (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

/-! ### 4. Theorem 5.6: Discrete Loss Descent of Algorithm 1 -/

/-- Exact pre-truncation one-step loss-descent inequality for discrete Algorithm 1 under
`TauCeti.HasLipschitzGrad`:
`ℓ (abcPSIStep g h τ st).1 ≤ ℓ st.eval - (1 - h * c_l / 2) * h * ‖basisProj U_hat * g st.eval‖ ^ 2`,
where `U_hat = canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)`. -/
theorem loss_abcPSIStep_preTrunc_le {m n : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (h τ : ℝ) (st : ABCPSIState m n) :
    ℓ (abcPSIStep g h τ st).1 ≤ ℓ st.eval -
      (1 - h * c_l / 2) * h *
        ‖basisProj (canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)) * g st.eval‖ ^ 2 := by
  set U_hat := canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)
  have haug : IsOrthoAugmentation st.K (abcEulerKStep g h st.K st.V) U_hat :=
    isOrthoAugmentation_canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)
  have hU_hat : U_hat.IsOrthonormalCols := (isOrthoAugmentation_iff.mp haug).1
  have hquad := loss_le_add_inner_add_half_mul_norm_sq hsmooth (abcPSIStep g h τ st).1 st.eval
  have hstep_sub : (abcPSIStep g h τ st).1 - st.eval = -(h • (basisProj U_hat * g st.eval)) := by
    rw [abcPSIStep_preTrunc_eq g h τ st]
    abel
  rw [hstep_sub, inner_neg_right, frobenius_inner_smul_right_matrix,
    frobenius_inner_basisProj_eq_norm_sq hU_hat (g st.eval), norm_neg, norm_smul_matrix,
    mul_pow, sq_abs] at hquad
  linarith

/-- Monotonic pre-truncation loss descent `ℓ (abcPSIStep g h τ st).1 ≤ ℓ st.eval` whenever
`0 ≤ h` and `h * c_l ≤ 2`. -/
theorem loss_abcPSIStep_preTrunc_le_eval {m n : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {h : ℝ} (hh : 0 ≤ h) (hhc : h * c_l ≤ 2)
    (τ : ℝ) (st : ABCPSIState m n) :
    ℓ (abcPSIStep g h τ st).1 ≤ ℓ st.eval := by
  have hdesc := loss_abcPSIStep_preTrunc_le hsmooth h τ st
  have hcoeff : 0 ≤ 1 - h * c_l / 2 := by linarith
  have hdrop : 0 ≤ (1 - h * c_l / 2) * h *
      ‖basisProj (canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)) * g st.eval‖ ^ 2 :=
    mul_nonneg (mul_nonneg hcoeff hh) (sq_nonneg _)
  linarith

end Papers.arxiv_2502_03006
