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

public import Papers.arxiv_2512_22697.MinimaxPacking

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Information-Theoretic Minimax Lower Bound for Noisy Instrumental Variable Regression

This module establishes the main information-theoretic minimax squared $\ell_2$ estimation lower
bounds (both for $r_* \ge 8$ via Fano's inequality and for all $r_* \ge 1$ by combining Fano with
Le Cam's two-point bound), weak-alignment estimation breakdown (bounded and unbounded parameter
classes), subspace-overlap and unit-scaled reformulations, low-rank rate simplification, and
balanced-spectrum rate optimality of canonical correlation regression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.minimax_lower_bound_all_rank`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_rank8`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_all_rank_unbounded`: Theorem 3 over bounded,
  low-rank-bounded, and unbounded parameter spaces across all $r_* \ge 1$ and $r_* \ge 8$.
* `Papers.arxiv_2512_22697.minimax_lower_bound_weak_alignment_bounded`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_weak_alignment_unbounded`: weak-alignment
  breakdown ($\gtrsim B^2$ when norm-bounded; $=\infty$ when norm-unbounded).
* `Papers.arxiv_2512_22697.oracleWeightedCorr_singularValue_zero_bounds`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_overlap`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_unit_scaled`: singular-value overlap bounds and
  unit-scaled Theorem 3 display.
* `Papers.arxiv_2512_22697.genCondNum_subspaceOverlap_sq_eq`,
  `Papers.arxiv_2512_22697.minimax_rate_low_rank_simplification`,
  `Papers.arxiv_2512_22697.minimax_matches_pca_variance_balanced`,
  `Papers.arxiv_2512_22697.minimax_matches_cca_variance_balanced`: Remarks 1 and 2.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Section `\label{sec:lower-bound}` (`5_lower.tex:20-96`) and
Appendix `\label{sec:lower-bound-proof}` (`A_proofs.tex:459-593`): Theorem `\label{thm:minimax-lb}`,
Remarks `\label{rem:lb-low-rank-regime}` and `\label{rem:lb-ub-match}`, weak-alignment breakdown,
and the remark relaxing Assumption `\label{ass:rank8}` to all $r_* \ge 1$.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix

/-- **Minimax lower bound for all positive oracle ranks** (`\label{thm:minimax-lb}` together with
Remark relaxing `\label{ass:rank8}`, `5_lower.tex:20-36`, `A_proofs.tex:463-593`): holds over both
`LowRankBoundedIVParam n p k B` and `BoundedIVParam n p B`, and under both
`exogenousGaussianIVKernel` and `reducedFormGaussianIVKernel`. -/
theorem minimax_lower_bound_all_rank {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hr : 1 ≤ (oracleWeightedCorr DX DW).rank)
    {σ_ε σ_X σ_W B : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 < B)
    (hlow : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 <
      (oracleWeightedCorr DX DW).singularValue 0 ^ 2) :
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  let rStar := (oracleWeightedCorr DX DW).rank
  let s₁ := (oracleWeightedCorr DX DW).singularValue 0
  let rate := minimaxRate rStar s₁ σ_ε σ_X
  obtain ⟨DΔ, hDΔ⟩ := exists_isRankCompactSVD (oracleWeightedCorr DX DW)
  have hden_pos : 0 < s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 := sub_pos.mpr hlow
  have hmax_eq : rate =
      (σ_ε ^ 2 * (rStar : ℝ)) / (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2) :=
    minimaxRate_eq_left hlow
  let u : ℝ := min (B ^ 2) (8 * minimaxNoiseConst * rate)
  have hu_nn : 0 ≤ u := le_min (sq_nonneg B)
    (mul_nonneg (mul_nonneg (by norm_num) minimaxNoiseConst_pos.le) (by rw [hmax_eq]; positivity))
  have hscale : u * (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2) ≤
      8 * minimaxNoiseConst * σ_ε ^ 2 * (rStar : ℝ) := by
    calc u * (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2)
        ≤ (8 * minimaxNoiseConst * rate) *
            (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
      _ = 8 * minimaxNoiseConst * σ_ε ^ 2 * (rStar : ℝ) := by
          rw [hmax_eq]; field_simp [hden_pos.ne']
  obtain ⟨hcore_ex, hcore_red⟩ := minimax_lower_bound_of_scale hDX hDW hDΔ hr hε hX hW hB.le
    hu_nn (min_le_left _ _) hscale
  have h8c_lt1 : 8 * minimaxNoiseConst ≤ 1 := by
    rw [minimaxNoiseConst_def]; linarith [Real.log_two_lt_d9]
  have hlb_le : minimaxLowerConst * min (B ^ 2) rate ≤ u / 32 := by
    have hmin : 8 * minimaxNoiseConst * min (B ^ 2) rate ≤ u := by
      refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (mul_nonneg (by norm_num) minimaxNoiseConst_pos.le))
      calc 8 * minimaxNoiseConst * min (B ^ 2) rate ≤ 1 * B ^ 2 :=
            mul_le_mul h8c_lt1 (min_le_left _ _)
              (le_min (sq_nonneg B) (by rw [hmax_eq]; positivity)) zero_le_one
        _ = B ^ 2 := one_mul _
    rw [minimaxNoiseConst_def] at hmin; rw [minimaxLowerConst_def]; linarith
  have hex := (ENNReal.ofReal_le_ofReal hlb_le).trans hcore_ex
  have hred := (ENNReal.ofReal_le_ofReal hlb_le).trans hcore_red
  exact ⟨hex, hex.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2),
    hred, hred.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2)⟩

/-- **Theorem 3 under Assumption 11**:
specialization of `minimax_lower_bound_all_rank` to `HasRankAtLeastEight DX DW` ($8 \le r_*$). -/
theorem minimax_lower_bound_rank8 {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hr8 : HasRankAtLeastEight DX DW)
    {σ_ε σ_X σ_W B : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 < B)
    (hlow : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 <
      (oracleWeightedCorr DX DW).singularValue 0 ^ 2) :
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) (minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  have hr1 : 1 ≤ (oracleWeightedCorr DX DW).rank := by
    have h8 := hasRankAtLeastEight_iff.mp hr8; omega
  have hall := minimax_lower_bound_all_rank hDX hDW hr1 hε hX hW hB hlow
  exact ⟨hall.2.1, hall.2.2.2⟩

/-- Uncapped minimax lower bound over `LowRankIVParam n p k` and unrestricted
$\mathbb{R}^{n \times p} \times \mathbb{R}^p$ (without norm radius $B$). -/
theorem minimax_lower_bound_all_rank_unbounded {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hr : 1 ≤ (oracleWeightedCorr DX DW).rank)
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W)
    (hlow : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 <
      (oracleWeightedCorr DX DW).singularValue 0 ^ 2) :
    ENNReal.ofReal (minimaxLowerConst * minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X) ≤
      minimaxRisk (sqEuclideanLoss fun θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
        θ.2) (exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W) ∧
    ENNReal.ofReal (minimaxLowerConst * minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * minimaxRate (oracleWeightedCorr DX DW).rank
        ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X) ≤
      minimaxRisk (sqEuclideanLoss fun θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
        θ.2) (reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W) := by
  let rate := minimaxRate (oracleWeightedCorr DX DW).rank
    ((oracleWeightedCorr DX DW).singularValue 0) σ_ε σ_X
  have hrate_pos : 0 < rate := by
    dsimp [rate]; rw [minimaxRate_eq_left hlow]
    exact div_pos (mul_pos (sq_pos_of_pos hε) (by exact_mod_cast hr)) (sub_pos.mpr hlow)
  let B : ℝ := Real.sqrt rate
  obtain ⟨hex, -, hred, -⟩ := minimax_lower_bound_all_rank hDX hDW hr hε hX hW
    (Real.sqrt_pos.mpr hrate_pos) hlow
  change ENNReal.ofReal (minimaxLowerConst * min (B ^ 2) rate) ≤ _ at hex hred
  rw [Real.sq_sqrt hrate_pos.le, min_self] at hex hred
  have hex1 := hex.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.1)
  have hred1 := hred.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.1)
  exact ⟨hex1, hex1.trans (minimaxRisk_comap_le _ Prod.snd measurable_subtype_coe),
    hred1, hred1.trans (minimaxRisk_comap_le _ Prod.snd measurable_subtype_coe)⟩

/-- **Weak-alignment breakdown** (bounded parameter norm, `5_lower.tex:88-96`): when
$\sigma_1(\Delta_*)^2 \le c_1 r_* \sigma_X^2$, the minimax squared error is at least $B^2 / 32$
regardless of how small $\sigma_\varepsilon > 0$ is. -/
theorem minimax_lower_bound_weak_alignment_bounded {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hr : 1 ≤ (oracleWeightedCorr DX DW).rank)
    {σ_ε σ_X σ_W B : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 ≤ B)
    (hweak : (oracleWeightedCorr DX DW).singularValue 0 ^ 2 ≤
      minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2) :
    ENNReal.ofReal (B ^ 2 / 32) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (B ^ 2 / 32) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  obtain ⟨DΔ, hDΔ⟩ := exists_isRankCompactSVD (oracleWeightedCorr DX DW)
  refine minimax_lower_bound_of_scale hDX hDW hDΔ hr hε hX hW hB (sq_nonneg B) le_rfl ?_
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) (sub_nonpos.mpr hweak)).trans
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) minimaxNoiseConst_pos.le) (sq_nonneg σ_ε))
      (Nat.cast_nonneg _))

/-- **Weak-alignment breakdown** (unbounded parameter norm, `5_lower.tex:90`): when
$\sigma_1(\Delta_*)^2 \le c_1 r_* \sigma_X^2$, the minimax squared $\ell_2$ risk equals $\infty$. -/
theorem minimax_lower_bound_weak_alignment_unbounded {n p q k ℓ : ℕ}
    {X₀ : Matrix (Fin n) (Fin p) ℝ} {W₀ : Matrix (Fin n) (Fin q) ℝ}
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hr : 1 ≤ (oracleWeightedCorr DX DW).rank) {σ_ε σ_X σ_W : ℝ}
    (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W)
    (hweak : (oracleWeightedCorr DX DW).singularValue 0 ^ 2 ≤
      minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2) :
    minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
      ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) = ⊤ ∧
    minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
      ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
        Subtype.val measurable_subtype_coe) = ⊤ := by
  have haux : ∀ c : ℝ≥0, (c : ℝ≥0∞) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
      (c : ℝ≥0∞) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankIVParam n p k ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
    intro c
    let B : ℝ := Real.sqrt (32 * (c : ℝ))
    obtain ⟨hex, hred⟩ := minimax_lower_bound_weak_alignment_bounded hDX hDW hr hε hX hW
      (Real.sqrt_nonneg _) hweak
    have hval : ENNReal.ofReal (B ^ 2 / 32) = (c : ℝ≥0∞) := by
      dsimp [B]
      rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num),
        ENNReal.ofReal_coe_nnreal]
    rw [hval] at hex hred
    exact ⟨hex.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.1),
      hred.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.1)⟩
  exact ⟨ENNReal.eq_top_of_forall_nnreal_le fun c ↦ (haux c).1,
    ENNReal.eq_top_of_forall_nnreal_le fun c ↦ (haux c).2⟩

/-- Two-sided singular-value bounds relating $\sigma_1(\Delta_*)$ and $\sigma_1(\widetilde{U}_*^\top
U_*)$ via $\sigma_{\min}(X_0)$ and $\sigma_{\max}(X_0)$. -/
theorem oracleWeightedCorr_singularValue_zero_bounds {n p q k ℓ : ℕ}
    {X₀ : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    (DW : Matrix.CompactSVD n q ℓ) (hDX : IsRankCompactSVD DX X₀) (hk : 1 ≤ k) :
    X₀.singularValue (k - 1) * (subspaceOverlap DW.U DX.U).singularValue 0 ≤
        (oracleWeightedCorr DX DW).singularValue 0 ∧
      (oracleWeightedCorr DX DW).singularValue 0 ≤
        (subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0 := by
  have hdiag_norm : Matrix.spectralNorm (Matrix.diagonal DX.s) = X₀.singularValue 0 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm]; nth_rw 1 [hDX.eq_eval]
    rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc,
      hDX.isOrthonormalCols_U.singularValue_mul_left,
      hDX.isOrthonormalCols_V.singularValue_mul_transpose_right]
  refine ⟨?_, ?_⟩
  · have hk1 : k - 1 < k := by omega
    have hsk : X₀.singularValue (k - 1) = DX.s ⟨k - 1, hk1⟩ :=
      (hDX.s_eq_singularValue ⟨k - 1, hk1⟩).symm
    have hsk_pos : 0 < X₀.singularValue (k - 1) := hsk ▸ hDX.s_pos ⟨k - 1, hk1⟩
    have hinv_eq : subspaceOverlap DW.U DX.U =
        oracleWeightedCorr DX DW * Matrix.diagonal (fun i ↦ (DX.s i)⁻¹) := by
      rw [subspaceOverlap_def, oracleWeightedCorr_def, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun i : Fin k ↦ DX.s i * (DX.s i)⁻¹) = 1 := by
        convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hDX.s_pos i).ne'
      rw [h1, Matrix.mul_one]
    have hinv_norm : Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (DX.s i)⁻¹)) ≤
        (X₀.singularValue (k - 1))⁻¹ := by
      refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hsk_pos.le)).mpr fun x ↦ ?_
      have hsq : ‖(Matrix.diagonal (fun i ↦ (DX.s i)⁻¹)).toEuclideanLin x‖ ^ 2 ≤
          ((X₀.singularValue (k - 1))⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hc := Matrix.mulVec_diagonal (fun i ↦ (DX.s i)⁻¹) x.ofLp j
        change ‖(Matrix.diagonal (fun i ↦ (DX.s i)⁻¹) *ᵥ x.ofLp) j‖ ^ 2 ≤ _
        rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        have hle : (DX.s j)⁻¹ ≤ (X₀.singularValue (k - 1))⁻¹ := by
          rw [hsk]
          exact inv_anti₀ (hDX.s_pos ⟨k - 1, hk1⟩)
            (hDX.antitone_s (by simp [Fin.le_iff_val_le_val]; omega))
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr (hDX.s_pos j).le) hle 2) (sq_nonneg _)
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (inv_nonneg.mpr hsk_pos.le) (norm_nonneg x))
        (by simpa only [sq] using hsq)
    have hsub : (subspaceOverlap DW.U DX.U).singularValue 0 ≤
        (oracleWeightedCorr DX DW).singularValue 0 * (X₀.singularValue (k - 1))⁻¹ := by
      rw [Matrix.singularValue_zero_eq_spectralNorm,
        Matrix.singularValue_zero_eq_spectralNorm (oracleWeightedCorr DX DW)]
      nth_rw 1 [hinv_eq]
      exact (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hinv_norm (Matrix.spectralNorm_nonneg _))
    rw [mul_comm]; exact (le_div_iff₀ hsk_pos).mp (by simpa [div_eq_mul_inv] using hsub)
  · rw [oracleWeightedCorr_def, Matrix.singularValue_zero_eq_spectralNorm,
      subspaceOverlap_def, Matrix.singularValue_zero_eq_spectralNorm, ← hdiag_norm]
    exact Matrix.spectralNorm_mul_le _ _

/-- **Subspace-overlap minimax lower bound** deduced from $\sigma_1(\Delta_*) \le
\sigma_1(\widetilde{U}_*^\top U_*) \sigma_1(X_0)$. -/
theorem minimax_lower_bound_overlap {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hk : 1 ≤ k) (hr : 1 ≤ (oracleWeightedCorr DX DW).rank)
    {σ_ε σ_X σ_W B : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 < B)
    (hlow : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 <
      ((subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0) ^ 2) :
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2)
        (minimaxRate (oracleWeightedCorr DX DW).rank
          ((subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2)
        (minimaxRate (oracleWeightedCorr DX DW).rank
          ((subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0) σ_ε σ_X)) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  let rStar := (oracleWeightedCorr DX DW).rank
  let s₁ := (oracleWeightedCorr DX DW).singularValue 0
  let sUpper := (subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0
  let rate := minimaxRate rStar sUpper σ_ε σ_X
  have hs1_le : s₁ ^ 2 ≤ sUpper ^ 2 :=
    pow_le_pow_left₀ (Matrix.singularValue_nonneg _ 0)
      (oracleWeightedCorr_singularValue_zero_bounds DW hDX hk).2 2
  by_cases hs1_low : minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 < s₁ ^ 2
  · obtain ⟨-, hex, -, hred⟩ := minimax_lower_bound_all_rank hDX hDW hr hε hX hW hB hs1_low
    have hrate_le : minimaxLowerConst * min (B ^ 2) rate ≤
        minimaxLowerConst * min (B ^ 2) (minimaxRate rStar s₁ σ_ε σ_X) := by
      refine mul_le_mul_of_nonneg_left (min_le_min_left (B ^ 2) ?_) minimaxLowerConst_pos.le
      dsimp [rate]; rw [minimaxRate_eq_left hlow, minimaxRate_eq_left hs1_low]
      exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hs1_low) (by linarith)
    exact ⟨(ENNReal.ofReal_le_ofReal hrate_le).trans hex,
      (ENNReal.ofReal_le_ofReal hrate_le).trans hred⟩
  · obtain ⟨hex, hred⟩ := minimax_lower_bound_weak_alignment_bounded hDX hDW hr hε hX hW hB.le
      (le_of_not_gt hs1_low)
    have hle : minimaxLowerConst * min (B ^ 2) rate ≤ B ^ 2 / 32 := by
      have h1 : min (B ^ 2) rate ≤ B ^ 2 := min_le_left _ _
      rw [minimaxLowerConst_def]
      nlinarith [Real.log_two_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 2), sq_nonneg B]
    exact ⟨(ENNReal.ofReal_le_ofReal hle).trans
        (hex.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2)),
      (ENNReal.ofReal_le_ofReal hle).trans
        (hred.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2))⟩

/-- **Unit-scaled Theorem 3 formula** (`5_lower.tex:28-34`): when $\sigma_{\max}(X_0) = 1$ and
$\sigma_{\min}(W_0) = 1$, the lower bound takes the exact displayed form in terms of
$\sigma_{\max}(\widetilde{U}_*^\top U_*)^2$ and $\sigma_{\min}(W_0)^2$. -/
theorem minimax_lower_bound_unit_scaled {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hk : 1 ≤ k) (hr : 1 ≤ (oracleWeightedCorr DX DW).rank)
    (hX_unit : X₀.singularValue 0 = 1) (hW_unit : W₀.singularValue (ℓ - 1) = 1)
    {σ_ε σ_X σ_W B : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 < B)
    (hlow : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 *
        W₀.singularValue (ℓ - 1) ^ 2 < (subspaceOverlap DW.U DX.U).singularValue 0 ^ 2) :
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2)
        (max ((σ_ε ^ 2 * ((oracleWeightedCorr DX DW).rank : ℝ) * W₀.singularValue (ℓ - 1) ^ 2) /
            ((subspaceOverlap DW.U DX.U).singularValue 0 ^ 2 -
              minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 *
                W₀.singularValue (ℓ - 1) ^ 2))
          ((σ_ε ^ 2 * ((oracleWeightedCorr DX DW).rank : ℝ) * W₀.singularValue (ℓ - 1) ^ 2) /
            (subspaceOverlap DW.U DX.U).singularValue 0 ^ 2))) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (minimaxLowerConst * min (B ^ 2)
        (max ((σ_ε ^ 2 * ((oracleWeightedCorr DX DW).rank : ℝ) * W₀.singularValue (ℓ - 1) ^ 2) /
            ((subspaceOverlap DW.U DX.U).singularValue 0 ^ 2 -
              minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 *
                W₀.singularValue (ℓ - 1) ^ 2))
          ((σ_ε ^ 2 * ((oracleWeightedCorr DX DW).rank : ℝ) * W₀.singularValue (ℓ - 1) ^ 2) /
            (subspaceOverlap DW.U DX.U).singularValue 0 ^ 2))) ≤
      minimaxRisk (sqEuclideanLoss fun θ : BoundedIVParam n p B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  have hlow' : minimaxNoiseConst * ((oracleWeightedCorr DX DW).rank : ℝ) * σ_X ^ 2 <
      ((subspaceOverlap DW.U DX.U).singularValue 0 * X₀.singularValue 0) ^ 2 := by
    simpa [hX_unit, hW_unit] using hlow
  simpa [minimaxRate_def, hX_unit, hW_unit] using
    minimax_lower_bound_overlap hDX hDW hk hr hε hX hW hB hlow'

/-- Generalized condition-number identity (`5_lower.tex:42-48`) in Remark 1. -/
theorem genCondNum_subspaceOverlap_sq_eq {n q ℓ k : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ) :
    (subspaceOverlap U_W U_X).singularValue 0 ^ 2 / W₀.singularValue (ℓ - 1) ^ 2 =
      genCondNum (subspaceOverlap U_W U_X) W₀ ℓ ^ 2 := by
  rw [genCondNum_def, div_pow]

/-- **Remark 1: Low-rank regime simplification** (`\label{rem:lb-low-rank-regime}`,
`5_lower.tex:38-55`): when $c_1 r_* \sigma_X^2 \le \frac{1}{2} s_1^2$, `minimaxRate` lies between
$1$ and $2$ times the single-term rate $\frac{\sigma_\varepsilon^2 r_*}{s_1^2}$. -/
theorem minimax_rate_low_rank_simplification {rStar : ℕ} {s₁ σ_ε σ_X : ℝ} (hs₁ : 0 < s₁)
    (hregime : minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 ≤ (1 / 2) * s₁ ^ 2) :
    (σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2 ≤ minimaxRate rStar s₁ σ_ε σ_X ∧
      minimaxRate rStar s₁ σ_ε σ_X ≤ 2 * ((σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2) := by
  rw [minimaxRate_def]
  refine ⟨le_max_right _ _, max_le ?_ ?_⟩
  · have hhalf : (1 / 2) * s₁ ^ 2 ≤ s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 := by
      linarith
    calc (σ_ε ^ 2 * (rStar : ℝ)) / (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2)
        ≤ (σ_ε ^ 2 * (rStar : ℝ)) / ((1 / 2) * s₁ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = 2 * ((σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2) := by field_simp [hs₁.ne']
  · have : 0 ≤ (σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2 := by positivity
    linarith

private theorem oracleWeightedCorr_singularValue_zero_sq_le_cond {n p q k ℓ : ℕ}
    {X₀ : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    (DW : Matrix.CompactSVD n q ℓ) (hDX : IsRankCompactSVD DX X₀) (hk : 1 ≤ k)
    (hover : HasFullSubspaceOverlap DW.U DX.U) {κ_M xUpper : ℝ}
    (hbalM : condNum (subspaceOverlap DW.U DX.U) k ≤ κ_M) (hxUpper : X₀.singularValue 0 ≤ xUpper) :
    0 < (subspaceOverlap DW.U DX.U).singularValue (k - 1) ∧
      0 < (oracleWeightedCorr DX DW).singularValue 0 ∧
      (oracleWeightedCorr DX DW).singularValue 0 ^ 2 ≤
        κ_M ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 * xUpper ^ 2 := by
  have hk1 : k - 1 < k := by omega
  have hXmin_pos : 0 < X₀.singularValue (k - 1) :=
    (hDX.s_eq_singularValue ⟨k - 1, hk1⟩) ▸ hDX.s_pos ⟨k - 1, hk1⟩
  have hMmin_pos : 0 < (subspaceOverlap DW.U DX.U).singularValue (k - 1) := by
    rw [subspaceOverlap_def]; exact (hasFullSubspaceOverlap_iff_singularValue_pos hk).mp hover
  have hM0_pos : 0 < (subspaceOverlap DW.U DX.U).singularValue 0 :=
    lt_of_lt_of_le hMmin_pos (Matrix.singularValue_antitone _ (Nat.zero_le _))
  have hMmax_le : (subspaceOverlap DW.U DX.U).singularValue 0 ≤
      κ_M * (subspaceOverlap DW.U DX.U).singularValue (k - 1) := by
    rwa [condNum_def, div_le_iff₀ hMmin_pos] at hbalM
  have hs1_pos : 0 < (oracleWeightedCorr DX DW).singularValue 0 :=
    lt_of_lt_of_le (mul_pos hXmin_pos hM0_pos)
      (oracleWeightedCorr_singularValue_zero_bounds DW hDX hk).1
  have hs1_le : (oracleWeightedCorr DX DW).singularValue 0 ≤
      (κ_M * (subspaceOverlap DW.U DX.U).singularValue (k - 1)) * xUpper :=
    ((oracleWeightedCorr_singularValue_zero_bounds DW hDX hk).2).trans
      (mul_le_mul hMmax_le hxUpper (Matrix.singularValue_nonneg X₀ 0)
        (le_trans hM0_pos.le hMmax_le))
  refine ⟨hMmin_pos, hs1_pos, ?_⟩
  have hp := pow_le_pow_left₀ hs1_pos.le hs1_le 2
  linarith [show ((κ_M * (subspaceOverlap DW.U DX.U).singularValue (k - 1)) * xUpper) ^ 2 =
    κ_M ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 * xUpper ^ 2 by ring]

/-- **Remark 2 (PCA-2SLS / scale-equivariant optimality)** (`\label{rem:lb-ub-match}`,
`5_lower.tex:67-76`): under $\kappa(X_0) \le \kappa_X$ and $\kappa(\widetilde{U}_*^\top U_*) \le
\kappa_M$, the Theorem 1 variance functional for PCA weights matches the minimax lower bound rate
$\frac{\sigma_\varepsilon^2 r_*}{\sigma_1(\Delta_*)^2}$ up to
$\frac{\kappa_M^2 \kappa_X^2}{c_\ell^2 c_k^2}$. -/
theorem minimax_matches_pca_variance_balanced {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} (DW : Matrix.CompactSVD n q ℓ)
    (hDX : IsRankCompactSVD DX X₀) (hk : 1 ≤ k) (hover : HasFullSubspaceOverlap DW.U DX.U)
    {c_ℓ c_k κ_X κ_M σ_ε : ℝ} (hcℓ : 0 < c_ℓ) (hck : 0 < c_k)
    (hbalX : condNum X₀ k ≤ κ_X) (hbalM : condNum (subspaceOverlap DW.U DX.U) k ≤ κ_M)
    (rStar : ℕ) :
    (σ_ε ^ 2 * (rStar : ℝ)) /
        (c_ℓ ^ 2 * c_k ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
          X₀.singularValue (k - 1) ^ 2) ≤
      (κ_M ^ 2 * κ_X ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) *
        ((σ_ε ^ 2 * (rStar : ℝ)) / (oracleWeightedCorr DX DW).singularValue 0 ^ 2) := by
  have hk1 : k - 1 < k := by omega
  have hXmin_pos : 0 < X₀.singularValue (k - 1) :=
    (hDX.s_eq_singularValue ⟨k - 1, hk1⟩) ▸ hDX.s_pos ⟨k - 1, hk1⟩
  have hXmax_le : X₀.singularValue 0 ≤ κ_X * X₀.singularValue (k - 1) := by
    rwa [condNum_def, div_le_iff₀ hXmin_pos] at hbalX
  obtain ⟨hMmin_pos, hs1_pos, hs1_sq⟩ := oracleWeightedCorr_singularValue_zero_sq_le_cond DW hDX
    hk hover hbalM hXmax_le
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnn : 0 ≤ (σ_ε ^ 2 * (rStar : ℝ)) * (c_ℓ ^ 2 * c_k ^ 2) := by positivity
  nlinarith [show κ_M ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
      (κ_X * X₀.singularValue (k - 1)) ^ 2 =
    κ_M ^ 2 * κ_X ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
      X₀.singularValue (k - 1) ^ 2 by ring]

/-- **Remark 2 (CCA-2SLS optimality)** (`\label{rem:lb-ub-match}`, `5_lower.tex:67-76`): for
CCA-2SLS ($A_L = \widetilde{\Sigma}_*^{-1}$, $A_R = I_k$), under $\kappa(W_0) \le \kappa_W$ and
$\kappa(\widetilde{U}_*^\top U_*) \le \kappa_M$, the Theorem 1 variance functional matches both the
unit-scaled display $\frac{\sigma_\varepsilon^2 r_* \sigma_\ell(W_0)^2}{
\sigma_1(\widetilde{U}_*^\top U_*)^2}$ up to $\frac{\kappa_W^2 \kappa_M^2}{c_\ell^2 c_k^2}$ and
the general minimax rate $\frac{\sigma_\varepsilon^2 r_*}{\sigma_1(\Delta_*)^2}$ up to
$\frac{\sigma_1(W_0)^2 \sigma_1(X_0)^2 \kappa_M^2}{c_\ell^2 c_k^2}$. -/
theorem minimax_matches_cca_variance_balanced {n p q k ℓ : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X₀)
    (hDW : IsRankCompactSVD DW W₀) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hover : HasFullSubspaceOverlap DW.U DX.U)
    {c_ℓ c_k κ_W κ_M σ_ε : ℝ} (hcℓ : 0 < c_ℓ) (hck : 0 < c_k)
    (hbalW : condNum W₀ ℓ ≤ κ_W) (hbalM : condNum (subspaceOverlap DW.U DX.U) k ≤ κ_M)
    (rStar : ℕ) :
    (σ_ε ^ 2 * (rStar : ℝ)) /
        (c_ℓ ^ 2 * c_k ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
          (W₀.singularValue 0)⁻¹ ^ 2) ≤
      (κ_W ^ 2 * κ_M ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) *
        ((σ_ε ^ 2 * (rStar : ℝ) * W₀.singularValue (ℓ - 1) ^ 2) /
          (subspaceOverlap DW.U DX.U).singularValue 0 ^ 2) ∧
    (σ_ε ^ 2 * (rStar : ℝ)) /
        (c_ℓ ^ 2 * c_k ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
          (W₀.singularValue 0)⁻¹ ^ 2) ≤
      (W₀.singularValue 0 ^ 2 * X₀.singularValue 0 ^ 2 * κ_M ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) *
        ((σ_ε ^ 2 * (rStar : ℝ)) / (oracleWeightedCorr DX DW).singularValue 0 ^ 2) := by
  have hℓ1 : ℓ - 1 < ℓ := by omega
  have hWmin_pos : 0 < W₀.singularValue (ℓ - 1) :=
    (hDW.s_eq_singularValue ⟨ℓ - 1, hℓ1⟩) ▸ hDW.s_pos ⟨ℓ - 1, hℓ1⟩
  have hW0_pos : 0 < W₀.singularValue 0 :=
    lt_of_lt_of_le hWmin_pos (Matrix.singularValue_antitone _ (Nat.zero_le _))
  obtain ⟨hMmin_pos, hs1_pos, hs1_sq⟩ := oracleWeightedCorr_singularValue_zero_sq_le_cond DW hDX
    hk hover hbalM le_rfl
  have hM0_pos : 0 < (subspaceOverlap DW.U DX.U).singularValue 0 :=
    lt_of_lt_of_le hMmin_pos (Matrix.singularValue_antitone _ (Nat.zero_le _))
  have hWmax_le : W₀.singularValue 0 ≤ κ_W * W₀.singularValue (ℓ - 1) := by
    rwa [condNum_def, div_le_iff₀ hWmin_pos] at hbalW
  have hMmax_le : (subspaceOverlap DW.U DX.U).singularValue 0 ≤
      κ_M * (subspaceOverlap DW.U DX.U).singularValue (k - 1) := by
    rwa [condNum_def, div_le_iff₀ hMmin_pos] at hbalM
  have hcca_eq : (σ_ε ^ 2 * (rStar : ℝ)) /
      (c_ℓ ^ 2 * c_k ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 *
        (W₀.singularValue 0)⁻¹ ^ 2) = (σ_ε ^ 2 * (rStar : ℝ) * W₀.singularValue 0 ^ 2) /
      (c_ℓ ^ 2 * c_k ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2) := by
    rw [inv_pow]; field_simp [hcℓ.ne', hck.ne', hMmin_pos.ne', hW0_pos.ne']
  have hnn : 0 ≤ (σ_ε ^ 2 * (rStar : ℝ)) * (c_ℓ ^ 2 * c_k ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hcca_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hW_sq : W₀.singularValue 0 ^ 2 ≤ κ_W ^ 2 * W₀.singularValue (ℓ - 1) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hW0_pos.le hWmax_le 2
    have hM_sq : (subspaceOverlap DW.U DX.U).singularValue 0 ^ 2 ≤
        κ_M ^ 2 * (subspaceOverlap DW.U DX.U).singularValue (k - 1) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hM0_pos.le hMmax_le 2
    have hprod := mul_le_mul hW_sq hM_sq (sq_nonneg _) (by positivity)
    nlinarith
  · rw [hcca_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod := mul_le_mul_of_nonneg_left hs1_sq (sq_nonneg (W₀.singularValue 0))
    nlinarith

end Papers.arxiv_2512_22697
