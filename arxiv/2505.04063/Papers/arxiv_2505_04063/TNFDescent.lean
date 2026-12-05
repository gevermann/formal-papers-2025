module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.Subproblems

/-!
# Descent and Subgradient Estimates for TNF-ADMM (`arXiv:2505.04063v1`, §3.3 & §C.1)

This module formalizes the dual-difference, augmented Lagrangian descent, and limiting
subgradient estimates for the TNF-ADMM algorithm (eq. (11)):

* Norm and Fermat helpers: `tFrobNorm_le_sqrt_mul_tensorNuclearNorm`, `isTNFADMMSeq_Y_eq`, and
  `tnfState_eta`.
* Lemma 1 (`lemma_1_tnf_Y_diff_sq_le`, eq. (17)): sharp repaired dual-difference bound for
  `k ≥ 1` with coefficient `8 * M^2 / δ^6`.
* Lemma 2 (`lemma_2_tnfLagrangian_descent`, eq. (18)): repaired descent inequality with
  `tnfDescentC1`, `tnfDescentC2`, and `exists_large_params_tnfDescentPos`.
* Lemma 3 (`lemma_3_tnfLagrangian_subgrad_bound`, eq. (19)): limiting subgradient bound
  `‖V^{(k+1)}‖^2 ≤ κ ‖C^{(k+1)} - C^{(k)}‖^2`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix Topology
open Matrix

/-! ### Section 1: Norm & Fermat Helpers -/

/-- Frobenius norm bounded by `√n₃` times the tensor nuclear norm. -/
lemma tFrobNorm_le_sqrt_mul_tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm A ≤ Real.sqrt (n₃ : ℝ) * tensorNuclearNorm A := by
  obtain ⟨U, S, V, hSVD⟩ := exists_orderedFullTSVD A
  rw [tFrobNorm_def, tFrobNormSq_eq_sum_orderedFullTSVD hSVD,
    tensorNuclearNorm_eq_sum_orderedFullTSVD hSVD]
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  let σ : Fin n₃ → Fin (min n₁ n₂) → ℝ := fun ξ j ↦ (tFftReal S ξ (iL j) (iR j)).re
  have hσ_nn : ∀ ξ j, 0 ≤ σ ξ j := fun ξ j ↦ (hSVD.2.1 ξ j).1
  have htot : ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j ^ 2 ≤
      (∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 :=
    (Finset.sum_le_sum fun ξ _ ↦
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hσ_nn ξ j).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun ξ _ ↦ Finset.sum_nonneg fun j _ ↦ hσ_nn ξ j)
  have hn3pos : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hn3pos.le)
      (Finset.sum_nonneg fun ξ _ ↦ Finset.sum_nonneg fun j _ ↦ hσ_nn ξ j)), ?_⟩
  have hsq : (Real.sqrt (n₃ : ℝ) *
      ((n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j)) ^ 2 =
      (n₃ : ℝ)⁻¹ * (∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn3pos.le, mul_pow, inv_pow]; field_simp [hn3pos.ne']
  rw [hsq]
  exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn3pos.le)

/-- Dual `Y`-multiplier formula from the `H`-subproblem Fermat condition and `Y`-update. -/
lemma isTNFADMMSeq_Y_eq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} {C : ℕ → TNFState n₁ n₂ n₃}
    (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C) (k : ℕ) :
    C (k + 1) 3 =
      -(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 := by
  have hk := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
  have hferm := tnfLagrangian_H_fermat X lam μ₁ μ₂ (C (k + 1) 0) (C (k + 1) 1)
    (C k 2) (C k 3) (C k 4) hk.2.1 hk.2.2.1
  rw [hk.2.2.2.2.1]
  have h2 : μ₁ • (C (k + 1) 0 - C (k + 1) 1) = -(μ₁ • (C (k + 1) 1 - C (k + 1) 0)) := by
    rw [← smul_neg, neg_sub]
  rw [h2, ← sub_eq_add_neg, ← sub_eq_zero]
  calc C k 3 - μ₁ • (C (k + 1) 1 - C (k + 1) 0) -
        -(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1
      = -(-(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) •
          C (k + 1) 1 + μ₁ • (C (k + 1) 1 - C (k + 1) 0) - C k 3) := by abel
    _ = 0 := by rw [hferm, neg_zero]

/-- Eta expansion for `TNFState` into its five component blocks. -/
lemma tnfState_eta {n₁ n₂ n₃ : ℕ} (s : TNFState n₁ n₂ n₃) :
    s = mkTNFStateVec (s 0) (s 1) (s 2) (s 3) (s 4) := by
  ext i; fin_cases i <;> simp

/-! ### Section 2: Lemma 1 (Repaired Dual-Difference Bound) -/

/-- Repaired Lemma 1 (eq. (17)): for `k ≥ 1`,
`‖Y^{(k+1)} - Y^{(k)}‖² ≤ (2 min(n₁, n₂) / δ⁴) ‖L^{(k+1)} - L^{(k)}‖² +
(8 M² / δ⁶) ‖H^{(k+1)} - H^{(k)}‖²`. -/
theorem lemma_1_tnf_Y_diff_sq_le {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} {C : ℕ → TNFState n₁ n₂ n₃}
    (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C) {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖) {k : ℕ} (hk : 1 ≤ k) :
    ‖C (k + 1) 3 - C k 3‖ ^ 2 ≤
      (2 * (min n₁ n₂ : ℝ) / δ ^ 4) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        (8 * M ^ 2 / δ ^ 6) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hY1 := isTNFADMMSeq_Y_eq hseq m
  have hY2 := isTNFADMMSeq_Y_eq hseq (m + 1)
  set L₁ := ofVec (C (m + 1) 0)
  set L₂ := ofVec (C (m + 1 + 1) 0)
  set H₁ := C (m + 1) 1
  set H₂ := C (m + 1 + 1) 1
  have hsplit : C (m + 1 + 1) 3 - C (m + 1) 3 =
      (tensorNuclearNorm L₁ - tensorNuclearNorm L₂) • ((‖H₂‖⁻¹ ^ 3) • H₂) +
        tensorNuclearNorm L₁ • ((‖H₁‖⁻¹ ^ 3) • H₁ - (‖H₂‖⁻¹ ^ 3) • H₂) := by
    rw [hY2, hY1, smul_sub, sub_smul]; simp only [smul_smul, neg_smul]; abel
  have hH₂_pos : 0 < ‖H₂‖ := lt_of_lt_of_le hδ (hA2 (m + 1 + 1))
  have ht1 : ‖(tensorNuclearNorm L₁ - tensorNuclearNorm L₂) • ((‖H₂‖⁻¹ ^ 3) • H₂)‖ ≤
      (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hH2_norm : ‖H₂‖⁻¹ ^ 3 * ‖H₂‖ ≤ δ⁻¹ ^ 2 := by
      rw [show ‖H₂‖⁻¹ ^ 3 * ‖H₂‖ = ‖H₂‖⁻¹ ^ 2 by field_simp [hH₂_pos.ne']]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ (hA2 (m + 1 + 1))) 2
    have hL_diff : |tensorNuclearNorm L₁ - tensorNuclearNorm L₂| ≤
        Real.sqrt (min n₁ n₂ : ℝ) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ := by
      calc |tensorNuclearNorm L₁ - tensorNuclearNorm L₂|
          ≤ tensorNuclearNorm (L₁ - L₂) := abs_tensorNuclearNorm_sub_le L₁ L₂
        _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * tFrobNorm (L₁ - L₂) :=
            tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm _
        _ = Real.sqrt (min n₁ n₂ : ℝ) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ := by
            rw [← norm_toVec, toVec_sub, toVec_ofVec, toVec_ofVec, norm_sub_rev]
    calc |tensorNuclearNorm L₁ - tensorNuclearNorm L₂| * (‖H₂‖⁻¹ ^ 3 * ‖H₂‖)
        ≤ (Real.sqrt (min n₁ n₂ : ℝ) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖) * δ⁻¹ ^ 2 :=
          mul_le_mul hL_diff hH2_norm (by positivity) (by positivity)
      _ = (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ := by
          rw [inv_pow, div_eq_mul_inv]; ring
  have ht2 : ‖tensorNuclearNorm L₁ • ((‖H₁‖⁻¹ ^ 3) • H₁ - (‖H₂‖⁻¹ ^ 3) • H₂)‖ ≤
      (2 * M / δ ^ 3) * ‖C (m + 1 + 1) 1 - C (m + 1) 1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (tensorNuclearNorm_nonneg _)]
    have hinv := norm_inv_norm_cubed_smul_sub_le hδ (hA2 (m + 1)) (hA2 (m + 1 + 1))
    rw [norm_sub_rev H₁ H₂] at hinv
    calc tensorNuclearNorm L₁ * ‖(‖H₁‖⁻¹ ^ 3) • H₁ - (‖H₂‖⁻¹ ^ 3) • H₂‖
        ≤ M * ((2 / δ ^ 3) * ‖H₂ - H₁‖) :=
          mul_le_mul (hA1 (m + 1)) hinv (norm_nonneg _)
            ((tensorNuclearNorm_nonneg L₁).trans (hA1 (m + 1)))
      _ = (2 * M / δ ^ 3) * ‖C (m + 1 + 1) 1 - C (m + 1) 1‖ := by ring
  have hnorm : ‖C (m + 1 + 1) 3 - C (m + 1) 3‖ ≤
      (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ +
        (2 * M / δ ^ 3) * ‖C (m + 1 + 1) 1 - C (m + 1) 1‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  set A := (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖
  set B := (2 * M / δ ^ 3) * ‖C (m + 1 + 1) 1 - C (m + 1) 1‖
  have hsq : ‖C (m + 1 + 1) 3 - C (m + 1) 3‖ ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (A - B)]
  have hA_sq :
      2 * A ^ 2 = (2 * (min n₁ n₂ : ℝ) / δ ^ 4) * ‖C (m + 1 + 1) 0 - C (m + 1) 0‖ ^ 2 := by
    dsimp [A]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
      show (δ ^ 2) ^ 2 = δ ^ 4 by ring]; ring
  have hB_sq : 2 * B ^ 2 = (8 * M ^ 2 / δ ^ 6) * ‖C (m + 1 + 1) 1 - C (m + 1) 1‖ ^ 2 := by
    dsimp [B]; rw [mul_pow, div_pow, mul_pow, show (δ ^ 3) ^ 2 = δ ^ 6 by ring]; ring
  linarith [hsq, hA_sq, hB_sq]

/-! ### Section 3: Lemma 2 (Repaired Descent) -/

/-- Repaired first descent coefficient `c₁` in Lemma 2 (eq. (18)). -/
noncomputable def tnfDescentC1 (n₁ n₂ : ℕ) (μ₁ μ₂ δ : ℝ) : ℝ :=
  (μ₁ + μ₂) / 2 - 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ ^ 4)

lemma tnfDescentC1_def (n₁ n₂ : ℕ) (μ₁ μ₂ δ : ℝ) :
    tnfDescentC1 n₁ n₂ μ₁ μ₂ δ =
      (μ₁ + μ₂) / 2 - 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ ^ 4) := by rfl

/-- Repaired second descent coefficient `c₂` in Lemma 2 (eq. (18)), using `8 * M² / (μ₁ * δ⁶)`. -/
noncomputable def tnfDescentC2 (μ₁ M δ : ℝ) : ℝ :=
  μ₁ / 2 - 3 * M / δ ^ 3 - 8 * M ^ 2 / (μ₁ * δ ^ 6)

lemma tnfDescentC2_def (μ₁ M δ : ℝ) :
    tnfDescentC2 μ₁ M δ = μ₁ / 2 - 3 * M / δ ^ 3 - 8 * M ^ 2 / (μ₁ * δ ^ 6) := by rfl

/-- Positivity of `tnfDescentC1` and `tnfDescentC2` for sufficiently large `μ₁` and any `μ₂ > 0`. -/
theorem exists_large_params_tnfDescentPos (n₁ n₂ : ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ₁ μ₂ : ℝ, μ₀ ≤ μ₁ → 0 < μ₂ →
      0 < tnfDescentC1 n₁ n₂ μ₁ μ₂ δ ∧ 0 < tnfDescentC2 μ₁ M δ := by
  set A := 2 * (min n₁ n₂ : ℝ) / δ ^ 4
  set B := 3 * M / δ ^ 3
  set D := 8 * M ^ 2 / δ ^ 6
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + 4 * A + 4 * B + 4 * D, by linarith, fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
  have hμ₁_1 : 1 ≤ μ₁ := by linarith
  have hA_le : 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ ^ 4) ≤ A := by
    rw [show 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ ^ 4) = A / μ₁ by dsimp [A]; ring]
    exact div_le_self hA hμ₁_1
  have hD_le : 8 * M ^ 2 / (μ₁ * δ ^ 6) ≤ D := by
    rw [show 8 * M ^ 2 / (μ₁ * δ ^ 6) = D / μ₁ by dsimp [D]; ring]
    exact div_le_self hD hμ₁_1
  refine ⟨by rw [tnfDescentC1_def]; linarith, by rw [tnfDescentC2_def]; linarith⟩

/-- Repaired Lemma 2 (eq. (18)): augmented Lagrangian descent for `k ≥ 1`. -/
theorem lemma_2_tnfLagrangian_descent {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C)
    {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖) {k : ℕ} (hk : 1 ≤ k) :
    tnfLagrangian X lam μ₁ μ₂ (C (k + 1)) ≤
      tnfLagrangian X lam μ₁ μ₂ (C k) -
        tnfDescentC1 n₁ n₂ μ₁ μ₂ δ * ‖C (k + 1) 0 - C k 0‖ ^ 2 -
        tnfDescentC2 μ₁ M δ * ‖C (k + 1) 1 - C k 1‖ ^ 2 -
        (μ₂ / 2) * ‖C (k + 1) 2 - C k 2‖ ^ 2 +
        μ₂⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2 := by
  have hseq_k := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
  have hHk_ne : C k 1 ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ (hA2 k)).ne'
  have hL_eq := (tnfLagrangian_L_subproblem_eq_tSVT X lam μ₁ μ₂ hμ₁ hμ₂ hHk_ne
    (C k 2) (C k 3) (C k 4) (C (k + 1) 0)).mp hseq_k.1
  have hL_gap :=
    tnfLagrangian_L_gap X lam μ₁ μ₂ hμ₁ hμ₂ hHk_ne (C k 2) (C k 3) (C k 4) (C k 0)
  dsimp only at hL_gap
  rw [← hL_eq, norm_sub_rev (C k 0) (C (k + 1) 0)] at hL_gap
  have hL_step : tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4)) +
      ((μ₁ + μ₂) / 2) * ‖C (k + 1) 0 - C k 0‖ ^ 2 ≤
      tnfLagrangian X lam μ₁ μ₂ (C k) := by
    conv_rhs => rw [tnfState_eta (C k)]
    exact hL_gap
  have hH_inv := inv_norm_le_linear_add_sq hδ (hA2 k) (hA2 (k + 1))
  have hH_lip := norm_inv_norm_cubed_smul_sub_le hδ (hA2 k) (hA2 (k + 1))
  have hYk1 := isTNFADMMSeq_Y_eq hseq k
  have hY_upd : C (k + 1) 3 = C k 3 + μ₁ • (C (k + 1) 0 - C (k + 1) 1) := hseq_k.2.2.2.2.1
  have hH_quad : (μ₁ / 2) * ‖C (k + 1) 0 - C (k + 1) 1‖ ^ 2 -
      (μ₁ / 2) * ‖C (k + 1) 0 - C k 1‖ ^ 2 +
      ⟪C k 3, C (k + 1) 0 - C (k + 1) 1⟫_ℝ - ⟪C k 3, C (k + 1) 0 - C k 1⟫_ℝ =
      -(μ₁ / 2) * ‖C (k + 1) 1 - C k 1‖ ^ 2 - ⟪C (k + 1) 3, C (k + 1) 1 - C k 1⟫_ℝ := by
    have hq1 : ‖C (k + 1) 0 - C (k + 1) 1‖ ^ 2 - ‖C (k + 1) 0 - C k 1‖ ^ 2 =
        ‖C (k + 1) 1‖ ^ 2 - ‖C k 1‖ ^ 2 - 2 * ⟪C (k + 1) 0, C (k + 1) 1 - C k 1⟫_ℝ := by
      rw [norm_sub_sq_real (C (k + 1) 0) (C (k + 1) 1),
        norm_sub_sq_real (C (k + 1) 0) (C k 1), inner_sub_right]; ring
    have hq2 := norm_sub_sq_real (C (k + 1) 1) (C k 1)
    have hL_rel : μ₁ * ⟪C (k + 1) 0, C (k + 1) 1 - C k 1⟫_ℝ =
        μ₁ * ⟪C (k + 1) 1, C (k + 1) 1 - C k 1⟫_ℝ +
          ⟪C (k + 1) 3 - C k 3, C (k + 1) 1 - C k 1⟫_ℝ := by
      rw [← real_inner_smul_left,
        show μ₁ • C (k + 1) 0 = μ₁ • C (k + 1) 1 + (C (k + 1) 3 - C k 3) by
          rw [hY_upd, smul_sub]; abel,
        inner_add_left, real_inner_smul_left]
    have hself : ⟪C (k + 1) 1, C (k + 1) 1 - C k 1⟫_ℝ =
        ‖C (k + 1) 1‖ ^ 2 - ⟪C (k + 1) 1, C k 1⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hin_y : ⟪C k 3, C (k + 1) 0 - C (k + 1) 1⟫_ℝ - ⟪C k 3, C (k + 1) 0 - C k 1⟫_ℝ =
        -⟪C k 3, C (k + 1) 1 - C k 1⟫_ℝ := by
      rw [← inner_sub_right, show (C (k + 1) 0 - C (k + 1) 1) - (C (k + 1) 0 - C k 1) =
        -(C (k + 1) 1 - C k 1) by abel, inner_neg_right]
    have h1 := congrArg ((μ₁ / 2) * ·) hq1
    have h2 := congrArg ((μ₁ / 2) * ·) hq2
    have h3 := congrArg (μ₁ * ·) hself
    have h4 := inner_sub_left (𝕜 := ℝ) (C (k + 1) 3) (C k 3) (C (k + 1) 1 - C k 1)
    ring_nf at h1 h2 h3 h4 hL_rel hin_y ⊢
    linarith only [h1, h2, h3, h4, hL_rel, hin_y]
  have hH_inn : -⟪C (k + 1) 3, C (k + 1) 1 - C k 1⟫_ℝ -
      tensorNuclearNorm (ofVec (C (k + 1) 0)) *
        ⟪(‖C k 1‖⁻¹ ^ 3) • C k 1, C (k + 1) 1 - C k 1⟫_ℝ ≤
      (2 * tensorNuclearNorm (ofVec (C (k + 1) 0)) / δ ^ 3) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by
    rw [show -⟪C (k + 1) 3, C (k + 1) 1 - C k 1⟫_ℝ -
        tensorNuclearNorm (ofVec (C (k + 1) 0)) *
          ⟪(‖C k 1‖⁻¹ ^ 3) • C k 1, C (k + 1) 1 - C k 1⟫_ℝ =
        tensorNuclearNorm (ofVec (C (k + 1) 0)) *
          ⟪(‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 - (‖C k 1‖⁻¹ ^ 3) • C k 1,
            C (k + 1) 1 - C k 1⟫_ℝ by
      rw [hYk1, neg_smul, inner_neg_left, neg_neg, mul_smul, real_inner_smul_left,
        inner_sub_left]; ring]
    rw [norm_sub_rev (C k 1) (C (k + 1) 1), norm_sub_rev ((‖C k 1‖⁻¹ ^ 3) • C k 1)] at hH_lip
    have hcs2 : ⟪(‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 - (‖C k 1‖⁻¹ ^ 3) • C k 1,
          C (k + 1) 1 - C k 1⟫_ℝ ≤ (2 / δ ^ 3) * ‖C (k + 1) 1 - C k 1‖ ^ 2 :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        ((mul_le_mul_of_nonneg_right hH_lip (norm_nonneg _)).trans (by ring_nf; rfl))
    calc tensorNuclearNorm (ofVec (C (k + 1) 0)) * ⟪_, _⟫_ℝ
        ≤ tensorNuclearNorm (ofVec (C (k + 1) 0)) * ((2 / δ ^ 3) * ‖C (k + 1) 1 - C k 1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (tensorNuclearNorm_nonneg _)
      _ = (2 * tensorNuclearNorm (ofVec (C (k + 1) 0)) / δ ^ 3) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by
        ring
  have hH_step : tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3) (C k 4)) -
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4)) ≤
      -(μ₁ / 2 - 3 * M / δ ^ 3) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by
    rw [tnfLagrangian_def, tnfLagrangian_def]
    simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
    have hmul_inv :=
      mul_le_mul_of_nonneg_left hH_inv (tensorNuclearNorm_nonneg (ofVec (C (k + 1) 0)))
    rw [mul_add, mul_sub] at hmul_inv
    have h123 : tensorNuclearNorm (ofVec (C (k + 1) 0)) *
          (1 / δ ^ 3 * ‖C (k + 1) 1 - C k 1‖ ^ 2) +
        2 * tensorNuclearNorm (ofVec (C (k + 1) 0)) / δ ^ 3 * ‖C (k + 1) 1 - C k 1‖ ^ 2 =
        3 * tensorNuclearNorm (ofVec (C (k + 1) 0)) / δ ^ 3 * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by ring
    have hM_mul : 3 * tensorNuclearNorm (ofVec (C (k + 1) 0)) / δ ^ 3 * ‖C (k + 1) 1 - C k 1‖ ^ 2 ≤
        3 * M / δ ^ 3 * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by gcongr; exact hA1 (k + 1)
    rw [div_eq_mul_inv (tensorNuclearNorm _) ‖C (k + 1) 1‖,
      div_eq_mul_inv (tensorNuclearNorm _) ‖C k 1‖]
    linarith [hmul_inv, hH_quad, hH_inn, hM_mul, h123]
  have hE_eq := (tnfLagrangian_E_subproblem_eq_tensorShrink X hlam μ₁ hμ₂
    (C (k + 1) 0) (C (k + 1) 1) (C k 3) (C k 4) (C (k + 1) 2)).mp hseq_k.2.2.2.1
  have hE_gap := tnfLagrangian_E_gap X hlam μ₁ hμ₂
    (C (k + 1) 0) (C (k + 1) 1) (C k 3) (C k 4) (C k 2)
  dsimp only at hE_gap
  rw [← hE_eq, norm_sub_rev (C k 2) (C (k + 1) 2)] at hE_gap
  have hYZ_step : tnfLagrangian X lam μ₁ μ₂ (C (k + 1)) -
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3) (C k 4)) =
      μ₁⁻¹ * ‖C (k + 1) 3 - C k 3‖ ^ 2 + μ₂⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2 := by
    conv_lhs => rw [tnfState_eta (C (k + 1))]
    rw [tnfLagrangian_def, tnfLagrangian_def]
    simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
    have hLH : C (k + 1) 0 - C (k + 1) 1 = μ₁⁻¹ • (C (k + 1) 3 - C k 3) := by
      rw [hY_upd, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₁.ne', one_smul]
    have hLEX : C (k + 1) 0 + C (k + 1) 2 - toVec X = μ₂⁻¹ • (C (k + 1) 4 - C k 4) := by
      rw [hseq_k.2.2.2.2.2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂.ne', one_smul]
    have h1 : ⟪C (k + 1) 3, C (k + 1) 0 - C (k + 1) 1⟫_ℝ -
        ⟪C k 3, C (k + 1) 0 - C (k + 1) 1⟫_ℝ = μ₁⁻¹ * ‖C (k + 1) 3 - C k 3‖ ^ 2 := by
      rw [← inner_sub_left, hLH, inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪C (k + 1) 4, C (k + 1) 0 + C (k + 1) 2 - toVec X⟫_ℝ -
        ⟪C k 4, C (k + 1) 0 + C (k + 1) 2 - toVec X⟫_ℝ = μ₂⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2 := by
      rw [← inner_sub_left, hLEX, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h1, h2]
  have hY_diff := mul_le_mul_of_nonneg_left
    (lemma_1_tnf_Y_diff_sq_le hseq hδ hA1 hA2 hk) (inv_nonneg.mpr hμ₁.le)
  rw [tnfDescentC1_def, tnfDescentC2_def]
  have hid1 : μ₁⁻¹ * ((2 * (min n₁ n₂ : ℝ) / δ ^ 4) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
      (8 * M ^ 2 / δ ^ 6) * ‖C (k + 1) 1 - C k 1‖ ^ 2) =
      (2 * (min n₁ n₂ : ℝ) / (μ₁ * δ ^ 4)) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        (8 * M ^ 2 / (μ₁ * δ ^ 6)) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by field_simp [hμ₁.ne']
  linarith [hL_step, hH_step, hE_gap, hYZ_step, hY_diff, hid1]

/-! ### Section 4: Lemma 3 (Subgradient Bound) -/

private lemma cross_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δ0 Δ1 Δ2 Δ3 Δ4 : E) :
    -2 * (‖Δ0‖ ^ 2 + ‖Δ1‖ ^ 2 + ‖Δ2‖ ^ 2 + ‖Δ3‖ ^ 2 + ‖Δ4‖ ^ 2) ≤
      ⟪Δ3, Δ0 - Δ1⟫_ℝ + ⟪Δ4, Δ0 + Δ2⟫_ℝ := by
  have h1 := abs_real_inner_le_norm Δ3 (Δ0 - Δ1)
  have h2 := abs_real_inner_le_norm Δ4 (Δ0 + Δ2)
  have h3 : ‖Δ3‖ * ‖Δ0 - Δ1‖ ≤ ‖Δ3‖ * (‖Δ0‖ + ‖Δ1‖) :=
    mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have h4 : ‖Δ4‖ * ‖Δ0 + Δ2‖ ≤ ‖Δ4‖ * (‖Δ0‖ + ‖Δ2‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  have ham : ‖Δ3‖ * (‖Δ0‖ + ‖Δ1‖) + ‖Δ4‖ * (‖Δ0‖ + ‖Δ2‖) ≤
      2 * (‖Δ0‖ ^ 2 + ‖Δ1‖ ^ 2 + ‖Δ2‖ ^ 2 + ‖Δ3‖ ^ 2 + ‖Δ4‖ ^ 2) := by
    generalize ‖Δ0‖ = d0, ‖Δ1‖ = d1, ‖Δ2‖ = d2, ‖Δ3‖ = d3, ‖Δ4‖ = d4
    nlinarith [sq_nonneg (d3 - d0), sq_nonneg (d3 - d1),
      sq_nonneg (d4 - d0), sq_nonneg (d4 - d2)]
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

private lemma four_sum_sq_le (p q r s : ℝ) :
    (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s),
    sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (r - s)]

private lemma tnfLagrangian_frechetGrad_witness {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {C0 : TNFState n₁ n₂ n₃} (hH'_ne : C0 1 ≠ 0)
    {Q W : Tensor3 n₁ n₂ n₃}
    (hQ_spec : tensorSpectralNorm Q ≤ 1)
    (hQ_inn : tFrobInner Q (ofVec (C0 0)) = tensorNuclearNorm (ofVec (C0 0)))
    (hQ_norm : ‖toVec Q‖ ≤ Real.sqrt (min n₁ n₂ : ℝ))
    (hW_grad : toVec W ∈ VariationalAnalysis.frechetGrad
      (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) (C0 2)) :
    let V0 :=
      ‖C0 1‖⁻¹ • toVec Q + μ₁ • (C0 0 - C0 1) + C0 3 + μ₂ • (C0 0 + C0 2 - toVec X) + C0 4
    let V1 :=
      -(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1 - μ₁ • (C0 0 - C0 1) - C0 3
    let V2 := lam • toVec W + μ₂ • (C0 0 + C0 2 - toVec X) + C0 4
    let V3 := C0 0 - C0 1
    let V4 := C0 0 + C0 2 - toVec X
    mkTNFStateVec V0 V1 V2 V3 V4 ∈
      VariationalAnalysis.frechetGrad (tnfLagrangian X lam μ₁ μ₂) C0 := by
  intro V0 V1 V2 V3 V4
  set V := mkTNFStateVec V0 V1 V2 V3 V4
  rw [VariationalAnalysis.mem_frechetGrad_iff_eventually]
  intro ε hε
  have hH'_pos : 0 < ‖C0 1‖ := norm_pos_iff.mpr hH'_ne
  let cErr : ℝ := 2 + 2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2
  have hcErr_pos : 0 < cErr := by dsimp [cErr]; positivity
  let ε₁ : ℝ := ε / (4 * (tensorNuclearNorm (ofVec (C0 0)) + 1))
  let ε₂ : ℝ := ε / (4 * (lam + 1))
  have hε₁ : 0 < ε₁ := by
    have hnn := tensorNuclearNorm_nonneg (ofVec (C0 0)); dsimp [ε₁]; positivity
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hinv_C : ∀ᶠ C' in 𝓝 C0,
      ‖C' 1‖⁻¹ - ‖C0 1‖⁻¹ - ⟪-((‖C0 1‖⁻¹ ^ 3) • C0 1), C' 1 - C0 1⟫_ℝ ≥ -ε₁ * ‖C' 1 - C0 1‖ := by
    have hinv_ev : ∀ᶠ h in 𝓝 (C0 1),
        ‖h‖⁻¹ - ‖C0 1‖⁻¹ - ⟪-((‖C0 1‖⁻¹ ^ 3) • C0 1), h - C0 1⟫_ℝ ≥ -ε₁ * ‖h - C0 1‖ := by
      filter_upwards [(hasFDerivAt_inv_norm hH'_ne).isLittleO.bound hε₁] with h hh
      simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at hh
      linarith [(abs_le.mp hh).1]
    exact (PiLp.continuous_apply 2 _ (1 : Fin 5)).continuousAt.tendsto.eventually hinv_ev
  have hE_C : ∀ᶠ C' in 𝓝 C0,
      tensorL1Norm (ofVec (C0 2)) + ⟪toVec W, C' 2 - C0 2⟫_ℝ - ε₂ * ‖C' 2 - C0 2‖ ≤
        tensorL1Norm (ofVec (C' 2)) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 5)).continuousAt.tendsto.eventually
      (VariationalAnalysis.mem_frechetGrad_iff_eventually.mp hW_grad ε₂ hε₂)
  let r : ℝ := min (‖C0 1‖ / 2) (ε / (2 * cErr))
  have hr : 0 < r := lt_min (half_pos hH'_pos) (div_pos hε (mul_pos two_pos hcErr_pos))
  filter_upwards [hinv_C, hE_C, Metric.ball_mem_nhds C0 hr] with C' hH'_in hE'_in hC'_ball
  have hΔ_lt : ‖C' - C0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hC'_ball
  have hΔ_lt_half : ‖C' - C0‖ < ‖C0 1‖ / 2 := lt_of_lt_of_le hΔ_lt (min_le_left _ _)
  have hΔ_lt_eps : ‖C' - C0‖ < ε / (2 * cErr) := lt_of_lt_of_le hΔ_lt (min_le_right _ _)
  have hblock : ∀ i : Fin 5, ‖C' i - C0 i‖ ≤ ‖C' - C0‖ := fun i ↦ by
    simpa using PiLp.norm_apply_le (C' - C0) i
  have hH'_low : ‖C0 1‖ / 2 ≤ ‖C' 1‖ := by
    have h1 : ‖C0 1‖ - ‖C' 1‖ ≤ ‖C' 1 - C0 1‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith [hblock 1]
  have hC'1_pos : 0 < ‖C' 1‖ := by linarith
  have hinv_diff : |‖C' 1‖⁻¹ - ‖C0 1‖⁻¹| ≤ (2 / ‖C0 1‖ ^ 2) * ‖C' 1 - C0 1‖ := by
    rw [show ‖C' 1‖⁻¹ - ‖C0 1‖⁻¹ = (‖C0 1‖ - ‖C' 1‖) / (‖C' 1‖ * ‖C0 1‖) by
      field_simp [hC'1_pos.ne', hH'_pos.ne'], abs_div, abs_of_pos (mul_pos hC'1_pos hH'_pos)]
    have hnum : |‖C0 1‖ - ‖C' 1‖| ≤ ‖C' 1 - C0 1‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    exact (div_le_div₀ (norm_nonneg _) hnum (by positivity)
      (show ‖C0 1‖ ^ 2 / 2 ≤ ‖C' 1‖ * ‖C0 1‖ by nlinarith)).trans (by ring_nf; rfl)
  set Δ0 := C' 0 - C0 0; set Δ1 := C' 1 - C0 1; set Δ2 := C' 2 - C0 2
  set Δ3 := C' 3 - C0 3; set Δ4 := C' 4 - C0 4
  have hNuc_ge : tensorNuclearNorm (ofVec (C' 0)) - tensorNuclearNorm (ofVec (C0 0)) ≥
      ⟪toVec Q, Δ0⟫_ℝ := by
    have hg := tensorNuclearNorm_ge_of_dual hQ_spec hQ_inn (ofVec (C' 0))
    have hin : tFrobInner Q (ofVec (C' 0) - ofVec (C0 0)) = ⟪toVec Q, Δ0⟫_ℝ := by
      rw [← inner_toVec, toVec_sub, toVec_ofVec, toVec_ofVec]
    linarith
  have hRatio1 : (tensorNuclearNorm (ofVec (C' 0)) - tensorNuclearNorm (ofVec (C0 0))) * ‖C' 1‖⁻¹ ≥
      ⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ -
        (2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2) * ‖C' - C0‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hNuc_ge (inv_nonneg.mpr (norm_nonneg (C' 1)))
    have h2 : ‖C' 1‖⁻¹ * ⟪toVec Q, Δ0⟫_ℝ =
        ⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ + (‖C' 1‖⁻¹ - ‖C0 1‖⁻¹) * ⟪toVec Q, Δ0⟫_ℝ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial]; ring
    have h3 : |(‖C' 1‖⁻¹ - ‖C0 1‖⁻¹) * ⟪toVec Q, Δ0⟫_ℝ| ≤
        (2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2) * ‖C' - C0‖ ^ 2 := by
      rw [abs_mul]
      calc |‖C' 1‖⁻¹ - ‖C0 1‖⁻¹| * |⟪toVec Q, Δ0⟫_ℝ|
          ≤ ((2 / ‖C0 1‖ ^ 2) * ‖Δ1‖) * (‖toVec Q‖ * ‖Δ0‖) :=
            mul_le_mul hinv_diff (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ ≤ ((2 / ‖C0 1‖ ^ 2) * ‖C' - C0‖) * (Real.sqrt (min n₁ n₂ : ℝ) * ‖C' - C0‖) := by
            gcongr
            · exact hblock 1
            · exact hblock 0
        _ = (2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2) * ‖C' - C0‖ ^ 2 := by ring
    linarith [(abs_le.mp h3).1]
  have hRatio2 : tensorNuclearNorm (ofVec (C0 0)) * (‖C' 1‖⁻¹ - ‖C0 1‖⁻¹) ≥
      ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ -
        (ε / 4) * ‖C' - C0‖ := by
    have hm := mul_le_mul_of_nonneg_left hH'_in (tensorNuclearNorm_nonneg (ofVec (C0 0)))
    have hin : tensorNuclearNorm (ofVec (C0 0)) * ⟪-((‖C0 1‖⁻¹ ^ 3) • C0 1), Δ1⟫_ℝ =
        ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ := by
      rw [inner_neg_left, neg_smul, inner_neg_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]; ring
    have herr : tensorNuclearNorm (ofVec (C0 0)) * (ε₁ * ‖Δ1‖) ≤ (ε / 4) * ‖C' - C0‖ := by
      have hb1 : tensorNuclearNorm (ofVec (C0 0)) * ε₁ ≤ ε / 4 := by
        have hnn := tensorNuclearNorm_nonneg (ofVec (C0 0))
        dsimp [ε₁]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (mul_le_mul hb1 (hblock 1) (norm_nonneg _) (by positivity)).trans' (by ring_nf; rfl)
    linarith [hm, hin, herr]
  have hRatio_tot : tensorNuclearNorm (ofVec (C' 0)) / ‖C' 1‖ -
      tensorNuclearNorm (ofVec (C0 0)) / ‖C0 1‖ ≥
      ⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ +
        ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ -
        (2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2) * ‖C' - C0‖ ^ 2 - (ε / 4) * ‖C' - C0‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linarith [show tensorNuclearNorm (ofVec (C' 0)) * ‖C' 1‖⁻¹ -
        tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ =
      (tensorNuclearNorm (ofVec (C' 0)) - tensorNuclearNorm (ofVec (C0 0))) * ‖C' 1‖⁻¹ +
        tensorNuclearNorm (ofVec (C0 0)) * (‖C' 1‖⁻¹ - ‖C0 1‖⁻¹) by ring]
  have hL1_tot : lam * tensorL1Norm (ofVec (C' 2)) - lam * tensorL1Norm (ofVec (C0 2)) ≥
      ⟪lam • toVec W, Δ2⟫_ℝ - (ε / 4) * ‖C' - C0‖ := by
    have hm := mul_le_mul_of_nonneg_left hE'_in hlam
    have hin : lam * ⟪toVec W, Δ2⟫_ℝ = ⟪lam • toVec W, Δ2⟫_ℝ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have herr : lam * (ε₂ * ‖Δ2‖) ≤ (ε / 4) * ‖C' - C0‖ := by
      have hb2 : lam * ε₂ ≤ ε / 4 := by
        dsimp [ε₂]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact (mul_le_mul hb2 (hblock 2) (norm_nonneg _) (by positivity)).trans' (by ring_nf; rfl)
    linarith
  set S_smooth := ⟪μ₁ • (C0 0 - C0 1), Δ0 - Δ1⟫_ℝ + ⟪C0 3, Δ0 - Δ1⟫_ℝ + ⟪Δ3, C0 0 - C0 1⟫_ℝ +
    ⟪μ₂ • (C0 0 + C0 2 - toVec X), Δ0 + Δ2⟫_ℝ + ⟪C0 4, Δ0 + Δ2⟫_ℝ + ⟪Δ4, C0 0 + C0 2 - toVec X⟫_ℝ
  have hQ_smooth : ((μ₁ / 2) * ‖C' 0 - C' 1‖ ^ 2 + ⟪C' 3, C' 0 - C' 1⟫_ℝ +
        (μ₂ / 2) * ‖C' 0 + C' 2 - toVec X‖ ^ 2 + ⟪C' 4, C' 0 + C' 2 - toVec X⟫_ℝ) -
      ((μ₁ / 2) * ‖C0 0 - C0 1‖ ^ 2 + ⟪C0 3, C0 0 - C0 1⟫_ℝ +
        (μ₂ / 2) * ‖C0 0 + C0 2 - toVec X‖ ^ 2 + ⟪C0 4, C0 0 + C0 2 - toVec X⟫_ℝ) =
      S_smooth + ((μ₁ / 2) * ‖Δ0 - Δ1‖ ^ 2 + (μ₂ / 2) * ‖Δ0 + Δ2‖ ^ 2) +
        (⟪Δ3, Δ0 - Δ1⟫_ℝ + ⟪Δ4, Δ0 + Δ2⟫_ℝ) := by
    have hq1 : (μ₁ / 2) * ‖C' 0 - C' 1‖ ^ 2 - (μ₁ / 2) * ‖C0 0 - C0 1‖ ^ 2 =
        ⟪μ₁ • (C0 0 - C0 1), Δ0 - Δ1⟫_ℝ + (μ₁ / 2) * ‖Δ0 - Δ1‖ ^ 2 := by
      rw [show C' 0 - C' 1 = (C0 0 - C0 1) + (Δ0 - Δ1) by dsimp [Δ0, Δ1]; abel,
        norm_add_sq_real, inner_smul_left, starRingEnd_apply, star_trivial]; ring
    have hl1 : ⟪C' 3, C' 0 - C' 1⟫_ℝ - ⟪C0 3, C0 0 - C0 1⟫_ℝ =
        ⟪C0 3, Δ0 - Δ1⟫_ℝ + ⟪Δ3, C0 0 - C0 1⟫_ℝ + ⟪Δ3, Δ0 - Δ1⟫_ℝ := by
      rw [show C' 3 = C0 3 + Δ3 by dsimp [Δ3]; abel,
        show C' 0 - C' 1 = (C0 0 - C0 1) + (Δ0 - Δ1) by dsimp [Δ0, Δ1]; abel,
        inner_add_left]; simp only [inner_add_right]; ring
    have hq2 : (μ₂ / 2) * ‖C' 0 + C' 2 - toVec X‖ ^ 2 - (μ₂ / 2) * ‖C0 0 + C0 2 - toVec X‖ ^ 2 =
        ⟪μ₂ • (C0 0 + C0 2 - toVec X), Δ0 + Δ2⟫_ℝ + (μ₂ / 2) * ‖Δ0 + Δ2‖ ^ 2 := by
      rw [show C' 0 + C' 2 - toVec X = (C0 0 + C0 2 - toVec X) + (Δ0 + Δ2) by
        dsimp [Δ0, Δ2]; abel, norm_add_sq_real, inner_smul_left, starRingEnd_apply,
          star_trivial]; ring
    have hl2 : ⟪C' 4, C' 0 + C' 2 - toVec X⟫_ℝ - ⟪C0 4, C0 0 + C0 2 - toVec X⟫_ℝ =
        ⟪C0 4, Δ0 + Δ2⟫_ℝ + ⟪Δ4, C0 0 + C0 2 - toVec X⟫_ℝ + ⟪Δ4, Δ0 + Δ2⟫_ℝ := by
      rw [show C' 4 = C0 4 + Δ4 by dsimp [Δ4]; abel,
        show C' 0 + C' 2 - toVec X = (C0 0 + C0 2 - toVec X) + (Δ0 + Δ2) by dsimp [Δ0, Δ2]; abel,
        inner_add_left]; simp only [inner_add_right]; ring
    dsimp [S_smooth]; linarith
  have hcross : -2 * ‖C' - C0‖ ^ 2 ≤ ⟪Δ3, Δ0 - Δ1⟫_ℝ + ⟪Δ4, Δ0 + Δ2⟫_ℝ := by
    have hsq_sum : ‖Δ0‖ ^ 2 + ‖Δ1‖ ^ 2 + ‖Δ2‖ ^ 2 + ‖Δ3‖ ^ 2 + ‖Δ4‖ ^ 2 = ‖C' - C0‖ ^ 2 := by
      symm; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]; rfl
    rw [← hsq_sum]
    exact cross_inner_bound Δ0 Δ1 Δ2 Δ3 Δ4
  have hV_inner : ⟪V, C' - C0⟫_ℝ =
      ⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ +
        ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ +
        ⟪lam • toVec W, Δ2⟫_ℝ + S_smooth := by
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp only [V, mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3,
      mkTNFStateVec_4]
    have h0 : ⟪V0, Δ0⟫_ℝ = ⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ + ⟪μ₁ • (C0 0 - C0 1), Δ0⟫_ℝ +
        ⟪C0 3, Δ0⟫_ℝ + ⟪μ₂ • (C0 0 + C0 2 - toVec X), Δ0⟫_ℝ + ⟪C0 4, Δ0⟫_ℝ := by
      dsimp [V0]; simp only [inner_add_left]
    have h1 : ⟪V1, Δ1⟫_ℝ = ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ -
        ⟪μ₁ • (C0 0 - C0 1), Δ1⟫_ℝ - ⟪C0 3, Δ1⟫_ℝ := by
      dsimp [V1]; simp only [inner_sub_left]
    have h2 : ⟪V2, Δ2⟫_ℝ = ⟪lam • toVec W, Δ2⟫_ℝ + ⟪μ₂ • (C0 0 + C0 2 - toVec X), Δ2⟫_ℝ +
        ⟪C0 4, Δ2⟫_ℝ := by
      dsimp [V2]; simp only [inner_add_left]
    change ⟪V0, Δ0⟫_ℝ + ⟪V1, Δ1⟫_ℝ + ⟪V2, Δ2⟫_ℝ + ⟪V3, Δ3⟫_ℝ + ⟪V4, Δ4⟫_ℝ = _
    rw [h0, h1, h2, show ⟪V3, Δ3⟫_ℝ = ⟪Δ3, V3⟫_ℝ from real_inner_comm _ _,
      show ⟪V4, Δ4⟫_ℝ = ⟪Δ4, V4⟫_ℝ from real_inner_comm _ _]
    dsimp [V3, V4, S_smooth]
    simp only [inner_sub_right, inner_add_right]
    ring
  have hquad_nn : 0 ≤ (μ₁ / 2) * ‖Δ0 - Δ1‖ ^ 2 + (μ₂ / 2) * ‖Δ0 + Δ2‖ ^ 2 := by positivity
  have hquad_eps : cErr * ‖C' - C0‖ ^ 2 ≤ (ε / 2) * ‖C' - C0‖ := by
    have h1 : cErr * ‖C' - C0‖ ≤ ε / 2 := by
      rw [← le_div_iff₀' hcErr_pos]
      exact hΔ_lt_eps.le.trans (by ring_nf; rfl)
    calc cErr * ‖C' - C0‖ ^ 2 = (cErr * ‖C' - C0‖) * ‖C' - C0‖ := by ring
      _ ≤ (ε / 2) * ‖C' - C0‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  rw [tnfLagrangian_def, tnfLagrangian_def]
  have hdiff_tot : (tensorNuclearNorm (ofVec (C' 0)) / ‖C' 1‖ + lam * tensorL1Norm (ofVec (C' 2)) +
      (μ₁ / 2) * ‖C' 0 - C' 1‖ ^ 2 + ⟪C' 3, C' 0 - C' 1⟫_ℝ +
      (μ₂ / 2) * ‖C' 0 + C' 2 - toVec X‖ ^ 2 + ⟪C' 4, C' 0 + C' 2 - toVec X⟫_ℝ) -
    (tensorNuclearNorm (ofVec (C0 0)) / ‖C0 1‖ + lam * tensorL1Norm (ofVec (C0 2)) +
      (μ₁ / 2) * ‖C0 0 - C0 1‖ ^ 2 + ⟪C0 3, C0 0 - C0 1⟫_ℝ +
      (μ₂ / 2) * ‖C0 0 + C0 2 - toVec X‖ ^ 2 + ⟪C0 4, C0 0 + C0 2 - toVec X⟫_ℝ) ≥
    ⟪V, C' - C0⟫_ℝ - ε * ‖C' - C0‖ := by
    calc ⟪V, C' - C0⟫_ℝ - ε * ‖C' - C0‖
        = ⟪V, C' - C0⟫_ℝ - (ε / 4 * ‖C' - C0‖ + ε / 4 * ‖C' - C0‖ + ε / 2 * ‖C' - C0‖) := by ring
      _ ≤ ⟪V, C' - C0⟫_ℝ - (ε / 4 * ‖C' - C0‖ + ε / 4 * ‖C' - C0‖ + cErr * ‖C' - C0‖ ^ 2) := by
          gcongr
      _ = (⟪‖C0 1‖⁻¹ • toVec Q, Δ0⟫_ℝ +
            ⟪-(tensorNuclearNorm (ofVec (C0 0)) * ‖C0 1‖⁻¹ ^ 3) • C0 1, Δ1⟫_ℝ -
            (2 * Real.sqrt (min n₁ n₂ : ℝ) / ‖C0 1‖ ^ 2) * ‖C' - C0‖ ^ 2 - (ε / 4) * ‖C' - C0‖) +
          (⟪lam • toVec W, Δ2⟫_ℝ - (ε / 4) * ‖C' - C0‖) +
          (S_smooth + 0 + (-2 * ‖C' - C0‖ ^ 2)) := by rw [hV_inner]; dsimp [cErr]; ring
      _ ≤ (tensorNuclearNorm (ofVec (C' 0)) / ‖C' 1‖ - tensorNuclearNorm (ofVec (C0 0)) / ‖C0 1‖) +
          (lam * tensorL1Norm (ofVec (C' 2)) - lam * tensorL1Norm (ofVec (C0 2))) +
          ((μ₁ / 2) * ‖C' 0 - C' 1‖ ^ 2 + ⟪C' 3, C' 0 - C' 1⟫_ℝ +
            (μ₂ / 2) * ‖C' 0 + C' 2 - toVec X‖ ^ 2 + ⟪C' 4, C' 0 + C' 2 - toVec X⟫_ℝ -
            ((μ₁ / 2) * ‖C0 0 - C0 1‖ ^ 2 + ⟪C0 3, C0 0 - C0 1⟫_ℝ +
            (μ₂ / 2) * ‖C0 0 + C0 2 - toVec X‖ ^ 2 + ⟪C0 4, C0 0 + C0 2 - toVec X⟫_ℝ)) := by
          refine add_le_add (add_le_add hRatio_tot hL1_tot) ?_
          rw [hQ_smooth]
          gcongr
      _ = _ := by ring
  linarith only [hdiff_tot]

/-- Lemma 3 (`lem:partialTRPCA`, eq. (19)): there exists `κ > 0` and for every `k` a
limiting subgradient `V ∈ ∂L₁(C^{(k+1)})` satisfying `‖V‖² ≤ κ ‖C^{(k+1)} - C^{(k)}‖²`. -/
theorem lemma_3_tnfLagrangian_subgrad_bound {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C)
    {δ : ℝ} (hδ : 0 < δ) (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, ∃ V : TNFState n₁ n₂ n₃,
      V ∈ VariationalAnalysis.limitingGrad (tnfLagrangian X lam μ₁ μ₂) (C (k + 1)) ∧
      ‖V‖ ^ 2 ≤ κ * ‖C (k + 1) - C k‖ ^ 2 := by
  let A0 : ℝ := Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2 + μ₁
  let κ : ℝ := 1 + 4 * A0 ^ 2 + 4 * μ₂ ^ 2 + 5 + μ₁⁻¹ ^ 2 + 5 + μ₂⁻¹ ^ 2
  refine ⟨κ, by dsimp [κ]; positivity, fun k ↦ ?_⟩
  have hseq_k := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
  set L := C k 0; set H := C k 1; set E := C k 2; set Y := C k 3; set Z := C k 4
  set L' := C (k + 1) 0; set H' := C (k + 1) 1; set E' := C (k + 1) 2
  set Y' := C (k + 1) 3; set Z' := C (k + 1) 4
  have hH_pos : 0 < ‖H‖ := lt_of_lt_of_le hδ (hA2 k)
  have hH'_pos : 0 < ‖H'‖ := lt_of_lt_of_le hδ (hA2 (k + 1))
  have hH_ne : H ≠ 0 := norm_ne_zero_iff.mp hH_pos.ne'
  have hH'_ne : H' ≠ 0 := norm_ne_zero_iff.mp hH'_pos.ne'
  set A_L : Tensor3 n₁ n₂ n₃ :=
    (μ₁ + μ₂)⁻¹ • (μ₁ • ofVec H + μ₂ • (X - ofVec E) - ofVec Y - ofVec Z)
  set τ_L : ℝ := (μ₁ + μ₂)⁻¹ * ‖H‖⁻¹
  have hτ_L : 0 < τ_L := by dsimp [τ_L]; positivity
  have hL'_eq := (tnfLagrangian_L_subproblem_eq_tSVT X lam μ₁ μ₂ hμ₁ hμ₂ hH_ne
    E Y Z L').mp hseq_k.1
  have hQ_wit := tSVT_dual_witness hτ_L A_L
  set Q : Tensor3 n₁ n₂ n₃ := τ_L⁻¹ • (A_L - tSVT τ_L A_L)
  have hQ_spec : tensorSpectralNorm Q ≤ 1 := hQ_wit.1
  have hQ_inn : tFrobInner Q (ofVec L') = tensorNuclearNorm (ofVec L') := by
    have ht : tSVT τ_L A_L = ofVec L' := by rw [hL'_eq, ofVec_toVec]
    simpa [ht] using hQ_wit.2.1
  have hQ_norm : ‖toVec Q‖ ≤ Real.sqrt (min n₁ n₂ : ℝ) := by
    rw [norm_toVec]
    exact (tFrobNorm_le_sqrt_min_mul_tensorSpectralNorm Q).trans
      ((mul_le_mul_of_nonneg_left hQ_spec (Real.sqrt_nonneg _)).trans (mul_one _).le)
  have hL_opt : ‖H‖⁻¹ • toVec Q + μ₁ • (L' - H) + Y + μ₂ • (L' + E - toVec X) + Z = 0 := by
    have ht : toVec (tSVT τ_L A_L) = L' := hL'_eq.symm
    have hAL_vec : toVec A_L = (μ₁ + μ₂)⁻¹ • (μ₁ • H + μ₂ • (toVec X - E) - Y - Z) := by
      simp [A_L, toVec_sub, toVec_add, toVec_ofVec]
    have hQ_vec : ‖H‖⁻¹ • toVec Q = (μ₁ + μ₂) • (toVec A_L - L') := by
      dsimp [Q]; rw [toVec_smul, toVec_sub, ht, smul_smul,
        show ‖H‖⁻¹ * τ_L⁻¹ = μ₁ + μ₂ by
          dsimp [τ_L]; field_simp [(add_pos hμ₁ hμ₂).ne', hH_pos.ne']]
    rw [hQ_vec, hAL_vec, smul_sub, smul_smul, mul_inv_cancel₀ (add_pos hμ₁ hμ₂).ne', one_smul]
    module
  set B_E : Tensor3 n₁ n₂ n₃ := X - ofVec L' - μ₂⁻¹ • ofVec Z
  have hE'_eq := (tnfLagrangian_E_subproblem_eq_tensorShrink X hlam μ₁ hμ₂
    L' H' Y Z E').mp hseq_k.2.2.2.1
  obtain ⟨W, _, _, hW_grad, hW_eq⟩ := exists_frechetGrad_tensorL1Norm_of_min hlam hμ₂ B_E
  have hW_grad' : toVec W ∈ VariationalAnalysis.frechetGrad
      (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) E' := by
    rwa [hE'_eq]
  have hE_opt : lam • toVec W + μ₂ • (L' + E' - toVec X) + Z = 0 := by
    have ht : toVec (tensorShrink (lam / μ₂) B_E) = E' := hE'_eq.symm
    have hW_vec : lam • toVec W = μ₂ • (toVec B_E - E') := by
      rw [← toVec_smul, hW_eq, toVec_smul, toVec_sub, ht]
    have hBE_vec : toVec B_E = toVec X - L' - μ₂⁻¹ • Z := by simp [B_E, toVec_sub, toVec_ofVec]
    rw [hW_vec, hBE_vec, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hμ₂.ne', one_smul]
    module
  let V0 := ‖H'‖⁻¹ • toVec Q + μ₁ • (L' - H') + Y' + μ₂ • (L' + E' - toVec X) + Z'
  let V1 := -(tensorNuclearNorm (ofVec L') * ‖H'‖⁻¹ ^ 3) • H' - μ₁ • (L' - H') - Y'
  let V2 := lam • toVec W + μ₂ • (L' + E' - toVec X) + Z'
  let V3 := L' - H'; let V4 := L' + E' - toVec X; let V := mkTNFStateVec V0 V1 V2 V3 V4
  have hV_frechet := tnfLagrangian_frechetGrad_witness X hlam hμ₁.le hμ₂.le hH'_ne hQ_spec hQ_inn
    hQ_norm hW_grad'
  have hV0_eq : V0 = (‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q - μ₁ • (H' - H) + (Y' - Y) +
      μ₂ • (E' - E) + (Z' - Z) := by
    have h0 := congrArg (fun u ↦ V0 - u) hL_opt; simp only [sub_zero] at h0
    rw [← h0]; dsimp [V0]; module
  have hV1_eq : V1 = Y - Y' := by
    have hferm := tnfLagrangian_H_fermat X lam μ₁ μ₂ L' H' E Y Z hH'_ne hseq_k.2.2.1
    rw [show μ₁ • (H' - L') = -(μ₁ • (L' - H')) by rw [← smul_neg, neg_sub]] at hferm
    calc V1 = (-(tensorNuclearNorm (ofVec L') * ‖H'‖⁻¹ ^ 3) • H' + -(μ₁ • (L' - H')) - Y) +
          (Y - Y') := by dsimp [V1]; abel
      _ = Y - Y' := by rw [hferm, zero_add]
  have hV2_eq : V2 = Z' - Z := by
    calc V2 = (lam • toVec W + μ₂ • (L' + E' - toVec X) + Z) + (Z' - Z) := by dsimp [V2]; abel
      _ = Z' - Z := by rw [hE_opt, zero_add]
  have hV3_eq : V3 = μ₁⁻¹ • (Y' - Y) := by
    dsimp [V3]; rw [hseq_k.2.2.2.2.1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₁.ne',
      one_smul]
  have hV4_eq : V4 = μ₂⁻¹ • (Z' - Z) := by
    dsimp [V4]; rw [hseq_k.2.2.2.2.2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂.ne',
      one_smul]
  refine ⟨V, VariationalAnalysis.frechetGrad_subset_limitingGrad _ _ hV_frechet, ?_⟩
  have hV0_norm : ‖V0‖ ≤ A0 * ‖H' - H‖ + ‖Y' - Y‖ + μ₂ * ‖E' - E‖ + ‖Z' - Z‖ := by
    rw [hV0_eq]
    have h1 : ‖(‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q‖ ≤ (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖H' - H‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinv_d : |‖H'‖⁻¹ - ‖H‖⁻¹| ≤ ‖H' - H‖ / δ ^ 2 := by
        rw [show ‖H'‖⁻¹ - ‖H‖⁻¹ = (‖H‖ - ‖H'‖) / (‖H'‖ * ‖H‖) by
          field_simp [hH'_pos.ne', hH_pos.ne'], abs_div, abs_of_pos (mul_pos hH'_pos hH_pos)]
        have hnum : |‖H‖ - ‖H'‖| ≤ ‖H' - H‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
        have hden : δ ^ 2 ≤ ‖H'‖ * ‖H‖ := by
          rw [sq]; exact mul_le_mul (hA2 (k + 1)) (hA2 k) hδ.le hH'_pos.le
        exact div_le_div₀ (norm_nonneg _) hnum (by positivity) hden
      calc |‖H'‖⁻¹ - ‖H‖⁻¹| * ‖toVec Q‖
          ≤ (‖H' - H‖ / δ ^ 2) * Real.sqrt (min n₁ n₂ : ℝ) :=
            mul_le_mul hinv_d hQ_norm (norm_nonneg _) (by positivity)
        _ = (Real.sqrt (min n₁ n₂ : ℝ) / δ ^ 2) * ‖H' - H‖ := by ring
    have h2 : ‖μ₁ • (H' - H)‖ = μ₁ * ‖H' - H‖ := by rw [norm_smul, Real.norm_of_nonneg hμ₁.le]
    have h3 : ‖μ₂ • (E' - E)‖ = μ₂ * ‖E' - E‖ := by rw [norm_smul, Real.norm_of_nonneg hμ₂.le]
    have t1 := norm_add_le ((‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q - μ₁ • (H' - H) + (Y' - Y) +
      μ₂ • (E' - E)) (Z' - Z)
    have t2 := norm_add_le ((‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q - μ₁ • (H' - H) + (Y' - Y)) (μ₂ • (E' - E))
    have t3 := norm_add_le ((‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q - μ₁ • (H' - H)) (Y' - Y)
    have t4 := norm_sub_le ((‖H'‖⁻¹ - ‖H‖⁻¹) • toVec Q) (μ₁ • (H' - H))
    dsimp [A0]; linarith only [h1, h2, h3, t1, t2, t3, t4]
  have hV0_sq : ‖V0‖ ^ 2 ≤ 4 * A0 ^ 2 * ‖H' - H‖ ^ 2 + 4 * ‖Y' - Y‖ ^ 2 +
      4 * μ₂ ^ 2 * ‖E' - E‖ ^ 2 + 4 * ‖Z' - Z‖ ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hV0_norm 2
    set p := A0 * ‖H' - H‖; set q := ‖Y' - Y‖; set r' := μ₂ * ‖E' - E‖; set s := ‖Z' - Z‖
    have h4 := four_sum_sq_le p q r' s
    have h4_eq : 4 * (p ^ 2 + q ^ 2 + r' ^ 2 + s ^ 2) =
        4 * A0 ^ 2 * ‖H' - H‖ ^ 2 + 4 * ‖Y' - Y‖ ^ 2 + 4 * μ₂ ^ 2 * ‖E' - E‖ ^ 2 +
          4 * ‖Z' - Z‖ ^ 2 := by dsimp [p, q, r', s]; ring
    linarith only [hsq1, h4, h4_eq]
  have hV1_sq : ‖V1‖ ^ 2 = ‖Y' - Y‖ ^ 2 := by rw [hV1_eq, norm_sub_rev]
  have hV2_sq : ‖V2‖ ^ 2 = ‖Z' - Z‖ ^ 2 := by rw [hV2_eq]
  have hV3_sq : ‖V3‖ ^ 2 = μ₁⁻¹ ^ 2 * ‖Y' - Y‖ ^ 2 := by
    rw [hV3_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁.le), mul_pow]
  have hV4_sq : ‖V4‖ ^ 2 = μ₂⁻¹ ^ 2 * ‖Z' - Z‖ ^ 2 := by
    rw [hV4_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₂.le), mul_pow]
  have hV_norm_sq : ‖V‖ ^ 2 = ‖V0‖ ^ 2 + ‖V1‖ ^ 2 + ‖V2‖ ^ 2 + ‖V3‖ ^ 2 + ‖V4‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]
    simp only [V, mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3,
      mkTNFStateVec_4]
  have hΔ_norm_sq : ‖C (k + 1) - C k‖ ^ 2 =
      ‖L' - L‖ ^ 2 + ‖H' - H‖ ^ 2 + ‖E' - E‖ ^ 2 + ‖Y' - Y‖ ^ 2 + ‖Z' - Z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]; rfl
  have hcA : 4 * A0 ^ 2 ≤ κ := by
    dsimp [κ]; have : 0 ≤ 1 + 4 * μ₂ ^ 2 + 5 + μ₁⁻¹ ^ 2 + 5 + μ₂⁻¹ ^ 2 := by positivity
    linarith only [this]
  have hcE : 4 * μ₂ ^ 2 ≤ κ := by
    dsimp [κ]; have : 0 ≤ 1 + 4 * A0 ^ 2 + 5 + μ₁⁻¹ ^ 2 + 5 + μ₂⁻¹ ^ 2 := by positivity
    linarith only [this]
  have hcY : 5 + μ₁⁻¹ ^ 2 ≤ κ := by
    dsimp [κ]; have : 0 ≤ 1 + 4 * A0 ^ 2 + 4 * μ₂ ^ 2 + 5 + μ₂⁻¹ ^ 2 := by positivity
    linarith only [this]
  have hcZ : 5 + μ₂⁻¹ ^ 2 ≤ κ := by
    dsimp [κ]; have : 0 ≤ 1 + 4 * A0 ^ 2 + 4 * μ₂ ^ 2 + 5 + μ₁⁻¹ ^ 2 := by positivity
    linarith only [this]
  have hκ_nn : 0 ≤ κ := by dsimp [κ]; positivity
  calc ‖V‖ ^ 2
      = ‖V0‖ ^ 2 + ‖V1‖ ^ 2 + ‖V2‖ ^ 2 + ‖V3‖ ^ 2 + ‖V4‖ ^ 2 := hV_norm_sq
    _ = ‖V0‖ ^ 2 + ‖Y' - Y‖ ^ 2 + ‖Z' - Z‖ ^ 2 +
          μ₁⁻¹ ^ 2 * ‖Y' - Y‖ ^ 2 + μ₂⁻¹ ^ 2 * ‖Z' - Z‖ ^ 2 := by
        rw [hV1_sq, hV2_sq, hV3_sq, hV4_sq]
    _ ≤ (4 * A0 ^ 2 * ‖H' - H‖ ^ 2 + 4 * ‖Y' - Y‖ ^ 2 + 4 * μ₂ ^ 2 * ‖E' - E‖ ^ 2 +
          4 * ‖Z' - Z‖ ^ 2) + ‖Y' - Y‖ ^ 2 + ‖Z' - Z‖ ^ 2 +
          μ₁⁻¹ ^ 2 * ‖Y' - Y‖ ^ 2 + μ₂⁻¹ ^ 2 * ‖Z' - Z‖ ^ 2 := by gcongr
    _ = 4 * A0 ^ 2 * ‖H' - H‖ ^ 2 + 4 * μ₂ ^ 2 * ‖E' - E‖ ^ 2 +
          (5 + μ₁⁻¹ ^ 2) * ‖Y' - Y‖ ^ 2 + (5 + μ₂⁻¹ ^ 2) * ‖Z' - Z‖ ^ 2 := by ring
    _ ≤ 0 + κ * ‖H' - H‖ ^ 2 + κ * ‖E' - E‖ ^ 2 + κ * ‖Y' - Y‖ ^ 2 + κ * ‖Z' - Z‖ ^ 2 := by
        rw [zero_add]; gcongr
    _ ≤ κ * ‖L' - L‖ ^ 2 + κ * ‖H' - H‖ ^ 2 + κ * ‖E' - E‖ ^ 2 +
          κ * ‖Y' - Y‖ ^ 2 + κ * ‖Z' - Z‖ ^ 2 := by gcongr; exact mul_nonneg hκ_nn (sq_nonneg _)
    _ = κ * ‖C (k + 1) - C k‖ ^ 2 := by rw [hΔ_norm_sq]; ring

end Papers.arxiv_2505_04063
