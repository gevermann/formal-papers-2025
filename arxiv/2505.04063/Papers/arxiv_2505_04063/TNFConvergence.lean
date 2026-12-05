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

public import Papers.arxiv_2505_04063.TNFDescent
public import Papers.arxiv_2505_04063.TNFScalarOrbit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Convergence Analysis of TNF-ADMM (`arXiv:2505.04063v1`, §3.3 & §C.1)

This module formalizes Theorem 2 (`proofthmP`) and its concrete non-vacuity witness for the
TNF-ADMM algorithm (eq. (11)) on top of `TNFDescent` and `TNFScalarOrbit`:

* `isTNFADMMSeq_L_bounded`: boundedness of `{L^{(k)}}` under assumption A1.
* `theorem_2_part_i_bounded`: boundedness of `{H^{(k)}}`, `{E^{(k)}}`, `{Y^{(k)}}`, and
  `{Z^{(k)}}` under assumptions A1–A2.
* `theorem_2_part_ii_subseq_convergence`: existence of a convergent subsequence and limiting
  criticality `0 ∈ ∂L₁(C^*)` when `‖Z^{(k+1)} - Z^{(k)}‖ → 0`.
* `theorem_2_tnf_admm_convergence`, `theorem_2_nonvacuous`: combined Theorem 2 and concrete
  `1 × 1 × 1` non-vacuity witness.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix Topology
open Matrix

/-! ### Theorem 2 (`proofthmP`) & Non-Vacuity -/

/-- Boundedness of the `L^{(k)}` iterates under assumption A1. -/
lemma isTNFADMMSeq_L_bounded {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {C : ℕ → TNFState n₁ n₂ n₃} {M : ℝ}
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M) :
    ∃ BL : ℝ, ∀ k : ℕ, ‖C k 0‖ ≤ BL := by
  refine ⟨Real.sqrt (n₃ : ℝ) * M, fun k ↦ ?_⟩
  rw [← norm_ofVec]
  exact (tFrobNorm_le_sqrt_mul_tensorNuclearNorm (ofVec (C k 0))).trans
    (mul_le_mul_of_nonneg_left (hA1 k) (Real.sqrt_nonneg _))

/-- Theorem 2(i) (`proofthmP`): under A1–A2, `{H^{(k)}}`, `{E^{(k)}}`, `{Y^{(k)}}`, and
`{Z^{(k)}}` are bounded. -/
theorem theorem_2_part_i_bounded {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C)
    {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖) :
    (∃ BH : ℝ, ∀ k : ℕ, ‖C k 1‖ ≤ BH) ∧
    (∃ BE : ℝ, ∀ k : ℕ, ‖C k 2‖ ≤ BE) ∧
    (∃ BY : ℝ, ∀ k : ℕ, ‖C k 3‖ ≤ BY) ∧
    (∃ BZ : ℝ, ∀ k : ℕ, ‖C k 4‖ ≤ BZ) := by
  obtain ⟨BL, hBL⟩ := isTNFADMMSeq_L_bounded hA1
  have hY_bd : ∃ BY : ℝ, ∀ k : ℕ, ‖C k 3‖ ≤ BY := by
    refine ⟨max ‖C 0 3‖ (M / δ ^ 2), fun k ↦ ?_⟩
    rcases k with _ | k
    · exact le_max_left _ _
    · rw [isTNFADMMSeq_Y_eq hseq k, norm_smul, norm_neg,
        Real.norm_of_nonneg (mul_nonneg (tensorNuclearNorm_nonneg _) (by positivity))]
      have hH_pos : 0 < ‖C (k + 1) 1‖ := lt_of_lt_of_le hδ (hA2 (k + 1))
      rw [show tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3 * ‖C (k + 1) 1‖ =
        tensorNuclearNorm (ofVec (C (k + 1) 0)) / ‖C (k + 1) 1‖ ^ 2 by field_simp [hH_pos.ne']]
      exact (div_le_div₀ ((tensorNuclearNorm_nonneg _).trans (hA1 (k + 1))) (hA1 (k + 1))
        (by positivity) (pow_le_pow_left₀ hδ.le (hA2 (k + 1)) 2)).trans (le_max_right _ _)
  rcases hY_bd with ⟨BY, hBY⟩
  have hH_bd : ∃ BH : ℝ, ∀ k : ℕ, ‖C k 1‖ ≤ BH := by
    refine ⟨max ‖C 0 1‖ (BL + μ₁⁻¹ * (2 * BY)), fun k ↦ ?_⟩
    rcases k with _ | k
    · exact le_max_left _ _
    · have hk := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
      have hH_eq : C (k + 1) 1 = C (k + 1) 0 - μ₁⁻¹ • (C (k + 1) 3 - C k 3) := by
        rw [hk.2.2.2.2.1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₁.ne', one_smul]; abel
      have hnorm : ‖C (k + 1) 1‖ ≤ ‖C (k + 1) 0‖ + μ₁⁻¹ * (‖C (k + 1) 3‖ + ‖C k 3‖) := by
        rw [hH_eq]
        calc ‖C (k + 1) 0 - μ₁⁻¹ • (C (k + 1) 3 - C k 3)‖
            ≤ ‖C (k + 1) 0‖ + ‖μ₁⁻¹ • (C (k + 1) 3 - C k 3)‖ := norm_sub_le _ _
          _ ≤ ‖C (k + 1) 0‖ + μ₁⁻¹ * (‖C (k + 1) 3‖ + ‖C k 3‖) := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁.le)]
              gcongr; exact norm_sub_le _ _
      exact (hnorm.trans (add_le_add (hBL (k + 1))
        (mul_le_mul_of_nonneg_left (add_le_add (hBY (k + 1)) (hBY k))
          (inv_nonneg.mpr hμ₁.le)))).trans
        (le_trans (le_of_eq (by ring)) (le_max_right _ _))
  rcases hH_bd with ⟨BH, hBH⟩
  have hZ_bd : ∃ BZ : ℝ, ∀ k : ℕ, ‖C k 4‖ ≤ BZ := by
    refine ⟨max ‖C 0 4‖ (Real.sqrt (n₁ * n₂ * n₃ : ℝ) * lam), fun k ↦ ?_⟩
    rcases k with _ | k
    · exact le_max_left _ _
    · have hk := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
      have hE_eq := (tnfLagrangian_E_subproblem_eq_tensorShrink X hlam μ₁ hμ₂
        (C (k + 1) 0) (C (k + 1) 1) (C k 3) (C k 4) (C (k + 1) 2)).mp hk.2.2.2.1
      set B_E : Tensor3 n₁ n₂ n₃ := X - ofVec (C (k + 1) 0) - μ₂⁻¹ • ofVec (C k 4)
      have hZ_eq : C (k + 1) 4 = μ₂ • (C (k + 1) 2 - toVec B_E) := by
        rw [hk.2.2.2.2.2]
        have hBE : toVec B_E = toVec X - C (k + 1) 0 - μ₂⁻¹ • C k 4 := by
          simp [B_E, toVec_sub, toVec_ofVec]
        rw [hBE, smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hμ₂.ne', one_smul]
        simp only [smul_add, smul_sub]; abel
      have hsq : ‖C (k + 1) 4‖ ^ 2 ≤ (Real.sqrt (n₁ * n₂ * n₃ : ℝ) * lam) ^ 2 := by
        rw [hZ_eq, norm_smul, Real.norm_of_nonneg hμ₂.le, mul_pow, hE_eq, norm_sub_rev, ← toVec_sub,
          norm_toVec_sq]
        calc μ₂ ^ 2 * tFrobNormSq (B_E - tensorShrink (lam / μ₂) B_E)
            ≤ μ₂ ^ 2 * ((n₁ * n₂ * n₃ : ℝ) * (lam / μ₂) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (tFrobNormSq_sub_tensorShrink_le (div_nonneg hlam hμ₂.le) B_E) (sq_nonneg _)
          _ = (Real.sqrt (n₁ * n₂ * n₃ : ℝ) * lam) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hμ₂.ne']
      exact (by nlinarith [norm_nonneg (C (k + 1) 4),
        mul_nonneg (Real.sqrt_nonneg (n₁ * n₂ * n₃ : ℝ)) hlam] :
        ‖C (k + 1) 4‖ ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) * lam).trans (le_max_right _ _)
  rcases hZ_bd with ⟨BZ, hBZ⟩
  have hE_bd : ∃ BE : ℝ, ∀ k : ℕ, ‖C k 2‖ ≤ BE := by
    refine ⟨max ‖C 0 2‖ (‖toVec X‖ + BL + μ₂⁻¹ * (2 * BZ)), fun k ↦ ?_⟩
    rcases k with _ | k
    · exact le_max_left _ _
    · have hk := (isTNFADMMSeq_def X lam μ₁ μ₂ C).mp hseq k
      have hE_eq : C (k + 1) 2 = toVec X - C (k + 1) 0 + μ₂⁻¹ • (C (k + 1) 4 - C k 4) := by
        rw [hk.2.2.2.2.2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂.ne', one_smul]; abel
      have hnorm : ‖C (k + 1) 2‖ ≤ ‖toVec X‖ + ‖C (k + 1) 0‖ +
          μ₂⁻¹ * (‖C (k + 1) 4‖ + ‖C k 4‖) := by
        rw [hE_eq]
        calc ‖toVec X - C (k + 1) 0 + μ₂⁻¹ • (C (k + 1) 4 - C k 4)‖
            ≤ ‖toVec X - C (k + 1) 0‖ + ‖μ₂⁻¹ • (C (k + 1) 4 - C k 4)‖ := norm_add_le _ _
          _ ≤ (‖toVec X‖ + ‖C (k + 1) 0‖) + μ₂⁻¹ * (‖C (k + 1) 4‖ + ‖C k 4‖) := by
              gcongr
              · exact norm_sub_le _ _
              · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₂.le)]
                exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hμ₂.le)
      refine le_trans ?_ (le_max_right _ _)
      calc ‖C (k + 1) 2‖
          ≤ ‖toVec X‖ + ‖C (k + 1) 0‖ + μ₂⁻¹ * (‖C (k + 1) 4‖ + ‖C k 4‖) := hnorm
        _ ≤ ‖toVec X‖ + BL + μ₂⁻¹ * (BZ + BZ) := by
            gcongr
            · exact hBL (k + 1)
            · exact hBZ (k + 1)
            · exact hBZ k
        _ = ‖toVec X‖ + BL + μ₂⁻¹ * (2 * BZ) := by ring
  rcases hE_bd with ⟨BE, hBE⟩
  exact ⟨⟨BH, hBH⟩, ⟨BE, hBE⟩, ⟨BY, hBY⟩, ⟨BZ, hBZ⟩⟩

private lemma tnfLagrangian_bounded_of_bounded {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖)
    {B : ℝ} (hB : ∀ k : ℕ, ‖C k‖ ≤ B) :
    ∃ U : ℝ, ∀ k : ℕ, |tnfLagrangian X lam μ₁ μ₂ (C k)| ≤ U := by
  have hB_nn : 0 ≤ B := (norm_nonneg (C 0)).trans (hB 0)
  have hM_nn : 0 ≤ M := (tensorNuclearNorm_nonneg _).trans (hA1 0)
  let U : ℝ := M / δ + lam * (Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * B) +
    (μ₁ / 2) * (2 * B) ^ 2 + B * (2 * B) +
    (μ₂ / 2) * (2 * B + ‖toVec X‖) ^ 2 + B * (2 * B + ‖toVec X‖)
  refine ⟨U, fun k ↦ ?_⟩
  have hblk : ∀ i : Fin 5, ‖C k i‖ ≤ B := fun i ↦
    (by simpa using PiLp.norm_apply_le (C k) i : ‖C k i‖ ≤ ‖C k‖).trans (hB k)
  have ht1 : |tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖| ≤ M / δ := by
    rw [abs_of_nonneg (div_nonneg (tensorNuclearNorm_nonneg _) (norm_nonneg _))]
    exact div_le_div₀ hM_nn (hA1 k) hδ (hA2 k)
  have ht2 : |lam * tensorL1Norm (ofVec (C k 2))| ≤
      lam * (Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * B) := by
    rw [abs_of_nonneg (mul_nonneg hlam (tensorL1Norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    calc tensorL1Norm (ofVec (C k 2)) ≤
      Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * tFrobNorm (ofVec (C k 2)) :=
          tensorL1Norm_le_sqrt_mul_tFrobNorm _
      _ = Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * ‖C k 2‖ := by rw [norm_ofVec]
      _ ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * B :=
        mul_le_mul_of_nonneg_left (hblk 2) (Real.sqrt_nonneg _)
  have hd01 : ‖C k 0 - C k 1‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hblk 0, hblk 1])
  have hd02X : ‖C k 0 + C k 2 - toVec X‖ ≤ 2 * B + ‖toVec X‖ := by
    calc ‖C k 0 + C k 2 - toVec X‖ ≤ ‖C k 0 + C k 2‖ + ‖toVec X‖ := norm_sub_le _ _
      _ ≤ (‖C k 0‖ + ‖C k 2‖) + ‖toVec X‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * B + ‖toVec X‖ := by linarith [hblk 0, hblk 2]
  have ht3 : |(μ₁ / 2) * ‖C k 0 - C k 1‖ ^ 2| ≤ (μ₁ / 2) * (2 * B) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd01 2) (by positivity)
  have ht4 : |⟪C k 3, C k 0 - C k 1⟫_ℝ| ≤ B * (2 * B) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hblk 3) hd01 (norm_nonneg _) hB_nn)
  have ht5 : |(μ₂ / 2) * ‖C k 0 + C k 2 - toVec X‖ ^ 2| ≤ (μ₂ / 2) * (2 * B + ‖toVec X‖) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd02X 2) (by positivity)
  have ht6 : |⟪C k 4, C k 0 + C k 2 - toVec X⟫_ℝ| ≤ B * (2 * B + ‖toVec X‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hblk 4) hd02X (norm_nonneg _) hB_nn)
  rw [tnfLagrangian_def]
  have a1 := abs_add_le (tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖ +
    lam * tensorL1Norm (ofVec (C k 2)) + (μ₁ / 2) * ‖C k 0 - C k 1‖ ^ 2 +
    ⟪C k 3, C k 0 - C k 1⟫_ℝ + (μ₂ / 2) * ‖C k 0 + C k 2 - toVec X‖ ^ 2)
    ⟪C k 4, C k 0 + C k 2 - toVec X⟫_ℝ
  have a2 := abs_add_le (tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖ +
    lam * tensorL1Norm (ofVec (C k 2)) + (μ₁ / 2) * ‖C k 0 - C k 1‖ ^ 2 +
    ⟪C k 3, C k 0 - C k 1⟫_ℝ) ((μ₂ / 2) * ‖C k 0 + C k 2 - toVec X‖ ^ 2)
  have a3 := abs_add_le (tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖ +
    lam * tensorL1Norm (ofVec (C k 2)) + (μ₁ / 2) * ‖C k 0 - C k 1‖ ^ 2)
    ⟪C k 3, C k 0 - C k 1⟫_ℝ
  have a4 := abs_add_le (tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖ +
    lam * tensorL1Norm (ofVec (C k 2))) ((μ₁ / 2) * ‖C k 0 - C k 1‖ ^ 2)
  have a5 := abs_add_le (tensorNuclearNorm (ofVec (C k 0)) / ‖C k 1‖)
    (lam * tensorL1Norm (ofVec (C k 2)))
  dsimp [U]; linarith

private lemma continuousAt_tnfLagrangian {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) {CStar : TNFState n₁ n₂ n₃} (hH : CStar 1 ≠ 0) :
    ContinuousAt (tnfLagrangian X lam μ₁ μ₂) CStar := by
  have hcont_nuc : Continuous (fun u : Tensor3Vec n₁ n₂ n₃ ↦ tensorNuclearNorm (ofVec u)) := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε / (Real.sqrt (min n₁ n₂ : ℝ) +
      1), by positivity, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]
    calc |tensorNuclearNorm (ofVec v) - tensorNuclearNorm (ofVec u)|
        ≤ tensorNuclearNorm (ofVec v - ofVec u) := abs_tensorNuclearNorm_sub_le _ _
      _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * tFrobNorm (ofVec v - ofVec u) :=
          tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm _
      _ = Real.sqrt (min n₁ n₂ : ℝ) * dist v u := by rw [← ofVec_sub, norm_ofVec, dist_eq_norm]
      _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * (ε / (Real.sqrt (min n₁ n₂ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hv.le (Real.sqrt_nonneg _)
      _ < ε := by rw [mul_div_assoc',
        div_lt_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg (min n₁ n₂ : ℝ)]
  have hcont_l1 : Continuous (fun u : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec u)) := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε / (Real.sqrt ((n₁ : ℝ) * n₂ * n₃) +
      1), by positivity, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]
    calc |tensorL1Norm (ofVec v) - tensorL1Norm (ofVec u)|
        ≤ tensorL1Norm (ofVec v - ofVec u) := abs_tensorL1Norm_sub_le _ _
      _ ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * tFrobNorm (ofVec v - ofVec u) :=
          tensorL1Norm_le_sqrt_mul_tFrobNorm _
      _ = Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * dist v u := by rw [← ofVec_sub, norm_ofVec, dist_eq_norm]
      _ ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * (ε / (Real.sqrt ((n₁ : ℝ) * n₂ * n₃) + 1)) :=
          mul_le_mul_of_nonneg_left hv.le (Real.sqrt_nonneg _)
      _ < ε := by rw [mul_div_assoc',
        div_lt_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg ((n₁ : ℝ) * n₂ * n₃)]
  have h0 : Continuous (fun C : TNFState n₁ n₂ n₃ ↦ C 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ Tensor3Vec n₁ n₂ n₃) 0
  have h1 : Continuous (fun C : TNFState n₁ n₂ n₃ ↦ C 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ Tensor3Vec n₁ n₂ n₃) 1
  have h2 : Continuous (fun C : TNFState n₁ n₂ n₃ ↦ C 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ Tensor3Vec n₁ n₂ n₃) 2
  have hc1 : ContinuousAt (fun C : TNFState n₁ n₂ n₃ ↦
      tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖) CStar :=
    (hcont_nuc.comp h0).continuousAt.div (continuous_norm.comp h1).continuousAt
      (norm_ne_zero_iff.mpr hH)
  have hc2 : ContinuousAt (fun C : TNFState n₁ n₂ n₃ ↦ lam * tensorL1Norm (ofVec (C 2))) CStar :=
    continuousAt_const.mul (hcont_l1.comp h2).continuousAt
  have hsm : Continuous (fun C : TNFState n₁ n₂ n₃ ↦
      (μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 3, C 0 - C 1⟫_ℝ +
      (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 4, C 0 + C 2 - toVec X⟫_ℝ) := by
    fun_prop
  rw [show tnfLagrangian X lam μ₁ μ₂ = fun C ↦
      (tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖ + lam * tensorL1Norm (ofVec (C 2))) +
      ((μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 3, C 0 - C 1⟫_ℝ +
      (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 4, C 0 + C 2 - toVec X⟫_ℝ) by
    ext C; rw [tnfLagrangian_def]; ring]
  exact (hc1.add hc2).add hsm.continuousAt

/-- Theorem 2(ii) (`proofthmP`): `{C^{(k)}}` admits a convergent subsequence, and if
`‖Z^{(k+1)} - Z^{(k)}‖ → 0` then it converges to a critical point of `tnfLagrangian`. -/
theorem theorem_2_part_ii_subseq_convergence {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C)
    {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖)
    (hc1 : 0 < tnfDescentC1 n₁ n₂ μ₁ μ₂ δ) (hc2 : 0 < tnfDescentC2 μ₁ M δ) :
    ∃ (CStar : TNFState n₁ n₂ n₃) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (C ∘ φ) Filter.atTop (𝓝 CStar) ∧
      (Filter.Tendsto (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) Filter.atTop (𝓝 0) →
        (0 : TNFState n₁ n₂ n₃) ∈
          VariationalAnalysis.limitingGrad (tnfLagrangian X lam μ₁ μ₂) CStar) := by
  obtain ⟨BL, hBL⟩ := isTNFADMMSeq_L_bounded hA1
  obtain ⟨⟨BH, hBH⟩, ⟨BE, hBE⟩, ⟨BY, hBY⟩, ⟨BZ, hBZ⟩⟩ :=
    theorem_2_part_i_bounded hlam hμ₁ hμ₂ hseq hδ hA1 hA2
  let M0 : ℝ := |BL| + |BH| + |BE| + |BY| + |BZ| + 1
  have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
  let B : ℝ := 3 * M0
  have hC_bd : ∀ k : ℕ, ‖C k‖ ≤ B := fun k ↦ by
    have habs : ∀ x : ℝ, 0 ≤ |x| := abs_nonneg
    have h0 : ‖C k 0‖ ≤ M0 := (hBL k).trans
      (by dsimp [M0]; linarith [le_abs_self BL, habs BH, habs BE, habs BY, habs BZ])
    have h1 : ‖C k 1‖ ≤ M0 := (hBH k).trans
      (by dsimp [M0]; linarith [le_abs_self BH, habs BL, habs BE, habs BY, habs BZ])
    have h2 : ‖C k 2‖ ≤ M0 := (hBE k).trans
      (by dsimp [M0]; linarith [le_abs_self BE, habs BL, habs BH, habs BY, habs BZ])
    have h3 : ‖C k 3‖ ≤ M0 := (hBY k).trans
      (by dsimp [M0]; linarith [le_abs_self BY, habs BL, habs BH, habs BE, habs BZ])
    have h4 : ‖C k 4‖ ≤ M0 := (hBZ k).trans
      (by dsimp [M0]; linarith [le_abs_self BZ, habs BL, habs BH, habs BE, habs BY])
    have hsq : ‖C k‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]
      have s0 := pow_le_pow_left₀ (norm_nonneg _) h0 2
      have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have s3 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have s4 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      dsimp [B]; linarith [sq_nonneg M0]
    nlinarith [norm_nonneg (C k)]
  by_cases hZ : Filter.Tendsto (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) Filter.atTop (𝓝 0)
  · obtain ⟨U, hU⟩ := tnfLagrangian_bounded_of_bounded X hlam hμ₁ hμ₂ hδ hA1 hA2 hC_bd
    let D : ℕ → ℝ := fun k ↦
      tnfDescentC1 n₁ n₂ μ₁ μ₂ δ * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        tnfDescentC2 μ₁ M δ * ‖C (k + 1) 1 - C k 1‖ ^ 2 +
        (μ₂ / 2) * ‖C (k + 1) 2 - C k 2‖ ^ 2
    have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ by dsimp [D]; positivity
    have hClaim : ∀ N : ℕ, ∃ k ≥ max 1 N, D k < ((N : ℝ) + 1)⁻¹ := by
      intro N; by_contra hcontra; push Not at hcontra
      have hZ_sq : Filter.Tendsto (fun k : ℕ ↦ μ₂⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2)
          Filter.atTop (𝓝 0) := by
        simpa only [sq, mul_zero] using (tendsto_const_nhds (x := μ₂⁻¹)).mul (hZ.pow 2)
      have hev := hZ_sq.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ / 2))
      rw [Filter.eventually_atTop] at hev; obtain ⟨K0, hK0⟩ := hev
      let K := max (max 1 N) K0
      have hstep : ∀ t : ℕ, tnfLagrangian X lam μ₁ μ₂ (C (K + t)) ≤
          tnfLagrangian X lam μ₁ μ₂ (C K) - (t : ℝ) * (((N : ℝ) + 1)⁻¹ / 2) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          have h1 : 1 ≤ K + t :=
            le_trans (le_trans (le_max_left 1 N) (le_max_left _ _)) (Nat.le_add_right _ _)
          have hdes := lemma_2_tnfLagrangian_descent hlam hμ₁ hμ₂ hseq hδ hA1 hA2 h1
          have hDk := hcontra (K + t) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
          have hZk := hK0 (K + t) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
          rw [show K + (t + 1) = K + t + 1 by omega]
          dsimp [D] at hDk
          rw [show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; ring]; linarith
      obtain ⟨t, ht⟩ :=
        exists_nat_gt (2 * ((N : ℝ) + 1) * (U + tnfLagrangian X lam μ₁ μ₂ (C K)))
      have hlt : tnfLagrangian X lam μ₁ μ₂ (C K) - (t : ℝ) * (((N : ℝ) + 1)⁻¹ / 2) < -U := by
        have h1 : U + tnfLagrangian X lam μ₁ μ₂ (C K) < (t : ℝ) * (((N : ℝ) + 1)⁻¹ / 2) := by
          rw [show (t : ℝ) * (((N : ℝ) + 1)⁻¹ / 2) = (t : ℝ) / (2 * ((N : ℝ) + 1)) by
            field_simp, lt_div_iff₀ (by positivity)]
          linarith
        linarith
      linarith [hstep t, (abs_le.mp (hU (K + t))).1]
    classical
    let ψ : ℕ → ℕ := Nat.rec (Nat.find (hClaim 0))
      (fun j prev ↦ Nat.find (hClaim (max (prev + 1) (j + 1))))
    have hψ_spec : ∀ j, max 1 j ≤ ψ j ∧ D (ψ j) < ((j : ℝ) + 1)⁻¹ := fun j ↦ by
      rcases j with _ | j
      · have hs := Nat.find_spec (hClaim 0)
        change max 1 0 ≤ Nat.find (hClaim 0) ∧ D (Nat.find (hClaim 0)) < (((0 : ℕ) : ℝ) + 1)⁻¹
        exact hs
      · have hs := Nat.find_spec (hClaim (max (ψ j + 1) (j + 1)))
        change max 1 (j + 1) ≤ Nat.find (hClaim (max (ψ j + 1) (j + 1))) ∧
          D (Nat.find (hClaim (max (ψ j + 1) (j + 1)))) < (((j + 1 : ℕ) : ℝ) + 1)⁻¹
        exact ⟨le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs.1,
          hs.2.trans_le (inv_anti₀ (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (le_max_right _ _)))⟩
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
      have hs := (Nat.find_spec (hClaim (max (ψ j + 1) (j + 1)))).1
      exact Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs)
    have hD_lim : Filter.Tendsto (fun j ↦ D (ψ j)) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ hD_nn (ψ j)) (fun j ↦ (hψ_spec j).2.le)
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hΔL_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 0 - C (ψ j) 0‖) Filter.atTop (𝓝 0) := by
      have hlim : Filter.Tendsto (fun j ↦ D (ψ j) / tnfDescentC1 n₁ n₂ μ₁ μ₂ δ)
          Filter.atTop (𝓝 0) := by
        simpa using hD_lim.div_const (tnfDescentC1 n₁ n₂ μ₁ μ₂ δ)
      have hsq : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 0 - C (ψ j) 0‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ (le_div_iff₀' hc1).mpr (by
          dsimp [D]; linarith [mul_nonneg hc2.le (sq_nonneg ‖C (ψ j + 1) 1 - C (ψ j) 1‖),
            mul_nonneg (half_pos hμ₂).le (sq_nonneg ‖C (ψ j + 1) 2 - C (ψ j) 2‖)])) hlim
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    have hΔH_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 1 - C (ψ j) 1‖) Filter.atTop (𝓝 0) := by
      have hlim : Filter.Tendsto (fun j ↦ D (ψ j) / tnfDescentC2 μ₁ M δ)
          Filter.atTop (𝓝 0) := by
        simpa using hD_lim.div_const (tnfDescentC2 μ₁ M δ)
      have hsq : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 1 - C (ψ j) 1‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ (le_div_iff₀' hc2).mpr (by
          dsimp [D]; linarith [mul_nonneg hc1.le (sq_nonneg ‖C (ψ j + 1) 0 - C (ψ j) 0‖),
            mul_nonneg (half_pos hμ₂).le (sq_nonneg ‖C (ψ j + 1) 2 - C (ψ j) 2‖)])) hlim
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    have hΔE_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 2 - C (ψ j) 2‖) Filter.atTop (𝓝 0) := by
      have hlim : Filter.Tendsto (fun j ↦ D (ψ j) / (μ₂ / 2)) Filter.atTop (𝓝 0) := by
        simpa using hD_lim.div_const (μ₂ / 2)
      have hsq : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 2 - C (ψ j) 2‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ (le_div_iff₀' (half_pos hμ₂)).mpr (by
          dsimp [D]; linarith [mul_nonneg hc1.le (sq_nonneg ‖C (ψ j + 1) 0 - C (ψ j) 0‖),
            mul_nonneg hc2.le (sq_nonneg ‖C (ψ j + 1) 1 - C (ψ j) 1‖)])) hlim
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    have hΔY_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 3 - C (ψ j) 3‖) Filter.atTop (𝓝 0) := by
      have hrhs : Filter.Tendsto (fun j ↦
          (2 * (min n₁ n₂ : ℝ) / δ ^ 4) * ‖C (ψ j + 1) 0 - C (ψ j) 0‖ ^ 2 +
          (8 * M ^ 2 / δ ^ 6) * ‖C (ψ j + 1) 1 - C (ψ j) 1‖ ^ 2) Filter.atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 * (min n₁ n₂ : ℝ) / δ ^ 4)).mul
          (hΔL_lim.pow 2)).add ((tendsto_const_nhds (x := 8 * M ^ 2 / δ ^ 6)).mul
          (hΔH_lim.pow 2))
      have hsq : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 3 - C (ψ j) 3‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun j ↦ sq_nonneg _)
          (fun j ↦ lemma_1_tnf_Y_diff_sq_le hseq hδ hA1 hA2
            (le_trans (le_max_left 1 j) (hψ_spec j).1)) hrhs
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    have hΔZ_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 4 - C (ψ j) 4‖) Filter.atTop (𝓝 0) :=
      hZ.comp hψ_mono.tendsto_atTop
    have hΔC_lim : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) - C (ψ j)‖) Filter.atTop (𝓝 0) := by
      have hsq : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) - C (ψ j)‖ ^ 2) Filter.atTop (𝓝 0) := by
        have hsum : Filter.Tendsto (fun j ↦ ‖C (ψ j + 1) 0 - C (ψ j) 0‖ ^ 2 +
            ‖C (ψ j + 1) 1 - C (ψ j) 1‖ ^ 2 + ‖C (ψ j + 1) 2 - C (ψ j) 2‖ ^ 2 +
            ‖C (ψ j + 1) 3 - C (ψ j) 3‖ ^ 2 + ‖C (ψ j +
              1) 4 - C (ψ j) 4‖ ^ 2) Filter.atTop (𝓝 0) := by
          simpa using ((((hΔL_lim.pow 2).add (hΔH_lim.pow 2)).add (hΔE_lim.pow 2)).add
            (hΔY_lim.pow 2)).add (hΔZ_lim.pow 2)
        refine hsum.congr fun j ↦ ?_
        conv_rhs => rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]
        rfl
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    obtain ⟨CStar, _, α, hα_mono, hCα⟩ :=
      (isCompact_closedBall (0 : TNFState n₁ n₂ n₃) B).tendsto_subseq
        fun j ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC_bd (ψ j)
    refine ⟨CStar, ψ ∘ α, hψ_mono.comp hα_mono, hCα, fun _ ↦ ?_⟩
    have hC_succ : Filter.Tendsto (fun m ↦ C (ψ (α m) + 1)) Filter.atTop (𝓝 CStar) := by
      have hdiff0 : Filter.Tendsto (fun m ↦ C (ψ (α m) + 1) - C (ψ (α m))) Filter.atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hΔC_lim.comp hα_mono.tendsto_atTop)
      simpa using hCα.add hdiff0
    have hCStar_H : δ ≤ ‖CStar 1‖ := by
      have hnorm : Filter.Tendsto (fun m ↦ ‖C (ψ (α m)) 1‖) Filter.atTop (𝓝 ‖CStar 1‖) :=
        ((PiLp.continuous_apply 2
          (fun _ : Fin 5 ↦ Tensor3Vec n₁ n₂ n₃) 1).continuousAt.norm).tendsto.comp hCα
      exact ge_of_tendsto hnorm (Filter.Eventually.of_forall fun m ↦ hA2 (ψ (α m)))
    have hCStar_Hne : CStar 1 ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hCStar_H).ne'
    have hval : Filter.Tendsto (fun m ↦ tnfLagrangian X lam μ₁ μ₂ (C (ψ (α m) + 1)))
        Filter.atTop (𝓝 (tnfLagrangian X lam μ₁ μ₂ CStar)) :=
      (continuousAt_tnfLagrangian X lam μ₁ μ₂ hCStar_Hne).tendsto.comp hC_succ
    obtain ⟨κ, _, hlem3⟩ := lemma_3_tnfLagrangian_subgrad_bound hlam hμ₁ hμ₂ hseq hδ hA2
    choose V hV_mem hV_bd using hlem3
    have hV_lim : Filter.Tendsto (fun m ↦ V (ψ (α m))) Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Filter.Tendsto (fun m ↦ ‖V (ψ (α m))‖ ^ 2) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun m ↦ sq_nonneg _) (fun m ↦ hV_bd (ψ (α m)))
          (by simpa using tendsto_const_nhds.mul ((hΔC_lim.comp hα_mono.tendsto_atTop).pow 2))
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    exact VariationalAnalysis.mem_limitingGrad_of_tendsto
      (fun m ↦ hV_mem (ψ (α m))) hC_succ hval hV_lim
  · obtain ⟨CStar, _, φ, hφ_mono, hCφ⟩ :=
      (isCompact_closedBall (0 : TNFState n₁ n₂ n₃) B).tendsto_subseq
        fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC_bd k
    exact ⟨CStar, φ, hφ_mono, hCφ, fun hz ↦ False.elim (hZ hz)⟩

/-- Theorem 2 (`proofthmP`): combined boundedness and subsequential convergence to a critical
point of `tnfLagrangian`. -/
theorem theorem_2_tnf_admm_convergence {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {C : ℕ → TNFState n₁ n₂ n₃} (hseq : IsTNFADMMSeq X lam μ₁ μ₂ C)
    {M δ : ℝ} (hδ : 0 < δ)
    (hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA2 : ∀ k : ℕ, δ ≤ ‖C k 1‖)
    (hc1 : 0 < tnfDescentC1 n₁ n₂ μ₁ μ₂ δ) (hc2 : 0 < tnfDescentC2 μ₁ M δ) :
    ((∃ BH : ℝ, ∀ k : ℕ, ‖C k 1‖ ≤ BH) ∧
      (∃ BE : ℝ, ∀ k : ℕ, ‖C k 2‖ ≤ BE) ∧
      (∃ BY : ℝ, ∀ k : ℕ, ‖C k 3‖ ≤ BY) ∧
      (∃ BZ : ℝ, ∀ k : ℕ, ‖C k 4‖ ≤ BZ)) ∧
    (∃ (CStar : TNFState n₁ n₂ n₃) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (C ∘ φ) Filter.atTop (𝓝 CStar) ∧
      (Filter.Tendsto (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) Filter.atTop (𝓝 0) →
        (0 : TNFState n₁ n₂ n₃) ∈
          VariationalAnalysis.limitingGrad (tnfLagrangian X lam μ₁ μ₂) CStar)) :=
  ⟨theorem_2_part_i_bounded hlam hμ₁ hμ₂ hseq hδ hA1 hA2,
    theorem_2_part_ii_subseq_convergence hlam hμ₁ hμ₂ hseq hδ hA1 hA2 hc1 hc2⟩

/-- Non-vacuity witness for Theorem 2 on a non-degenerate `1 × 1 × 1` instance with
`X ≠ 0`, `C k 0 ≠ 0`, `C k 1 ≠ 0`, `0 < lam`, and all ADMM and descent hypotheses satisfied. -/
theorem theorem_2_nonvacuous :
    ∃ (X : Tensor3 1 1 1) (lam μ₁ μ₂ M δ : ℝ) (C : ℕ → TNFState 1 1 1),
      X ≠ 0 ∧ 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ 0 < δ ∧
      (∀ k : ℕ, C k 0 ≠ 0 ∧ C k 1 ≠ 0) ∧
      IsTNFADMMSeq X lam μ₁ μ₂ C ∧
      (∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M) ∧
      (∀ k : ℕ, δ ≤ ‖C k 1‖) ∧
      0 < tnfDescentC1 1 1 μ₁ μ₂ δ ∧ 0 < tnfDescentC2 μ₁ M δ ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) Filter.atTop (𝓝 0) ∧
      (0 : TNFState 1 1 1) ∈ VariationalAnalysis.limitingGrad (tnfLagrangian X lam μ₁ μ₂) (C 0)
        := by
  let C0 : TNFState 1 1 1 :=
    mkTNFStateVec (scalarVec 1) (scalarVec 1) (scalarVec 0) (scalarVec (-1)) (scalarVec 0)
  let C : ℕ → TNFState 1 1 1 := fun _ ↦ C0
  have hX : scalarTensor 1 ≠ 0 := by
    intro h0; have := congrArg (fun T : Tensor3 1 1 1 ↦ T 0 0 0) h0
    rw [scalarTensor_apply] at this; norm_num at this
  have hC0_ne : scalarVec 1 ≠ 0 := by
    intro h0; have := congrArg (fun v : Tensor3Vec 1 1 1 ↦ v (0, 0, 0)) h0
    rw [scalarVec_apply] at this; norm_num at this
  have hseq : IsTNFADMMSeq (scalarTensor 1) 1 1000 3000 C := by
    rw [isTNFADMMSeq_def]; intro k
    have hK_eq : scalarVec 1 + (1000 : ℝ)⁻¹ • scalarVec (-1) = scalarVec (999 / 1000) := by
      rw [scalarVec_smul, scalarVec_add]; congr 1; norm_num
    have hK_ne : scalarVec 1 + (1000 : ℝ)⁻¹ • scalarVec (-1) ≠ 0 := by
      rw [hK_eq]; intro h0; have := congrArg (fun v : Tensor3Vec 1 1 1 ↦ v (0, 0, 0)) h0
      rw [scalarVec_apply] at this; norm_num at this
    have hs_eq : cardanoScale (tensorNuclearNorm (ofVec (scalarVec 1)) /
        (1000 * ‖scalarVec 1 + (1000 : ℝ)⁻¹ • scalarVec (-1)‖ ^ 3)) = 1000 / 999 := by
      rw [tensorNuclearNorm_scalar, hK_eq, norm_scalarVec, abs_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 999 / 1000)]
      set E : ℝ := 1 / (1000 * (999 / 1000) ^ 3); set s := cardanoScale E
      have hs1 : 1 ≤ s := one_le_cardanoScale (by dsimp [E]; positivity)
      have hcub : s ^ 3 - s ^ 2 = E := cardanoScale_cubed_sub_sq (E := E) (by dsimp [E]; positivity)
      have h2 : (1000 / 999 : ℝ) ^ 3 - (1000 / 999 : ℝ) ^ 2 = E := by dsimp [E]; norm_num
      have halg : (s - 1000 / 999) * ((s - 1 / 2) ^ 2 + s * (1000 / 999) +
          (1000 / 999) ^ 2 - 1 / 4 - 1000 / 999) =
          (s ^ 3 - s ^ 2) - ((1000 / 999 : ℝ) ^ 3 - (1000 / 999 : ℝ) ^ 2) := by ring
      have hfac : (s - 1000 / 999) * ((s - 1 / 2) ^ 2 + s * (1000 / 999) +
          (1000 / 999) ^ 2 - 1 / 4 - 1000 / 999) = 0 := by
        rw [halg, hcub, h2, sub_self]
      have hpos : 0 < (s - 1 / 2) ^ 2 + s * (1000 / 999) +
          (1000 / 999) ^ 2 - 1 / 4 - 1000 / 999 := by
        nlinarith [sq_nonneg (s - 1 / 2)]
      rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
    have hopt := tnfLagrangian_H_subproblem_opt (scalarTensor 1) 1
      (by norm_num : (0 : ℝ) < 1000) 3000 (scalarVec 1) (scalarVec 0) (scalarVec (-1))
      (scalarVec 0) hK_ne
    have hH_eq : cardanoScale (tensorNuclearNorm (ofVec (scalarVec 1)) /
        (1000 * ‖scalarVec 1 + (1000 : ℝ)⁻¹ • scalarVec (-1)‖ ^ 3)) •
        (scalarVec 1 + (1000 : ℝ)⁻¹ • scalarVec (-1)) = scalarVec 1 := by
      rw [hs_eq, hK_eq, scalarVec_smul]; congr 1; norm_num
    dsimp only at hopt; rw [hH_eq] at hopt
    dsimp only [C, C0]
    rw [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
    refine ⟨?_, hC0_ne, hopt.2, ?_, ?_, ?_⟩
    · intro L'; rw [scalarVec_eq L']; set x := L' (0, 0, 0)
      have hmin := Real.isMinOn_proximal_softThreshold (by norm_num : (0 : ℝ) ≤ 1 / 4000)
        (4001 / 4000) (Set.mem_univ x)
      rw [show Real.softThreshold (1 / 4000) (4001 / 4000) = 1 by
        rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num] at hmin
      have hmin' : 4000 * ((1 / 2 : ℝ) * (4001 / 4000 - 1) ^ 2 + (1 / 4000) * |1|) ≤
          4000 * ((1 / 2 : ℝ) * (4001 / 4000 - x) ^ 2 + (1 / 4000) * |x|) :=
        mul_le_mul_of_nonneg_left hmin (by norm_num)
      have hLag : ∀ u : ℝ,
          tnfLagrangian (scalarTensor 1) 1 1000 3000
            (mkTNFStateVec (scalarVec u) (scalarVec 1) (scalarVec 0) (scalarVec (-1))
              (scalarVec 0)) =
            4000 * ((1 / 2) * (4001 / 4000 - u) ^ 2 + (1 / 4000) * |u|) +
              (500 + 1 + 1500 - 4000 * (1 / 2) * (4001 / 4000) ^ 2) := by
        intro u; rw [tnfLagrangian_def]
        have hsv1 : toVec (scalarTensor 1) = scalarVec 1 := by
          rw [scalarVec_eq (toVec (scalarTensor 1)), toVec_apply, scalarTensor_apply]
        simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3,
          mkTNFStateVec_4, hsv1, scalarVec_sub, scalarVec_add, tensorNuclearNorm_scalar,
          tensorL1Norm_scalar, norm_scalarVec, abs_one, abs_zero, div_one, inner_scalarVec, sq_abs]
        ring
      rw [hLag 1, hLag x]; linarith
    · intro E'
      have hgap := tnfLagrangian_E_gap (scalarTensor 1) (by norm_num : (0 : ℝ) ≤ 1) 1000
        (by norm_num : (0 : ℝ) < 3000) (scalarVec 1) (scalarVec 1) (scalarVec (-1)) (scalarVec 0) E'
      have hE_eq : toVec (tensorShrink (1 / 3000)
          (scalarTensor 1 - ofVec (scalarVec 1) - (3000 : ℝ)⁻¹ • ofVec (scalarVec 0))) =
          scalarVec 0 := by
        have hsub : scalarTensor 1 - ofVec (scalarVec 1) - (3000 : ℝ)⁻¹ • ofVec (scalarVec 0) =
            scalarTensor 0 := by
          ext k i j
          simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, ofVec_apply, scalarVec_apply, scalarTensor_apply]
          norm_num
        rw [hsub]
        ext ⟨k, i, j⟩; fin_cases k; fin_cases i; fin_cases j
        rw [toVec_apply, tensorShrink_apply, scalarVec_apply]
        change Real.softThreshold (1 / 3000) (scalarTensor 0 0 0 0) = 0
        rw [scalarTensor_apply,
          Real.softThreshold_zero_right_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3000)]
      have hnn : 0 ≤ ((3000 : ℝ) / 2) * ‖E' - scalarVec 0‖ ^ 2 := by positivity
      dsimp +zetaDelta only at hgap; erw [hE_eq] at hgap; linarith [hgap, hnn]
    · rw [scalarVec_sub, scalarVec_smul, scalarVec_add]; congr 1; norm_num
    · have hsv1 : toVec (scalarTensor 1) = scalarVec 1 := by
        rw [scalarVec_eq (toVec (scalarTensor 1)), toVec_apply, scalarTensor_apply]
      rw [hsv1, scalarVec_add, scalarVec_sub, scalarVec_smul, scalarVec_add]; congr 1; norm_num
  have hA1 : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ 1 := fun _ ↦ by
    dsimp only [C, C0]; rw [mkTNFStateVec_0, tensorNuclearNorm_scalar]; norm_num
  have hA2 : ∀ k : ℕ, 1 ≤ ‖C k 1‖ := fun _ ↦ by
    dsimp only [C, C0]; rw [mkTNFStateVec_1, norm_scalarVec]; norm_num
  have hc1 : 0 < tnfDescentC1 1 1 1000 3000 1 := by rw [tnfDescentC1_def]; norm_num
  have hc2 : 0 < tnfDescentC2 1000 1 1 := by rw [tnfDescentC2_def]; norm_num
  have hZ : Filter.Tendsto (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) Filter.atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ‖C (k + 1) 4 - C k 4‖) = fun _ ↦ 0 := by
      ext k; simp [C]
    rw [heq]; exact tendsto_const_nhds
  obtain ⟨CStar, φ, _, hCφ, hcrit⟩ :=
    theorem_2_part_ii_subseq_convergence (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1000)
      (by norm_num : (0 : ℝ) < 3000) hseq (by norm_num : (0 : ℝ) < 1) hA1 hA2 hc1 hc2
  have hC_const : Filter.Tendsto (C ∘ φ) Filter.atTop (𝓝 (C 0)) := by
    have heq : (C ∘ φ) = fun _ ↦ C 0 := rfl
    rw [heq]; exact tendsto_const_nhds
  have hCStar_eq : CStar = C 0 := tendsto_nhds_unique hCφ hC_const
  refine ⟨scalarTensor 1, 1, 1000, 3000, 1, 1, C, hX, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ ⟨by dsimp [C, C0]; rw [mkTNFStateVec_0]; exact hC0_ne,
      by dsimp [C, C0]; rw [mkTNFStateVec_1]; exact hC0_ne⟩,
    hseq, hA1, hA2, hc1, hc2, hZ, ?_⟩
  rw [← hCStar_eq]; exact hcrit hZ

end Papers.arxiv_2505_04063
