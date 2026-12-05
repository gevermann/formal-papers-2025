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
# Descent Analysis for TNF+-ADMM (`arXiv:2505.04063v1`, §4.2 & §C.2)

This module formalizes the dual difference bounds and augmented Lagrangian descent analysis
for the seven-block TNF+-ADMM algorithm (Lemmas 4–5 in Section 4.2 and Appendix C.2 of
Zheng–Lou–Tian–Wang, `arXiv:2505.04063v1`), including the Case-1 repairs and sharp missing-`λ`
counterexample:

* `isTNFPlusADMMSeq_Y_eq`, `isTNFPlusADMMSeq_U_eq`: dual variable identities at iterates `k + 1`.
* `lemma_4_tnfPlus_YU_diff_sq_le`: sharp `8 M^2 / δ₁^6` and `8 lam^2 m^2 / δ₂^6` bounds for
  `k ≥ 1`.
* `tnfPlusDescentC5`, `tnfPlusDescentC6`, `tnfPlusDescentC7`, `tnfPlusDescentC8`,
  `exists_large_params_tnfPlusDescentPos`, `lemma_5_tnfPlusLagrangian_descent`,
  `lemma_5_paper_c8_missing_lambda_counterexample`: repaired augmented Lagrangian descent
  (fixing `4 → 8`, `δ → δ₁, δ₂`, and the missing `λ` in `3 λ m / δ₂^3`), existence of large
  penalty parameters `μ₁, μ₃`, and explicit refutation of the missing-`λ` descent inequality.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix Topology
open Matrix

/-! ### 1. Norm and Fermat Helpers -/

private lemma tFrobNorm_le_sqrt_mul_tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm A ≤ Real.sqrt (n₃ : ℝ) * tensorNuclearNorm A := by
  obtain ⟨U, S, V, hSVD⟩ := exists_orderedFullTSVD A
  rw [tFrobNorm_def, tFrobNormSq_eq_sum_orderedFullTSVD hSVD,
    tensorNuclearNorm_eq_sum_orderedFullTSVD hSVD]
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  let σ : Fin n₃ → Fin (min n₁ n₂) → ℝ := fun ξ j ↦ (tFftReal S ξ (iL j) (iR j)).re
  have hσ_nn : ∀ ξ j, 0 ≤ σ ξ j := fun ξ j ↦ by
    change 0 ≤ (tFftReal S ξ (iL j) (iR j)).re
    rw [hSVD.fourier_singularValue_eq ξ j]
    exact LinearMap.singularValues_nonneg _ _
  have hsq_inner : ∀ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j ^ 2 ≤
      (∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 := fun ξ ↦
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hσ_nn ξ j
  have hsq_outer : ∑ ξ : Fin n₃, (∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 ≤
      (∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun ξ _ ↦
      Finset.sum_nonneg fun j _ ↦ hσ_nn ξ j
  have hsum_le : ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j ^ 2 ≤
      (∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 :=
    (Finset.sum_le_sum fun ξ _ ↦ hsq_inner ξ).trans hsq_outer
  have hn3_pos : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  have hsum_nn : 0 ≤ ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j :=
    Finset.sum_nonneg fun ξ _ ↦ Finset.sum_nonneg fun j _ ↦ hσ_nn ξ j
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hn3_pos.le]
  calc (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j ^ 2
      ≤ (n₃ : ℝ)⁻¹ * (∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn3_pos.le)
    _ = (n₃ : ℝ) * ((n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ ξ j) ^ 2 := by
        field_simp [hn3_pos.ne']

/-- Exact closed-form dual relation `Y_{k+1} = -(‖L_{k+1}‖_* / ‖H_{k+1}‖_F^3) H_{k+1}`
for `k ≥ 0`. -/
lemma isTNFPlusADMMSeq_Y_eq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    (k : ℕ) :
    C (k + 1) 4 = -(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) •
      C (k + 1) 1 := by
  rcases (isTNFPlusADMMSeq_def _ _ _ _ _ _).mp hseq k with
    ⟨-, hHne, hHmin, -, -, -, hY, -, -⟩
  have hfermat := tnfPlusLagrangian_H_fermat X lam μ₁ μ₂ μ₃
    (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6) hHne hHmin
  rw [hY]
  have hzero : -(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 +
      μ₁ • (C (k + 1) 1 - C (k + 1) 0) - C k 4 = 0 := hfermat
  calc C k 4 + μ₁ • (C (k + 1) 0 - C (k + 1) 1)
      = (-(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1) -
          (-(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 +
            μ₁ • (C (k + 1) 1 - C (k + 1) 0) - C k 4) := by module
    _ = -(tensorNuclearNorm (ofVec (C (k + 1) 0)) * ‖C (k + 1) 1‖⁻¹ ^ 3) • C (k + 1) 1 := by
          rw [hzero, sub_zero]

/-- Exact closed-form dual relation `U_{k+1} = -(λ ‖E_{k+1}‖₁ / ‖D_{k+1}‖_F^3) D_{k+1}`
for `k ≥ 0`. -/
lemma isTNFPlusADMMSeq_U_eq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    (k : ℕ) :
    C (k + 1) 6 = -(lam * tensorL1Norm (ofVec (C (k + 1) 2)) * ‖C (k + 1) 3‖⁻¹ ^ 3) •
      C (k + 1) 3 := by
  rcases (isTNFPlusADMMSeq_def _ _ _ _ _ _).mp hseq k with
    ⟨-, -, -, -, hDne, hDmin, -, -, hU⟩
  have hfermat := tnfPlusLagrangian_D_fermat X lam μ₁ μ₂ μ₃
    (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C (k + 1) 3) (C k 4) (C k 5) (C k 6) hDne hDmin
  rw [hU]
  have hzero : -(lam * tensorL1Norm (ofVec (C (k + 1) 2)) * ‖C (k + 1) 3‖⁻¹ ^ 3) • C (k + 1) 3 +
      μ₃ • (C (k + 1) 3 - C (k + 1) 2) - C k 6 = 0 := hfermat
  calc C k 6 + μ₃ • (C (k + 1) 2 - C (k + 1) 3)
      = (-(lam * tensorL1Norm (ofVec (C (k + 1) 2)) * ‖C (k + 1) 3‖⁻¹ ^ 3) • C (k + 1) 3) -
          (-(lam * tensorL1Norm (ofVec (C (k + 1) 2)) * ‖C (k + 1) 3‖⁻¹ ^ 3) • C (k + 1) 3 +
            μ₃ • (C (k + 1) 3 - C (k + 1) 2) - C k 6) := by module
    _ = -(lam * tensorL1Norm (ofVec (C (k + 1) 2)) * ‖C (k + 1) 3‖⁻¹ ^ 3) • C (k + 1) 3 := by
          rw [hzero, sub_zero]

/-! ### 2. Lemma 4 (`lemma4`, eqs. (27)–(28)) — Sharp Repair -/

/-- Repaired Lemma 4 (`lemma4`, eqs. (27)–(28)): for `k ≥ 1`, under assumptions A3–A4,
the squared consecutive dual differences `‖Y_{k+1} - Y_k‖^2` and `‖U_{k+1} - U_k‖^2` obey
the sharp bounds with coefficients `8 M^2 / δ₁^6` and `8 λ^2 m^2 / δ₂^6`. -/
theorem lemma_4_tnfPlus_YU_diff_sq_le {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ} (hlam : 0 ≤ lam)
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    {M m δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA3L : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA3E : ∀ k : ℕ, tensorL1Norm (ofVec (C k 2)) ≤ m)
    (hA4H : ∀ k : ℕ, δ₁ ≤ ‖C k 1‖) (hA4D : ∀ k : ℕ, δ₂ ≤ ‖C k 3‖)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖C (k + 1) 4 - C k 4‖ ^ 2 ≤
      (2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        (8 * M ^ 2 / δ₁ ^ 6) * ‖C (k + 1) 1 - C k 1‖ ^ 2 ∧
    ‖C (k + 1) 6 - C k 6‖ ^ 2 ≤
      (2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) * ‖C (k + 1) 2 - C k 2‖ ^ 2 +
        (8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6) * ‖C (k + 1) 3 - C k 3‖ ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hY1 := isTNFPlusADMMSeq_Y_eq hseq (j + 1)
  have hY0 := isTNFPlusADMMSeq_Y_eq hseq j
  have hU1 := isTNFPlusADMMSeq_U_eq hseq (j + 1)
  have hU0 := isTNFPlusADMMSeq_U_eq hseq j
  constructor
  · set a₁ := tensorNuclearNorm (ofVec (C (j + 1 + 1) 0))
    set a₀ := tensorNuclearNorm (ofVec (C (j + 1) 0))
    set h₁ := C (j + 1 + 1) 1
    set h₀ := C (j + 1) 1
    have hdiff : C (j + 1 + 1) 4 - C (j + 1) 4 =
        ((a₀ - a₁) * ‖h₁‖⁻¹ ^ 3) • h₁ +
          a₀ • ((‖h₀‖⁻¹ ^ 3) • h₀ - (‖h₁‖⁻¹ ^ 3) • h₁) := by
      rw [hY1, hY0]; module
    have hδh₁ : δ₁ ≤ ‖h₁‖ := hA4H (j + 1 + 1)
    have hδh₀ : δ₁ ≤ ‖h₀‖ := hA4H (j + 1)
    have hh₁_pos : 0 < ‖h₁‖ := lt_of_lt_of_le hδ₁ hδh₁
    have hterm1 : ‖((a₀ - a₁) * ‖h₁‖⁻¹ ^ 3) • h₁‖ ≤
        (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ := by
      have hpow3_nn : 0 ≤ ‖h₁‖⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow3_nn]
      have ha : |a₀ - a₁| ≤ Real.sqrt (min n₁ n₂ : ℝ) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ := by
        rw [abs_sub_comm]
        calc |a₁ - a₀|
            ≤ tensorNuclearNorm (ofVec (C (j + 1 + 1) 0) - ofVec (C (j + 1) 0)) :=
              abs_tensorNuclearNorm_sub_le _ _
          _ ≤ Real.sqrt (min n₁ n₂ : ℝ) *
                tFrobNorm (ofVec (C (j + 1 + 1) 0) - ofVec (C (j + 1) 0)) :=
              tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm _
          _ = Real.sqrt (min n₁ n₂ : ℝ) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ := by
              rw [← ofVec_sub, norm_ofVec]
      have hpow : ‖h₁‖⁻¹ ^ 3 * ‖h₁‖ ≤ 1 / δ₁ ^ 2 := by
        calc ‖h₁‖⁻¹ ^ 3 * ‖h₁‖ = 1 / ‖h₁‖ ^ 2 := by field_simp [hh₁_pos.ne']
          _ ≤ 1 / δ₁ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hδ₁)
              (pow_le_pow_left₀ hδ₁.le hδh₁ 2)
      calc |a₀ - a₁| * ‖h₁‖⁻¹ ^ 3 * ‖h₁‖
          = |a₀ - a₁| * (‖h₁‖⁻¹ ^ 3 * ‖h₁‖) := by ring
        _ ≤ (Real.sqrt (min n₁ n₂ : ℝ) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖) * (1 / δ₁ ^ 2) :=
            mul_le_mul ha hpow (by positivity) (by positivity)
        _ = (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ := by ring
    have ha₀_nn : 0 ≤ a₀ := tensorNuclearNorm_nonneg _
    have hterm2 : ‖a₀ • ((‖h₀‖⁻¹ ^ 3) • h₀ - (‖h₁‖⁻¹ ^ 3) • h₁)‖ ≤
        (2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha₀_nn]
      have hlip := norm_inv_norm_cubed_smul_sub_le hδ₁ hδh₀ hδh₁
      rw [norm_sub_rev h₀ h₁] at hlip
      calc a₀ * ‖(‖h₀‖⁻¹ ^ 3) • h₀ - (‖h₁‖⁻¹ ^ 3) • h₁‖
          ≤ M * ((2 / δ₁ ^ 3) * ‖h₁ - h₀‖) :=
            mul_le_mul (hA3L (j + 1)) hlip (norm_nonneg _) (le_trans ha₀_nn (hA3L (j + 1)))
        _ = (2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖ := by ring
    have hnorm_le : ‖C (j + 1 + 1) 4 - C (j + 1) 4‖ ≤
        (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ +
          (2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖ := by
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hsq_le : ‖C (j + 1 + 1) 4 - C (j + 1) 4‖ ^ 2 ≤
        2 * ((Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖) ^ 2 +
          2 * ((2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖) ^ 2 := by
      have hsq1 : ‖C (j + 1 + 1) 4 - C (j + 1) 4‖ ^ 2 ≤
          ((Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ +
            (2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hsq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      exact hsq1.trans (hsq2 _ _)
    have hrw1 : 2 * ((Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) *
          ‖C (j + 1 + 1) 0 - C (j + 1) 0‖) ^ 2 =
        (2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) * ‖C (j + 1 + 1) 0 - C (j + 1) 0‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), show (δ₁ ^ 2) ^ 2 = δ₁ ^ 4 by ring]
      ring
    have hrw2 : 2 * ((2 * M / δ₁ ^ 3) * ‖h₁ - h₀‖) ^ 2 =
        (8 * M ^ 2 / δ₁ ^ 6) * ‖h₁ - h₀‖ ^ 2 := by
      rw [mul_pow, div_pow, show (δ₁ ^ 3) ^ 2 = δ₁ ^ 6 by ring]
      ring
    linarith [hsq_le, hrw1, hrw2]
  · set b₁ := tensorL1Norm (ofVec (C (j + 1 + 1) 2))
    set b₀ := tensorL1Norm (ofVec (C (j + 1) 2))
    set d₁ := C (j + 1 + 1) 3
    set d₀ := C (j + 1) 3
    have hdiff : C (j + 1 + 1) 6 - C (j + 1) 6 =
        (lam * (b₀ - b₁) * ‖d₁‖⁻¹ ^ 3) • d₁ +
          (lam * b₀) • ((‖d₀‖⁻¹ ^ 3) • d₀ - (‖d₁‖⁻¹ ^ 3) • d₁) := by
      rw [hU1, hU0]; module
    have hδd₁ : δ₂ ≤ ‖d₁‖ := hA4D (j + 1 + 1)
    have hδd₀ : δ₂ ≤ ‖d₀‖ := hA4D (j + 1)
    have hd₁_pos : 0 < ‖d₁‖ := lt_of_lt_of_le hδ₂ hδd₁
    have hterm1 : ‖(lam * (b₀ - b₁) * ‖d₁‖⁻¹ ^ 3) • d₁‖ ≤
        (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ := by
      have hpow3_nn : 0 ≤ ‖d₁‖⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlam,
        abs_of_nonneg hpow3_nn]
      have hb : |b₀ - b₁| ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ := by
        rw [abs_sub_comm]
        calc |b₁ - b₀|
            ≤ tensorL1Norm (ofVec (C (j + 1 + 1) 2) - ofVec (C (j + 1) 2)) :=
              abs_tensorL1Norm_sub_le _ _
          _ ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) *
                tFrobNorm (ofVec (C (j + 1 + 1) 2) - ofVec (C (j + 1) 2)) :=
              tensorL1Norm_le_sqrt_mul_tFrobNorm _
          _ = Real.sqrt (n₁ * n₂ * n₃ : ℝ) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ := by
              rw [← ofVec_sub, norm_ofVec]
      have hpow : ‖d₁‖⁻¹ ^ 3 * ‖d₁‖ ≤ 1 / δ₂ ^ 2 := by
        calc ‖d₁‖⁻¹ ^ 3 * ‖d₁‖ = 1 / ‖d₁‖ ^ 2 := by field_simp [hd₁_pos.ne']
          _ ≤ 1 / δ₂ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hδ₂)
              (pow_le_pow_left₀ hδ₂.le hδd₁ 2)
      calc lam * |b₀ - b₁| * ‖d₁‖⁻¹ ^ 3 * ‖d₁‖
          = lam * |b₀ - b₁| * (‖d₁‖⁻¹ ^ 3 * ‖d₁‖) := by ring
        _ ≤ lam * (Real.sqrt (n₁ * n₂ * n₃ : ℝ) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖) *
              (1 / δ₂ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb hlam) hpow (by positivity) (by positivity)
        _ = (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ := by
            ring
    have hb₀_nn : 0 ≤ b₀ := tensorL1Norm_nonneg _
    have hterm2 : ‖(lam * b₀) • ((‖d₀‖⁻¹ ^ 3) • d₀ - (‖d₁‖⁻¹ ^ 3) • d₁)‖ ≤
        (2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hb₀_nn)]
      have hlip := norm_inv_norm_cubed_smul_sub_le hδ₂ hδd₀ hδd₁
      rw [norm_sub_rev d₀ d₁] at hlip
      have hm_nn : 0 ≤ m := le_trans hb₀_nn (hA3E (j + 1))
      calc (lam * b₀) * ‖(‖d₀‖⁻¹ ^ 3) • d₀ - (‖d₁‖⁻¹ ^ 3) • d₁‖
          ≤ (lam * m) * ((2 / δ₂ ^ 3) * ‖d₁ - d₀‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hA3E (j + 1)) hlam) hlip (norm_nonneg _)
              (mul_nonneg hlam hm_nn)
        _ = (2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖ := by ring
    have hnorm_le : ‖C (j + 1 + 1) 6 - C (j + 1) 6‖ ≤
        (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ +
          (2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖ := by
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hsq_le : ‖C (j + 1 + 1) 6 - C (j + 1) 6‖ ^ 2 ≤
        2 * ((lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) *
            ‖C (j + 1 + 1) 2 - C (j + 1) 2‖) ^ 2 +
          2 * ((2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖) ^ 2 := by
      have hsq1 : ‖C (j + 1 + 1) 6 - C (j + 1) 6‖ ^ 2 ≤
          ((lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ +
            (2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hsq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      exact hsq1.trans (hsq2 _ _)
    have hrw1 : 2 * ((lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) *
          ‖C (j + 1 + 1) 2 - C (j + 1) 2‖) ^ 2 =
        (2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) * ‖C (j + 1 + 1) 2 - C (j + 1) 2‖ ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (δ₂ ^ 2) ^ 2 = δ₂ ^ 4 by ring]
      ring
    have hrw2 : 2 * ((2 * lam * m / δ₂ ^ 3) * ‖d₁ - d₀‖) ^ 2 =
        (8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6) * ‖d₁ - d₀‖ ^ 2 := by
      rw [mul_pow, div_pow, show (δ₂ ^ 3) ^ 2 = δ₂ ^ 6 by ring]
      ring
    linarith [hsq_le, hrw1, hrw2]

/-! ### 3. Lemma 5 (`lemmasdTRPCAL`) — Repaired Descent and Missing-`λ` Counterexample -/

/-- Repaired descent coefficient `c₅` on `‖L_{k+1} - L_k‖^2` in Lemma 5. -/
noncomputable def tnfPlusDescentC5 (n₁ n₂ : ℕ) (μ₁ μ₂ δ₁ : ℝ) : ℝ :=
  (μ₁ + μ₂) / 2 - 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ₁ ^ 4)

lemma tnfPlusDescentC5_def (n₁ n₂ : ℕ) (μ₁ μ₂ δ₁ : ℝ) :
    tnfPlusDescentC5 n₁ n₂ μ₁ μ₂ δ₁ =
      (μ₁ + μ₂) / 2 - 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ₁ ^ 4) := by rfl

/-- Repaired descent coefficient `c₆` on `‖H_{k+1} - H_k‖^2` in Lemma 5 (fixing `4 → 8`). -/
noncomputable def tnfPlusDescentC6 (μ₁ M δ₁ : ℝ) : ℝ :=
  μ₁ / 2 - 3 * M / δ₁ ^ 3 - 8 * M ^ 2 / (μ₁ * δ₁ ^ 6)

lemma tnfPlusDescentC6_def (μ₁ M δ₁ : ℝ) :
    tnfPlusDescentC6 μ₁ M δ₁ = μ₁ / 2 - 3 * M / δ₁ ^ 3 - 8 * M ^ 2 / (μ₁ * δ₁ ^ 6) := by rfl

/-- Repaired descent coefficient `c₇` on `‖E_{k+1} - E_k‖^2` in Lemma 5. -/
noncomputable def tnfPlusDescentC7 (n₁ n₂ n₃ : ℕ) (lam μ₂ μ₃ δ₂ : ℝ) : ℝ :=
  (μ₂ + μ₃) / 2 - 2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / (μ₃ * δ₂ ^ 4)

lemma tnfPlusDescentC7_def (n₁ n₂ n₃ : ℕ) (lam μ₂ μ₃ δ₂ : ℝ) :
    tnfPlusDescentC7 n₁ n₂ n₃ lam μ₂ μ₃ δ₂ =
      (μ₂ + μ₃) / 2 - 2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / (μ₃ * δ₂ ^ 4) := by rfl

/-- Repaired descent coefficient `c₈` on `‖D_{k+1} - D_k‖^2` in Lemma 5
(fixing `4 → 8` and the missing factor `λ` in `3 λ m / δ₂^3`). -/
noncomputable def tnfPlusDescentC8 (lam μ₃ m δ₂ : ℝ) : ℝ :=
  μ₃ / 2 - 3 * lam * m / δ₂ ^ 3 - 8 * lam ^ 2 * m ^ 2 / (μ₃ * δ₂ ^ 6)

lemma tnfPlusDescentC8_def (lam μ₃ m δ₂ : ℝ) :
    tnfPlusDescentC8 lam μ₃ m δ₂ =
      μ₃ / 2 - 3 * lam * m / δ₂ ^ 3 - 8 * lam ^ 2 * m ^ 2 / (μ₃ * δ₂ ^ 6) := by rfl

/-- Sufficiently large penalty parameters `μ₁, μ₃ > 0` ensure all four repaired descent
coefficients `c₅, c₆, c₇, c₈` are strictly positive. -/
theorem exists_large_params_tnfPlusDescentPos (n₁ n₂ n₃ : ℕ)
    {lam μ₂ M m δ₁ δ₂ : ℝ} (hlam : 0 ≤ lam) (hμ₂ : 0 < μ₂)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ μ₁ μ₃ : ℝ, 0 < μ₁ ∧ 0 < μ₃ ∧
      0 < tnfPlusDescentC5 n₁ n₂ μ₁ μ₂ δ₁ ∧
      0 < tnfPlusDescentC6 μ₁ M δ₁ ∧
      0 < tnfPlusDescentC7 n₁ n₂ n₃ lam μ₂ μ₃ δ₂ ∧
      0 < tnfPlusDescentC8 lam μ₃ m δ₂ := by
  let μ₁ : ℝ := 1 + 6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6 + 4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4
  let μ₃ : ℝ := 1 + 6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 +
    4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4
  have hμ₁_ge : 1 ≤ μ₁ := by
    dsimp [μ₁]; have : 0 ≤ 6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6 +
      4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4 := by positivity
    linarith
  have hμ₃_ge : 1 ≤ μ₃ := by
    dsimp [μ₃]; have : 0 ≤ 6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 +
      4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4 := by positivity
    linarith
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le zero_lt_one hμ₁_ge
  have hμ₃_pos : 0 < μ₃ := lt_of_lt_of_le zero_lt_one hμ₃_ge
  refine ⟨μ₁, μ₃, hμ₁_pos, hμ₃_pos, ?_, ?_, ?_, ?_⟩
  · rw [tnfPlusDescentC5_def]
    have hdiv : 2 * (min n₁ n₂ : ℝ) / (μ₁ * δ₁ ^ 4) ≤ 2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hμ₁_ge)
    have hnn : 0 ≤ 6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6 := by positivity
    have hlo : 2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4 < μ₁ / 2 := by
      dsimp [μ₁]
      rw [show (1 + 6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6 + 4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) / 2 =
        1 / 2 + (6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6) / 2 +
          2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4 by ring]
      linarith
    linarith
  · rw [tnfPlusDescentC6_def]
    have hdiv : 8 * M ^ 2 / (μ₁ * δ₁ ^ 6) ≤ 8 * M ^ 2 / δ₁ ^ 6 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hμ₁_ge)
    have hnn : 0 ≤ 4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4 := by positivity
    have hlo : 3 * M / δ₁ ^ 3 + 8 * M ^ 2 / δ₁ ^ 6 < μ₁ / 2 := by
      dsimp [μ₁]
      rw [show (1 + 6 * M / δ₁ ^ 3 + 16 * M ^ 2 / δ₁ ^ 6 + 4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) / 2 =
        1 / 2 + (3 * M / δ₁ ^ 3 + 8 * M ^ 2 / δ₁ ^ 6) +
          (4 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) / 2 by ring]
      linarith
    linarith
  · rw [tnfPlusDescentC7_def]
    have hdiv : 2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / (μ₃ * δ₂ ^ 4) ≤
        2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hμ₃_ge)
    have hnn : 0 ≤ 6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 := by positivity
    have hlo : 2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4 < μ₃ / 2 := by
      dsimp [μ₃]
      rw [show (1 + 6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 +
          4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) / 2 =
        1 / 2 + (6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6) / 2 +
          2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4 by ring]
      linarith
    linarith
  · rw [tnfPlusDescentC8_def]
    have hdiv : 8 * lam ^ 2 * m ^ 2 / (μ₃ * δ₂ ^ 6) ≤ 8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hμ₃_ge)
    have hnn : 0 ≤ 4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4 := by positivity
    have hlo : 3 * lam * m / δ₂ ^ 3 + 8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 < μ₃ / 2 := by
      dsimp [μ₃]
      rw [show (1 + 6 * lam * m / δ₂ ^ 3 + 16 * lam ^ 2 * m ^ 2 / δ₂ ^ 6 +
          4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) / 2 =
        1 / 2 + (3 * lam * m / δ₂ ^ 3 + 8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6) +
          (4 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) / 2 by ring]
      linarith
    linarith

private lemma tnfPlusLagrangian_H_descent_step {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ)
    (l e d y z u h h' : Tensor3Vec n₁ n₂ n₃)
    {M δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hρ : tensorNuclearNorm (ofVec l) ≤ M)
    (hh : δ₁ ≤ ‖h‖) (hh' : δ₁ ≤ ‖h'‖)
    (hmin : ∀ H'' : Tensor3Vec n₁ n₂ n₃, H'' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h' e d y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l H'' e d y z u)) :
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h' e d y z u) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) -
        (μ₁ / 2 - 3 * M / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by
  have hh'_ne : h' ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ₁ hh').ne'
  have hfermat := tnfPlusLagrangian_H_fermat X lam μ₁ μ₂ μ₃ l h' e d y z u hh'_ne hmin
  set ρ := tensorNuclearNorm (ofVec l)
  have hy_eq : y = -(ρ * ‖h'‖⁻¹ ^ 3) • h' + μ₁ • (h' - l) := by
    calc y = y + (-(ρ * ‖h'‖⁻¹ ^ 3) • h' + μ₁ • (h' - l) - y) := by rw [hfermat, add_zero]
      _ = -(ρ * ‖h'‖⁻¹ ^ 3) • h' + μ₁ • (h' - l) := by abel
  have hquad : (μ₁ / 2) * ‖l - h'‖ ^ 2 - (μ₁ / 2) * ‖l - h‖ ^ 2 +
      ⟪μ₁ • (h' - l), h - h'⟫_ℝ = -(μ₁ / 2) * ‖h' - h‖ ^ 2 := by
    have hlh : l - h = (l - h') - (h - h') := by abel
    rw [hlh, norm_sub_sq_real (l - h') (h - h'), inner_smul_left, starRingEnd_apply, star_trivial,
      show ⟪h' - l, h - h'⟫_ℝ = -⟪l - h', h - h'⟫_ℝ by rw [← inner_neg_left, neg_sub],
      norm_sub_rev h h']
    ring
  have hinv_le := inv_norm_le_linear_add_sq hδ₁ hh hh'
  have hlip := norm_inv_norm_cubed_smul_sub_le hδ₁ hh' hh
  have hcs : ⟪(‖h'‖⁻¹ ^ 3) • h' - (‖h‖⁻¹ ^ 3) • h, h' - h⟫_ℝ ≤
      (2 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by
    calc ⟪(‖h'‖⁻¹ ^ 3) • h' - (‖h‖⁻¹ ^ 3) • h, h' - h⟫_ℝ
        ≤ ‖(‖h'‖⁻¹ ^ 3) • h' - (‖h‖⁻¹ ^ 3) • h‖ * ‖h' - h‖ :=
          le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
      _ ≤ ((2 / δ₁ ^ 3) * ‖h' - h‖) * ‖h' - h‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = (2 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by ring
  have hinv_diff : ‖h'‖⁻¹ - ‖h‖⁻¹ - ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ ≤
      (3 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by
    have hid : ‖h'‖⁻¹ - ‖h‖⁻¹ - ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ =
        (‖h'‖⁻¹ - ‖h‖⁻¹ + ⟪(‖h‖⁻¹ ^ 3) • h, h' - h⟫_ℝ) +
          ⟪(‖h'‖⁻¹ ^ 3) • h' - (‖h‖⁻¹ ^ 3) • h, h' - h⟫_ℝ := by
      rw [inner_sub_left, show ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ =
        -⟪(‖h'‖⁻¹ ^ 3) • h', h' - h⟫_ℝ by rw [← inner_neg_right, neg_sub]]
      ring
    rw [hid]
    have h12 : (1 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 + (2 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 =
        (3 / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by ring
    linarith [hinv_le, hcs, h12]
  have hρ_nn : 0 ≤ ρ := tensorNuclearNorm_nonneg _
  have hρ_mul : ρ * (‖h'‖⁻¹ - ‖h‖⁻¹ - ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ) ≤
      (3 * M / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by
    calc ρ * (‖h'‖⁻¹ - ‖h‖⁻¹ - ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ)
        ≤ ρ * ((3 / δ₁ ^ 3) * ‖h' - h‖ ^ 2) := mul_le_mul_of_nonneg_left hinv_diff hρ_nn
      _ ≤ M * ((3 / δ₁ ^ 3) * ‖h' - h‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = (3 * M / δ₁ ^ 3) * ‖h' - h‖ ^ 2 := by ring
  have hdiff : tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h' e d y z u) -
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) =
      ρ * (‖h'‖⁻¹ - ‖h‖⁻¹ - ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ) +
        ((μ₁ / 2) * ‖l - h'‖ ^ 2 - (μ₁ / 2) * ‖l - h‖ ^ 2 +
          ⟪μ₁ • (h' - l), h - h'⟫_ℝ) := by
    rw [tnfPlusLagrangian_def, tnfPlusLagrangian_def]
    simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
      mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
    have hinner : ⟪y, l - h'⟫_ℝ - ⟪y, l - h⟫_ℝ =
        -ρ * ⟪(‖h'‖⁻¹ ^ 3) • h', h - h'⟫_ℝ + ⟪μ₁ • (h' - l), h - h'⟫_ℝ := by
      rw [← inner_sub_right, show (l - h') - (l - h) = h - h' by abel, hy_eq, inner_add_left]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hdiv : ρ / ‖h'‖ - ρ / ‖h‖ = ρ * (‖h'‖⁻¹ - ‖h‖⁻¹) := by ring
    linarith [hinner, hdiv]
  linarith [hdiff, hρ_mul, hquad]

private lemma tnfPlusLagrangian_D_descent_step {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₁ μ₂ μ₃ : ℝ} (hlam : 0 ≤ lam)
    (l h e y z u d d' : Tensor3Vec n₁ n₂ n₃)
    {m δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hρ : tensorL1Norm (ofVec e) ≤ m)
    (hd : δ₂ ≤ ‖d‖) (hd' : δ₂ ≤ ‖d'‖)
    (hmin : ∀ D'' : Tensor3Vec n₁ n₂ n₃, D'' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d' y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e D'' y z u)) :
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d' y z u) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) -
        (μ₃ / 2 - 3 * lam * m / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by
  have hd'_ne : d' ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ₂ hd').ne'
  have hfermat := tnfPlusLagrangian_D_fermat X lam μ₁ μ₂ μ₃ l h e d' y z u hd'_ne hmin
  set ρ := lam * tensorL1Norm (ofVec e)
  have hu_eq : u = -(ρ * ‖d'‖⁻¹ ^ 3) • d' + μ₃ • (d' - e) := by
    calc u = u + (-(ρ * ‖d'‖⁻¹ ^ 3) • d' + μ₃ • (d' - e) - u) := by rw [hfermat, add_zero]
      _ = -(ρ * ‖d'‖⁻¹ ^ 3) • d' + μ₃ • (d' - e) := by abel
  have hquad : (μ₃ / 2) * ‖e - d'‖ ^ 2 - (μ₃ / 2) * ‖e - d‖ ^ 2 +
      ⟪μ₃ • (d' - e), d - d'⟫_ℝ = -(μ₃ / 2) * ‖d' - d‖ ^ 2 := by
    have hed : e - d = (e - d') - (d - d') := by abel
    rw [hed, norm_sub_sq_real (e - d') (d - d'), inner_smul_left, starRingEnd_apply, star_trivial,
      show ⟪d' - e, d - d'⟫_ℝ = -⟪e - d', d - d'⟫_ℝ by rw [← inner_neg_left, neg_sub],
      norm_sub_rev d d']
    ring
  have hinv_le := inv_norm_le_linear_add_sq hδ₂ hd hd'
  have hlip := norm_inv_norm_cubed_smul_sub_le hδ₂ hd' hd
  have hcs : ⟪(‖d'‖⁻¹ ^ 3) • d' - (‖d‖⁻¹ ^ 3) • d, d' - d⟫_ℝ ≤
      (2 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by
    calc ⟪(‖d'‖⁻¹ ^ 3) • d' - (‖d‖⁻¹ ^ 3) • d, d' - d⟫_ℝ
        ≤ ‖(‖d'‖⁻¹ ^ 3) • d' - (‖d‖⁻¹ ^ 3) • d‖ * ‖d' - d‖ :=
          le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
      _ ≤ ((2 / δ₂ ^ 3) * ‖d' - d‖) * ‖d' - d‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = (2 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by ring
  have hinv_diff : ‖d'‖⁻¹ - ‖d‖⁻¹ - ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ ≤
      (3 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by
    have hid : ‖d'‖⁻¹ - ‖d‖⁻¹ - ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ =
        (‖d'‖⁻¹ - ‖d‖⁻¹ + ⟪(‖d‖⁻¹ ^ 3) • d, d' - d⟫_ℝ) +
          ⟪(‖d'‖⁻¹ ^ 3) • d' - (‖d‖⁻¹ ^ 3) • d, d' - d⟫_ℝ := by
      rw [inner_sub_left, show ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ =
        -⟪(‖d'‖⁻¹ ^ 3) • d', d' - d⟫_ℝ by rw [← inner_neg_right, neg_sub]]
      ring
    rw [hid]
    have h12 : (1 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 + (2 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 =
        (3 / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by ring
    linarith [hinv_le, hcs, h12]
  have hρ_nn : 0 ≤ ρ := mul_nonneg hlam (tensorL1Norm_nonneg _)
  have hρ_le : ρ ≤ lam * m := mul_le_mul_of_nonneg_left hρ hlam
  have hρ_mul : ρ * (‖d'‖⁻¹ - ‖d‖⁻¹ - ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ) ≤
      (3 * lam * m / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by
    calc ρ * (‖d'‖⁻¹ - ‖d‖⁻¹ - ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ)
        ≤ ρ * ((3 / δ₂ ^ 3) * ‖d' - d‖ ^ 2) := mul_le_mul_of_nonneg_left hinv_diff hρ_nn
      _ ≤ (lam * m) * ((3 / δ₂ ^ 3) * ‖d' - d‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hρ_le (by positivity)
      _ = (3 * lam * m / δ₂ ^ 3) * ‖d' - d‖ ^ 2 := by ring
  have hdiff : tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d' y z u) -
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) =
      ρ * (‖d'‖⁻¹ - ‖d‖⁻¹ - ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ) +
        ((μ₃ / 2) * ‖e - d'‖ ^ 2 - (μ₃ / 2) * ‖e - d‖ ^ 2 +
          ⟪μ₃ • (d' - e), d - d'⟫_ℝ) := by
    rw [tnfPlusLagrangian_def, tnfPlusLagrangian_def]
    simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
      mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
    have hinner : ⟪u, e - d'⟫_ℝ - ⟪u, e - d⟫_ℝ =
        -ρ * ⟪(‖d'‖⁻¹ ^ 3) • d', d - d'⟫_ℝ + ⟪μ₃ • (d' - e), d - d'⟫_ℝ := by
      rw [← inner_sub_right, show (e - d') - (e - d) = d - d' by abel, hu_eq, inner_add_left]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hdiv : lam * (tensorL1Norm (ofVec e) / ‖d'‖) - lam * (tensorL1Norm (ofVec e) / ‖d‖) =
        ρ * (‖d'‖⁻¹ - ‖d‖⁻¹) := by dsimp [ρ]; ring
    linarith [hinner, hdiv]
  linarith [hdiff, hρ_mul, hquad]

/-- Repaired Lemma 5 (`lemmasdTRPCAL`): one-step augmented Lagrangian descent for `k ≥ 1`
with repaired coefficients `c₅, c₆, c₇, c₈` and `μ₂⁻¹`. -/
theorem lemma_5_tnfPlusLagrangian_descent {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    {M m δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA3L : ∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M)
    (hA3E : ∀ k : ℕ, tensorL1Norm (ofVec (C k 2)) ≤ m)
    (hA4H : ∀ k : ℕ, δ₁ ≤ ‖C k 1‖) (hA4D : ∀ k : ℕ, δ₂ ≤ ‖C k 3‖)
    {k : ℕ} (hk : 1 ≤ k) :
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (C (k + 1)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (C k) -
        tnfPlusDescentC5 n₁ n₂ μ₁ μ₂ δ₁ * ‖C (k + 1) 0 - C k 0‖ ^ 2 -
        tnfPlusDescentC6 μ₁ M δ₁ * ‖C (k + 1) 1 - C k 1‖ ^ 2 -
        tnfPlusDescentC7 n₁ n₂ n₃ lam μ₂ μ₃ δ₂ * ‖C (k + 1) 2 - C k 2‖ ^ 2 -
        tnfPlusDescentC8 lam μ₃ m δ₂ * ‖C (k + 1) 3 - C k 3‖ ^ 2 +
        μ₂⁻¹ * ‖C (k + 1) 5 - C k 5‖ ^ 2 := by
  rcases (isTNFPlusADMMSeq_def _ _ _ _ _ _).mp hseq k with
    ⟨hLmin, -, hHmin, hEmin, -, hDmin, hY, hZ, hU⟩
  have hCk1_ne : C k 1 ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ₁ (hA4H k)).ne'
  have hL_eq : C (k + 1) 0 = toVec (tSVT ((μ₁ + μ₂)⁻¹ * ‖C k 1‖⁻¹)
      ((μ₁ + μ₂)⁻¹ • (μ₁ • ofVec (C k 1) + μ₂ • (X - ofVec (C k 2)) -
        ofVec (C k 4) - ofVec (C k 5)))) :=
    (tnfPlusLagrangian_L_subproblem_eq_tSVT X lam μ₁ μ₂ μ₃ hμ₁ hμ₂ hCk1_ne
      (C k 2) (C k 3) (C k 4) (C k 5) (C k 6) (C (k + 1) 0)).mp hLmin
  have hL_gap := tnfPlusLagrangian_L_gap X lam μ₁ μ₂ μ₃ hμ₁ hμ₂ hCk1_ne
    (C k 2) (C k 3) (C k 4) (C k 5) (C k 6) (C k 0)
  dsimp only at hL_gap
  rw [← hL_eq] at hL_gap
  have hCk_eq : C k = mkTNFPlusStateVec (C k 0) (C k 1) (C k 2) (C k 3)
      (C k 4) (C k 5) (C k 6) := by
    ext i
    fin_cases i <;> simp
  have hCk1_eq : C (k + 1) = mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2)
      (C (k + 1) 3) (C (k + 1) 4) (C (k + 1) 5) (C (k + 1) 6) := by
    ext i
    fin_cases i <;> simp
  have hstepL : tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (C k) -
        ((μ₁ + μ₂) / 2) * ‖C (k + 1) 0 - C k 0‖ ^ 2 := by
    conv_rhs => lhs; rw [hCk_eq]
    rw [norm_sub_rev (C k 0) (C (k + 1) 0)] at hL_gap
    linarith
  have hstepH := tnfPlusLagrangian_H_descent_step X lam μ₁ μ₂ μ₃
    (C (k + 1) 0) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6) (C k 1) (C (k + 1) 1)
    hδ₁ (hA3L (k + 1)) (hA4H k) (hA4H (k + 1)) hHmin
  have hE_eq : C (k + 1) 2 = toVec (tensorShrink (lam / ((μ₂ + μ₃) * ‖C k 3‖))
      ((μ₂ + μ₃)⁻¹ • (μ₂ • (X - ofVec (C (k + 1) 0)) + μ₃ • ofVec (C k 3) -
        ofVec (C k 5) - ofVec (C k 6)))) :=
    (tnfPlusLagrangian_E_subproblem_eq_tensorShrink X hlam μ₁ hμ₂ hμ₃
      (C (k + 1) 0) (C (k + 1) 1) (C k 3) (C k 4) (C k 5) (C k 6) (C (k + 1) 2)).mp hEmin
  have hE_gap := tnfPlusLagrangian_E_gap X hlam μ₁ hμ₂ hμ₃
    (C (k + 1) 0) (C (k + 1) 1) (C k 3) (C k 4) (C k 5) (C k 6) (C k 2)
  dsimp only at hE_gap
  rw [← hE_eq] at hE_gap
  have hstepE : tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3)
          (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3)
          (C k 4) (C k 5) (C k 6)) -
        ((μ₂ + μ₃) / 2) * ‖C (k + 1) 2 - C k 2‖ ^ 2 := by
    rw [norm_sub_rev (C k 2) (C (k + 1) 2)] at hE_gap
    linarith
  have hstepD := tnfPlusLagrangian_D_descent_step X hlam
    (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 4) (C k 5) (C k 6) (C k 3) (C (k + 1) 3)
    hδ₂ (hA3E (k + 1)) (hA4D k) (hA4D (k + 1)) hDmin
  have hdual : tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (C (k + 1)) -
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C (k + 1) 3)
          (C k 4) (C k 5) (C k 6)) =
      μ₁⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2 + μ₂⁻¹ * ‖C (k + 1) 5 - C k 5‖ ^ 2 +
        μ₃⁻¹ * ‖C (k + 1) 6 - C k 6‖ ^ 2 := by
    conv_lhs => rw [hCk1_eq]
    rw [tnfPlusLagrangian_def, tnfPlusLagrangian_def]
    simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
      mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
    have hY' : C (k + 1) 0 - C (k + 1) 1 = μ₁⁻¹ • (C (k + 1) 4 - C k 4) := by
      rw [hY, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₁.ne', one_smul]
    have hZ' : C (k + 1) 0 + C (k + 1) 2 - toVec X = μ₂⁻¹ • (C (k + 1) 5 - C k 5) := by
      rw [hZ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂.ne', one_smul]
    have hU' : C (k + 1) 2 - C (k + 1) 3 = μ₃⁻¹ • (C (k + 1) 6 - C k 6) := by
      rw [hU, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₃.ne', one_smul]
    have h4 : ⟪C (k + 1) 4, C (k + 1) 0 - C (k + 1) 1⟫_ℝ -
        ⟪C k 4, C (k + 1) 0 - C (k + 1) 1⟫_ℝ = μ₁⁻¹ * ‖C (k + 1) 4 - C k 4‖ ^ 2 := by
      rw [← inner_sub_left, hY', inner_smul_right, real_inner_self_eq_norm_sq]
    have h5 : ⟪C (k + 1) 5, C (k + 1) 0 + C (k + 1) 2 - toVec X⟫_ℝ -
        ⟪C k 5, C (k + 1) 0 + C (k + 1) 2 - toVec X⟫_ℝ = μ₂⁻¹ * ‖C (k + 1) 5 - C k 5‖ ^ 2 := by
      rw [← inner_sub_left, hZ', inner_smul_right, real_inner_self_eq_norm_sq]
    have h6 : ⟪C (k + 1) 6, C (k + 1) 2 - C (k + 1) 3⟫_ℝ -
        ⟪C k 6, C (k + 1) 2 - C (k + 1) 3⟫_ℝ = μ₃⁻¹ * ‖C (k + 1) 6 - C k 6‖ ^ 2 := by
      rw [← inner_sub_left, hU', inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h4, h5, h6]
  have hlem4 := lemma_4_tnfPlus_YU_diff_sq_le hlam hseq hδ₁ hδ₂ hA3L hA3E hA4H hA4D hk
  have hY_mul := mul_le_mul_of_nonneg_left hlem4.1 (inv_nonneg.mpr hμ₁.le)
  have hU_mul := mul_le_mul_of_nonneg_left hlem4.2 (inv_nonneg.mpr hμ₃.le)
  rw [tnfPlusDescentC5_def, tnfPlusDescentC6_def, tnfPlusDescentC7_def, tnfPlusDescentC8_def]
  have hid1 : μ₁⁻¹ * ((2 * (min n₁ n₂ : ℝ) / δ₁ ^ 4) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        (8 * M ^ 2 / δ₁ ^ 6) * ‖C (k + 1) 1 - C k 1‖ ^ 2) =
      (2 * (min n₁ n₂ : ℝ) / (μ₁ * δ₁ ^ 4)) * ‖C (k + 1) 0 - C k 0‖ ^ 2 +
        (8 * M ^ 2 / (μ₁ * δ₁ ^ 6)) * ‖C (k + 1) 1 - C k 1‖ ^ 2 := by
    field_simp [hμ₁.ne']
  have hid2 : μ₃⁻¹ * ((2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 4) *
          ‖C (k + 1) 2 - C k 2‖ ^ 2 +
        (8 * lam ^ 2 * m ^ 2 / δ₂ ^ 6) * ‖C (k + 1) 3 - C k 3‖ ^ 2) =
      (2 * lam ^ 2 * (n₁ * n₂ * n₃ : ℝ) / (μ₃ * δ₂ ^ 4)) * ‖C (k + 1) 2 - C k 2‖ ^ 2 +
        (8 * lam ^ 2 * m ^ 2 / (μ₃ * δ₂ ^ 6)) * ‖C (k + 1) 3 - C k 3‖ ^ 2 := by
    field_simp [hμ₃.ne']
  linarith [hstepL, hstepH, hstepE, hstepD, hdual, hY_mul, hU_mul, hid1, hid2]

/-- Explicit counterexample refuting the manuscript's missing-`λ` `D`-subproblem descent
inequality (and showing its formula `μ₃ / 2 - 3 m / δ₂^3 - 4 λ^2 m^2 / (μ₃ δ₂^6) > 0`
gives a false positive while the true `tnfPlusDescentC8` is negative) for `λ = 10 > 1`. -/
theorem lemma_5_paper_c8_missing_lambda_counterexample :
    ∃ (X : Tensor3 1 1 1) (lam μ₁ μ₂ μ₃ m δ₂ : ℝ)
      (l h e d d' y z u : Tensor3Vec 1 1 1),
      0 ≤ lam ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ 0 < μ₃ ∧ 0 < δ₂ ∧
      tensorL1Norm (ofVec e) ≤ m ∧ δ₂ ≤ ‖d‖ ∧ δ₂ ≤ ‖d'‖ ∧ d' ≠ 0 ∧
      (∀ D'' : Tensor3Vec 1 1 1, D'' ≠ 0 →
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d' y z u) ≤
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e D'' y z u)) ∧
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) -
          (μ₃ / 2 - 3 * m / δ₂ ^ 3) * ‖d' - d‖ ^ 2 <
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d' y z u) ∧
      0 < μ₃ / 2 - 3 * m / δ₂ ^ 3 - 4 * lam ^ 2 * m ^ 2 / (μ₃ * δ₂ ^ 6) ∧
      tnfPlusDescentC8 lam μ₃ m δ₂ < 0 := by
  let e₁ : Tensor3 1 1 1 := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let v₁ : Tensor3Vec 1 1 1 := toVec e₁
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_toVec, tFrobNorm_def, tFrobNormSq_def, tFrobInner_def]
    simp [e₁]
  have he₁_l1 : tensorL1Norm e₁ = 1 := by simp [tensorL1Norm_def, e₁]
  let d : Tensor3Vec 1 1 1 := -v₁
  let d' : Tensor3Vec 1 1 1 := v₁
  let u : Tensor3Vec 1 1 1 := (-10 : ℝ) • v₁
  refine ⟨0, 10, 1, 1, 50, 1, 1, 0, v₁, v₁, d, d', 0, 0, u,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [ofVec_toVec]; exact le_of_eq he₁_l1
  · simp [d, hv₁_norm]
  · simp [d', hv₁_norm]
  · intro h0; have := congrArg norm h0; rw [hv₁_norm, norm_zero] at this; norm_num at this
  · have hK : v₁ + (50 : ℝ)⁻¹ • u = (4 / 5 : ℝ) • v₁ := by
      dsimp [u]; rw [smul_smul]; module
    have hK_ne : v₁ + (50 : ℝ)⁻¹ • u ≠ 0 := by
      rw [hK]; exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [hv₁_norm]; norm_num))
    have hK_norm : ‖v₁ + (50 : ℝ)⁻¹ • u‖ = 4 / 5 := by
      rw [hK, norm_smul, Real.norm_of_nonneg (by norm_num), hv₁_norm, mul_one]
    have hE : (10 : ℝ) * tensorL1Norm (ofVec v₁) / (50 * ‖v₁ + (50 : ℝ)⁻¹ • u‖ ^ 3) = 25 / 64 := by
      rw [show ofVec v₁ = e₁ from ofVec_toVec e₁, he₁_l1, hK_norm]; norm_num
    have hscale : cardanoScale (25 / 64 : ℝ) = 5 / 4 := by
      have h1 := one_le_cardanoScale (show (0 : ℝ) ≤ 25 / 64 by norm_num)
      have hcub := cardanoScale_cubed_sub_sq (show (0 : ℝ) ≤ 25 / 64 by norm_num)
      set s := cardanoScale (25 / 64 : ℝ)
      have hfac : (s - 5 / 4) * (s ^ 2 + (1 / 4) * s + 5 / 16) = 0 := by linarith [hcub]
      have hpos : 0 < s ^ 2 + (1 / 4) * s + 5 / 16 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
    have hDStar : cardanoScale ((10 : ℝ) * tensorL1Norm (ofVec v₁) /
          (50 * ‖v₁ + (50 : ℝ)⁻¹ • u‖ ^ 3)) • (v₁ + (50 : ℝ)⁻¹ • u) = d' := by
      rw [hE, hscale, hK, smul_smul]; norm_num [d']
    have hopt := tnfPlusLagrangian_D_subproblem_opt (0 : Tensor3 1 1 1) (by norm_num : (0 : ℝ) ≤ 10)
      1 1 (by norm_num : (0 : ℝ) < 50) 0 v₁ v₁ 0 0 u hK_ne
    dsimp only at hopt
    rw [hDStar] at hopt
    exact hopt.2
  · have hd_norm : ‖d‖ = 1 := by simp [d, hv₁_norm]
    have hd'_norm : ‖d'‖ = 1 := hv₁_norm
    have hdiff_norm : ‖d' - d‖ = 2 := by
      rw [show d' - d = (2 : ℝ) • v₁ by dsimp [d', d]; module, norm_smul,
        Real.norm_of_nonneg (by norm_num), hv₁_norm]; norm_num
    have hL_d : tnfPlusLagrangian 0 10 1 1 50 (mkTNFPlusStateVec 0 v₁ v₁ d 0 0 u) = 91 := by
      rw [tnfPlusLagrangian_def]
      simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2,
        mkTNFPlusStateVec_3, mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6,
        sub_zero, zero_sub, zero_add, norm_neg, hv₁_norm, hd_norm, inner_zero_left,
        map_zero, tensorNuclearNorm_zero]
      have hl1 : tensorL1Norm (ofVec v₁) = 1 := by rw [ofVec_toVec]; exact he₁_l1
      have hed : ‖v₁ - d‖ = 2 := by
        rw [show v₁ - d = (2 : ℝ) • v₁ by dsimp [d]; module, norm_smul,
          Real.norm_of_nonneg (by norm_num), hv₁_norm]; norm_num
      have hinn : ⟪u, v₁ - d⟫_ℝ = -20 := by
        rw [show v₁ - d = (2 : ℝ) • v₁ by dsimp [d]; module, show u = (-10 : ℝ) • v₁ from rfl,
          inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm]
        norm_num
      rw [hl1, hed, hinn]; norm_num
    have hL_d' : tnfPlusLagrangian 0 10 1 1 50 (mkTNFPlusStateVec 0 v₁ v₁ d' 0 0 u) = 11 := by
      rw [tnfPlusLagrangian_def]
      simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2,
        mkTNFPlusStateVec_3, mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6,
        sub_zero, zero_sub, zero_add, norm_neg, hv₁_norm, inner_zero_left,
        map_zero, tensorNuclearNorm_zero, d', sub_self, norm_zero, inner_zero_right]
      have hl1 : tensorL1Norm (ofVec v₁) = 1 := by rw [ofVec_toVec]; exact he₁_l1
      rw [hl1]; norm_num
    rw [hL_d, hL_d', hdiff_norm]; norm_num
  · norm_num
  · rw [tnfPlusDescentC8_def]; norm_num

end Papers.arxiv_2505_04063
