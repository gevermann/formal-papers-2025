module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.TSVD
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_04989.Norms

/-!
# Image Quality Metrics, Synthetic Decay Profiles, and Tensor Completion ALS Equivalence

Formalizes Section 5 of `arXiv:2504.04989` on `Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ` under
standard Lean axioms: evaluation metrics (`tMSE`, `tPSNR`, `tRelError`), Example 1
synthetic singular-value decay profiles and spectral/Frobenius norms, and Example 3
mask projections via `Matrix.tHadamard` and `Matrix.tOnes`, full joint variational equivalence
between Equation `(14)` and Equation `(15)`,
and monotone ALS descent including `truncTSVDOp` via `Matrix.exists_orderedFullTSVD` and
`Matrix.tEckartYoung_le`.

## Main declarations

1. **Image quality and approximation error metrics**:
   `numElements`, `tMSE`, `tMSE_eq_zero_iff`, `tPSNR`, `tPSNR_anti_of_tMSE_le`, `tRelError`,
   `tRelError_zero_approx`.
2. **Example 1 synthetic decay profiles and norms**:
   `synthProfileCase1`, `synthProfileCase2`, `synthProfileCase3`, `synthProfileCase2_le_case1`,
   `synthProfileCase3_le_case1_of_le`, `synthDiagTensor`, `synthDiagTruncTensor`,
   `tFrobNormSq_synthDiagTensor`, `tFrobNormSq_synthDiagTensor_sub_trunc`,
   `tSpectralNorm_synthDiagTensor`.
3. **Example 3 tensor completion and ALS descent**:
   `maskIndicator`, `maskComplIndicator`, `tOnes_sub_maskIndicator`, `maskProj`, `maskComplProj`,
   `tFrobInner_maskProj_maskComplProj`, `tFrobNormSq_sub_eq_maskProj_add_maskComplProj`,
   `alsUpdateC`, `isLeast_completion_subproblem`, `isLeast_minRankCompl2_iff_minRankCompl3`,
   `sInf_minRankCompl2_eq_minRankCompl3`, `minimizer_minRankCompl2_iff_minRankCompl3`,
   `exists_tubalRank_eq_of_le`, `als_step_monotone`, `alsIterate`, `alsIterate_feasible`,
   `alsIterate_antitone`, `truncTSVDOp`, `alsIterate_truncTSVDOp_antitone`.

## Source correspondence

- `elsarticle-template-num.tex`, Section 5:
  - Quality metrics (lines 816--825): `numElements`, `tMSE`, `tPSNR`, `tRelError`.
  - Example 1 (, lines 827--868): `synthProfileCase1`, `synthProfileCase2`,
    `synthProfileCase3`, `synthDiagTensor`, `synthDiagTruncTensor`, `tFrobNormSq_synthDiagTensor`,
    `tFrobNormSq_synthDiagTensor_sub_trunc`, `tSpectralNorm_synthDiagTensor`.
  - Example 3 (, lines 882--914), Equation `(14)`,
    Equation `(15)`, and unnumbered ALS updates: `maskProj`, `maskComplProj`, `alsUpdateC`,
    `isLeast_minRankCompl2_iff_minRankCompl3`, `sInf_minRankCompl2_eq_minRankCompl3`,
    `minimizer_minRankCompl2_iff_minRankCompl3`, `als_step_monotone`, `alsIterate`,
    `alsIterate_antitone`, `truncTSVDOp`, `alsIterate_truncTSVDOp_antitone`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Image quality and approximation error metrics -/

section Metrics

variable {n₁ n₂ n₃ : ℕ}

/-- Total number of scalar entries `n₁ * n₂ * n₃` of a third-order tensor. -/
def numElements {R : Type*} (_X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) : ℕ := n₁ * n₂ * n₃
theorem numElements_def {R : Type*} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    numElements X = n₁ * n₂ * n₃ := by rfl
@[simp, grind =] theorem numElements_eq {R : Type*} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    numElements X = n₁ * n₂ * n₃ := by rfl

/-- Mean squared error `‖X - Y‖_F^2 / numElements X` between two third-order real tensors. -/
noncomputable def tMSE (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  Matrix.tFrobNormSq (X - Y) / (numElements X : ℝ)
theorem tMSE_def (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tMSE X Y = Matrix.tFrobNormSq (X - Y) / (numElements X : ℝ) := by rfl
theorem tMSE_nonneg (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : 0 ≤ tMSE X Y :=
  div_nonneg (Matrix.tFrobNormSq_nonneg _) (Nat.cast_nonneg _)
theorem tMSE_symm (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : tMSE X Y = tMSE Y X := by
  rw [tMSE_def, tMSE_def, numElements_eq, numElements_eq, ← neg_sub Y X, tFrobNormSq_neg]
@[simp] theorem tMSE_self (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : tMSE X X = 0 := by
  simp [tMSE_def]

/-- Positive definiteness of `tMSE` on nonempty third-order tensors (`0 < n₁, n₂, n₃`). -/
theorem tMSE_eq_zero_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    {X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} : tMSE X Y = 0 ↔ X = Y := by
  have hnum : (numElements X : ℝ) ≠ 0 := by
    rw [numElements_eq]; exact Nat.cast_ne_zero.mpr (by positivity)
  rw [tMSE_def, div_eq_zero_iff, or_iff_left hnum, Matrix.tFrobNormSq_eq_zero_iff, sub_eq_zero]

/-- Peak signal-to-noise ratio `10 * log₁₀(255^2 / tMSE X Y)` in dB. -/
noncomputable def tPSNR (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  10 * Real.logb 10 ((255 : ℝ) ^ 2 / tMSE X Y)
theorem tPSNR_def (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tPSNR X Y = 10 * Real.logb 10 ((255 : ℝ) ^ 2 / tMSE X Y) := by rfl
theorem tPSNR_symm (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : tPSNR X Y = tPSNR Y X := by
  simp only [tPSNR_def, tMSE_symm]

/-- Anti-monotonicity of `tPSNR` in positive mean squared error (`0 < tMSE X Y₁ ≤ tMSE X Y₂`). -/
theorem tPSNR_anti_of_tMSE_le {X Y₁ Y₂ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    (hpos : 0 < tMSE X Y₁) (hle : tMSE X Y₁ ≤ tMSE X Y₂) : tPSNR X Y₂ ≤ tPSNR X Y₁ := by
  have hpos₂ : 0 < tMSE X Y₂ := lt_of_lt_of_le hpos hle
  have hnum : (0 : ℝ) < (255 : ℝ) ^ 2 := by norm_num
  rw [tPSNR_def, tPSNR_def]
  exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb (by norm_num) (div_pos hnum hpos₂)
    (div_pos hnum hpos)).mpr (div_le_div_of_nonneg_left hnum.le hpos hle)) (by norm_num)

/-- Relative Frobenius approximation error `‖X - XApprox‖_F / ‖X‖_F`. -/
noncomputable def tRelError (X XApprox : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  Matrix.tFrobNorm (X - XApprox) / Matrix.tFrobNorm X
theorem tRelError_def (X XApprox : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tRelError X XApprox = Matrix.tFrobNorm (X - XApprox) / Matrix.tFrobNorm X := by rfl
theorem tRelError_nonneg (X XApprox : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ tRelError X XApprox := div_nonneg (Matrix.tFrobNorm_nonneg _) (Matrix.tFrobNorm_nonneg _)
@[simp] theorem tRelError_self (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tRelError X X = 0 := by simp [tRelError_def]

/-- Exact zero-approximant relative error `tRelError X 0 = 1` whenever `X ≠ 0`. -/
theorem tRelError_zero_approx {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hX : X ≠ 0) :
    tRelError X 0 = 1 := by
  rw [tRelError_def, sub_zero, div_self (mt Matrix.tFrobNorm_eq_zero_iff.mp hX)]

end Metrics

/-! ### 2. Example 1: Synthetic singular-value decay profiles -/

/-- Algebraic singular-value decay profile `m ↦ 1 / (m + 1)^5`. -/
noncomputable def synthProfileCase1 (m : ℕ) : ℝ := 1 / ((m + 1 : ℝ) ^ (5 : ℕ))
theorem synthProfileCase1_def (m : ℕ) : synthProfileCase1 m = 1 / ((m + 1 : ℝ) ^ (5 : ℕ)) := by rfl
@[simp, grind =] theorem synthProfileCase1_apply (m : ℕ) :
    synthProfileCase1 m = 1 / ((m + 1 : ℝ) ^ (5 : ℕ)) := by rfl

/-- Algebraic singular-value decay profile `m ↦ 1 / (m + 1)^6`. -/
noncomputable def synthProfileCase2 (m : ℕ) : ℝ := 1 / ((m + 1 : ℝ) ^ (6 : ℕ))
theorem synthProfileCase2_def (m : ℕ) : synthProfileCase2 m = 1 / ((m + 1 : ℝ) ^ (6 : ℕ)) := by rfl
@[simp, grind =] theorem synthProfileCase2_apply (m : ℕ) :
    synthProfileCase2 m = 1 / ((m + 1 : ℝ) ^ (6 : ℕ)) := by rfl

/-- Exponential singular-value decay profile `m ↦ (1 / 2)^(m + 1)`. -/
noncomputable def synthProfileCase3 (m : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (m + 1)
theorem synthProfileCase3_def (m : ℕ) : synthProfileCase3 m = ((1 : ℝ) / 2) ^ (m + 1) := by rfl
@[simp, grind =] theorem synthProfileCase3_apply (m : ℕ) :
    synthProfileCase3 m = ((1 : ℝ) / 2) ^ (m + 1) := by rfl

theorem synthProfileCase1_pos (m : ℕ) : 0 < synthProfileCase1 m := by
  rw [synthProfileCase1_def]; exact one_div_pos.mpr (pow_pos (by positivity) 5)
theorem synthProfileCase1_nonneg (m : ℕ) : 0 ≤ synthProfileCase1 m := (synthProfileCase1_pos m).le
theorem synthProfileCase2_pos (m : ℕ) : 0 < synthProfileCase2 m := by
  rw [synthProfileCase2_def]; exact one_div_pos.mpr (pow_pos (by positivity) 6)
theorem synthProfileCase2_nonneg (m : ℕ) : 0 ≤ synthProfileCase2 m := (synthProfileCase2_pos m).le
theorem synthProfileCase3_pos (m : ℕ) : 0 < synthProfileCase3 m := by
  rw [synthProfileCase3_def]; positivity
theorem synthProfileCase3_nonneg (m : ℕ) : 0 ≤ synthProfileCase3 m := (synthProfileCase3_pos m).le

/-- Strict antitonicity of `synthProfileCase1`. -/
theorem synthProfileCase1_strictAnti : StrictAnti synthProfileCase1 := fun a b hab ↦ by
  rw [synthProfileCase1_def, synthProfileCase1_def]
  exact one_div_lt_one_div_of_lt (pow_pos (by positivity) 5)
    (pow_lt_pow_left₀ (by exact_mod_cast Nat.succ_lt_succ hab) (by positivity) (by omega))
/-- Strict antitonicity of `synthProfileCase2`. -/
theorem synthProfileCase2_strictAnti : StrictAnti synthProfileCase2 := fun a b hab ↦ by
  rw [synthProfileCase2_def, synthProfileCase2_def]
  exact one_div_lt_one_div_of_lt (pow_pos (by positivity) 6)
    (pow_lt_pow_left₀ (by exact_mod_cast Nat.succ_lt_succ hab) (by positivity) (by omega))
/-- Strict antitonicity of `synthProfileCase3`. -/
theorem synthProfileCase3_strictAnti : StrictAnti synthProfileCase3 := fun _ _ hab ↦ by
  rw [synthProfileCase3_def, synthProfileCase3_def]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ hab)

/-- `synthProfileCase2` decays at least as fast as `synthProfileCase1` for all `m`. -/
theorem synthProfileCase2_le_case1 (m : ℕ) : synthProfileCase2 m ≤ synthProfileCase1 m := by
  rw [synthProfileCase2_def, synthProfileCase1_def]
  exact one_div_le_one_div_of_le (pow_pos (by positivity) 5)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega))

private lemma pow5_le_two_pow_of_le {m : ℕ} (hm : 22 ≤ m) :
    ((m + 1 : ℝ) ^ (5 : ℕ)) ≤ (2 : ℝ) ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (23 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    have hstep : (((k + 1 : ℕ) + 1 : ℝ) ^ (5 : ℕ)) ≤ 2 * ((k + 1 : ℝ) ^ (5 : ℕ)) := by
      push_cast; nlinarith [sq_nonneg ((k + 1 : ℝ) - 23), sq_nonneg ((k + 1 : ℝ) ^ 2)]
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    linarith

/-- Exponential decay `(1 / 2)^(m + 1)` is bounded by `1 / (m + 1)^5` for `m ≥ 22`. -/
theorem synthProfileCase3_le_case1_of_le {m : ℕ} (hm : 22 ≤ m) :
    synthProfileCase3 m ≤ synthProfileCase1 m := by
  rw [synthProfileCase3_def, synthProfileCase1_def, one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos (by positivity) 5) (pow5_le_two_pow_of_le hm)

/-- Synthetic `n × n × n` third-order tensor with all frontal slices equal to `Matrix.diagonal σ`.
-/
def synthDiagTensor (n : ℕ) (σ : Fin n → ℝ) : Fin n → Matrix (Fin n) (Fin n) ℝ :=
  fun _ ↦ Matrix.diagonal σ
theorem synthDiagTensor_def (n : ℕ) (σ : Fin n → ℝ) :
    synthDiagTensor n σ = fun _ ↦ Matrix.diagonal σ := by rfl
@[simp, grind =] theorem synthDiagTensor_apply (n : ℕ) (σ : Fin n → ℝ) (k i j : Fin n) :
    synthDiagTensor n σ k i j = if i = j then σ i else 0 := by
  simp [synthDiagTensor_def, Matrix.diagonal_apply]

/-- Rank-`R` diagonal truncation of `synthDiagTensor n σ` via `Matrix.tTruncateFDiag`. -/
def synthDiagTruncTensor (n R : ℕ) (σ : Fin n → ℝ) : Fin n → Matrix (Fin n) (Fin n) ℝ :=
  Matrix.tTruncateFDiag (synthDiagTensor n σ) R
theorem synthDiagTruncTensor_def (n R : ℕ) (σ : Fin n → ℝ) :
    synthDiagTruncTensor n R σ = Matrix.tTruncateFDiag (synthDiagTensor n σ) R := by rfl
@[simp, grind =] theorem synthDiagTruncTensor_apply (n R : ℕ) (σ : Fin n → ℝ) (k i j : Fin n) :
    synthDiagTruncTensor n R σ k i j = if i = j then (if (i : ℕ) < R then σ i else 0) else 0 := by
  simp only [synthDiagTruncTensor_def, Matrix.tTruncateFDiag_apply, synthDiagTensor_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.ext_iff.not.mp hij]

/-- Exact squared Frobenius norm `‖synthDiagTensor n σ‖_F^2 = n * ∑ m : Fin n, σ m ^ 2`. -/
theorem tFrobNormSq_synthDiagTensor (n : ℕ) (σ : Fin n → ℝ) :
    Matrix.tFrobNormSq (synthDiagTensor n σ) = (n : ℝ) * ∑ m : Fin n, σ m ^ 2 := by
  rw [Matrix.tFrobNormSq_def, Matrix.tFrobInner_def]
  have hslice (k : Fin n) :
      ∑ i : Fin n, ∑ j : Fin n, synthDiagTensor n σ k i j * synthDiagTensor n σ k i j =
        ∑ i : Fin n, σ i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact rank-`R` truncation squared Frobenius error for `synthDiagTensor n σ`. -/
theorem tFrobNormSq_synthDiagTensor_sub_trunc (n R : ℕ) (σ : Fin n → ℝ) :
    Matrix.tFrobNormSq (synthDiagTensor n σ - synthDiagTruncTensor n R σ) =
      (n : ℝ) * ∑ m : Fin n, if R ≤ (m : ℕ) then σ m ^ 2 else 0 := by
  have hdiff : synthDiagTensor n σ - synthDiagTruncTensor n R σ =
      synthDiagTensor n fun m ↦ if R ≤ (m : ℕ) then σ m else 0 := by
    ext k i j
    simp only [Pi.sub_apply, Matrix.sub_apply, synthDiagTensor_apply, synthDiagTruncTensor_apply]
    split_ifs <;> try omega
    · ring
    · simp
    · simp
  rw [hdiff, tFrobNormSq_synthDiagTensor]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring

private lemma sum_stdAddChar_neg_mul {n : ℕ} [NeZero n] (k : Fin n) :
    (∑ d : Fin n, ZMod.stdAddChar (-(ZMod.finEquiv n d * ZMod.finEquiv n k))) =
      if k = 0 then (n : ℂ) else 0 := by
  let F : Fin n → Matrix (Fin 1) (Fin 1) ℂ := fun ξ ↦ if ξ = 0 then (n : ℂ) • 1 else 0
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinv : Matrix.tIfft F = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext d i j; rw [Matrix.tIfft_apply, Finset.sum_eq_single 0]
    · simp [F, smul_eq_mul, hn0]
    · intro ξ _ hξ; simp [F, hξ]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  have hfft := congrArg (fun X ↦ Matrix.tFft X k 0 0) hinv
  rw [Matrix.tFft_tIfft, Matrix.tFft_entry] at hfft
  by_cases hk : k = 0
  · subst hk; simp only [Matrix.one_apply_eq, mul_one] at hfft; rw [← hfft]; simp [F]
  · have h0 : F k 0 0 = 0 := by simp [F, hk]
    simpa [hk, h0] using hfft.symm

/-- Exact tensor spectral norm `tSpectralNorm (synthDiagTensor n σ) = n * σ ⟨0, hn⟩`. -/
theorem tSpectralNorm_synthDiagTensor {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ}
    (hnonneg : ∀ m, 0 ≤ σ m) (hanti : Antitone σ) :
    tSpectralNorm (synthDiagTensor n σ) = (n : ℝ) * σ ⟨0, hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  let diagEntry : Fin n × Fin n → ℂ := fun p ↦ if p.1 = ⟨0, hn⟩ then ((n : ℝ) * σ p.2 : ℂ) else 0
  have hbdiag : Matrix.blockDiagRect (Matrix.tFftReal (synthDiagTensor n σ)) =
      Matrix.diagonal diagEntry := by
    ext ⟨k, i⟩ ⟨l, j⟩
    simp only [Matrix.blockDiagRect_apply, Matrix.tFftReal_def, Matrix.tFft_entry,
      Matrix.tComplexOfReal_apply, synthDiagTensor_apply, Matrix.diagonal_apply, diagEntry]
    by_cases hkl : k = l
    · subst hkl; by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_comm _ (σ i : ℂ), ← Finset.mul_sum, sum_stdAddChar_neg_mul]
        by_cases hk0 : k = ⟨0, hn⟩
        · subst hk0; simp
        · have hk0' : k ≠ 0 := hk0; simp [hk0']
      · have hne : (k, i) ≠ (k, j) := fun h ↦ hij (Prod.mk.inj h).2; simp [hij, hne]
    · have hne : (k, i) ≠ (l, j) := fun h ↦ hkl (Prod.mk.inj h).1; simp [hkl, hne]
  have hM : 0 ≤ (n : ℝ) * σ ⟨0, hn⟩ := mul_nonneg (Nat.cast_nonneg n) (hnonneg ⟨0, hn⟩)
  rw [tSpectralNorm_eq_l2OpNorm_blockDiagRect_tFftReal, hbdiag]
  open scoped Matrix.Norms.L2Operator in change ‖Matrix.diagonal diagEntry‖ = (n : ℝ) * σ ⟨0, hn⟩
  open scoped Matrix.Norms.L2Operator in rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hM).mpr fun p ↦ ?_) ?_
  · simp only [diagEntry]; split_ifs with hp
    · rw [← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hnonneg p.2))]
      exact mul_le_mul_of_nonneg_left (hanti (Fin.zero_le p.2)) (Nat.cast_nonneg n)
    · simpa using hM
  · have h0 := norm_le_pi_norm diagEntry (⟨0, hn⟩, ⟨0, hn⟩)
    simpa [diagEntry, Complex.norm_real, Real.norm_of_nonneg (hnonneg 0)] using h0

/-! ### 3. Example 3: Tensor completion optimization and ALS variational equivalence -/

section Completion

variable {n₁ n₂ n₃ : ℕ} (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]

/-- Binary indicator tensor taking value `1` on `Ω` and `0` elsewhere. -/
def maskIndicator : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then 1 else 0
theorem maskIndicator_def :
    maskIndicator Ω = fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then 1 else 0 := by rfl
@[simp, grind =] theorem maskIndicator_apply (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    maskIndicator Ω k i j = if (k, i, j) ∈ Ω then 1 else 0 := by rfl

/-- Complementary binary indicator tensor taking value `0` on `Ω` and `1` on `Ωᶜ`. -/
def maskComplIndicator : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then 0 else 1
theorem maskComplIndicator_def :
    maskComplIndicator Ω = fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then 0 else 1 := by rfl
@[simp, grind =] theorem maskComplIndicator_apply (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    maskComplIndicator Ω k i j = if (k, i, j) ∈ Ω then 0 else 1 := by rfl

/-- Complement relation `Matrix.tOnes - maskIndicator Ω = maskComplIndicator Ω`. -/
theorem tOnes_sub_maskIndicator :
    (Matrix.tOnes : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) - maskIndicator Ω =
      maskComplIndicator Ω := by
  ext k i j; simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.tOnes_apply, maskIndicator_apply,
    maskComplIndicator_apply]; split_ifs <;> norm_num

/-- Observation sampling projection `P_Ω(X) = Matrix.tHadamard (maskIndicator Ω) X`. -/
def maskProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.tHadamard (maskIndicator Ω) X
theorem maskProj_def (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω X = Matrix.tHadamard (maskIndicator Ω) X := by rfl
@[simp, grind =] theorem maskProj_apply (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (k : Fin n₃)
    (i : Fin n₁) (j : Fin n₂) : maskProj Ω X k i j = if (k, i, j) ∈ Ω then X k i j else 0 := by
  simp only [maskProj_def, Matrix.tHadamard_apply, maskIndicator_apply]; split_ifs <;> ring

/-- Complementary sampling projection `P_{Ωᶜ}(X) = Matrix.tHadamard (maskComplIndicator Ω) X`. -/
def maskComplProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.tHadamard (maskComplIndicator Ω) X
theorem maskComplProj_def (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskComplProj Ω X = Matrix.tHadamard (maskComplIndicator Ω) X := by rfl
@[simp, grind =] theorem maskComplProj_apply (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    maskComplProj Ω X k i j = if (k, i, j) ∈ Ω then 0 else X k i j := by
  simp only [maskComplProj_def, Matrix.tHadamard_apply, maskComplIndicator_apply]
  split_ifs <;> ring

/-- Orthogonal decomposition `maskProj Ω X + maskComplProj Ω X = X`. -/
theorem maskProj_add_maskComplProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω X + maskComplProj Ω X = X := by
  ext k i j; simp only [Pi.add_apply, Matrix.add_apply, maskProj_apply, maskComplProj_apply]
  split_ifs <;> ring
@[simp] theorem maskProj_maskProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω (maskProj Ω X) = maskProj Ω X := by
  ext k i j; simp only [maskProj_apply]; split_ifs <;> rfl
@[simp] theorem maskComplProj_maskComplProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskComplProj Ω (maskComplProj Ω X) = maskComplProj Ω X := by
  ext k i j; simp only [maskComplProj_apply]; split_ifs <;> rfl
@[simp] theorem maskProj_maskComplProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω (maskComplProj Ω X) = 0 := by
  ext k i j; simp only [maskProj_apply, maskComplProj_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl
@[simp] theorem maskComplProj_maskProj (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskComplProj Ω (maskProj Ω X) = 0 := by
  ext k i j; simp only [maskComplProj_apply, maskProj_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl
theorem maskProj_sub (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω (X - Y) = maskProj Ω X - maskProj Ω Y := by
  ext k i j; simp only [Pi.sub_apply, Matrix.sub_apply, maskProj_apply]; split_ifs <;> ring
theorem maskComplProj_sub (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskComplProj Ω (X - Y) = maskComplProj Ω X - maskComplProj Ω Y := by
  ext k i j; simp only [Pi.sub_apply, Matrix.sub_apply, maskComplProj_apply]; split_ifs <;> ring

/-- Orthogonality of `maskProj Ω X` and `maskComplProj Ω Y` in `Matrix.tFrobInner`. -/
theorem tFrobInner_maskProj_maskComplProj (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobInner (maskProj Ω X) (maskComplProj Ω Y) = 0 := by
  rw [Matrix.tFrobInner_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [maskProj_apply, maskComplProj_apply]; split_ifs <;> ring

/-- Pythagorean identity `‖Z‖_F^2 = ‖P_Ω(Z)‖_F^2 + ‖P_{Ωᶜ}(Z)‖_F^2`. -/
theorem tFrobNormSq_maskProj_add_maskComplProj (Z : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNormSq Z =
      Matrix.tFrobNormSq (maskProj Ω Z) + Matrix.tFrobNormSq (maskComplProj Ω Z) := by
  conv_lhs => rw [← maskProj_add_maskComplProj Ω Z]
  rw [Matrix.tFrobNormSq_def, Matrix.tFrobInner_add_left, Matrix.tFrobInner_add_right,
    Matrix.tFrobInner_add_right, tFrobInner_maskProj_maskComplProj,
    Matrix.tFrobInner_comm (maskComplProj Ω Z) (maskProj Ω Z),
    tFrobInner_maskProj_maskComplProj, ← Matrix.tFrobNormSq_def, ← Matrix.tFrobNormSq_def]
  ring

/-- Pythagorean splitting `‖X - C‖_F^2 = ‖P_Ω(X) - P_Ω(C)‖_F^2 + ‖P_{Ωᶜ}(X) - P_{Ωᶜ}(C)‖_F^2`. -/
theorem tFrobNormSq_sub_eq_maskProj_add_maskComplProj
    (X C : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix.tFrobNormSq (X - C) =
      Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω C) +
        Matrix.tFrobNormSq (maskComplProj Ω X - maskComplProj Ω C) := by
  rw [tFrobNormSq_maskProj_add_maskComplProj Ω (X - C), maskProj_sub, maskComplProj_sub]

/-- Closed-form completion update `T ⊛ M + (1 - T) ⊛ X`. -/
def alsUpdateC (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.tHadamard (maskIndicator Ω) M + Matrix.tHadamard (maskComplIndicator Ω) X
theorem alsUpdateC_def (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : alsUpdateC Ω M X =
    Matrix.tHadamard (maskIndicator Ω) M + Matrix.tHadamard (maskComplIndicator Ω) X := by rfl
theorem alsUpdateC_eq_tOnes_sub (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : alsUpdateC Ω M X =
    Matrix.tHadamard (maskIndicator Ω) M +
      Matrix.tHadamard (Matrix.tOnes - maskIndicator Ω) X := by
  rw [alsUpdateC_def, tOnes_sub_maskIndicator]
@[simp, grind =] theorem alsUpdateC_apply (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    alsUpdateC Ω M X k i j = if (k, i, j) ∈ Ω then M k i j else X k i j := by
  simp only [alsUpdateC_def, Pi.add_apply, Matrix.add_apply, Matrix.tHadamard_apply,
    maskIndicator_apply, maskComplIndicator_apply]; split_ifs <;> ring
@[simp] theorem maskProj_alsUpdateC (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskProj Ω (alsUpdateC Ω M X) = maskProj Ω M := by
  ext k i j; simp only [maskProj_apply, alsUpdateC_apply]; split_ifs <;> rfl
@[simp] theorem maskComplProj_alsUpdateC (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskComplProj Ω (alsUpdateC Ω M X) = maskComplProj Ω X := by
  ext k i j; simp only [maskComplProj_apply, alsUpdateC_apply]; split_ifs <;> rfl

/-- Objective identity `‖X - alsUpdateC Ω M X‖_F^2 = ‖P_Ω(X) - P_Ω(M)‖_F^2`. -/
theorem tFrobNormSq_sub_alsUpdateC (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNormSq (X - alsUpdateC Ω M X) =
      Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) := by
  rw [tFrobNormSq_sub_eq_maskProj_add_maskComplProj Ω X (alsUpdateC Ω M X),
    maskProj_alsUpdateC, maskComplProj_alsUpdateC, sub_self, Matrix.tFrobNormSq_zero, add_zero]

/-- Optimality of `alsUpdateC Ω M X` among all `C` satisfying `P_Ω(C) = P_Ω(M)`. -/
theorem tFrobNormSq_sub_alsUpdateC_le (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    {C : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hC : maskProj Ω C = maskProj Ω M) :
    Matrix.tFrobNormSq (X - alsUpdateC Ω M X) ≤ Matrix.tFrobNormSq (X - C) := by
  rw [tFrobNormSq_sub_alsUpdateC, tFrobNormSq_sub_eq_maskProj_add_maskComplProj Ω X C, hC]
  exact le_add_of_nonneg_right (Matrix.tFrobNormSq_nonneg _)

/-- Uniqueness of the optimal completion update among feasible `C` (`P_Ω(C) = P_Ω(M)`). -/
theorem tFrobNormSq_sub_eq_alsUpdateC_iff (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    {C : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hC : maskProj Ω C = maskProj Ω M) :
    Matrix.tFrobNormSq (X - C) = Matrix.tFrobNormSq (X - alsUpdateC Ω M X) ↔
      C = alsUpdateC Ω M X := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  rw [tFrobNormSq_sub_eq_maskProj_add_maskComplProj Ω X C, hC, tFrobNormSq_sub_alsUpdateC] at heq
  have hcompl : maskComplProj Ω C = maskComplProj Ω X :=
    (sub_eq_zero.mp (Matrix.tFrobNormSq_eq_zero_iff.mp (by linarith))).symm
  rw [← maskProj_add_maskComplProj Ω C, hC, hcompl, ← maskProj_alsUpdateC Ω M X,
    ← maskComplProj_alsUpdateC Ω M X, maskProj_add_maskComplProj]

/-- Fixed-`X` optimality of `alsUpdateC Ω M X` over `{‖X - C‖_F^2 | P_Ω(C) = P_Ω(M)}`. -/
theorem isLeast_completion_subproblem (M X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsLeast { v : ℝ | ∃ C, maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) }
      (Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M)) :=
  ⟨⟨alsUpdateC Ω M X, maskProj_alsUpdateC Ω M X, (tFrobNormSq_sub_alsUpdateC Ω M X).symm⟩,
    fun _ ⟨_, hC, hv⟩ ↦ hv ▸ (tFrobNormSq_sub_alsUpdateC Ω M X) ▸
      tFrobNormSq_sub_alsUpdateC_le Ω M X hC⟩

/-- Full joint variational equivalence (`IsLeast`) between the single-variable completion problem
over `X` and the two-variable auxiliary problem over `(X, C)` for any predicate `P`. -/
theorem isLeast_minRankCompl2_iff_minRankCompl3 (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (P : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Prop) (v₀ : ℝ) :
    IsLeast { v : ℝ | ∃ X, P X ∧ v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } v₀ ↔
      IsLeast { v : ℝ | ∃ X C,
        P X ∧ maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) } v₀ := by
  let S₂ := { v : ℝ | ∃ X, P X ∧ v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) }
  let S₃ := { v : ℝ | ∃ X C, P X ∧ maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) }
  have hsub : S₂ ⊆ S₃ := fun _ ⟨X, hPX, hv⟩ ↦ ⟨X, alsUpdateC Ω M X, hPX,
    maskProj_alsUpdateC Ω M X, hv ▸ (tFrobNormSq_sub_alsUpdateC Ω M X).symm⟩
  have hlb : lowerBounds S₂ = lowerBounds S₃ := by
    refine Set.Subset.antisymm ?_ fun _ hb _ hv ↦ hb (hsub hv)
    rintro b hb _ ⟨X, C, hPX, hC, rfl⟩
    exact (hb ⟨X, hPX, rfl⟩).trans
      ((tFrobNormSq_sub_alsUpdateC Ω M X).symm ▸ tFrobNormSq_sub_alsUpdateC_le Ω M X hC)
  refine ⟨fun ⟨hv₀, hlb₀⟩ ↦ ⟨hsub hv₀, hlb ▸ hlb₀⟩, ?_⟩
  rintro ⟨⟨X, C, hPX, hC, rfl⟩, hlb₀⟩
  have hw : Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) ∈ S₂ := ⟨X, hPX, rfl⟩
  have hle₂ : Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) ≤ Matrix.tFrobNormSq (X - C) := by
    rw [← tFrobNormSq_sub_alsUpdateC Ω M X]; exact tFrobNormSq_sub_alsUpdateC_le Ω M X hC
  exact ⟨(le_antisymm (hlb₀ (hsub hw)) hle₂).symm ▸ hw, hlb.symm ▸ hlb₀⟩

/-- Infimum equality and lower-boundedness for the single-variable and two-variable completion
problems whenever `{X | P X}.Nonempty`. -/
theorem sInf_minRankCompl2_eq_minRankCompl3 (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (P : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Prop)
    (hP : { X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ | P X }.Nonempty) :
    BddBelow { v : ℝ | ∃ X, P X ∧ v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } ∧
      BddBelow { v : ℝ | ∃ X C,
        P X ∧ maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) } ∧
      sInf { v : ℝ | ∃ X, P X ∧ v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } =
        sInf { v : ℝ | ∃ X C,
          P X ∧ maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) } := by
  let S₂ := { v : ℝ | ∃ X, P X ∧ v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) }
  let S₃ := { v : ℝ | ∃ X C, P X ∧ maskProj Ω C = maskProj Ω M ∧ v = Matrix.tFrobNormSq (X - C) }
  have hB₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Matrix.tFrobNormSq_nonneg _⟩
  have hB₃ : BddBelow S₃ := ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact Matrix.tFrobNormSq_nonneg _⟩
  obtain ⟨X₀, hX₀⟩ := hP
  refine ⟨hB₂, hB₃, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, X₀, alsUpdateC Ω M X₀, hX₀, maskProj_alsUpdateC Ω M X₀, rfl⟩ ?_
    rintro _ ⟨X, C, hPX, hC, rfl⟩
    exact (csInf_le hB₂ ⟨X, hPX, rfl⟩).trans
      ((tFrobNormSq_sub_alsUpdateC Ω M X).symm ▸ tFrobNormSq_sub_alsUpdateC_le Ω M X hC)
  · exact le_csInf ⟨_, X₀, hX₀, rfl⟩ fun _ ⟨X, hPX, hv⟩ ↦ csInf_le hB₃
      ⟨X, alsUpdateC Ω M X, hPX, maskProj_alsUpdateC Ω M X,
        hv ▸ (tFrobNormSq_sub_alsUpdateC Ω M X).symm⟩

/-- Joint minimizer bijection between the single-variable and two-variable completion problems. -/
theorem minimizer_minRankCompl2_iff_minRankCompl3 (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (P : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Prop)
    (XStar CStar : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (P XStar ∧ (∀ X, P X → Matrix.tFrobNormSq (maskProj Ω XStar - maskProj Ω M) ≤
        Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M)) ∧ CStar = alsUpdateC Ω M XStar) ↔
      (P XStar ∧ maskProj Ω CStar = maskProj Ω M ∧
        ∀ X C, P X → maskProj Ω C = maskProj Ω M →
          Matrix.tFrobNormSq (XStar - CStar) ≤ Matrix.tFrobNormSq (X - C)) := by
  refine ⟨fun ⟨hPX, hmin, hC⟩ ↦ ⟨hPX, hC ▸ maskProj_alsUpdateC Ω M XStar, fun X C hPX' hC' ↦ ?_⟩,
    fun ⟨hPX, hCStar, hmin⟩ ↦ ?_⟩
  · rw [hC, tFrobNormSq_sub_alsUpdateC]; exact (hmin X hPX').trans
      ((tFrobNormSq_sub_alsUpdateC Ω M X).symm ▸ tFrobNormSq_sub_alsUpdateC_le Ω M X hC')
  · have hCeq : CStar = alsUpdateC Ω M XStar :=
      (tFrobNormSq_sub_eq_alsUpdateC_iff Ω M XStar hCStar).mp <| le_antisymm
        (hmin XStar (alsUpdateC Ω M XStar) hPX (maskProj_alsUpdateC Ω M XStar))
        (tFrobNormSq_sub_alsUpdateC_le Ω M XStar hCStar)
    refine ⟨hPX, fun X hPX' ↦ ?_, hCeq⟩
    rw [← tFrobNormSq_sub_alsUpdateC Ω M XStar, ← hCeq, ← tFrobNormSq_sub_alsUpdateC Ω M X]
    exact hmin X (alsUpdateC Ω M X) hPX' (maskProj_alsUpdateC Ω M X)

omit Ω [DecidablePred (· ∈ Ω)] in
/-- Existence of a tensor with exact `Matrix.tubalRank X = R` when `R ≤ min n₁ n₂` and `n₃ ≠ 0`.
-/
theorem exists_tubalRank_eq_of_le {R : ℕ} [NeZero n₃] (hR : R ≤ min n₁ n₂) :
    ∃ X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ, Matrix.tubalRank X = R := by
  let X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < R then 1 else 0 else 0
  have hfft : ∀ (ξ : Fin n₃) (j : Fin (min n₁ n₂)),
      Matrix.tFftReal X ξ (Fin.castLE (Nat.min_le_left n₁ n₂) j)
        (Fin.castLE (Nat.min_le_right n₁ n₂) j) = if (j : ℕ) < R then 1 else 0 := fun ξ j ↦ by
    rw [Matrix.tFftReal_def, Matrix.tFft_entry, Finset.sum_eq_single 0]
    · simp only [map_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one,
        Matrix.tComplexOfReal_apply, one_mul, X, ↓reduceIte, Matrix.of_apply, Fin.val_castLE,
        true_and]; split_ifs <;> simp
    · intro k _ hk; simp [X, hk]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  have hSVD : Matrix.IsOrderedFullTSVD X (Matrix.tIdentity (Fin n₁) n₃ ℝ) X
      (Matrix.tIdentity (Fin n₂) n₃ ℝ) := by
    refine ⟨⟨Matrix.isTOrthogonal_tIdentity, fun k i j hij ↦ by dsimp [X]; split_ifs <;> simp [hij],
      Matrix.isTOrthogonal_tIdentity, by
        rw [Matrix.tIdentity_tMul, Matrix.tTranspose_tIdentity, Matrix.tMul_tIdentity]⟩,
      fun ξ j ↦ by rw [hfft ξ j]; split_ifs <;> norm_num, fun ξ j₁ j₂ hle ↦ by
        have := Fin.le_def.mp hle
        simp only [hfft ξ j₁, hfft ξ j₂]; split_ifs <;> first | omega | norm_num⟩
  refine ⟨X, ?_⟩; rw [Matrix.tubalRank_eq_card_nonzero_tubes hSVD]
  have hfilt : (Finset.univ.filter fun j : Fin (min n₁ n₂) ↦ ∃ k : Fin n₃,
      X k (Fin.castLE (Nat.min_le_left n₁ n₂) j) (Fin.castLE (Nat.min_le_right n₁ n₂) j) ≠ 0) =
      Finset.univ.filter fun j : Fin (min n₁ n₂) ↦ (j : ℕ) < R := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]
    exact ⟨fun ⟨k, hk⟩ ↦ (by
      rcases eq_or_ne k 0 with rfl | hk0
      · by_contra h; simp [h] at hk
      · simp [hk0] at hk), fun hj ↦ ⟨0, by simp [hj]⟩⟩
  rw [hfilt, Fin.card_filter_val_lt, min_eq_right hR]

/-- Specialization of `isLeast_minRankCompl2_iff_minRankCompl3` to `Matrix.tubalRank X = R`. -/
theorem isLeast_minRankCompl2_iff_minRankCompl3_tubalRank_eq {R : ℕ} [NeZero n₃]
    (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (v₀ : ℝ) :
    IsLeast { v | ∃ X, Matrix.tubalRank X = R ∧
        v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } v₀ ↔
      IsLeast { v | ∃ X C, Matrix.tubalRank X = R ∧ maskProj Ω C = maskProj Ω M ∧
        v = Matrix.tFrobNormSq (X - C) } v₀ :=
  isLeast_minRankCompl2_iff_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X = R) v₀
/-- Specialization of `sInf_minRankCompl2_eq_minRankCompl3` to `Matrix.tubalRank X = R`. -/
theorem sInf_minRankCompl2_eq_minRankCompl3_tubalRank_eq {R : ℕ} [NeZero n₃]
    (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (hR : R ≤ min n₁ n₂) :
    BddBelow { v | ∃ X, Matrix.tubalRank X = R ∧
        v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } ∧
      BddBelow { v | ∃ X C, Matrix.tubalRank X = R ∧ maskProj Ω C = maskProj Ω M ∧
        v = Matrix.tFrobNormSq (X - C) } ∧
      sInf { v | ∃ X, Matrix.tubalRank X = R ∧
          v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } =
        sInf { v | ∃ X C, Matrix.tubalRank X = R ∧ maskProj Ω C = maskProj Ω M ∧
          v = Matrix.tFrobNormSq (X - C) } :=
  sInf_minRankCompl2_eq_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X = R)
    (exists_tubalRank_eq_of_le hR)
/-- Specialization of `minimizer_minRankCompl2_iff_minRankCompl3` to `Matrix.tubalRank X = R`. -/
theorem minimizer_minRankCompl2_iff_minRankCompl3_tubalRank_eq {R : ℕ} [NeZero n₃]
    (M XStar CStar : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (Matrix.tubalRank XStar = R ∧ (∀ X, Matrix.tubalRank X = R → Matrix.tFrobNormSq
        (maskProj Ω XStar - maskProj Ω M) ≤ Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M)) ∧
        CStar = alsUpdateC Ω M XStar) ↔
      (Matrix.tubalRank XStar = R ∧ maskProj Ω CStar = maskProj Ω M ∧
        ∀ X C, Matrix.tubalRank X = R → maskProj Ω C = maskProj Ω M →
          Matrix.tFrobNormSq (XStar - CStar) ≤ Matrix.tFrobNormSq (X - C)) :=
  minimizer_minRankCompl2_iff_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X = R) XStar CStar
/-- Specialization of `isLeast_minRankCompl2_iff_minRankCompl3` to `Matrix.tubalRank X ≤ R`. -/
theorem isLeast_minRankCompl2_iff_minRankCompl3_tubalRank_le {R : ℕ} [NeZero n₃]
    (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (v₀ : ℝ) :
    IsLeast { v | ∃ X, Matrix.tubalRank X ≤ R ∧
        v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } v₀ ↔
      IsLeast { v | ∃ X C, Matrix.tubalRank X ≤ R ∧ maskProj Ω C = maskProj Ω M ∧
        v = Matrix.tFrobNormSq (X - C) } v₀ :=
  isLeast_minRankCompl2_iff_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X ≤ R) v₀
/-- Specialization of `sInf_minRankCompl2_eq_minRankCompl3` to `Matrix.tubalRank X ≤ R`. -/
theorem sInf_minRankCompl2_eq_minRankCompl3_tubalRank_le {R : ℕ} [NeZero n₃]
    (M : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    BddBelow { v | ∃ X, Matrix.tubalRank X ≤ R ∧
        v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } ∧
      BddBelow { v | ∃ X C, Matrix.tubalRank X ≤ R ∧ maskProj Ω C = maskProj Ω M ∧
        v = Matrix.tFrobNormSq (X - C) } ∧
      sInf { v | ∃ X, Matrix.tubalRank X ≤ R ∧
          v = Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M) } =
        sInf { v | ∃ X C, Matrix.tubalRank X ≤ R ∧ maskProj Ω C = maskProj Ω M ∧
          v = Matrix.tFrobNormSq (X - C) } :=
  sInf_minRankCompl2_eq_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X ≤ R)
    ⟨0, by simp [Matrix.tubalRank_zero]⟩
/-- Specialization of `minimizer_minRankCompl2_iff_minRankCompl3` to `Matrix.tubalRank X ≤ R`. -/
theorem minimizer_minRankCompl2_iff_minRankCompl3_tubalRank_le {R : ℕ} [NeZero n₃]
    (M XStar CStar : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (Matrix.tubalRank XStar ≤ R ∧ (∀ X, Matrix.tubalRank X ≤ R → Matrix.tFrobNormSq
        (maskProj Ω XStar - maskProj Ω M) ≤ Matrix.tFrobNormSq (maskProj Ω X - maskProj Ω M)) ∧
        CStar = alsUpdateC Ω M XStar) ↔
      (Matrix.tubalRank XStar ≤ R ∧ maskProj Ω CStar = maskProj Ω M ∧
        ∀ X C, Matrix.tubalRank X ≤ R → maskProj Ω C = maskProj Ω M →
          Matrix.tFrobNormSq (XStar - CStar) ≤ Matrix.tFrobNormSq (X - C)) :=
  minimizer_minRankCompl2_iff_minRankCompl3 Ω M (fun X ↦ Matrix.tubalRank X ≤ R) XStar CStar

/-- Monotone objective descent of one ALS cycle. -/
theorem als_step_monotone (M X_curr C_curr X_next C_next : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (hC_curr : maskProj Ω C_curr = maskProj Ω M)
    (hStep1 : Matrix.tFrobNormSq (X_next - C_curr) ≤ Matrix.tFrobNormSq (X_curr - C_curr))
    (hStep2 : C_next = alsUpdateC Ω M X_next) :
    Matrix.tFrobNormSq (X_next - C_next) ≤ Matrix.tFrobNormSq (X_curr - C_curr) := by
  rw [hStep2]; exact le_trans (tFrobNormSq_sub_alsUpdateC_le Ω M X_next hC_curr) hStep1

end Completion

section ALSIteration

variable {n₁ n₂ n₃ : ℕ}

/-- Iterative ALS sequence `(X^{(n)}, C^{(n+1)})` from initial completion `C₀` and operator `L`. -/
def alsIterate
    (L : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    ℕ → (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) × (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
  | 0 => (L C₀, alsUpdateC Ω M (L C₀))
  | n + 1 => let C := (alsIterate L Ω M C₀ n).2; (L C, alsUpdateC Ω M (L C))
@[simp, grind =] theorem alsIterate_zero
    (L : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    alsIterate L Ω M C₀ 0 = (L C₀, alsUpdateC Ω M (L C₀)) := by rfl
@[simp, grind =] theorem alsIterate_succ
    (L : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (n : ℕ) : alsIterate L Ω M C₀ (n + 1) =
      (L (alsIterate L Ω M C₀ n).2, alsUpdateC Ω M (L (alsIterate L Ω M C₀ n).2)) := by rfl

/-- Every iterate `C^{(n+1)}` produced by `alsIterate` satisfies `P_Ω(C^{(n+1)}) = P_Ω(M)`. -/
theorem alsIterate_feasible
    (L : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (n : ℕ) :
    maskProj Ω (alsIterate L Ω M C₀ n).2 = maskProj Ω M := by
  cases n with
  | zero => exact maskProj_alsUpdateC Ω M (L C₀)
  | succ k => exact maskProj_alsUpdateC Ω M (L (alsIterate L Ω M C₀ k).2)

/-- Whenever `L` does not increase the Frobenius distance to `C` relative to `X`, the ALS
objective sequence is monotonically nonincreasing. -/
theorem alsIterate_antitone
    (L : (Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) → Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (hL : ∀ n : ℕ, let s := alsIterate L Ω M C₀ n
      Matrix.tFrobNormSq (L s.2 - s.2) ≤ Matrix.tFrobNormSq (s.1 - s.2)) :
    Antitone fun n : ℕ ↦
      Matrix.tFrobNormSq ((alsIterate L Ω M C₀ n).1 - (alsIterate L Ω M C₀ n).2) :=
  antitone_nat_of_succ_le fun n ↦ als_step_monotone Ω M
    (alsIterate L Ω M C₀ n).1 (alsIterate L Ω M C₀ n).2
    (alsIterate L Ω M C₀ (n + 1)).1 (alsIterate L Ω M C₀ (n + 1)).2
    (alsIterate_feasible L Ω M C₀ n) (hL n) (by simp)

/-- Concrete rank-`R` truncated T-SVD operator via `Matrix.exists_orderedFullTSVD` and
`Matrix.tTruncateFDiag`. -/
noncomputable def truncTSVDOp [NeZero n₃] (R : ℕ)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  let hEx := Matrix.exists_orderedFullTSVD X
  Matrix.tMul (Matrix.tMul (Classical.choose hEx)
    (Matrix.tTruncateFDiag (Classical.choose (Classical.choose_spec hEx)) R))
    (Matrix.tTranspose (Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))))
theorem truncTSVDOp_def [NeZero n₃] (R : ℕ) (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    truncTSVDOp R X = let hEx := Matrix.exists_orderedFullTSVD X
      Matrix.tMul (Matrix.tMul (Classical.choose hEx)
        (Matrix.tTruncateFDiag (Classical.choose (Classical.choose_spec hEx)) R))
        (Matrix.tTranspose
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))) := by rfl
theorem tubalRank_truncTSVDOp_le [NeZero n₃] (R : ℕ) (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tubalRank (truncTSVDOp R X) ≤ R := by
  rw [truncTSVDOp_def]; exact Matrix.tubalRank_tMul_tTruncateFDiag_le _ _ _ R
/-- Best tubal-rank-`R` approximation inequality for `truncTSVDOp R` via `Matrix.tEckartYoung_le`.
-/
theorem tFrobNormSq_sub_truncTSVDOp_le [NeZero n₃] (R : ℕ)
    (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (hY : Matrix.tubalRank Y ≤ R) :
    Matrix.tFrobNormSq (X - truncTSVDOp R X) ≤ Matrix.tFrobNormSq (X - Y) := by
  let hEx := Matrix.exists_orderedFullTSVD X
  have hSVD := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
  simpa [truncTSVDOp_def] using Matrix.tEckartYoung_le hSVD R hY
theorem alsIterate_truncTSVDOp_tubalRank_le {R : ℕ} [NeZero n₃]
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (n : ℕ) :
    Matrix.tubalRank (alsIterate (truncTSVDOp R) Ω M C₀ n).1 ≤ R := by
  cases n with
  | zero => rw [alsIterate_zero]; exact tubalRank_truncTSVDOp_le R C₀
  | succ k => rw [alsIterate_succ]; exact tubalRank_truncTSVDOp_le R _
/-- Unconditional monotone objective descent of `alsIterate (truncTSVDOp R)` via
`Matrix.tEckartYoung_le`. -/
theorem alsIterate_truncTSVDOp_antitone {R : ℕ} [NeZero n₃]
    (Ω : Set (Fin n₃ × Fin n₁ × Fin n₂)) [DecidablePred (· ∈ Ω)]
    (M C₀ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : Antitone fun n : ℕ ↦
      Matrix.tFrobNormSq ((alsIterate (truncTSVDOp R) Ω M C₀ n).1 -
        (alsIterate (truncTSVDOp R) Ω M C₀ n).2) := by
  refine alsIterate_antitone (truncTSVDOp R) Ω M C₀ fun n ↦ ?_
  dsimp only
  rw [← neg_sub (alsIterate _ Ω M C₀ n).2 _, tFrobNormSq_neg,
    ← neg_sub (alsIterate _ Ω M C₀ n).2 (alsIterate _ Ω M C₀ n).1, tFrobNormSq_neg]
  exact tFrobNormSq_sub_truncTSVDOp_le R _ _
    (alsIterate_truncTSVDOp_tubalRank_le Ω M C₀ n (R := R))

end ALSIteration

end Papers.arxiv_2504_04989
