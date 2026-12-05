module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_11249.Equivalence
public import Papers.arxiv_2507_11249.KKTSolver

import Papers.arxiv_2507_11249.ConvexityAndKKT

/-!
# GRV-ML Algorithm Optimality and Unconditional Maximum Likelihood Estimator

This module formalizes Algorithm 1 (`GRV-ML`) and unconditional maximum
likelihood estimator existence and global optimality across all parameter regimes of Ruohai Guo,
Jiang Zhu, Xing Jiang, and Fengzhong Qu, *"Fast and Efficient Implementation of the Maximum
Likelihood Estimation for the Linear Regression with Gaussian Model Uncertainty"*,
`arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.svdRankLam`, `svdRankLam_antitone`, `svdRankLam_pos`: extraction of
  the `H.rank` positive singular values from any `Matrix.FullSVD M N`, together with antitonicity
  and strict positivity.
* `Papers.arxiv_2507_11249.grvML_case1_isMLE`,
  `Papers.arxiv_2507_11249.grvML_case1_exists_distinct_isMLE`,
  `Papers.arxiv_2507_11249.grvML_case2_existsUnique_nu_and_isMLE`,
  `Papers.arxiv_2507_11249.grvML_case3_isMLE`,
  `Papers.arxiv_2507_11249.grvML_case4a_existsUnique_nu_and_isMLE`,
  `Papers.arxiv_2507_11249.grvML_case4b_existsUnique_nu_and_isMLE`: optimality, uniqueness of
  the secular root, multiplicity in Case 1 when `S > 0`, and Tikhonov normal-equation equivalence
  across all four branches of Algorithm 1.
* `Papers.arxiv_2507_11249.grvMLEstimator`, `isMLE_grvMLEstimator`, `exists_isMLE`: complete
  unconditional GRV-ML estimator and global MLE optimality for all `1 ≤ M`, `0 < σ_e^2`, and
  `0 < σ_ε^2`.

## Source correspondence

* `main_SP.tex`, Section 3, lines 644–696 (`\label{algor}`,
  `\label{stepcase1}`–`\label{stepcase4end}`): `svdRankLam`,
  `grvML_case1_isMLE`, `grvML_case1_exists_distinct_isMLE`,
  `grvML_case2_existsUnique_nu_and_isMLE`, `grvML_case3_isMLE`,
  `grvML_case4a_existsUnique_nu_and_isMLE`, `grvML_case4b_existsUnique_nu_and_isMLE`,
  `grvMLEstimator`, `isMLE_grvMLEstimator`, `exists_isMLE`.

## Formalization Notes

See `README.md#formalization-notes` for the sharp minimal-singular-mode hypothesis in Case 4b
(Algorithm 1 Step 27 `\label{stepcase4}`) when `ỹ_R = 0`, handled unconditionally in
`grvMLEstimator` via `KKTSolver.exists_isGeneralKKT`.
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix
open scoped BigOperators

/-! ### 1. SVD Singular-Value Extraction and Four-Case GRV-ML Optimality (`§3`, Algorithm 1) -/

/-- Extraction of the leading `H.rank` singular values from a full SVD `D` of `H`
(`main_SP.tex`, Algorithm 1 `\label{algor}`, Step 2). -/
def svdRankLam {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (D : Matrix.FullSVD M N) :
    Fin H.rank → ℝ :=
  fun j ↦ D.s ⟨j.1, lt_of_lt_of_le j.2 (rank_le_min H)⟩

theorem svdRankLam_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (D : Matrix.FullSVD M N) :
    svdRankLam H D = fun j ↦ D.s ⟨j.1, lt_of_lt_of_le j.2 (rank_le_min H)⟩ := by rfl

@[simp, grind =]
theorem svdRankLam_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (D : Matrix.FullSVD M N)
    (j : Fin H.rank) :
    svdRankLam H D j = D.s ⟨j.1, lt_of_lt_of_le j.2 (rank_le_min H)⟩ := by rfl

/-- For any full SVD `D` of `H`, the extracted singular-value vector `svdRankLam H D` is
nonincreasing (`Antitone`). -/
theorem svdRankLam_antitone {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    (hD : D.IsFullSVD H) :
    Antitone (svdRankLam H D) := by
  intro i j hij
  rw [svdRankLam_apply, svdRankLam_apply]
  exact ((Matrix.FullSVD.isFullSVD_iff D H).mp hD).2.2.2.1 hij

/-- For any full SVD `D` of `H`, all `H.rank` entries of `svdRankLam H D` are strictly positive. -/
theorem svdRankLam_pos {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    (hD : D.IsFullSVD H) (j : Fin H.rank) :
    0 < svdRankLam H D j := by
  rw [svdRankLam_apply]
  have hthin := hD.toOrderedThinSVD
  have hiff := hthin.singularValues_pos_iff_lt_rank ⟨j.1, lt_of_lt_of_le j.2 (rank_le_min H)⟩
  rw [Matrix.FullSVD.toThin_s] at hiff
  exact hiff.mpr j.2

private lemma isMLE_of_isGeneralKKT_svd {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (hRM : H.rank ≤ M) (hRN : H.rank ≤ N)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ} (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    {wStar sgn : Fin N → ℝ} {zStar νStar : ℝ} {ηStar : Fin N → ℝ}
    (hKKT : IsGeneralKKT hRM hRN (svdRankLam H D) (rotVec D.U y) σeSq σepsSq wStar zStar νStar
      ηStar)
    (hsgn : ∀ i : Fin N, H.rank ≤ (i : ℕ) → sgn i ^ 2 = 1) :
    IsMLE H y σeSq σepsSq
      (unrotVec D.V (recoverRotXFromLifted hRM (rotVec D.U y) sgn wStar zStar)) := by
  have hlam_nn : ∀ j : Fin H.rank, 0 ≤ svdRankLam H D j :=
    fun j ↦ (svdRankLam_pos hD j).le
  have hopt := isLiftedOptimal_of_isGeneralKKT hlam_nn hKKT
  exact isMLE_recoverRotXFromLifted_of_isLiftedOptimal hD hRM hRN
    (fullSVD_s_eq_zero_of_rank_le hD) y hσe.le hσeps hopt hsgn

private lemma unit_sq_of_sign_or {N R : ℕ} {sgn : Fin N → ℝ}
    (hsgn : ∀ i : Fin N, R ≤ (i : ℕ) → sgn i = 1 ∨ sgn i = -1) :
    ∀ i : Fin N, R ≤ (i : ℕ) → sgn i ^ 2 = 1 := by
  intro i hi
  rcases hsgn i hi with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- **GRV-ML Case 1 Optimality** (`main_SP.tex`, Algorithm 1 `\label{algor}`, Steps 12–17
`\label{stepcase1}`–`\label{stepcase1end}`): when `H.rank < N`, `0 < tailNormSq H.rank ỹ`, and
`0 ≤ thresholdS`, any nonnegative tail vector `wTail` summing to `thresholdS` and any unit signs
`sgn_i ∈ {1, -1}` (`i ≥ H.rank`) yield a global MLE `x̂ = V x̃*` via `reconstructRotXNuZero`. -/
theorem grvML_case1_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    (hM : 1 ≤ M) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M) (hRN_lt : H.rank < N)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ} (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (htail : 0 < tailNormSq H.rank (rotVec D.U y))
    {wTail sgn : Fin N → ℝ}
    (hwTail_nn : ∀ i : Fin N, H.rank ≤ (i : ℕ) → 0 ≤ wTail i)
    (hwTail_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ H.rank ≤ (i : ℕ)), wTail i =
        thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq)
    (hsgn : ∀ i : Fin N, H.rank ≤ (i : ℕ) → sgn i = 1 ∨ sgn i = -1) :
    let zStar := (M : ℝ) / tailNormSq H.rank (rotVec D.U y)
    IsMLE H y σeSq σepsSq
      (unrotVec D.V
        (reconstructRotXNuZero hRM (svdRankLam H D) (rotVec D.U y) wTail sgn zStar)) := by
  intro zStar
  have hlam : ∀ j : Fin H.rank, 0 < svdRankLam H D j := svdRankLam_pos hD
  have hKKT := isGeneralKKT_nu_zero_of_tail_sum hRM hRN_lt.le hM hσe hlam htail hwTail_nn
    hwTail_sum
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hz_pos : 0 < zStar := div_pos hM_pos htail
  have hrec := recoverRotXFromLifted_nuZeroW hRM (rotVec D.U y) wTail sgn hlam hz_pos
  rw [← hrec]
  exact isMLE_of_isGeneralKKT_svd hD hRM hRN_lt.le y hσe hσeps hKKT (unit_sq_of_sign_or hsgn)

/-- **GRV-ML Case 1 Multiplicity** (`main_SP.tex`, lines 454, 463–465, 751–763): when `H.rank < N`,
`0 < tailNormSq H.rank ỹ`, and `0 < thresholdS`, there exist at least two distinct global maximum
likelihood estimators `x̂₁ ≠ x̂₂` (corresponding to opposite signs `±√(S / z*)` on coordinate
`H.rank`). -/
theorem grvML_case1_exists_distinct_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hM : 1 ≤ M) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M)
    (hRN_lt : H.rank < N) (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (htail : 0 < tailNormSq H.rank (rotVec D.U y))
    (hS_pos : 0 < thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq) :
    let zStar := (M : ℝ) / tailNormSq H.rank (rotVec D.U y)
    let wTail : Fin N → ℝ := fun i ↦
      if (i : ℕ) = H.rank then thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq else 0
    let xHatPos := unrotVec D.V
      (reconstructRotXNuZero hRM (svdRankLam H D) (rotVec D.U y) wTail (fun _ ↦ 1) zStar)
    let xHatNeg := unrotVec D.V
      (reconstructRotXNuZero hRM (svdRankLam H D) (rotVec D.U y) wTail (fun _ ↦ -1) zStar)
    IsMLE H y σeSq σepsSq xHatPos ∧ IsMLE H y σeSq σepsSq xHatNeg ∧ xHatPos ≠ xHatNeg := by
  intro zStar wTail xHatPos xHatNeg
  have hw_nn : ∀ i : Fin N, H.rank ≤ (i : ℕ) → 0 ≤ wTail i := by
    intro i _
    dsimp only [wTail]
    split_ifs
    · exact hS_pos.le
    · exact le_refl 0
  have hw_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ H.rank ≤ (i : ℕ)), wTail i =
        thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq := by
    let i₀ : Fin N := ⟨H.rank, hRN_lt⟩
    rw [Finset.sum_eq_single i₀]
    · simp [wTail, i₀]
    · intro i _ hi_ne
      have hval_ne : (i : ℕ) ≠ H.rank := fun h ↦ hi_ne (Fin.ext h)
      simp [wTail, hval_ne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_refl H.rank⟩) hnot
  have hPos : IsMLE H y σeSq σepsSq xHatPos :=
    grvML_case1_isMLE hM hD hRM hRN_lt y hσe hσeps htail hw_nn hw_sum (fun _ _ ↦ Or.inl rfl)
  have hNeg : IsMLE H y σeSq σepsSq xHatNeg :=
    grvML_case1_isMLE hM hD hRM hRN_lt y hσe hσeps htail hw_nn hw_sum (fun _ _ ↦ Or.inr rfl)
  refine ⟨hPos, hNeg, fun heq ↦ ?_⟩
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin N) ℝ := ((Matrix.FullSVD.isFullSVD_iff D H).mp hD).2.1
  have hrot := congrArg (fun v ↦ rotVec D.V v ⟨H.rank, hRN_lt⟩) heq
  dsimp only [xHatPos, xHatNeg] at hrot
  rw [rotVec_unrotVec hV, rotVec_unrotVec hV,
    reconstructRotXNuZero_of_ge hRM _ _ _ _ _ (le_refl H.rank),
    reconstructRotXNuZero_of_ge hRM _ _ _ _ _ (le_refl H.rank)] at hrot
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hz_pos : 0 < zStar := div_pos hM_pos htail
  have hw_i0 : wTail ⟨H.rank, hRN_lt⟩ =
      thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq := by
    simp [wTail]
  rw [hw_i0] at hrot
  have hsqrt_pos :
      0 < Real.sqrt (thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq / zStar) :=
    Real.sqrt_pos.mpr (div_pos hS_pos hz_pos)
  linarith

/-- **GRV-ML Case 2 Optimality** (`main_SP.tex`, Algorithm 1 `\label{algor}`, Steps 19–21
`\label{stepcase2}`–`\label{stepcase2end}`): when `H.rank < N` and either
`tailNormSq H.rank ỹ = 0` (`S = -∞` in Step 9) or `thresholdS < 0`, we have `g(0) < 0`, there
exists a unique root `ν* ∈ (0, M / 2]` of `g(ν*) = 0`, and `x̂ = V x̃*(ν*)` is a global MLE. -/
theorem grvML_case2_existsUnique_nu_and_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hM : 1 ≤ M) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M)
    (hRN_lt : H.rank < N) (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (hcase : tailNormSq H.rank (rotVec D.U y) = 0 ∨
      thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq < 0) :
    let lam := svdRankLam H D
    let yTilde := rotVec D.U y
    dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 ∧
      (∃! νStar : ℝ, νStar ∈ Set.Ioc 0 ((M : ℝ) / 2) ∧
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0) ∧
      ∀ νStar : ℝ, νStar ∈ Set.Ioc 0 ((M : ℝ) / 2) →
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0 →
        IsMLE H y σeSq σepsSq (unrotVec D.V (reconstructRotXNuNonzero hRM lam yTilde σeSq νStar)) :=
  by
    intro lam yTilde
    have hlam : ∀ j : Fin H.rank, 0 < lam j := svdRankLam_pos hD
    have hg0 : dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 := by
      by_cases ht0 : tailNormSq H.rank yTilde = 0
      · exact dualResidualG_zero_neg_of_tailNormSq_eq_zero hRM hM hσe.le hσeps
          (fun j ↦ (hlam j).ne') ht0
      · rcases hcase with h0 | hS_neg
        · exact absurd h0 ht0
        · have ht_nn : 0 ≤ tailNormSq H.rank yTilde := by
            rw [tailNormSq_def]
            exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have ht_pos : 0 < tailNormSq H.rank yTilde := lt_of_le_of_ne ht_nn (Ne.symm ht0)
          exact (thresholdS_sign_iff_dualResidualG_zero hRM (fun j ↦ (hlam j).ne') ht_pos
            hσe).2.2.mp hS_neg
    refine ⟨hg0, existsUnique_root_dualResidualG_Ioc_zero_half_M hRM hσe.le hσeps hlam hg0,
      fun νStar hmem hroot ↦ ?_⟩
    have hdenom : ∀ j : Fin H.rank, 0 < lam j ^ 2 + 2 * νStar * σeSq := by
      intro j
      have hlj := hlam j
      have hν_pos := hmem.1
      positivity
    have hKKT := isGeneralKKT_of_dualResidualG_eq_zero hRM hRN_lt.le hσe hσeps hlam hdenom hroot
      (Or.inr hmem.1.le)
    have hrec := recoverRotXFromLifted_dualW_dualZ hRM yTilde (fun _ : Fin N ↦ (1 : ℝ)) hσe.le
      hσeps hlam hdenom
    rw [← hrec]
    exact isMLE_of_isGeneralKKT_svd hD hRM hRN_lt.le y hσe hσeps hKKT (fun _ _ ↦ one_pow 2)

/-- **GRV-ML Case 3 Optimality** (`main_SP.tex`, Algorithm 1 `\label{algor}`, Step 25
`\label{stepcase3}`): when `H.rank = N`, `0 < tailNormSq H.rank ỹ`, and `thresholdS = 0`, the
closed-form vector `x̂ = V (ỹ_{1:N} ⊘ λ)` is a global MLE. -/
theorem grvML_case3_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    (hM : 1 ≤ M) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M) (hRN_eq : H.rank = N)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ} (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (htail : 0 < tailNormSq H.rank (rotVec D.U y))
    (hS : thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq = 0) :
    IsMLE H y σeSq σepsSq
      (unrotVec D.V (fun i : Fin N ↦
        rotVec D.U y (Fin.castLE (hRN_eq ▸ hRM) i) /
          svdRankLam H D (Fin.cast hRN_eq.symm i))) := by
  have hlam : ∀ j : Fin H.rank, 0 < svdRankLam H D j := svdRankLam_pos hD
  have hRN : H.rank ≤ N := hRN_eq.le
  let zStar := (M : ℝ) / tailNormSq H.rank (rotVec D.U y)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hz_pos : 0 < zStar := div_pos hM_pos htail
  have hKKT := isGeneralKKT_nu_zero_of_rank_eq_of_thresholdS_eq_zero hRM hRN hRN_eq hM hσe hlam
    htail hS
  have hrec := recoverRotXFromLifted_nuZeroW hRM (rotVec D.U y) (0 : Fin N → ℝ)
    (fun _ : Fin N ↦ (1 : ℝ)) hlam hz_pos
  have hx_eq :
      (fun i : Fin N ↦
        rotVec D.U y (Fin.castLE (hRN_eq ▸ hRM) i) / svdRankLam H D (Fin.cast hRN_eq.symm i)) =
      reconstructRotXNuZero hRM (svdRankLam H D) (rotVec D.U y) (0 : Fin N → ℝ)
        (fun _ : Fin N ↦ (1 : ℝ)) zStar := by
    funext i
    have hi : (i : ℕ) < H.rank := hRN_eq.symm ▸ i.2
    rw [reconstructRotXNuZero_def]
    simp only [hi, ↓reduceDIte]
    congr 2
  rw [hx_eq, ← hrec]
  exact isMLE_of_isGeneralKKT_svd hD hRM hRN y hσe hσeps hKKT (fun _ _ ↦ one_pow 2)

/-- **GRV-ML Case 4a Optimality (`R = N`, `S < 0` or `tailNormSq = 0`)** (`main_SP.tex`,
Algorithm 1 `\label{algor}`, Steps 29–31 `\label{stepcase4end}`, and Eq. `\label{xML}`): when
`H.rank = N` and either `tailNormSq = 0` or `thresholdS < 0`, we have `g(0) < 0`, a unique root
`ν* ∈ (0, M / 2]` of `g(ν*) = 0`, and `x̂ = V x̃*(ν*)` is a global MLE equal to the regularized
normal-equation solution `(Hᵀ H + 2 ν* σ_e^2 I_N)⁻¹ Hᵀ y`. -/
theorem grvML_case4a_existsUnique_nu_and_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hM : 1 ≤ M) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M)
    (hRN_eq : H.rank = N) (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (hcase : tailNormSq H.rank (rotVec D.U y) = 0 ∨
      thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq < 0) :
    let lam := svdRankLam H D
    let yTilde := rotVec D.U y
    dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 ∧
      (∃! νStar : ℝ, νStar ∈ Set.Ioc 0 ((M : ℝ) / 2) ∧
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0) ∧
      ∀ νStar : ℝ, νStar ∈ Set.Ioc 0 ((M : ℝ) / 2) →
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0 →
        let xHat := unrotVec D.V (reconstructRotXNuNonzero hRM lam yTilde σeSq νStar)
        let Mreg : Matrix (Fin N) (Fin N) ℝ :=
          Hᵀ * H + (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ)
        IsMLE H y σeSq σepsSq xHat ∧ IsUnit Mreg.det ∧
          xHat.ofLp = Mreg⁻¹ *ᵥ (Hᵀ *ᵥ y.ofLp) := by
  intro lam yTilde
  have hlam : ∀ j : Fin H.rank, 0 < lam j := svdRankLam_pos hD
  have hRN : H.rank ≤ N := hRN_eq.le
  have hg0 : dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 := by
    by_cases ht0 : tailNormSq H.rank yTilde = 0
    · exact dualResidualG_zero_neg_of_tailNormSq_eq_zero hRM hM hσe.le hσeps
        (fun j ↦ (hlam j).ne') ht0
    · rcases hcase with h0 | hS_neg
      · exact absurd h0 ht0
      · have ht_nn : 0 ≤ tailNormSq H.rank yTilde := by
          rw [tailNormSq_def]
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have ht_pos : 0 < tailNormSq H.rank yTilde := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        exact (thresholdS_sign_iff_dualResidualG_zero hRM (fun j ↦ (hlam j).ne') ht_pos
          hσe).2.2.mp hS_neg
  refine ⟨hg0, existsUnique_root_dualResidualG_Ioc_zero_half_M hRM hσe.le hσeps hlam hg0,
    fun νStar hmem hroot ↦ ?_⟩
  have hdenom : ∀ j : Fin H.rank, 0 < lam j ^ 2 + 2 * νStar * σeSq := by
    intro j
    have hlj := hlam j
    have hν_pos := hmem.1
    positivity
  have hKKT := isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam hdenom hroot
    (Or.inl hRN_eq)
  have hrec := recoverRotXFromLifted_dualW_dualZ hRM yTilde (fun _ : Fin N ↦ (1 : ℝ)) hσe.le
    hσeps hlam hdenom
  have hmle :
      IsMLE H y σeSq σepsSq (unrotVec D.V (reconstructRotXNuNonzero hRM lam yTilde σeSq νStar)) :=
    by
      rw [← hrec]
      exact isMLE_of_isGeneralKKT_svd hD hRM hRN y hσe hσeps hKKT (fun _ _ ↦ one_pow 2)
  obtain ⟨hdet, htik⟩ := unrotVec_reconstructRotXNuNonzero_eq_tikhonov hRM hRN y hRN_eq hD
    (fun j ↦ svdRankLam_apply H D j) hdenom
  exact ⟨hmle, hdet, htik⟩

/-- **GRV-ML Case 4b Optimality (`R = N > 0`, `S > 0`, active minimal singular mode)**
(`main_SP.tex`, Algorithm 1 `\label{algor}`, Steps 26–28 `\label{stepcase4}`, and Eq.
`\label{xML}`): when `H.rank = N`, `0 < N`, `0 < tailNormSq H.rank ỹ`, `0 < thresholdS`, and at
least one minimal singular mode carries a nonzero rotated observation `ỹ_{j₀} ≠ 0`, there exists a
unique root `ν* ∈ (-λ_R^2 / (2 σ_e^2), 0)` of `g(ν*) = 0`, and `x̂ = V x̃*(ν*)` is a global MLE
equal to `(Hᵀ H + 2 ν* σ_e^2 I_N)⁻¹ Hᵀ y`. -/
theorem grvML_case4b_existsUnique_nu_and_isMLE {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hM : 1 ≤ M) (hN : 0 < N) (hD : D.IsFullSVD H) (hRM : H.rank ≤ M)
    (hRN_eq : H.rank = N) (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (htail : 0 < tailNormSq H.rank (rotVec D.U y))
    (hS_pos : 0 < thresholdS hRM (svdRankLam H D) (rotVec D.U y) σeSq σepsSq)
    {j₀ : Fin H.rank}
    (hj₀_min : svdRankLam H D j₀ =
      svdRankLam H D ⟨H.rank - 1, Nat.sub_lt (hRN_eq.symm ▸ hN) Nat.zero_lt_one⟩)
    (hy₀ : rotVec D.U y (Fin.castLE hRM j₀) ≠ 0) :
    let lam := svdRankLam H D
    let yTilde := rotVec D.U y
    let lamMin := lam ⟨H.rank - 1, Nat.sub_lt (hRN_eq.symm ▸ hN) Nat.zero_lt_one⟩
    let νCrit := -lamMin ^ 2 / (2 * σeSq)
    0 < dualResidualG hRM lam yTilde σeSq σepsSq 0 ∧
      (∃! νStar : ℝ, νStar ∈ Set.Ioo νCrit 0 ∧
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0) ∧
      ∀ νStar : ℝ, νStar ∈ Set.Ioo νCrit 0 →
        dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0 →
        let xHat := unrotVec D.V (reconstructRotXNuNonzero hRM lam yTilde σeSq νStar)
        let Mreg : Matrix (Fin N) (Fin N) ℝ :=
          Hᵀ * H + (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ)
        IsMLE H y σeSq σepsSq xHat ∧ IsUnit Mreg.det ∧
          xHat.ofLp = Mreg⁻¹ *ᵥ (Hᵀ *ᵥ y.ofLp) := by
  intro lam yTilde lamMin νCrit
  have hR_pos : 0 < H.rank := hRN_eq.symm ▸ hN
  have hRN : H.rank ≤ N := hRN_eq.le
  have hlam : ∀ j : Fin H.rank, 0 < lam j := svdRankLam_pos hD
  have hanti : Antitone lam := svdRankLam_antitone hD
  have hg0 : 0 < dualResidualG hRM lam yTilde σeSq σepsSq 0 :=
    (thresholdS_sign_iff_dualResidualG_zero hRM (fun j ↦ (hlam j).ne') htail hσe).1.mp hS_pos
  have huniq := (existsUnique_root_dualResidualG_Ioc hRM hR_pos hM hσe hσeps hanti hlam
    hj₀_min hy₀).2 hg0
  refine ⟨hg0, huniq, fun νStar hmem hroot ↦ ?_⟩
  have hdenom : ∀ j : Fin H.rank, 0 < lam j ^ 2 + 2 * νStar * σeSq := by
    intro j
    have hj_le : j ≤ ⟨H.rank - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩ := by
      change (j : ℕ) ≤ H.rank - 1
      omega
    have hsq : lamMin ^ 2 ≤ lam j ^ 2 :=
      sq_le_sq' (by linarith [hlam ⟨H.rank - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩, hlam j])
        (hanti hj_le)
    have hgt : -lamMin ^ 2 < 2 * νStar * σeSq := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hmem.1
      linarith
    linarith
  have hKKT := isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam hdenom hroot
    (Or.inl hRN_eq)
  have hrec := recoverRotXFromLifted_dualW_dualZ hRM yTilde (fun _ : Fin N ↦ (1 : ℝ)) hσe.le
    hσeps hlam hdenom
  have hmle :
      IsMLE H y σeSq σepsSq (unrotVec D.V (reconstructRotXNuNonzero hRM lam yTilde σeSq νStar)) :=
    by
      rw [← hrec]
      exact isMLE_of_isGeneralKKT_svd hD hRM hRN y hσe hσeps hKKT (fun _ _ ↦ one_pow 2)
  obtain ⟨hdet, htik⟩ := unrotVec_reconstructRotXNuNonzero_eq_tikhonov hRM hRN y hRN_eq hD
    (fun j ↦ svdRankLam_apply H D j) hdenom
  exact ⟨hmle, hdet, htik⟩

/-! ### 2. Complete Unconditional GRV-ML Estimator (`grvMLEstimator` & `isMLE_grvMLEstimator`) -/

/-- Complete unconditional GRV-ML estimator for `H : Matrix (Fin M) (Fin N) ℝ`, observation
`y : EuclideanSpace ℝ (Fin M)`, and variances `σeSq`, `σepsSq`: computes the canonical full SVD
`D = Matrix.canonicalFullSVD H`, solves the exact KKT system across all regimes (including boundary
minimal-singular-mode poles when `1 ≤ M`, `0 < σeSq`, `0 < σepsSq`), and returns `V x̃*`
(`0` outside the valid variance/dimension domain). -/
noncomputable def grvMLEstimator {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if hdom : 1 ≤ M ∧ 0 < σeSq ∧ 0 < σepsSq then
    let D := Matrix.canonicalFullSVD H
    let hD : D.IsFullSVD H := Matrix.isFullSVD_canonicalFullSVD H
    let hRM : H.rank ≤ M := (le_min_iff.mp (rank_le_min H)).1
    let hRN : H.rank ≤ N := (le_min_iff.mp (rank_le_min H)).2
    let hex := exists_isGeneralKKT hRM hRN (rotVec D.U y) hdom.1 hdom.2.1 hdom.2.2
      (svdRankLam_antitone hD) (svdRankLam_pos hD)
    let wStar := hex.choose
    let zStar := hex.choose_spec.choose
    unrotVec D.V (recoverRotXFromLifted hRM (rotVec D.U y) (fun _ ↦ 1) wStar zStar)
  else
    0

theorem grvMLEstimator_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) :
    grvMLEstimator H y σeSq σepsSq =
      if hdom : 1 ≤ M ∧ 0 < σeSq ∧ 0 < σepsSq then
        let D := Matrix.canonicalFullSVD H
        let hD : D.IsFullSVD H := Matrix.isFullSVD_canonicalFullSVD H
        let hRM : H.rank ≤ M := (le_min_iff.mp (rank_le_min H)).1
        let hRN : H.rank ≤ N := (le_min_iff.mp (rank_le_min H)).2
        let hex := exists_isGeneralKKT hRM hRN (rotVec D.U y) hdom.1 hdom.2.1 hdom.2.2
          (svdRankLam_antitone hD) (svdRankLam_pos hD)
        let wStar := hex.choose
        let zStar := hex.choose_spec.choose
        unrotVec D.V (recoverRotXFromLifted hRM (rotVec D.U y) (fun _ ↦ 1) wStar zStar)
      else
        0 := by rfl

/-- Unconditional global optimality of `grvMLEstimator`: for all `M, N : ℕ` with `1 ≤ M`, every
matrix `H : Matrix (Fin M) (Fin N) ℝ`, every observation `y : EuclideanSpace ℝ (Fin M)`, and all
`0 < σeSq`, `0 < σepsSq`, `grvMLEstimator H y σeSq σepsSq` is a global maximum likelihood estimator.
-/
theorem isMLE_grvMLEstimator {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) :
    IsMLE H y σeSq σepsSq (grvMLEstimator H y σeSq σepsSq) := by
  have hdom : 1 ≤ M ∧ 0 < σeSq ∧ 0 < σepsSq := ⟨hM, hσe, hσeps⟩
  rw [grvMLEstimator_def, dite_eq_left hdom]
  let D := Matrix.canonicalFullSVD H
  have hD : D.IsFullSVD H := Matrix.isFullSVD_canonicalFullSVD H
  have hRM : H.rank ≤ M := (le_min_iff.mp (rank_le_min H)).1
  have hRN : H.rank ≤ N := (le_min_iff.mp (rank_le_min H)).2
  let hex := exists_isGeneralKKT hRM hRN (rotVec D.U y) hdom.1 hdom.2.1 hdom.2.2
    (svdRankLam_antitone hD) (svdRankLam_pos hD)
  obtain ⟨νStar, ηStar, hKKT⟩ := hex.choose_spec.choose_spec
  exact isMLE_of_isGeneralKKT_svd hD hRM hRN y hσe hσeps hKKT (fun _ _ ↦ one_pow 2)

/-- Unconditional existence of a global maximum likelihood estimator (`IsMLE`) for all `1 ≤ M`,
`0 < σeSq`, and `0 < σepsSq`. -/
theorem exists_isMLE {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) :
    ∃ xHat : EuclideanSpace ℝ (Fin N), IsMLE H y σeSq σepsSq xHat :=
  ⟨grvMLEstimator H y σeSq σepsSq, isMLE_grvMLEstimator H y hM hσe hσeps⟩


end Papers.arxiv_2507_11249
