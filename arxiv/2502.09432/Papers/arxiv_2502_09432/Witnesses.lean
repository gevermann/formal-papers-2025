module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.DualFormulation
public import Papers.arxiv_2502_09432.PolicyEvaluation
public import Papers.arxiv_2502_09432.PolicyGradientConvergence
public import Papers.arxiv_2502_09432.SpectralReformulation
public import Papers.arxiv_2502_09432.VolumeRatios
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate finite-MDP and spectral instances inhabiting the
joint standing hypotheses of every headline theorem and structure in `Papers.«arxiv-2502.09432»`:

1. A non-degenerate 3-state, 2-action interior discounted MDP (`S = Fin 3`, `A = Fin 2`,
   `Phat ≡ 1/3`, `γ = 1/2`, `p = q = 2`, `β = 1/10`, non-constant `[0, 1]`-valued rewards `R`,
   non-uniform strictly stochastic policy `π`, strictly positive initial distribution `μ`) jointly
   inhabiting the non-rectangular dual formulation (`DualFormulation`), Algorithm 1 bisection &
   linear convergence (`PolicyEvaluation`), rectangular Bellman/dual theorems (`RectangularDual`),
   Algorithm 3 Moreau-stationarity and `s`-rectangular global convergence
   (`PolicyGradientConvergence`), and exact volume-ratio bounds (`VolumeRatios`).
2. A concrete rank-3 symmetric PSD matrix `Aᵀ A = V diag(9, 4, 1) Vᵀ` with non-diagonal
   Helmert orthogonal eigenvectors `V` jointly inhabiting `OrientedSpectralDecomp`, the zero- and
   first-order spectral approximation theorems (`SpectralMethods`), the orthogonal and
   squared-projection reformulations (`SpectralReformulation`), and the standing hypotheses of the
   refuted Proposition H.8 (`main.tex:1509–1517`, `sqProjSphere_not_convex_three`).

## Main results

* `witness_nonRect_dual_and_algRPE`: joint non-vacuity and strict robustness-gap witness on
  `Fin 3 × Fin 2` for `robustReturn_nonRectSet_dual`, `nonRectSet_exists_rankOne_worstKernel`,
  `optRobustReturn_nonRectSet_dual`, and `algRPE_linear_convergence_unit`.
* `witness_sRect_and_algRPG`: joint non-vacuity witness on `Fin 3 × Fin 2` for
  `sRectSet_exists_rankOne_worstKernel`, `robustReturn_sRectSet_dual`,
  `sRect_moreau_global_domination`, and `algRPG_global_convergence_sRect`.
* `witness_volume_ratios`: concrete `Fin 3 × Fin 2` witness for `volume_ratio_nonRect_saRect_le`
  and `volume_ratio_nonRect_sRect_le`.
* `witness_oriented_spectral_and_sqProj`: concrete rank-3 non-diagonal `OrientedSpectralDecomp`
  jointly witnessing `nonnegMatrixNorm_le_sqrt_top_eig`, `zeroOrder_approx_sq`,
  `firstOrder_bound`, `nonnegMatrixNormSq_eq_sSup_sqProj`, and the standing hypotheses of
  `sqProjSphere_not_convex_three`.
-/

open scoped Matrix ENNReal BigOperators
open MeasureTheory

namespace Papers.arxiv_2502_09432

public section

private theorem holderConjugate_two_two : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ⟨by
    rw [← two_mul, inv_one]
    exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩

/-- **Joint non-vacuity witness for the Non-Rectangular Dual Formulation and Algorithm 1** on a
non-degenerate 3-state, 2-action interior MDP (`Phat ≡ 1/3`, `γ = 1/2`, `p = q = 2`, `β = 1/10`),
simultaneously certifying all standing hypotheses of `robustReturn_nonRectSet_dual`,
`nonRectSet_exists_rankOne_worstKernel`, `optRobustReturn_nonRectSet_dual`, and
`algRPE_linear_convergence_unit`, together with a strictly positive robustness penalty
`robustReturn < returnVal`. -/
theorem witness_nonRect_dual_and_algRPE :
    ∃ (Phat : Fin 3 → Fin 2 → Fin 3 → ℝ) (R π : Fin 3 → Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      IsTransitionKernel Phat ∧ IsPolicy π ∧ IsProbDist μ ∧ (∀ s, 1 / 6 ≤ μ s) ∧
      (∀ s a, 0 ≤ R s a ∧ R s a ≤ 1) ∧
      ValidUncertaintySet (nonRectSet Phat 2 (1 / 10)) ∧
      robustReturn (nonRectSet Phat 2 (1 / 10)) R π (1 / 2) μ <
        returnVal Phat R π (1 / 2) μ ∧
      (∀ n : ℕ,
        |rpeReturnSeq (returnVal Phat R π (1 / 2) μ)
            (rpeFixedPointFn Phat 2 2 (1 / 10) R π (1 / 2) μ) 0 (1 / (1 - 1 / 2)) n -
          robustReturn (nonRectSet Phat 2 (1 / 10)) R π (1 / 2) μ| ≤
          (1 / (1 - 1 / 2)) / (2 : ℝ) ^ (n + 1)) := by
  let Phat : Fin 3 → Fin 2 → Fin 3 → ℝ := fun _ _ _ ↦ 1 / 3
  let R : Fin 3 → Fin 2 → ℝ := fun s a ↦
    match s, a with
    | 0, 0 => 1
    | 0, 1 => 3 / 4
    | 1, _ => 1 / 2
    | 2, _ => 0
  let π : Fin 3 → Fin 2 → ℝ := fun s a ↦
    if s = 0 then (if a = 0 then 2 / 3 else 1 / 3) else (if a = 0 then 1 / 3 else 2 / 3)
  let μ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hPhat : IsTransitionKernel Phat := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [Phat], by simp [Phat]⟩
  have hπ : IsPolicy π := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    refine ⟨fun a ↦ by fin_cases s <;> fin_cases a <;> simp [π] <;> norm_num, ?_⟩
    fin_cases s <;> simp [π] <;> norm_num
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]
    exact ⟨fun s ↦ by fin_cases s <;> simp [μ],
      by simp [μ, Fin.sum_univ_three]; norm_num⟩
  have hμ_lb : ∀ s : Fin 3, (1 : ℝ) / 6 ≤ μ s := fun s ↦ by
    fin_cases s <;> simp [μ] <;> norm_num
  have hR_bnd : ∀ s a, 0 ≤ R s a ∧ R s a ≤ 1 := fun s a ↦ by
    fin_cases s <;> fin_cases a <;> simp [R] <;> norm_num
  have hValid : ValidUncertaintySet (nonRectSet Phat 2 (1 / 10)) := by
    rw [validUncertaintySet_iff]; intro P hP
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    refine ⟨fun s' ↦ ?_, hasUnitRowSums_iff.mp (mem_nonRectSet.mp hP).1 s a⟩
    have hle : |P s a s' - Phat s a s'| ≤ 1 / 10 :=
      (abs_le_lpNorm (p := 2) (fun sas' : (Fin 3 × Fin 2) × Fin 3 ↦
        P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) ((s, a), s')).trans
        (mem_nonRectSet.mp hP).2
    have h2 := neg_abs_le (P s a s' - Phat s a s')
    dsimp only [Phat] at hle h2
    linarith
  -- Certify strict robustness gap via a concrete rank-1 adversarial perturbation.
  have hv_eq : valueFn Phat R π (1 / 2) = ![(25 : ℝ) / 18, 35 / 36, 17 / 36] := by
    symm
    refine valueFn_unique hPhat hπ R (by norm_num) (by norm_num) ?_
    ext s; fin_cases s <;>
      simp [Phat, R, π, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
  let b₀ : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1 / 30
  have hb₀_mem : b₀ ∈ radiusBallSet 2 (1 / 10) := by
    rw [mem_radiusBallSet]
    refine ⟨fun _ _ ↦ by norm_num [b₀], ?_⟩
    have hsq : lpNorm 2 (fun sa : Fin 3 × Fin 2 ↦ b₀ sa.1 sa.2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [lpNorm_two_sq, Fintype.sum_prod_type]
      simp [b₀]; norm_num
    nlinarith [lpNorm_nonneg 2 (fun sa : Fin 3 × Fin 2 ↦ b₀ sa.1 sa.2)]
  let k₀ : Fin 3 → ℝ := ![1 / 2, 0, -1 / 2]
  have hk₀_mem : k₀ ∈ pertDirSet 2 := by
    rw [mem_pertDirSet]
    refine ⟨?_, by simp [k₀, Fin.sum_univ_three]; norm_num⟩
    have hsq : lpNorm 2 k₀ ^ 2 ≤ 1 ^ 2 := by
      rw [lpNorm_two_sq]; simp [k₀, Fin.sum_univ_three]; norm_num
    nlinarith [lpNorm_nonneg 2 k₀]
  have hP0_mem : rankOneKernel Phat b₀ k₀ ∈ nonRectSet Phat 2 (1 / 10) :=
    rankOneKernel_mem_nonRectSet hPhat.hasUnitRowSums hb₀_mem hk₀_mem
  have hvb_eq : valueFn Phat b₀ π (1 / 2) = ![(1 : ℝ) / 15, 1 / 15, 1 / 15] := by
    symm
    refine valueFn_unique hPhat hπ b₀ (by norm_num) (by norm_num) ?_
    ext s; fin_cases s <;>
      simp [Phat, b₀, π, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
  have hJb : occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π b₀ = 1 / 15 := by
    rw [← returnVal_eq_dot_occMeasure, returnVal_eq_dot, hvb_eq]
    simp [μ, dotProduct, Fin.sum_univ_three]; norm_num
  have hpen_pos : 0 < dualPenalty Phat R π (1 / 2) μ b₀ k₀ := by
    rw [dualPenalty_eq, hJb, hv_eq, hvb_eq]
    simp [k₀, dotProduct, Fin.sum_univ_three]; norm_num
  have hstrict : robustReturn (nonRectSet Phat 2 (1 / 10)) R π (1 / 2) μ <
      returnVal Phat R π (1 / 2) μ := by
    have hdual := robustReturn_nonRectSet_dual (γ := 1 / 2) holderConjugate_two_two
      hPhat.hasUnitRowSums (by norm_num) hValid R hπ hμ (by norm_num) (by norm_num)
    have hcont_pen := continuousOn_dualPenalty Phat R π (1 / 2) μ
      (T := radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)
      fun ⟨b, k⟩ ⟨hb, hk⟩ ↦
        ne_of_gt (denom_pos_of_nonRect hPhat.hasUnitRowSums hb hValid hk hπ
          (by norm_num) (by norm_num))
    have hcomp_img :=
      ((isCompact_radiusBallSet 2 (1 / 10)).prod (isCompact_pertDirSet 2)).image_of_continuousOn
        hcont_pen
    have hle : dualPenalty Phat R π (1 / 2) μ b₀ k₀ ≤
        sSup ((fun bk : (Fin 3 → Fin 2 → ℝ) × (Fin 3 → ℝ) ↦
          dualPenalty Phat R π (1 / 2) μ bk.1 bk.2) ''
          (radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)) :=
      le_csSup hcomp_img.bddAbove ⟨(b₀, k₀), ⟨hb₀_mem, hk₀_mem⟩, rfl⟩
    rw [hdual]; linarith
  refine ⟨Phat, R, π, μ, hPhat, hπ, hμ, hμ_lb, hR_bnd, hValid, hstrict, fun n ↦ ?_⟩
  exact algRPE_linear_convergence_unit holderConjugate_two_two hPhat.hasUnitRowSums (by norm_num)
    hValid (fun s a ↦ (hR_bnd s a).1) (fun s a ↦ (hR_bnd s a).2) hπ hμ
    (by norm_num) (by norm_num) n

/-- **Joint non-vacuity witness for `s`-Rectangular Duality, Moreau Domination, and Algorithm 3
Global Convergence** on a non-degenerate 3-state, 2-action interior MDP (`Phat ≡ 1/3`, `γ = 1/2`,
`p = q = 2`, `β ≡ 1/10`, `μ = (1/2, 1/3, 1/6) ≥ 1/6 > 0`), with an explicit exact adversarial
oracle from `sRectSet_exists_rankOne_worstKernel`. -/
theorem witness_sRect_and_algRPG :
    ∃ (Phat : Fin 3 → Fin 2 → Fin 3 → ℝ) (β : Fin 3 → ℝ) (R π0 : Fin 3 → Fin 2 → ℝ)
      (μ : Fin 3 → ℝ) (Poracle : ℕ → (Fin 3 → Fin 2 → ℝ) → (Fin 3 → Fin 2 → Fin 3 → ℝ)),
      IsTransitionKernel Phat ∧ (∀ s, 0 < β s) ∧
      ValidUncertaintySet (sRectSet Phat 2 β) ∧
      IsPolicy π0 ∧ IsProbDist μ ∧ (∀ s, 1 / 6 ≤ μ s) ∧
      (∀ s a, |R s a| ≤ 1) ∧
      (∀ k < 4, Poracle k (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) ∈
        sRectSet Phat 2 β) ∧
      (∃ k < 4,
        optRobustReturn (sRectSet Phat 2 β) R (1 / 2) μ -
          robustReturn (sRectSet Phat 2 β) R
            (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) (1 / 2) μ ≤
          (Real.sqrt (2 * Fintype.card (Fin 3)) / ((1 - 1 / 2) * (1 / 6)) +
              (1 * Real.sqrt (Fintype.card (Fin 2)) / (1 - 1 / 2) ^ 2) / (2 * 16)) *
            Real.sqrt
              ((4 / (1 * Real.sqrt 4)) *
                  (2 * 1 / (1 - 1 / 2) +
                    16 * 1 ^ 2 * (1 * Real.sqrt (Fintype.card (Fin 2)) / (1 - 1 / 2) ^ 2) ^ 2) +
                (8 * 16 / (4 : ℕ)) * (0 / (1 - 1 / 2)))) := by
  let Phat : Fin 3 → Fin 2 → Fin 3 → ℝ := fun _ _ _ ↦ 1 / 3
  let β : Fin 3 → ℝ := fun _ ↦ 1 / 10
  let R : Fin 3 → Fin 2 → ℝ := fun s a ↦
    match s, a with
    | 0, 0 => 1
    | 0, 1 => 3 / 4
    | 1, _ => 1 / 2
    | 2, _ => 0
  let π0 : Fin 3 → Fin 2 → ℝ := fun s a ↦
    if s = 0 then (if a = 0 then 2 / 3 else 1 / 3) else (if a = 0 then 1 / 3 else 2 / 3)
  let μ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hPhat : IsTransitionKernel Phat := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [Phat], by simp [Phat]⟩
  have hβ_pos : ∀ s : Fin 3, 0 < β s := fun _ ↦ by norm_num [β]
  have hβ_nn : ∀ s : Fin 3, 0 ≤ β s := fun s ↦ (hβ_pos s).le
  have hπ0 : IsPolicy π0 := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    refine ⟨fun a ↦ by fin_cases s <;> fin_cases a <;> simp [π0] <;> norm_num, ?_⟩
    fin_cases s <;> simp [π0] <;> norm_num
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]
    exact ⟨fun s ↦ by fin_cases s <;> simp [μ],
      by simp [μ, Fin.sum_univ_three]; norm_num⟩
  have hμ_lb : ∀ s : Fin 3, (1 : ℝ) / 6 ≤ μ s := fun s ↦ by
    fin_cases s <;> simp [μ] <;> norm_num
  have hR : ∀ s a, |R s a| ≤ 1 := fun s a ↦ by
    fin_cases s <;> fin_cases a <;> simp [R] <;> norm_num
  have hValid : ValidUncertaintySet (sRectSet Phat 2 β) := by
    rw [validUncertaintySet_iff]; intro P hP
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    refine ⟨fun s' ↦ ?_, hasUnitRowSums_iff.mp (mem_sRectSet.mp hP).1 s a⟩
    have hle : |P s a s' - Phat s a s'| ≤ 1 / 10 :=
      (abs_le_lpNorm (p := 2) (fun as' : Fin 2 × Fin 3 ↦
        P s as'.1 as'.2 - Phat s as'.1 as'.2) (a, s')).trans
        ((mem_sRectSet.mp hP).2 s)
    have h2 := neg_abs_le (P s a s' - Phat s a s')
    dsimp only [Phat] at hle h2
    linarith
  -- Construct an exact worst-kernel oracle on valid policies.
  have hex : ∀ π : Fin 3 → Fin 2 → ℝ, IsPolicy π →
      ∃ P ∈ sRectSet Phat 2 β,
        returnVal P R π (1 / 2) μ = robustReturn (sRectSet Phat 2 β) R π (1 / 2) μ := by
    intro π hπ
    obtain ⟨b, _, k, _, _, _, hP_mem, hP_val, hle_all⟩ :=
      sRectSet_exists_rankOne_worstKernel holderConjugate_two_two hPhat.hasUnitRowSums hβ_nn
        hValid R hπ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨rankOneKernel Phat b k, hP_mem, ?_⟩
    rw [robustReturn_eq_sInf]
    have hlb : ∀ P ∈ sRectSet Phat 2 β,
        returnVal (rankOneKernel Phat b k) R π (1 / 2) μ ≤ returnVal P R π (1 / 2) μ := by
      intro P hP
      rw [returnVal_eq_dot, returnVal_eq_dot, hP_val]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hle_all P hP s) ((isProbDist_iff.mp hμ).1 s)
    exact le_antisymm
      (le_csInf ⟨_, rankOneKernel Phat b k, hP_mem, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hlb P hP))
      (csInf_le ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact hlb P hP⟩ ⟨rankOneKernel Phat b k, hP_mem, rfl⟩)
  classical
  let Poracle : ℕ → (Fin 3 → Fin 2 → ℝ) → (Fin 3 → Fin 2 → Fin 3 → ℝ) := fun _ π ↦
    if h : IsPolicy π then Classical.choose (hex π h) else Phat
  have hPoracle_mem : ∀ k < 4,
      Poracle k (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) ∈ sRectSet Phat 2 β := by
    intro k _
    have hk_pol := isPolicy_algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle hπ0 k
    dsimp only [Poracle]
    split_ifs with h
    · exact (Classical.choose_spec (hex _ h)).1
    · exact absurd hk_pol h
  have hPoracle_err : ∀ k < 4,
      returnVal (Poracle k (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k)) R
          (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) (1 / 2) μ -
        robustReturn (sRectSet Phat 2 β) R
          (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) (1 / 2) μ ≤
        0 * (1 / 2 : ℝ) ^ k := by
    intro k _
    have hk_pol := isPolicy_algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle hπ0 k
    have heq : returnVal (Poracle k (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k)) R
        (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) (1 / 2) μ =
        robustReturn (sRectSet Phat 2 β) R
          (algRPGSeq R (1 / 2) μ (1 / Real.sqrt 4) Poracle π0 k) (1 / 2) μ := by
      dsimp only [Poracle]
      split_ifs with h
      · exact (Classical.choose_spec (hex _ h)).2
      · exact absurd hk_pol h
    linarith
  have hL_ge : 2 * (1 / 2 : ℝ) * 1 * Fintype.card (Fin 2) / (1 - 1 / 2) ^ 3 ≤ 16 := by
    simp; norm_num
  have hconv := algRPG_global_convergence_sRect (L := 16) (δ := 1) (ε₀ := 0) (μ_min := 1 / 6)
    (T := 4) holderConjugate_two_two hPhat.hasUnitRowSums hβ_nn hValid hπ0 hμ (by norm_num) hμ_lb
    (by norm_num) (by norm_num) hR (by norm_num) (by norm_num) hL_ge (by norm_num) le_rfl
    (by norm_num) (by simpa using hPoracle_mem) (by simpa using hPoracle_err)
  refine ⟨Phat, β, R, π0, μ, Poracle, hPhat, hβ_pos, hValid, hπ0, hμ, hμ_lb, hR,
    hPoracle_mem, ?_⟩
  simpa using hconv

/-- **Concrete `Fin 3 × Fin 2` witness for the Volume Ratio bounds (`VolumeRatios`)**:
for `S = Fin 3`, `A = Fin 2`, `β = 1 / 10`, both `sa`-rectangular and `s`-rectangular volume
ratios satisfy the exponential decay bounds with strictly positive denominator volumes. -/
theorem witness_volume_ratios :
    volume (nonRectPertSet (Fin 3) (Fin 2) (1 / 10)) /
        volume (saRectPertSet (Fin 3) (Fin 2) (fun _ _ ↦ 1 / 10)) ≤
        ENNReal.ofReal (2 * ((6 / 5 : ℝ)⁻¹) ^ (3 * 2)) ∧
      volume (nonRectPertSet (Fin 3) (Fin 2) (1 / 10)) /
        volume (sRectPertSet (Fin 3) (Fin 2) (fun _ ↦ 1 / 10)) ≤
        ENNReal.ofReal (2 * ((6 / 5 : ℝ)⁻¹) ^ 3) := by
  constructor
  · simpa using volume_ratio_nonRect_saRect_le (S := Fin 3) (A := Fin 2)
      (by decide) (by norm_num : (0 : ℝ) < 1 / 10)
  · simpa using volume_ratio_nonRect_sRect_le (S := Fin 3) (A := Fin 2)
      (by decide) (by norm_num : (0 : ℝ) < 1 / 10)

/-- **Joint non-vacuity witness for `OrientedSpectralDecomp`, Spectral Approximation Theorems,
and the standing hypotheses of the refuted Proposition (`main.tex:1509–1517`)**:
a concrete non-diagonal rank-3 matrix `A : Matrix (Fin 3) (Fin 3) ℝ` with distinct eigenvalues
`(9, 4, 1)` and Helmert orthogonal eigenvectors `V` satisfying `Vᵀ V = I`, `V Vᵀ = I`, and the
exact orientation condition `‖vᵢ⁻‖₂ ≤ ‖vᵢ⁺‖₂` for all `i`, witnessing that the hypotheses of
`zeroOrder_approx_sq`, `firstOrder_bound`, `nonnegMatrixNormSq_eq_sSup_sqProj`, and
`sqProjSphere_not_convex_three` are jointly inhabited on a genuine non-degenerate 3×3 instance. -/
theorem witness_oriented_spectral_and_sqProj :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (D : OrientedSpectralDecomp A),
      D.lam 0 = 9 ∧ D.lam 1 = 4 ∧ D.lam 2 = 1 ∧
      D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1 ∧
      (∀ i : Fin 3, lpNorm 2 (negPart (D.Vᵀ i)) ≤ lpNorm 2 (posPart (D.Vᵀ i))) ∧
      D.lam 0 / 2 ≤ zeroOrderApprox (by norm_num : 0 < 3) A D.V ^ 2 ∧
      (∃ j : Fin 3, ∀ i : Fin 3,
        D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 ≤
          lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2) ∧
      nonnegMatrixNorm A ≤ Real.sqrt (D.lam 0) ∧
      D.lam 0 / 2 ≤ nonnegMatrixNormSq A := by
  let a : ℝ := 1 / Real.sqrt 3
  let b : ℝ := 1 / Real.sqrt 2
  let c : ℝ := 1 / Real.sqrt 6
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hc_pos : 0 < c := by positivity
  have ha_sq : a * a = 1 / 3 := by
    dsimp only [a]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hb_sq : b * b = 1 / 2 := by
    dsimp only [b]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hc_sq : c * c = 1 / 6 := by
    dsimp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a, b, -c;
       a, -b, -c;
       a, 0, 2 * c]
  let lam : Fin 3 → ℝ := ![9, 4, 1]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M * Vᵀ
  have horth_l : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [ha_sq, hb_sq, hc_sq]
  have horth_r : V * Vᵀ = 1 := mul_eq_one_comm.mp horth_l
  have hspec : Aᵀ * A = V * Matrix.diagonal lam * Vᵀ := by
    have hdiag : Mᵀ * M = Matrix.diagonal lam := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, lam, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    calc Aᵀ * A = (V * Mᵀ) * (M * Vᵀ) := by simp [A, Matrix.transpose_mul]
      _ = V * (Mᵀ * M) * Vᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ]
      _ = V * Matrix.diagonal lam * Vᵀ := by rw [hdiag]
  have horient : ∀ i : Fin 3, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i)) := fun i ↦ by
    rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
    apply Real.sqrt_le_sqrt
    fin_cases i
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 0 = a := by simp [V]
      have h1 : V 1 0 = a := by simp [V]
      have h2 : V 2 0 = a := by simp [V]
      simp [h0, h1, h2, max_eq_right (by linarith : -a ≤ 0), max_eq_left ha_pos.le]
      nlinarith [ha_sq]
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 1 = b := by simp [V]
      have h1 : V 1 1 = -b := by simp [V]
      have h2 : V 2 1 = 0 := by simp [V]
      simp [h0, h1, h2, max_eq_right (by linarith : -b ≤ 0), max_eq_left hb_pos.le]
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 2 = -c := by simp [V]
      have h1 : V 1 2 = -c := by simp [V]
      have h2 : V 2 2 = 2 * c := by simp [V]
      simp [h0, h1, h2, max_eq_left hc_pos.le, max_eq_right (by linarith : -c ≤ 0),
        max_eq_right (by linarith : -(2 * c) ≤ 0), max_eq_left (by linarith : 0 ≤ 2 * c)]
      nlinarith [hc_sq]
  let D : OrientedSpectralDecomp A := {
    V := V
    lam := lam
    orth_left := horth_l
    orth_right := horth_r
    spectral := hspec
    lam_antitone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢; norm_num
    lam_nonneg := fun i ↦ by fin_cases i <;> simp [lam]
    oriented := horient
  }
  have hup := nonnegMatrixNorm_le_sqrt_top_eig (by norm_num : 0 < 3) D
  have hzo := zeroOrder_approx_sq (by norm_num : 0 < 3) D
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 3 ↦ D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2) Finset.univ_nonempty
  have hfo := firstOrder_bound (by norm_num : 0 < 3) D (fun i ↦ hj i (Finset.mem_univ i))
  refine ⟨A, D, rfl, rfl, rfl, horth_l, horth_r, horient, hzo.2.1, ⟨j, hfo.1⟩, hup, ?_⟩
  exact le_trans hfo.2.1 (by
    rw [nonnegMatrixNormSq_eq_sq]
    exact pow_le_pow_left₀ (lpNorm_nonneg 2 _)
      (lpNorm_mulVec_le_nonnegMatrixNorm A (projUnit_mem_nonnegUnitBall _)) 2)

end

end Papers.arxiv_2502_09432
