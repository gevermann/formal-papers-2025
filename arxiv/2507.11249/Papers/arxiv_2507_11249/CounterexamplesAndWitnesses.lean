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

public import Papers.arxiv_2507_11249.Algorithm

import Papers.arxiv_2507_11249.ConvexityAndKKT

/-!
# Source-Errata Counterexamples and Concrete Regime Witnesses (`§§3–4`)

This module formalizes standalone counterexamples on genuine matrices and observation vectors for
`README.md#formalization-notes`, together with concrete intended-domain non-vacuity witnesses
inhabiting all four GRV-ML regimes of Section 3 / Section 4 of Ruohai Guo, Jiang Zhu, Xing Jiang,
and Fengzhong Qu, *"Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
Linear Regression with Gaussian Model Uncertainty"*, `arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.counterexample_prop2_no_root_when_min_mode_zero`: concrete `3 × 2`
  full-column-rank counterexample (`R = N = 2`, `y ≠ 0`, `ỹ ≠ 0`, `S = 5 / 8 > 0`, `ỹ_2 = 0`)
  where `dualResidualG ... ν > 0` for all `ν > -λ_2^2 / (2 σ_e^2)` (so `g(ν) = 0` has no root in
  `(-λ_2^2 / (2 σ_e^2), M / 2]`) and two distinct global MLEs exist.
* `Papers.arxiv_2507_11249.counterexample_eta_pos_when_prefix_mode_zero`: concrete `2 × 2`
  rank-1 counterexample (`y ≠ 0`, `ỹ ≠ 0`, `ỹ_0 = 0`, `S = 7 / 8 > 0`) where no `(ν, η)` satisfies
  `IsInteriorKKT` and every `IsGeneralKKT` multiplier has `ν = 0` and `η_0 = 1 / 2 > 0`.
* `Papers.arxiv_2507_11249.counterexample_line591_g0_neg_when_nu_pos`: concrete `1 × 2`
  rank-1 counterexample (`y ≠ 0`, `ỹ ≠ 0`, `H.rank < 2`) with a strictly positive secular root
  `ν* ∈ (0, 1 / 2]` and `IsInteriorKKT`, where `g(0) < 0` and `¬ (0 < g(0))` (refuting the
  `g(0) > 0` sign typo at `main_SP.tex`, line 591).
* `Papers.arxiv_2507_11249.witness_regime1_rank_lt_thresholdS_pos`,
  `Papers.arxiv_2507_11249.witness_regime2_rank_lt_thresholdS_neg`,
  `Papers.arxiv_2507_11249.witness_regime3_rank_eq_thresholdS_zero`,
  `Papers.arxiv_2507_11249.witness_regime4_rank_eq_thresholdS_nonzero`: concrete intended-domain
  witnesses inhabiting all four GRV-ML regimes with `IsInteriorKKT`.

## Source correspondence

* `main_SP.tex`, Section 4, Subsection 4.2
  (`\label{Example1}`–`\label{Example5}`, lines 734–860):
  `witness_regime1_rank_lt_thresholdS_pos`, `witness_regime2_rank_lt_thresholdS_neg`,
  `witness_regime3_rank_eq_thresholdS_zero`, `witness_regime4_rank_eq_thresholdS_nonzero`.

## Formalization Notes

See `README.md#formalization-notes` for:
1. `counterexample_prop2_no_root_when_min_mode_zero` (Proposition `\label{prop2}` and
   Algorithm 1 Step 27 `\label{stepcase4}` when `ỹ_R = 0` despite `ỹ ≠ 0` and `R = N`);
2. `counterexample_eta_pos_when_prefix_mode_zero` (Eqs. `\label{etaj0}` and `\label{etaj0wi0}`
   when `ỹ_j = 0` on a prefix mode while `ỹ ≠ 0`);
3. `counterexample_line591_g0_neg_when_nu_pos` (sign of `g(0)` when `ν* > 0`, `main_SP.tex`,
   line 591).
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix
open scoped BigOperators

/-! ### 1. Compiling Counterexamples for `README.md#formalization-notes` (`§§3.1–3.2`, Algorithm
1) -/

private lemma isFullSVD_one_sigma {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {s : Fin (min M N) → ℝ} (hs_nn : ∀ k, 0 ≤ s k) (hs_anti : Antitone s)
    (hH : H = (⟨1, s, 1⟩ : Matrix.FullSVD M N).sigmaMatrix) :
    (⟨1, s, 1⟩ : Matrix.FullSVD M N).IsFullSVD H := by
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨one_mem _, one_mem _, hs_nn, hs_anti, ?_⟩
  rw [hH, Matrix.FullSVD.eval_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma rotVec_one {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    rotVec (1 : Matrix (Fin K) (Fin K) ℝ) v = v.ofLp := by
  rw [rotVec_def, Matrix.transpose_one, Matrix.one_mulVec]

private lemma unrotVec_one {K : ℕ} (v : Fin K → ℝ) :
    unrotVec (1 : Matrix (Fin K) (Fin K) ℝ) v = WithLp.toLp 2 v := by
  rw [unrotVec_def, Matrix.one_mulVec]

private lemma rank_eq_card_pos_of_isFullSVD {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) :
    H.rank = (Finset.univ.filter fun i : Fin (min M N) ↦ 0 < D.s i).card := by
  have hc := hD.toOrderedThinSVD.card_pos_eq_rank
  rw [Matrix.FullSVD.toThin_s] at hc
  exact hc.symm

/-- **Counterexample 1 (`README.md#formalization-notes` — Proposition 2 & Algorithm 1 Step 27 when
`ỹ_R = 0`)**:
on `M = 3`, `N = 2`, `H = diag(2, 1)` (`R = H.rank = 2 = N`), `y = [2, 0, 4]ᵀ ≠ 0`, and
`σ_e^2 = σ_ε^2 = 1`:
1. `D = ⟨1, ![2, 1], 1⟩` is a full SVD of `H` with `H.rank = 2 = N`, `ỹ = [2, 0, 4]ᵀ ≠ 0`,
   `tailNormSq 2 ỹ = 16 > 0`, and `thresholdS = 5 / 8 > 0` (entering Step 26–28 of Algorithm 1).
2. For every `ν > -λ_2^2 / (2 σ_e^2) = -1 / 2` (in particular on the entire Proposition 2 interval
   `(-1 / 2, 3 / 2]` and the Step 27 interval `(-1 / 2, 0)`), `dualResidualG ... ν > 0`, so
   `g(ν) = 0` has **no** root above the pole `-1 / 2`.
3. `x̂_+ = [4 / 3, 4 / 3]ᵀ` and `x̂_- = [4 / 3, -4 / 3]ᵀ` are **two distinct global MLEs**, showing
   that when `ỹ_R = 0`, the full-column-rank MLE need neither be unique nor take the single
   Tikhonov form `(Hᵀ H + 2 ν* σ_e^2 I)⁻¹ Hᵀ y` with `ν* > -λ_R^2 / (2 σ_e^2)`. -/
theorem counterexample_prop2_no_root_when_min_mode_zero :
    let H : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let D : Matrix.FullSVD 3 2 := ⟨1, ![2, 1], 1⟩
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 4]
    let hRM : (2 : ℕ) ≤ 3 := by decide
    let lam : Fin 2 → ℝ := ![2, 1]
    let xHatPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 3, 4 / 3]
    let xHatNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 3, -4 / 3]
    y ≠ 0 ∧
      rotVec D.U y ≠ 0 ∧
      D.IsFullSVD H ∧
      H.rank = 2 ∧
      tailNormSq 2 (rotVec D.U y) = 16 ∧
      thresholdS hRM lam (rotVec D.U y) 1 1 = 5 / 8 ∧
      0 < thresholdS hRM lam (rotVec D.U y) 1 1 ∧
      (∀ ν : ℝ, -(1 : ℝ) ^ 2 / (2 * 1) < ν →
        0 < dualResidualG hRM lam (rotVec D.U y) 1 1 ν) ∧
      (¬ ∃ ν ∈ Set.Ioc (-(1 : ℝ) ^ 2 / (2 * 1)) ((3 : ℝ) / 2),
        dualResidualG hRM lam (rotVec D.U y) 1 1 ν = 0) ∧
      xHatPos ≠ xHatNeg ∧
      IsMLE H y 1 1 xHatPos ∧
      IsMLE H y 1 1 xHatNeg := by
  intro H D y hRM lam xHatPos xHatNeg
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    norm_num [y] at h
  have hrot : rotVec D.U y = ![2, 0, 4] := by
    dsimp only [D, y]
    rw [rotVec_one, WithLp.ofLp_toLp]
  have hrot_ne : rotVec D.U y ≠ 0 := by
    rw [hrot]
    intro h0
    have h := congrFun h0 0
    norm_num at h
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k <;> norm_num) hanti ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 2 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 3 2) ↦ 0 < D.s i) = Finset.univ := by
      ext k
      fin_cases k <;> simp [D]
    rw [hfilt]
    decide
  have htail : tailNormSq 2 (rotVec D.U y) = 16 := by
    rw [hrot, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ (i : ℕ)) = {2} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]
    norm_num
  have hS : thresholdS hRM lam (rotVec D.U y) 1 1 = 5 / 8 := by
    rw [thresholdS_def, htail, hrot, Fin.sum_univ_two]
    norm_num [lam]
  have hg_pos : ∀ ν : ℝ, -(1 : ℝ) ^ 2 / (2 * 1) < ν →
      0 < dualResidualG hRM lam (rotVec D.U y) 1 1 ν := by
    intro ν hν
    rw [hrot, dualResidualG_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have htail16 : tailNormSq 2 (![2, 0, 4] : Fin 3 → ℝ) = 16 := by
      rw [← hrot]; exact htail
    have hc0 : Fin.castLE hRM 0 = 0 := rfl
    have hc1 : Fin.castLE hRM 1 = 1 := rfl
    rw [htail16, hc0, hc1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    push_cast
    have ht : 0 < ν + 1 / 2 := by linarith
    have hd : 0 < 4 + 2 * ν := by linarith
    have hd2 : 2 + ν ≠ 0 := by linarith
    have hid :
        (2 ^ 2 * ν * 1 / (2 ^ 2 + 2 * ν * 1) + 0 ^ 2 * ν * 1 / (1 ^ 2 + 2 * ν * 1)) +
          1 / 2 * 16 -
          3 / 2 * ((1 * 2 ^ 2 * 2 ^ 2 / (2 ^ 2 + 2 * ν * 1) ^ 2 +
            1 * 0 ^ 2 * 1 ^ 2 / (1 ^ 2 + 2 * ν * 1) ^ 2) + 1) + ν * 1 =
        8 / 3 +
          (16 * (ν + 1 / 2) * (3 + 2 * (ν + 1 / 2)) +
            8 * (12 * (ν + 1 / 2) + 4 * (ν + 1 / 2) ^ 2) +
            3 * (ν + 1 / 2) * (3 + 2 * (ν + 1 / 2)) ^ 2) /
          (3 * (4 + 2 * ν) ^ 2) := by
      field_simp [hd.ne', hd2]
      ring
    rw [hid]
    positivity
  have hno_root : ¬ ∃ ν ∈ Set.Ioc (-(1 : ℝ) ^ 2 / (2 * 1)) ((3 : ℝ) / 2),
      dualResidualG hRM lam (rotVec D.U y) 1 1 ν = 0 := by
    rintro ⟨ν, hmem, hzero⟩
    exact (hg_pos ν hmem.1).ne' hzero
  have hne_hat : xHatPos ≠ xHatNeg := by
    intro heq
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    norm_num [xHatPos, xHatNeg] at h
  have hfilt_crit : (Finset.univ.filter fun j : Fin 2 ↦ lam ⟨1, by decide⟩ < lam j) = {0} := by
    ext j; fin_cases j <;> simp [lam]
  have htail16 : tailNormSq 2 (![2, 0, 4] : Fin 3 → ℝ) = 16 := by rw [← hrot]; exact htail
  have hcrit_nn : 0 ≤ dualResidualGCrit hRM (by decide : 0 < 2) lam (rotVec D.U y) 1 1 := by
    rw [hrot, dualResidualGCrit_def]
    dsimp only
    rw [hfilt_crit, htail16, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [lam]
  have hKKT_crit := isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg hRM (le_refl 2)
    (by decide : 0 < 2) rfl (by decide : 1 ≤ 3) zero_lt_one zero_lt_one hanti
    (fun j ↦ by fin_cases j <;> norm_num [lam])
    (fun j hj ↦ by
      fin_cases j
      · norm_num [lam] at hj
      · rw [hrot]; rfl)
    hcrit_nn
  have hopt_crit := isLiftedOptimal_of_isGeneralKKT
    (fun j ↦ by fin_cases j <;> norm_num [lam]) hKKT_crit
  have hz_crit : boundaryCritZ hRM (by decide : 0 < 2) lam (rotVec D.U y) 1 1 = 9 / 41 := by
    rw [hrot, boundaryCritZ_def]
    dsimp only
    rw [hfilt_crit, htail16, Finset.sum_singleton]
    norm_num [lam]
  have hw_crit :
      boundaryCritW (N := 2) hRM (by decide : 0 < 2) lam (rotVec D.U y) 1 1 = ![16 / 41, 16 / 41] :=
    by
      funext i
      rw [boundaryCritW_def, hz_crit, hrot]
      dsimp only
      fin_cases i
      · simp [lam]; norm_num
      · simp only [Fin.isValue, Nat.one_lt_ofNat, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
          hfilt_crit, Finset.sum_singleton]
        norm_num [lam]
  have hrec_pos :
      unrotVec D.V
        (recoverRotXFromLifted hRM (rotVec D.U y) (fun _ ↦ 1)
          (boundaryCritW hRM (by decide : 0 < 2) lam (rotVec D.U y) 1 1)
          (boundaryCritZ hRM (by decide : 0 < 2) lam (rotVec D.U y) 1 1)) = xHatPos := by
    dsimp only [D, xHatPos]
    rw [unrotVec_one, hw_crit, hz_crit, hrot]
    congr 1
    funext i
    rw [recoverRotXFromLifted_def]
    have hdiv : (16 : ℝ) / 41 / (9 / 41) = (4 / 3) ^ 2 := by norm_num
    fin_cases i <;> simp [realSign_def, hdiv, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  have hmle_pos : IsMLE H y 1 1 xHatPos := by
    rw [← hrec_pos]
    exact isMLE_recoverRotXFromLifted_of_isLiftedOptimal hD hRM (le_refl 2)
      (fun k hk ↦ absurd k.2 (by omega)) y zero_le_one zero_lt_one hopt_crit
      (fun _ _ ↦ one_pow 2)
  have hmle_neg : IsMLE H y 1 1 xHatNeg := by
    have hobj_eq : mleNegLogLikelihood H y 1 1 xHatNeg = mleNegLogLikelihood H y 1 1 xHatPos := by
      rw [mleNegLogLikelihood_eq_rotatedMleObj hD hRM (le_refl 2)
          (fun k hk ↦ absurd k.2 (by omega)),
        mleNegLogLikelihood_eq_rotatedMleObj hD hRM (le_refl 2)
          (fun k hk ↦ absurd k.2 (by omega))]
      have hrot_pos : rotVec D.V xHatPos = ![4 / 3, 4 / 3] := by
        dsimp only [D, xHatPos]; rw [rotVec_one, WithLp.ofLp_toLp]
      have hrot_neg : rotVec D.V xHatNeg = ![4 / 3, -4 / 3] := by
        dsimp only [D, xHatNeg]; rw [rotVec_one, WithLp.ofLp_toLp]
      rw [hrot_pos, hrot_neg, hrot, rotatedMleObj_def, rotatedMleObj_def]
      simp only [Fin.sum_univ_two]
      norm_num [D]
    rw [isMLE_iff] at hmle_pos ⊢
    intro x
    rw [hobj_eq]
    exact hmle_pos x
  exact ⟨hy_ne, hrot_ne, hD, hrank, htail, hS, by linarith, hg_pos, hno_root, hne_hat, hmle_pos,
    hmle_neg⟩

/-- **Counterexample 2 (`README.md#formalization-notes` — Dual multiplier `η_j > 0` when
`ỹ_j = 0`)**:
on `M = 2`, `N = 2`, `H = diag(1, 0)` (`R = H.rank = 1 < N = 2`), `y = [0, 4]ᵀ ≠ 0`, and
`σ_e^2 = σ_ε^2 = 1`:
1. `D = ⟨1, ![1, 0], 1⟩` is a full SVD of `H` with `H.rank = 1 < 2`, `ỹ = [0, 4]ᵀ ≠ 0`,
   `ỹ_0 = 0`, `tailNormSq 1 ỹ = 16 > 0`, and `thresholdS = 7 / 8 > 0`.
2. `(w*, z*) = ([0, 7 / 8]ᵀ, 1 / 8)` is the unique optimal lifted solution (`IsLiftedOptimal`), and
   no `(ν, η)` satisfies `IsInteriorKKT` at `(w*, z*)` because `w*_0 = 0`.
3. Every `IsGeneralKKT` multiplier `(ν, η)` at `(w*, z*)` satisfies `ν = 0` and `η_0 = 1 / 2 > 0`
   (`η_0 ≠ 0`, refuting `η_j = 0` in Eq. `\label{etaj0}` / Eq. `\label{etaj0wi0}`), while the
   primal formulas `w*_0 = (ỹ_0^2 / λ_0^2) z* = 0` and `x̃*_0 = ỹ_0 / λ_0 = 0` remain valid. -/
theorem counterexample_eta_pos_when_prefix_mode_zero :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let D : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
    let hRM : (1 : ℕ) ≤ 2 := by decide
    let hRN : (1 : ℕ) ≤ 2 := by decide
    let lam : Fin 1 → ℝ := ![1]
    let wStar : Fin 2 → ℝ := ![0, 7 / 8]
    let zStar : ℝ := 1 / 8
    y ≠ 0 ∧
      rotVec D.U y ≠ 0 ∧
      rotVec D.U y 0 = 0 ∧
      D.IsFullSVD H ∧
      H.rank = 1 ∧
      tailNormSq 1 (rotVec D.U y) = 16 ∧
      thresholdS hRM lam (rotVec D.U y) 1 1 = 7 / 8 ∧
      IsLiftedOptimal hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ∧
      (∀ w z, IsLiftedOptimal hRM hRN lam (rotVec D.U y) 1 1 w z → w = wStar ∧ z = zStar) ∧
      (¬ ∃ ν η, IsInteriorKKT hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ν η) ∧
      (∀ ν η, IsGeneralKKT hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ν η →
        ν = 0 ∧ η 0 = 1 / 2 ∧ η 0 ≠ 0) ∧
      wStar 0 = (rotVec D.U y 0 ^ 2 / lam 0 ^ 2) * zStar ∧
      reconstructRotXNuZero hRM lam (rotVec D.U y) wStar (fun _ ↦ 1) zStar 0 =
        rotVec D.U y 0 / lam 0 ∧
      IsMLE H y 1 1
        (unrotVec D.V (reconstructRotXNuZero hRM lam (rotVec D.U y) wStar (fun _ ↦ 1) zStar)) := by
  intro H D y hRM hRN lam wStar zStar
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    norm_num [y] at h
  have hrot : rotVec D.U y = ![0, 4] := by
    dsimp only [D, y]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hrot_ne : rotVec D.U y ≠ 0 := by
    rw [hrot]; intro h0; have h := congrFun h0 1; norm_num at h
  have hrot0 : rotVec D.U y 0 = 0 := by rw [hrot]; rfl
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 1 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.s i) = {⟨0, by decide⟩} := by
      ext k; fin_cases k <;> simp [D]
    rw [hfilt]; decide
  have htail : tailNormSq 1 (rotVec D.U y) = 16 := by
    rw [hrot, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]; norm_num
  have hS : thresholdS hRM lam (rotVec D.U y) 1 1 = 7 / 8 := by
    rw [thresholdS_def, htail, hrot, Fin.sum_univ_one]
    norm_num [lam]
  have hlam : ∀ j : Fin 1, 0 < lam j := fun j ↦ by fin_cases j; norm_num [lam]
  have hwTail_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)), wStar i =
        thresholdS hRM lam (rotVec D.U y) 1 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton, hS]
    norm_num [wStar]
  have hKKT0 :
      IsGeneralKKT hRM hRN lam (rotVec D.U y) 1 1
        (nuZeroW hRM lam (rotVec D.U y) wStar ((2 : ℝ) / tailNormSq 1 (rotVec D.U y)))
        ((2 : ℝ) / tailNormSq 1 (rotVec D.U y)) 0 (nuZeroEta hRM lam (rotVec D.U y)) :=
    isGeneralKKT_nu_zero_of_tail_sum hRM hRN (by decide : 1 ≤ 2) zero_lt_one hlam
      (by linarith [htail] : 0 < tailNormSq 1 (rotVec D.U y))
      (fun i _ ↦ by fin_cases i <;> norm_num [wStar]) hwTail_sum
  have hwStar_eq : nuZeroW hRM lam (rotVec D.U y) wStar ((2 : ℝ) / tailNormSq 1 (rotVec D.U y)) =
      wStar := by
    rw [htail, hrot]
    funext i; fin_cases i <;> simp [nuZeroW_def, wStar]
  have hzStar_eq : (2 : ℝ) / tailNormSq 1 (rotVec D.U y) = zStar := by
    rw [htail]; norm_num [zStar]
  rw [hwStar_eq, hzStar_eq] at hKKT0
  have hopt : IsLiftedOptimal hRM hRN lam (rotVec D.U y) 1 1 wStar zStar :=
    isLiftedOptimal_of_isGeneralKKT (fun j ↦ (hlam j).le) hKKT0
  have huniq_opt : ∀ w z, IsLiftedOptimal hRM hRN lam (rotVec D.U y) 1 1 w z →
      w = wStar ∧ z = zStar := by
    intro w z hwz
    obtain ⟨ν, η, hKKT⟩ := exists_isGeneralKKT_of_isLiftedOptimal hlam zero_lt_one zero_lt_one hwz
    have hν_nn : 0 ≤ ν := nu_nonneg_of_rank_lt zero_lt_one (by decide : 1 < 2) hKKT
    have hν0 : ν = 0 := by
      by_contra hν_ne
      have hν_pos : 0 < ν := lt_of_le_of_ne hν_nn (Ne.symm hν_ne)
      have hdenom : ∀ j : Fin 1, 0 < lam j ^ 2 + 2 * ν * 1 := fun j ↦ by
        have hlj := hlam j; positivity
      have hroot := (kkt_nu_nonzero_characterization zero_lt_one zero_lt_one hlam hν_ne hdenom
        hKKT).2.2.2
      have hg0_pos : 0 < dualResidualG hRM lam (rotVec D.U y) 1 1 0 :=
        (thresholdS_sign_iff_dualResidualG_zero hRM (fun j ↦ (hlam j).ne')
          (by linarith [htail]) zero_lt_one).1.mp (by linarith [hS])
      have hmono := strictMonoOn_dualResidualG hRM lam (rotVec D.U y) zero_le_one zero_lt_one
      have h0_mem : (0 : ℝ) ∈ {x : ℝ | ∀ j : Fin 1, 0 < lam j ^ 2 + 2 * x * 1} := fun j ↦ by
        have hlj := hlam j; positivity
      have hlt := hmono h0_mem hdenom hν_pos
      linarith
    subst hν0
    have hchar := kkt_nu_zero_characterization (by decide : 1 ≤ 2) zero_lt_one hlam hKKT
    have hz_eq : z = zStar := hchar.2.2.2.1.trans hzStar_eq
    have hw0_eq : w 0 = 0 := by
      have hw0 := hchar.2.2.2.2.1 0
      rw [htail, hrot] at hw0
      simpa using hw0
    have hw1_eq : w 1 = 7 / 8 := by
      have hsum := hchar.2.2.2.2.2.2.1
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} := by
        ext i; fin_cases i <;> decide
      rw [hfilt, Finset.sum_singleton, hS] at hsum
      exact hsum
    refine ⟨?_, hz_eq⟩
    funext i; fin_cases i
    · simpa [wStar] using hw0_eq
    · simpa [wStar] using hw1_eq
  have hno_int : ¬ ∃ ν η, IsInteriorKKT hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ν η := by
    rintro ⟨ν, η, hint⟩
    have hw0_pos := ((isInteriorKKT_def hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ν η).mp
      hint).2.1 0
    norm_num [wStar] at hw0_pos
  have hgen_mult : ∀ ν η, IsGeneralKKT hRM hRN lam (rotVec D.U y) 1 1 wStar zStar ν η →
      ν = 0 ∧ η 0 = 1 / 2 ∧ η 0 ≠ 0 := by
    intro ν η hKKT
    obtain ⟨hη1, hcomp1⟩ := eta_tail_eq hKKT (show 1 ≤ ((1 : Fin 2) : ℕ) by decide)
    have hη1_zero : η 1 = 0 := by
      norm_num [wStar] at hcomp1
      exact hcomp1
    have hν0 : ν = 0 := by linarith [hη1, hη1_zero]
    subst hν0
    have hη0_eq := (kkt_nu_zero_prefix_mode hlam hKKT 0).1.2 hrot0
    have hη0 : η 0 = 1 / 2 := by
      have h := hη0_eq.2
      norm_num [lam] at h
      exact h
    exact ⟨rfl, hη0, by linarith⟩
  have hw0_primal : wStar 0 = (rotVec D.U y 0 ^ 2 / lam 0 ^ 2) * zStar := by
    rw [hrot0]; norm_num [wStar]
  have hx0_primal :
      reconstructRotXNuZero hRM lam (rotVec D.U y) wStar (fun _ ↦ 1) zStar 0 =
        rotVec D.U y 0 / lam 0 := by
    rw [reconstructRotXNuZero_def]
    simp
  have hmle :
      IsMLE H y 1 1
        (unrotVec D.V (reconstructRotXNuZero hRM lam (rotVec D.U y) wStar (fun _ ↦ 1) zStar)) := by
    have hrec := recoverRotXFromLifted_nuZeroW hRM (rotVec D.U y) wStar (fun _ : Fin 2 ↦ (1 : ℝ))
      hlam (by norm_num [zStar] : 0 < zStar)
    have hnw : nuZeroW hRM lam (rotVec D.U y) wStar zStar = wStar := by
      rw [← hzStar_eq]; exact hwStar_eq
    rw [hnw] at hrec
    rw [← hrec]
    have hlam_s : lam = fun j : Fin 1 ↦
        D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩ := by
      funext j; fin_cases j; rfl
    have hopt' := hopt
    rw [hlam_s] at hopt'
    exact isMLE_recoverRotXFromLifted_of_isLiftedOptimal hD hRM hRN
      (fun k hk ↦ by fin_cases k <;> simp [D] at hk ⊢) y zero_le_one zero_lt_one hopt'
      (fun _ _ ↦ one_pow 2)
  exact ⟨hy_ne, hrot_ne, hrot0, hD, hrank, htail, hS, hopt, huniq_opt, hno_int, hgen_mult,
    hw0_primal, hx0_primal, hmle⟩

/-! ### 2. Concrete Non-Vacuity Witnesses for All Four GRV-ML Regimes (`§4`, Examples 1–5) -/

/-- **Regime 1 Witness (`R < N` and `0 < S`, matching `§4.2` Example 1)**:
on `M = 3`, `N = 2`, `H = diag(1, 0)` (`R = H.rank = 1 < N = 2`), `y = [1, 0, 4]ᵀ` (active prefix
mode `ỹ_0 = 1 ≠ 0`), and `σ_e^2 = σ_ε^2 = 1`, we have `0 < tailNormSq`, `0 < thresholdS`, an
interior KKT solution with `ν = 0, η = 0`, and two distinct global MLEs. -/
theorem witness_regime1_rank_lt_thresholdS_pos :
    let H : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let D : Matrix.FullSVD 3 2 := ⟨1, ![1, 0], 1⟩
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 4]
    D.IsFullSVD H ∧
      ∃ hRN_lt : H.rank < 2,
        let hRM : H.rank ≤ 3 := (le_min_iff.mp (rank_le_min H)).1
        (∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0) ∧
        0 < tailNormSq H.rank (rotVec D.U y) ∧
        0 < thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 ∧
        (∃ wStar zStar,
          IsInteriorKKT hRM hRN_lt.le (svdRankLam H D) (rotVec D.U y) 1 1 wStar zStar 0 0) ∧
        ∃ xHat₁ xHat₂ : EuclideanSpace ℝ (Fin 2),
          IsMLE H y 1 1 xHat₁ ∧ IsMLE H y 1 1 xHat₂ ∧ xHat₁ ≠ xHat₂ := by
  intro H D y
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 1 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 3 2) ↦ 0 < D.s i) = {⟨0, by decide⟩} := by
      ext k; fin_cases k <;> simp [D]
    rw [hfilt]; decide
  have hRN_lt : H.rank < 2 := by omega
  let hRM : H.rank ≤ 3 := (le_min_iff.mp (rank_le_min H)).1
  have hrot : rotVec D.U y = ![1, 0, 4] := by
    dsimp only [D, y]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hy_ne : ∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0 := by
    intro j
    have hj0 : (j : ℕ) = 0 := by omega
    have hcj : Fin.castLE hRM j = 0 := Fin.ext hj0
    rw [hrot, hcj]; norm_num
  have htail : tailNormSq H.rank (rotVec D.U y) = 16 := by
    rw [hrank, hrot, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (i : ℕ)) = {1, 2} := by
      ext i; fin_cases i <;> decide
    rw [hfilt]; norm_num
  have hsum_lam :
      (∑ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ^ 2 / svdRankLam H D j ^ 2) = 1 := by
    let e : Fin 1 ≃ Fin H.rank := finCongr hrank.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one]
    have hcj : Fin.castLE hRM (e 0) = 0 := rfl
    have hlj : svdRankLam H D (e 0) = 1 := by rw [svdRankLam_apply]; rfl
    rw [hrot, hcj, hlj]; norm_num
  have hS : thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 = 5 / 8 := by
    rw [thresholdS_def, hsum_lam, htail]; norm_num
  have htail_pos : 0 < tailNormSq H.rank (rotVec D.U y) := by linarith
  have hS_pos : 0 < thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 := by linarith
  let wTail : Fin 2 → ℝ := ![0, 5 / 8]
  have hw_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ H.rank ≤ (i : ℕ)), wTail i =
        thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 := by
    rw [hS]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ H.rank ≤ (i : ℕ)) = {1} := by
      rw [hrank]; ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]; norm_num [wTail]
  have hint := isInteriorKKT_nu_zero_of_tail_sum hRM hRN_lt.le (by decide : 1 ≤ 3) zero_lt_one
    (svdRankLam_pos hD) htail_pos hy_ne (fun i _ ↦ by fin_cases i <;> norm_num [wTail]) hw_sum
  obtain ⟨hPos, hNeg, hne⟩ := grvML_case1_exists_distinct_isMLE (by decide : 1 ≤ 3) hD hRM hRN_lt
    y zero_lt_one zero_lt_one htail_pos hS_pos
  exact ⟨hD, hRN_lt, hy_ne, htail_pos, hS_pos, ⟨_, _, hint⟩, _, _, hPos, hNeg, hne⟩

/-- **Regime 2 Witness (`R < N` and `tailNormSq = 0` / `g(0) < 0`, matching `§4.2` Example 3)**:
underdetermined `M = 1 < N = 2` with `H = [1, 0]` (`R = H.rank = 1 < 2`), `y = [2]`
(`ỹ_0 = 2 ≠ 0`), and `σ_e^2 = σ_ε^2 = 1`, exhibiting `tailNormSq = 0`, `g(0) < 0`, a unique secular
root `ν* ∈ (0, 1 / 2]`, `IsInteriorKKT`, and global MLE optimality. -/
theorem witness_regime2_rank_lt_thresholdS_neg :
    let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let D : Matrix.FullSVD 1 2 := ⟨1, ![1], 1⟩
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    D.IsFullSVD H ∧
      ∃ hRN_lt : H.rank < 2,
        let hRM : H.rank ≤ 1 := (le_min_iff.mp (rank_le_min H)).1
        (∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0) ∧
        tailNormSq H.rank (rotVec D.U y) = 0 ∧
        dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 0 < 0 ∧
        ∃! νStar : ℝ, νStar ∈ Set.Ioc 0 ((1 : ℝ) / 2) ∧
          dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 νStar = 0 ∧
          (∃ wStar zStar ηStar,
            IsInteriorKKT hRM hRN_lt.le (svdRankLam H D) (rotVec D.U y) 1 1
              wStar zStar νStar ηStar) ∧
          IsMLE H y 1 1
            (unrotVec D.V
              (reconstructRotXNuNonzero hRM (svdRankLam H D) (rotVec D.U y) 1 νStar)) := by
  intro H D y
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k; norm_num)
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp) ?_
    ext i j; fin_cases i; fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 1 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 1 2) ↦ 0 < D.s i) = {⟨0, by decide⟩} := by
      ext k; fin_cases k; simp [D]
    rw [hfilt]; decide
  have hRN_lt : H.rank < 2 := by omega
  let hRM : H.rank ≤ 1 := (le_min_iff.mp (rank_le_min H)).1
  have hrot : rotVec D.U y = ![2] := by
    dsimp only [D, y]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hy_ne : ∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0 := by
    intro j
    have hj2 := j.2
    have hcj : Fin.castLE hRM j = 0 := Fin.ext (by omega)
    rw [hrot, hcj]; norm_num
  have htail : tailNormSq H.rank (rotVec D.U y) = 0 :=
    tailNormSq_of_le (by omega) _
  obtain ⟨hg0, ⟨νStar, ⟨hmem, hroot⟩, huniq⟩, hmle_fn⟩ :=
    grvML_case2_existsUnique_nu_and_isMLE (le_refl 1) hD hRM hRN_lt y zero_lt_one zero_lt_one
      (Or.inl htail)
  have hdenom : ∀ j : Fin H.rank, 0 < svdRankLam H D j ^ 2 + 2 * νStar * 1 := fun j ↦ by
    have hlj := svdRankLam_pos hD j
    have hν := hmem.1
    positivity
  have hint := isInteriorKKT_of_dualResidualG_eq_zero hRM hRN_lt.le zero_lt_one zero_lt_one
    (svdRankLam_pos hD) hdenom hy_ne hroot (Or.inr hmem.1.le)
  refine ⟨hD, hRN_lt, hy_ne, htail, hg0, νStar,
    ⟨by simpa using hmem, hroot, ⟨_, _, _, hint⟩, hmle_fn νStar hmem hroot⟩,
    fun ν' ⟨hmem', hroot', _, _⟩ ↦ huniq ν' ⟨by simpa using hmem', hroot'⟩⟩

/-- **Counterexample 3 (`README.md#formalization-notes` — Sign of `g(0)` when `ν* > 0`,
`main_SP.tex`, line 591)**:
on `M = 1`, `N = 2`, `H = [1, 0]` (`R = H.rank = 1 < N = 2`), `y = [2] ≠ 0`, and
`σ_e^2 = σ_ε^2 = 1`:
1. `D = ⟨1, ![1], 1⟩` is a full SVD of `H` with `y ≠ 0`, `ỹ = [2] ≠ 0`, and `H.rank < 2`.
2. There exists a strictly positive root `ν* ∈ (0, 1 / 2]` of `g(ν*) = 0` admitting an interior
   KKT solution (`IsInteriorKKT`).
3. By strict monotonicity (`dualResidualG_zero_neg_of_root_pos`), `g(0) < 0` and hence
   `¬ (0 < g(0))`, refuting the sign typo `g(0) > 0` at `main_SP.tex` line 591. -/
theorem counterexample_line591_g0_neg_when_nu_pos :
    let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let D : Matrix.FullSVD 1 2 := ⟨1, ![1], 1⟩
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    y ≠ 0 ∧
      rotVec D.U y ≠ 0 ∧
      D.IsFullSVD H ∧
      ∃ hRN_lt : H.rank < 2,
        let hRM : H.rank ≤ 1 := (le_min_iff.mp (rank_le_min H)).1
        ∃ νStar : ℝ,
          0 < νStar ∧
          νStar ≤ (1 : ℝ) / 2 ∧
          dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 νStar = 0 ∧
          (∃ wStar zStar ηStar,
            IsInteriorKKT hRM hRN_lt.le (svdRankLam H D) (rotVec D.U y) 1 1
              wStar zStar νStar ηStar) ∧
          dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 0 < 0 ∧
          ¬ (0 < dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 0) := by
  intro H D y
  obtain ⟨hD, hRN_lt, _, _, _, νStar, ⟨hmem, hroot, hint, _⟩, _⟩ :=
    witness_regime2_rank_lt_thresholdS_neg
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    norm_num [y] at h
  have hrot_ne : rotVec D.U y ≠ 0 := by
    have hrot : rotVec D.U y = ![2] := by
      dsimp only [D, y]; rw [rotVec_one, WithLp.ofLp_toLp]
    rw [hrot]; intro h0; have h := congrFun h0 0; norm_num at h
  let hRM : H.rank ≤ 1 := (le_min_iff.mp (rank_le_min H)).1
  have hg0_neg : dualResidualG hRM (svdRankLam H D) (rotVec D.U y) 1 1 0 < 0 :=
    dualResidualG_zero_neg_of_root_pos hRM zero_le_one zero_lt_one (svdRankLam_pos hD) hmem.1 hroot
  exact ⟨hy_ne, hrot_ne, hD, hRN_lt, νStar, hmem.1, hmem.2, hroot, hint, hg0_neg,
    not_lt.mpr hg0_neg.le⟩

/-- **Regime 3 Witness (`R = N` and `S = 0`, Algorithm 1 Step 25 `\label{stepcase3}`)**:
on `M = 2`, `N = 1`, `H = [1, 0]ᵀ` (`R = H.rank = 1 = N`), `y = [1, 2]ᵀ` (`ỹ_0 = 1 ≠ 0`), and
`σ_e^2 = σ_ε^2 = 1`, exhibiting `0 < tailNormSq`, `thresholdS = 0`, `IsInteriorKKT` with
`ν = 0, η = 0`, and exact closed-form global MLE `x̂ = [1]`. -/
theorem witness_regime3_rank_eq_thresholdS_zero :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let D : Matrix.FullSVD 2 1 := ⟨1, ![1], 1⟩
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    D.IsFullSVD H ∧
      ∃ hRN_eq : H.rank = 1,
        let hRM : H.rank ≤ 2 := (le_min_iff.mp (rank_le_min H)).1
        (∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0) ∧
        0 < tailNormSq H.rank (rotVec D.U y) ∧
        thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 = 0 ∧
        (∃ wStar zStar,
          IsInteriorKKT hRM hRN_eq.le (svdRankLam H D) (rotVec D.U y) 1 1 wStar zStar 0 0) ∧
        IsMLE H y 1 1 (WithLp.toLp 2 ![1]) := by
  intro H D y
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k; norm_num)
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 1 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 1) ↦ 0 < D.s i) = {⟨0, by decide⟩} := by
      ext k; fin_cases k; simp [D]
    rw [hfilt]; decide
  let hRM : H.rank ≤ 2 := (le_min_iff.mp (rank_le_min H)).1
  have hrot : rotVec D.U y = ![1, 2] := by
    dsimp only [D, y]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hy_ne : ∀ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ≠ 0 := by
    intro j
    have hj2 := j.2
    have hj0 : (j : ℕ) = 0 := by omega
    have hcj : Fin.castLE hRM j = 0 := Fin.ext hj0
    rw [hrot, hcj]; norm_num
  have htail : tailNormSq H.rank (rotVec D.U y) = 4 := by
    rw [hrank, hrot, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]; norm_num
  have hsum_lam :
      (∑ j : Fin H.rank, rotVec D.U y (Fin.castLE hRM j) ^ 2 / svdRankLam H D j ^ 2) = 1 := by
    let e : Fin 1 ≃ Fin H.rank := finCongr hrank.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one]
    have hcj : Fin.castLE hRM (e 0) = 0 := rfl
    have hlj : svdRankLam H D (e 0) = 1 := by rw [svdRankLam_apply]; rfl
    rw [hrot, hcj, hlj]; norm_num
  have hS : thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 = 0 := by
    rw [thresholdS_def, hsum_lam, htail]; norm_num
  have htail_pos : 0 < tailNormSq H.rank (rotVec D.U y) := by linarith
  have hw_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ H.rank ≤ (i : ℕ)), (0 : Fin 1 → ℝ) i =
        thresholdS hRM (svdRankLam H D) (rotVec D.U y) 1 1 := by
    rw [hS]; simp
  have hint := isInteriorKKT_nu_zero_of_tail_sum hRM hrank.le (by decide : 1 ≤ 2) zero_lt_one
    (svdRankLam_pos hD) htail_pos hy_ne (fun _ _ ↦ le_refl 0) hw_sum
  have hmle := grvML_case3_isMLE (by decide : 1 ≤ 2) hD hRM hrank y zero_lt_one zero_lt_one
    htail_pos hS
  have hx_eq :
      unrotVec D.V (fun i : Fin 1 ↦
        rotVec D.U y (Fin.castLE (hrank ▸ hRM) i) /
          svdRankLam H D (Fin.cast hrank.symm i)) = WithLp.toLp 2 ![1] := by
    have hv : D.V = 1 := rfl
    rw [hv, unrotVec_one]
    congr 1
    funext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hc : Fin.castLE (hrank ▸ hRM) 0 = 0 := rfl
    have hl : svdRankLam H D (Fin.cast hrank.symm 0) = 1 := by rw [svdRankLam_apply]; rfl
    rw [hrot, hc, hl]; norm_num
  rw [hx_eq] at hmle
  exact ⟨hD, hrank, hy_ne, htail_pos, hS, ⟨_, _, hint⟩, hmle⟩

/-- **Regime 4 Witness (`R = N` and `S ≠ 0`, matching `§4.2` Examples 4 & 5)**:
on `M = 3`, `N = 2`, `H = diag(2, 1)` (`R = H.rank = 2 = N`), and `σ_e^2 = σ_ε^2 = 1`, both
`yNeg = [2, 2, 1]ᵀ` (`S < 0`, unique `ν* ∈ (0, 3 / 2]`) and `yPos = [2, 1, 6]ᵀ` (`S > 0`, unique
`ν* ∈ (-1 / 2, 0)`) have all prefix coordinates nonzero and admit interior KKT solutions and global
MLEs given by the Tikhonov normal-equation formula `(Hᵀ H + 2 ν* I_2)⁻¹ Hᵀ y`. -/
theorem witness_regime4_rank_eq_thresholdS_nonzero :
    let H : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let D : Matrix.FullSVD 3 2 := ⟨1, ![2, 1], 1⟩
    let yNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 1]
    let yPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 6]
    D.IsFullSVD H ∧
      ∃ hRN_eq : H.rank = 2,
        let hRM : H.rank ≤ 3 := (le_min_iff.mp (rank_le_min H)).1
        (∀ j : Fin H.rank, rotVec D.U yNeg (Fin.castLE hRM j) ≠ 0) ∧
        thresholdS hRM (svdRankLam H D) (rotVec D.U yNeg) 1 1 < 0 ∧
        (∃! νStar : ℝ, νStar ∈ Set.Ioc 0 ((3 : ℝ) / 2) ∧
          dualResidualG hRM (svdRankLam H D) (rotVec D.U yNeg) 1 1 νStar = 0 ∧
          (∃ wStar zStar ηStar,
            IsInteriorKKT hRM hRN_eq.le (svdRankLam H D) (rotVec D.U yNeg) 1 1
              wStar zStar νStar ηStar) ∧
          let xHat := unrotVec D.V
            (reconstructRotXNuNonzero hRM (svdRankLam H D) (rotVec D.U yNeg) 1 νStar)
          IsMLE H yNeg 1 1 xHat ∧
            xHat.ofLp = (Hᵀ * H + (2 * νStar * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
              (Hᵀ *ᵥ yNeg.ofLp)) ∧
        (∀ j : Fin H.rank, rotVec D.U yPos (Fin.castLE hRM j) ≠ 0) ∧
        0 < thresholdS hRM (svdRankLam H D) (rotVec D.U yPos) 1 1 ∧
        (∃! νStar : ℝ, νStar ∈ Set.Ioo (-(1 : ℝ) / 2) 0 ∧
          dualResidualG hRM (svdRankLam H D) (rotVec D.U yPos) 1 1 νStar = 0 ∧
          (∃ wStar zStar ηStar,
            IsInteriorKKT hRM hRN_eq.le (svdRankLam H D) (rotVec D.U yPos) 1 1
              wStar zStar νStar ηStar) ∧
          let xHat := unrotVec D.V
            (reconstructRotXNuNonzero hRM (svdRankLam H D) (rotVec D.U yPos) 1 νStar)
          IsMLE H yPos 1 1 xHat ∧
            xHat.ofLp = (Hᵀ * H + (2 * νStar * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
              (Hᵀ *ᵥ yPos.ofLp)) := by
  intro H D yNeg yPos
  have hD : D.IsFullSVD H := by
    refine isFullSVD_one_sigma (fun k ↦ by fin_cases k <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : H.rank = 2 := by
    rw [rank_eq_card_pos_of_isFullSVD hD]
    have hfilt : (Finset.univ.filter fun i : Fin (min 3 2) ↦ 0 < D.s i) = Finset.univ := by
      ext k; fin_cases k <;> simp [D]
    rw [hfilt]; decide
  let hRM : H.rank ≤ 3 := (le_min_iff.mp (rank_le_min H)).1
  have hrot_neg : rotVec D.U yNeg = ![2, 2, 1] := by
    dsimp only [D, yNeg]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hrot_pos : rotVec D.U yPos = ![2, 1, 6] := by
    dsimp only [D, yPos]; rw [rotVec_one, WithLp.ofLp_toLp]
  have hyNeg_ne : ∀ j : Fin H.rank, rotVec D.U yNeg (Fin.castLE hRM j) ≠ 0 := by
    intro j
    have hj2 := j.2
    have h01 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    rcases h01 with hj0 | hj1
    · have hc : Fin.castLE hRM j = 0 := Fin.ext hj0; rw [hrot_neg, hc]; norm_num
    · have hc : Fin.castLE hRM j = 1 := Fin.ext hj1; rw [hrot_neg, hc]; norm_num
  have hyPos_ne : ∀ j : Fin H.rank, rotVec D.U yPos (Fin.castLE hRM j) ≠ 0 := by
    intro j
    have hj2 := j.2
    have h01 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    rcases h01 with hj0 | hj1
    · have hc : Fin.castLE hRM j = 0 := Fin.ext hj0; rw [hrot_pos, hc]; norm_num
    · have hc : Fin.castLE hRM j = 1 := Fin.ext hj1; rw [hrot_pos, hc]; norm_num
  have htail_neg : tailNormSq H.rank (rotVec D.U yNeg) = 1 := by
    rw [hrank, hrot_neg, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ (i : ℕ)) = {2} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]; norm_num
  have htail_pos : tailNormSq H.rank (rotVec D.U yPos) = 36 := by
    rw [hrank, hrot_pos, tailNormSq_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ (i : ℕ)) = {2} := by
      ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]; norm_num
  have hsum_eq : ∀ v : Fin 3 → ℝ,
      (∑ j : Fin H.rank, v (Fin.castLE hRM j) ^ 2 / svdRankLam H D j ^ 2) =
        v 0 ^ 2 / 4 + v 1 ^ 2 / 1 := by
    intro v
    let e : Fin 2 ≃ Fin H.rank := finCongr hrank.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    have hc0 : Fin.castLE hRM (e 0) = 0 := rfl
    have hc1 : Fin.castLE hRM (e 1) = 1 := rfl
    have hl0 : svdRankLam H D (e 0) = 2 := by rw [svdRankLam_apply]; rfl
    have hl1 : svdRankLam H D (e 1) = 1 := by rw [svdRankLam_apply]; rfl
    rw [hc0, hc1, hl0, hl1]; norm_num
  have hS_neg : thresholdS hRM (svdRankLam H D) (rotVec D.U yNeg) 1 1 < 0 := by
    rw [thresholdS_def, htail_neg, hsum_eq, hrot_neg]; norm_num
  have hS_pos : 0 < thresholdS hRM (svdRankLam H D) (rotVec D.U yPos) 1 1 := by
    rw [thresholdS_def, htail_pos, hsum_eq, hrot_pos]; norm_num
  obtain ⟨_, ⟨ν₁, ⟨hmem₁, hroot₁⟩, huniq₁⟩, h4a⟩ :=
    grvML_case4a_existsUnique_nu_and_isMLE (by decide : 1 ≤ 3) hD hRM hrank yNeg
      zero_lt_one zero_lt_one (Or.inr hS_neg)
  have hdenom₁ : ∀ j : Fin H.rank, 0 < svdRankLam H D j ^ 2 + 2 * ν₁ * 1 := fun j ↦ by
    have hlj := svdRankLam_pos hD j; have hν := hmem₁.1; positivity
  have hint₁ := isInteriorKKT_of_dualResidualG_eq_zero hRM hrank.le zero_lt_one zero_lt_one
    (svdRankLam_pos hD) hdenom₁ hyNeg_ne hroot₁ (Or.inl hrank)
  obtain ⟨hmle₁, _, htik₁⟩ := h4a ν₁ hmem₁ hroot₁
  let jMin : Fin H.rank := ⟨H.rank - 1, Nat.sub_lt (hrank.symm ▸ (by decide : 0 < 2))
    Nat.zero_lt_one⟩
  obtain ⟨_, ⟨ν₂, ⟨hmem₂, hroot₂⟩, huniq₂⟩, h4b⟩ :=
    grvML_case4b_existsUnique_nu_and_isMLE (by decide : 1 ≤ 3) (by decide : 0 < 2) hD hRM hrank
      yPos zero_lt_one zero_lt_one (by linarith [htail_pos]) hS_pos (j₀ := jMin) rfl (hyPos_ne jMin)
  have hcrit_val : -svdRankLam H D jMin ^ 2 / (2 * 1) = -(1 : ℝ) / 2 := by
    have hlj : svdRankLam H D jMin = 1 := by
      rw [svdRankLam_apply]
      have hjv : (jMin : ℕ) = 1 := by dsimp [jMin]; omega
      simp [D, hjv]
    rw [hlj]; norm_num
  have hmem₂' : ν₂ ∈ Set.Ioo (-(1 : ℝ) / 2) 0 := by rwa [← hcrit_val]
  have hdenom₂ : ∀ j : Fin H.rank, 0 < svdRankLam H D j ^ 2 + 2 * ν₂ * 1 := by
    intro j
    have hj_le : j ≤ jMin := by change (j : ℕ) ≤ H.rank - 1; omega
    have hsq : svdRankLam H D jMin ^ 2 ≤ svdRankLam H D j ^ 2 :=
      sq_le_sq' (by linarith [svdRankLam_pos hD jMin, svdRankLam_pos hD j])
        (svdRankLam_antitone hD hj_le)
    linarith [hmem₂.1, hcrit_val]
  have hint₂ := isInteriorKKT_of_dualResidualG_eq_zero hRM hrank.le zero_lt_one zero_lt_one
    (svdRankLam_pos hD) hdenom₂ hyPos_ne hroot₂ (Or.inl hrank)
  obtain ⟨hmle₂, _, htik₂⟩ := h4b ν₂ hmem₂ hroot₂
  refine ⟨hD, hrank, hyNeg_ne, hS_neg,
    ⟨ν₁, ⟨by simpa using hmem₁, hroot₁, ⟨_, _, _, hint₁⟩, hmle₁, htik₁⟩,
      fun ν' ⟨hm', hr', _, _⟩ ↦ huniq₁ ν' ⟨by simpa using hm', hr'⟩⟩,
    hyPos_ne, hS_pos,
    ⟨ν₂, ⟨hmem₂', hroot₂, ⟨_, _, _, hint₂⟩, hmle₂, htik₂⟩,
      fun ν' ⟨hm', hr', _, _⟩ ↦ huniq₂ ν' ⟨by rwa [hcrit_val], hr'⟩⟩⟩

end Papers.arxiv_2507_11249
