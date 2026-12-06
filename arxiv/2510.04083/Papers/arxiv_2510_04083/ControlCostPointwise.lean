module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04083.Preliminaries
public import Papers.arxiv_2510_04083.ControlCostTrajectory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pointwise Control Cost Reconstruction and Problem 1(b) for Continuous-Time Inverse LQR

Formalization of Section 3 (Method 2 and Problem 1(b)) and Appendix B of `arXiv:2510.04083v1`:
pointwise reconstruction of the control cost matrix `R ≻ 0` from `Bᵀ * P(t) = -R * K(t)` when
`P(t)` is positive definite or positive semidefinite, single-snapshot and multi-snapshot unique
recovery for Problem 1(a), and the three-regime solution-space characterization for Problem 1(b)
when only the terminal cost matrix `F` is known.

## Main declarations

- `Papers.«arxiv-2510.04083».particularRPosDef`, `Papers.«arxiv-2510.04083».particularRPosDef_def`,
  `Papers.«arxiv-2510.04083».isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq`,
  `Papers.«arxiv-2510.04083».particularRPosDef_props_of_feedbackEq`,
  `Papers.«arxiv-2510.04083».posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq`,
  `Papers.«arxiv-2510.04083».posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose`,
  `Papers.«arxiv-2510.04083».posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq`.
- `Papers.«arxiv-2510.04083».problem1a_wellPosed_of_exists_rank_eq`,
  `Papers.«arxiv-2510.04083».stackedGainSnapshots`,
  `Papers.«arxiv-2510.04083».stackedGainSnapshots_def`,
  `Papers.«arxiv-2510.04083».stackedSylvesterSnapshots`,
  `Papers.«arxiv-2510.04083».stackedSylvesterSnapshots_def`,
  `Papers.«arxiv-2510.04083».eq_neg_inv_mul_stackedSnapshots_of_mem_problem1aSolutions`,
  `Papers.«arxiv-2510.04083».exists_stackedGainSnapshots_rank_eq_of_rowIndep`,
  `Papers.«arxiv-2510.04083».exists_stackedGainSnapshots_rank_eq_of_isUnit_gramFeedback`,
  `Papers.«arxiv-2510.04083».exists_stackedGainSnapshots_recovery_of_isUnit_gramFeedback`.
- `Papers.«arxiv-2510.04083».particularRPosSemidef`,
  `Papers.«arxiv-2510.04083».particularRPosSemidef_def`,
  `Papers.«arxiv-2510.04083».particularRPosSemidef_props_of_feedbackEq`,
  `Papers.«arxiv-2510.04083».isSymm_feedbackEq_iff_particularRPosSemidef_add`,
  `Papers.«arxiv-2510.04083».posDef_feedbackEq_iff_particularRPosSemidef_add`.
- `Papers.«arxiv-2510.04083».rank_mul_eq_card_of_feedbackEq`,
  `Papers.«arxiv-2510.04083».rank_mul_eq_card_iff_rank_eq_and_posDef`,
  `Papers.«arxiv-2510.04083».problem1b_terminal_unique_of_rank_eq`,
  `Papers.«arxiv-2510.04083».problem1b_terminal_iff_of_rank_lt_of_rank_eq`,
  `Papers.«arxiv-2510.04083».problem1b_terminal_iff_of_rank_lt_of_rank_lt`,
  `Papers.«arxiv-2510.04083».mem_problem1bSolutions_imp_terminal_feedbackEq`,
  `Papers.«arxiv-2510.04083».eq_particularRPosDef_of_mem_problem1bSolutions_of_rank_eq`.
- `Papers.«arxiv-2510.04083».inverseLQR_pointwise_fin2_witnesses`,
  `Papers.«arxiv-2510.04083».remark3_7_multiSnapshot_fin2_witness`,
  `Papers.«arxiv-2510.04083».proposition4_rankFB_posDef_counterexample`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1` (`jssc-module.tex`, lines 347–506 and 1128–1137):
- Theorem 3.5 & Eq. (6) (`jssc-module.tex:350-356`): `particularRPosDef`,
  `isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq`,
  `particularRPosDef_props_of_feedbackEq`,
  `posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq`,
  `posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose`,
  `posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq`.
- Proposition 3.6 & Eq. (8) (`jssc-module.tex:415-421`):
  `problem1a_wellPosed_of_exists_rank_eq`.
- Remark 3.7 (`jssc-module.tex:436-438`): `stackedGainSnapshots`,
  `stackedSylvesterSnapshots`, `eq_neg_inv_mul_stackedSnapshots_of_mem_problem1aSolutions`,
  `exists_stackedGainSnapshots_rank_eq_of_rowIndep`,
  `exists_stackedGainSnapshots_rank_eq_of_isUnit_gramFeedback`,
  `exists_stackedGainSnapshots_recovery_of_isUnit_gramFeedback`.
- Proposition 3.8, Eq. (9)–(10), & Appendix B (`jssc-module.tex:453-463, 1128-1137`):
  `particularRPosSemidef`, `particularRPosSemidef_props_of_feedbackEq`,
  `isSymm_feedbackEq_iff_particularRPosSemidef_add`,
  `posDef_feedbackEq_iff_particularRPosSemidef_add`.
- Proposition 3.9 & Eq. (11)–(12) (`jssc-module.tex:487-499`): `rank_mul_eq_card_of_feedbackEq`,
  `rank_mul_eq_card_iff_rank_eq_and_posDef`,
  `problem1b_terminal_unique_of_rank_eq`, `problem1b_terminal_iff_of_rank_lt_of_rank_eq`,
  `problem1b_terminal_iff_of_rank_lt_of_rank_lt`,
  `mem_problem1bSolutions_imp_terminal_feedbackEq`,
  `eq_particularRPosDef_of_mem_problem1bSolutions_of_rank_eq`.
-/

public section

open Matrix

namespace Papers.arxiv_2510_04083

/-! ### 1. Private Algebraic and Spectral Helpers -/

section PrivateHelpers

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma pinv_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).pinv = -A.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.neg_mul, Matrix.mul_neg, mul_pinv_mul_self]
  · simp [Matrix.neg_mul, Matrix.mul_neg, pinv_mul_self_mul_pinv]
  · simpa [Matrix.neg_mul, Matrix.mul_neg] using isHermitian_mul_pinv A
  · simpa [Matrix.neg_mul, Matrix.mul_neg] using isHermitian_pinv_mul A

private lemma spectral_real_factors {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    ∃ (U : Matrix m m ℝ) (d : m → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ IsUnit U ∧
      M = U * diagonal d * Uᵀ ∧ ∀ i, d i = hM.eigenvalues i := by
  let U : Matrix m m ℝ := hM.eigenvectorUnitary
  have h1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have h2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  refine ⟨U, hM.eigenvalues, h1, h2, Units.isUnit ⟨U, Uᵀ, h1, h2⟩, ?_, fun _ ↦ rfl⟩
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem

private lemma posSemidef_factor_mul_transpose {m k : ℕ}
    {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosSemidef) (hY_rank : Y.rank = k) :
    ∃ W : Matrix (Fin m) (Fin k) ℝ, Function.Injective W.mulVec ∧ W * Wᵀ = Y := by
  classical
  obtain ⟨U, d, hUUT, hUTU, hU_unit, hY_spec, hd_eq⟩ := spectral_real_factors hY.isHermitian
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU_unit
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hd_eq i ▸ hY.eigenvalues_nonneg i
  have hcard : Fintype.card { i : Fin m // 0 < d i } = k := by
    have hr1 : Y.rank = (diagonal d).rank := by
      calc Y.rank = (U * diagonal d * Uᵀ).rank := congrArg Matrix.rank hY_spec
        _ = (U * diagonal d).rank :=
              rank_mul_eq_left_of_isUnit_det Uᵀ _ (by simpa using hU_det)
        _ = (diagonal d).rank := rank_mul_eq_right_of_isUnit_det U _ hU_det
    rw [← hY_rank, hr1, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦
      ⟨fun hpos ↦ ne_of_gt hpos, fun hne ↦ lt_of_le_of_ne (hd_nonneg i) (Ne.symm hne)⟩)
  obtain ⟨e⟩ : Nonempty (Fin k ≃ { i : Fin m // 0 < d i }) :=
    ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  let ι : Fin k → Fin m := fun j ↦ (e j).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hι_pos : ∀ j, 0 < d (ι j) := fun j ↦ (e j).2
  have hι_mem : ∀ i, 0 < d i → ∃ j, ι j = i := fun i hi ↦
    ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  let W : Matrix (Fin m) (Fin k) ℝ :=
    Matrix.of fun r j ↦ Real.sqrt (d (ι j)) * U r (ι j)
  have hW_col : ∀ j, W.col j = Real.sqrt (d (ι j)) • U.col (ι j) := fun j ↦ by
    ext r; rfl
  have hW_li : LinearIndependent ℝ W.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hli : LinearIndependent ℝ (U.col ∘ ι) :=
      (Matrix.linearIndependent_col_iff_isUnit.mpr hU_unit).comp ι hι_inj
    have hc' : ∑ j : Fin k, (c j * Real.sqrt (d (ι j))) • (U.col ∘ ι) j = 0 := by
      have hterm : ∀ j : Fin k,
          (c j * Real.sqrt (d (ι j))) • (U.col ∘ ι) j = c j • W.col j := fun j ↦ by
        simp only [Function.comp_apply, hW_col, smul_smul]
      simp_rw [hterm]; exact hc
    have hzero := Fintype.linearIndependent_iff.mp hli _ hc'
    exact fun j ↦ (mul_eq_zero.mp (hzero j)).resolve_right (Real.sqrt_pos.mpr (hι_pos j)).ne'
  have hW_inj : Function.Injective W.mulVec := by
    intro x y hxy
    have hcomb : ∑ j : Fin k, (x j - y j) • W.col j = 0 := by
      ext r
      have hr := congrFun hxy r
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul,
        Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hr ⊢
      simpa only [mul_comm] using hr
    have hzero := Fintype.linearIndependent_iff.mp hW_li (fun j ↦ x j - y j) hcomb
    exact funext fun j ↦ sub_eq_zero.mp (hzero j)
  have hUTW : ∀ (i : Fin m) (j : Fin k),
      (Uᵀ * W) i j = if i = ι j then Real.sqrt (d i) else 0 := fun i j ↦ by
    have horth : (Uᵀ * U) i (ι j) = (1 : Matrix (Fin m) (Fin m) ℝ) i (ι j) := by rw [hUTU]
    simp only [Matrix.mul_apply, transpose_apply] at horth
    calc (Uᵀ * W) i j = ∑ r : Fin m, U r i * (Real.sqrt (d (ι j)) * U r (ι j)) := rfl
      _ = Real.sqrt (d (ι j)) * ∑ r : Fin m, U r i * U r (ι j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = Real.sqrt (d (ι j)) * (1 : Matrix (Fin m) (Fin m) ℝ) i (ι j) := by rw [horth]
      _ = if i = ι j then Real.sqrt (d i) else 0 := by
            rw [Matrix.one_apply]; split_ifs with h <;> simp [h]
  have hGram : (Uᵀ * W) * (Uᵀ * W)ᵀ = diagonal d := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, transpose_apply, hUTW, diagonal, of_apply]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte]
      by_cases hpos : 0 < d i₁
      · obtain ⟨j₀, hj₀⟩ := hι_mem i₁ hpos
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀, Real.mul_self_sqrt hpos.le]
        · intro j _ hjne
          have hne : i₁ ≠ ι j := fun h ↦ hjne (hι_inj (hj₀.trans h).symm)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      · have hdi : d i₁ = 0 := le_antisymm (not_lt.mp hpos) (hd_nonneg i₁)
        have hzero : ∀ j : Fin k, i₁ ≠ ι j := fun j h ↦ by
          have := hι_pos j; rw [← h] at this; exact hpos this
        simp [hzero, hdi]
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj1 : i₁ = ι j
      · have hj2 : i₂ ≠ ι j := fun h ↦ h12 (hj1.trans h.symm)
        simp [hj1, hj2]
      · simp [hj1]
  have hWWT : W * Wᵀ = Y := by
    calc W * Wᵀ = (U * Uᵀ) * (W * Wᵀ) * (U * Uᵀ) := by
          rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * ((Uᵀ * W) * (Uᵀ * W)ᵀ) * Uᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U * diagonal d * Uᵀ := by rw [hGram]
      _ = Y := hY_spec.symm
  exact ⟨W, hW_inj, hWWT⟩

end PrivateHelpers

/-! ### 2. Pointwise Reconstruction When `P` Is Positive Definite (Theorem 3.5) -/

section Theorem2

variable {n m : ℕ}

/-- Particular solution `R₀ = -Bᵀ * P * (P * B * K)† * P * B` of `Bᵀ * P = -R * K`
(Eq. (6), `jssc-module.tex:352`). -/
@[expose] noncomputable def particularRPosDef (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -Bᵀ * P * (P * B * K).pinv * P * B

/-- Definitional formula for `Papers.«arxiv-2510.04083».particularRPosDef`. -/
theorem particularRPosDef_def (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    particularRPosDef B P K = -Bᵀ * P * (P * B * K).pinv * P * B := rfl

/-- When `P ≽ 0` and `Bᵀ * P = -R_star * K` holds for some `R_star ≻ 0`, the product `P * B * K`
is symmetric and `-(P * B * K)` is positive semidefinite. -/
theorem isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K) :
    (P * B * K).IsSymm ∧ (-(P * B * K)).PosSemidef := by
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hR_starsymm : R_star.IsSymm := hR_star.isHermitian.isSymm
  have hPBK_T : (P * B * K)ᵀ = -(Kᵀ * R_star * K) := by
    calc (P * B * K)ᵀ = Kᵀ * (Bᵀ * Pᵀ) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Kᵀ * (-R_star * K) := by rw [hPsymm.eq, hEq_star]
      _ = -(Kᵀ * R_star * K) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hSymm : (P * B * K).IsSymm := by
    rw [IsSymm]
    have hT : ((P * B * K)ᵀ)ᵀ = (P * B * K)ᵀ := by
      rw [hPBK_T, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
        hR_starsymm.eq, Matrix.mul_assoc]
    simpa only [transpose_transpose] using hT.symm
  have hNeg : -(P * B * K) = Kᴴ * R_star * K := by
    rw [← hSymm.eq, hPBK_T, neg_neg, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hSymm, ?_⟩
  rw [hNeg]
  exact hR_star.posSemidef.conjTranspose_mul_mul_same K

/-- Properties of `R₀ = particularRPosDef B P K` when `P ≽ 0` and `Bᵀ * P = -R_star * K` is
consistent with some `R_star ≻ 0`: `R₀` is symmetric, positive semidefinite, and satisfies
`Bᵀ * P = -R₀ * K`. -/
theorem particularRPosDef_props_of_feedbackEq
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K) :
    (particularRPosDef B P K).IsSymm ∧ (particularRPosDef B P K).PosSemidef ∧
      Bᵀ * P = -(particularRPosDef B P K) * K := by
  obtain ⟨hS_symm, hS_nsd⟩ := isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq hP hCons
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hR_starunit : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star.isUnit
  set S : Matrix (Fin n) (Fin n) ℝ := P * B * K
  have hSpin_symm : S.pinv.IsSymm := isSymm_pinv hS_symm
  have hR₀_symm : (particularRPosDef B P K).IsSymm := by
    rw [particularRPosDef_def, IsSymm]
    simp only [transpose_mul, transpose_neg, transpose_transpose, hPsymm.eq,
      Matrix.neg_mul, Matrix.mul_assoc]
    have hpinvT : (P * (B * K)).pinvᵀ = (P * (B * K)).pinv := by
      rw [← Matrix.mul_assoc]; exact hSpin_symm.eq
    rw [hpinvT]
  have hR₀_psd : (particularRPosDef B P K).PosSemidef := by
    have hEq_gram : particularRPosDef B P K = (P * B)ᴴ * (-S.pinv) * (P * B) := by
      rw [particularRPosDef_def, conjTranspose_eq_transpose_of_trivial, transpose_mul, hPsymm.eq]
      simp only [S, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [hEq_gram]
    have hSpin_nsd : (-S.pinv).PosSemidef := by
      simpa only [pinv_neg] using posSemidef_pinv hS_nsd
    exact hSpin_nsd.conjTranspose_mul_mul_same (P * B)
  have hS_rank : S.rank = (P * B).rank := by
    have hPB_eq : P * B = -Kᵀ * R_star := by
      calc P * B = (Bᵀ * Pᵀ)ᵀ := by simp only [transpose_mul, transpose_transpose]
        _ = (-R_star * K)ᵀ := by rw [hPsymm.eq, hEq_star]
        _ = -Kᵀ * R_star := by
              rw [Matrix.neg_mul, transpose_neg, transpose_mul, hR_star.isHermitian.isSymm.eq,
                Matrix.neg_mul]
    have hNegS_eq : -S = Kᵀ * R_star * K := by
      rw [← hS_symm.eq]
      calc -(P * B * K)ᵀ = -(Kᵀ * (Bᵀ * Pᵀ)) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = -(Kᵀ * (-R_star * K)) := by rw [hPsymm.eq, hEq_star]
        _ = Kᵀ * R_star * K := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hker : LinearMap.ker (-S).mulVecLin = LinearMap.ker K.mulVecLin := by
      refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [LinearMap.mem_ker, mulVecLin_apply, hNegS_eq] at hx
        have hdot : (K *ᵥ x) ⬝ᵥ (R_star *ᵥ (K *ᵥ x)) = 0 := by
          calc (K *ᵥ x) ⬝ᵥ (R_star *ᵥ (K *ᵥ x))
              = (R_star *ᵥ (K *ᵥ x)) ⬝ᵥ (K *ᵥ x) := dotProduct_comm _ _
            _ = Kᵀ *ᵥ (R_star *ᵥ (K *ᵥ x)) ⬝ᵥ x :=
                  (transpose_mulVec_dotProduct K (R_star *ᵥ (K *ᵥ x)) x).symm
            _ = x ⬝ᵥ ((Kᵀ * R_star * K) *ᵥ x) := by
                  rw [dotProduct_comm]; simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = 0 := by rw [hx, dotProduct_zero]
        rw [LinearMap.mem_ker, mulVecLin_apply]
        have hR_star_mul : R_star *ᵥ (K *ᵥ x) = 0 := by
          simpa only [star_trivial] using
            hR_star.posSemidef.dotProduct_mulVec_zero_iff.mp
              (by simpa only [star_trivial] using hdot)
        exact hR_star.mulVec_injective (hR_star_mul.trans (mulVec_zero R_star).symm)
      · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
        rw [hNegS_eq, ← mulVec_mulVec, hx, mulVec_zero]
    have hrank_negS : S.rank = K.rank := by
      have h1 := (-S).mulVecLin.finrank_range_add_finrank_ker
      have h2 := K.mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, rank_neg] at h1
      rw [← Matrix.rank] at h2
      rw [hker] at h1; omega
    calc S.rank = K.rank := hrank_negS
      _ = Kᵀ.rank := (rank_transpose K).symm
      _ = (-Kᵀ).rank := (rank_neg Kᵀ).symm
      _ = (-Kᵀ * R_star).rank := (rank_mul_eq_left_of_isUnit_det R_star _ hR_starunit).symm
      _ = (P * B).rank := by rw [hPB_eq]
  have hSPB : S * S.pinv * (P * B) = P * B :=
    mul_mul_pinv_mul_eq_self_of_rank_eq (P * B) K hS_rank
  have hBtP : Bᵀ * P = -(particularRPosDef B P K) * K := by
    have hT := congrArg transpose hSPB
    simp only [transpose_mul, hPsymm.eq, hSpin_symm.eq, hS_symm.eq, Matrix.mul_assoc] at hT
    calc Bᵀ * P = Bᵀ * (P * (S.pinv * S)) := hT.symm
      _ = -(particularRPosDef B P K) * K := by
            rw [particularRPosDef_def]
            simp only [S, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  exact ⟨hR₀_symm, hR₀_psd, hBtP⟩

/-- Full characterization of positive definite solutions `R` of `Bᵀ * P = -R * K` under
`P ≽ 0`, consistency `∃ R_star ≻ 0, Bᵀ * P = -R_star * K`, and `K.rank = B.rank`:
`R ≻ 0 ∧ Bᵀ * P = -R * K` iff `∃ W ∈ ℝ^{m × (m - r_b)}` with `W.mulVec` injective, `Kᵀ * W = 0`,
and `R = R₀ + W * Wᵀ`. -/
theorem posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K)
    (hKB_rank : K.rank = B.rank) (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * P = -R * K ↔
      ∃ W : Matrix (Fin m) (Fin (m - B.rank)) ℝ,
        Function.Injective W.mulVec ∧ Kᵀ * W = 0 ∧ R = particularRPosDef B P K + W * Wᵀ := by
  classical
  obtain ⟨hS_symm, hS_nsd⟩ := isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq hP hCons
  obtain ⟨hR₀_symm, hR₀_psd, hBtP₀⟩ := particularRPosDef_props_of_feedbackEq hP hCons
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hAdm : IsAdmissibleGainAt B K :=
    (exists_posDef_posSemidef_feedbackEq_iff B K).mp ⟨R_star, P, hR_star, hP, hEq_star⟩
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hR_starunit : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star.isUnit
  set S : Matrix (Fin n) (Fin n) ℝ := P * B * K
  set R₀ : Matrix (Fin m) (Fin m) ℝ := particularRPosDef B P K
  have hSpin_symm : S.pinv.IsSymm := isSymm_pinv hS_symm
  have hker_Kt_dim : Module.finrank ℝ (LinearMap.ker Kᵀ.mulVecLin) = m - B.rank := by
    have hk := Kᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, rank_transpose, hKB_rank, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hk
    omega
  constructor
  · rintro ⟨hR, hEq⟩
    let Yr : Matrix (Fin m) (Fin m) ℝ := R - R₀
    have hYr_symm : Yr.IsSymm := hR.isHermitian.isSymm.sub hR₀_symm
    have hKtYr : Kᵀ * Yr = 0 := by
      have hYrK : Yr * K = 0 := by
        have hRK : R * K = -(Bᵀ * P) := by
          calc R * K = -(-R * K) := by rw [Matrix.neg_mul, neg_neg]
            _ = -(Bᵀ * P) := by rw [hEq]
        have hR₀K : R₀ * K = -(Bᵀ * P) := by
          calc R₀ * K = -(-R₀ * K) := by rw [Matrix.neg_mul, neg_neg]
            _ = -(Bᵀ * P) := by rw [hBtP₀]
        simp only [Yr, Matrix.sub_mul, hRK, hR₀K, sub_self]
      calc Kᵀ * Yr = (Yr * K)ᵀ := by rw [transpose_mul, hYr_symm.eq]
        _ = 0 := by rw [hYrK, transpose_zero]
    let M : Matrix (Fin m) (Fin m) ℝ := 1 - K * S.pinv * P * B
    have hRM : R * M = Yr := by
      have hRK : R * K = -(Bᵀ * P) := by
        calc R * K = -(-R * K) := by rw [Matrix.neg_mul, neg_neg]
          _ = -(Bᵀ * P) := by rw [hEq]
      calc R * M = R - (R * K) * S.pinv * P * B := by
            simp only [M, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = R - R₀ := by
            rw [hRK]
            simp only [R₀, particularRPosDef_def, S, Matrix.neg_mul, Matrix.mul_assoc]
    have hMTYr : Mᵀ * Yr = Yr := by
      calc Mᵀ * Yr = Yr - Bᵀ * P * S.pinv * (Kᵀ * Yr) := by
            simp only [M, transpose_sub, transpose_one, transpose_mul, hPsymm.eq, hSpin_symm.eq,
              Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = Yr := by rw [hKtYr, Matrix.mul_zero, sub_zero]
    have hquad_eq : ∀ η : Fin m → ℝ, (M *ᵥ η) ⬝ᵥ (R *ᵥ (M *ᵥ η)) = η ⬝ᵥ (Yr *ᵥ η) := fun η ↦ by
      calc (M *ᵥ η) ⬝ᵥ (R *ᵥ (M *ᵥ η))
          = (M *ᵥ η) ⬝ᵥ (Yr *ᵥ η) := by rw [mulVec_mulVec, hRM]
        _ = (Yr *ᵥ η) ⬝ᵥ (M *ᵥ η) := dotProduct_comm _ _
        _ = Mᵀ *ᵥ (Yr *ᵥ η) ⬝ᵥ η := (transpose_mulVec_dotProduct M (Yr *ᵥ η) η).symm
        _ = η ⬝ᵥ (Mᵀ *ᵥ (Yr *ᵥ η)) := dotProduct_comm _ _
        _ = η ⬝ᵥ (Yr *ᵥ η) := by rw [mulVec_mulVec, hMTYr]
    have hYr_psd : Yr.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hYr_symm, fun η ↦ ?_⟩
      simpa only [star_trivial, hquad_eq η] using hR.posSemidef.dotProduct_mulVec_nonneg (M *ᵥ η)
    have hYr_pos_ker : ∀ η ∈ LinearMap.ker Kᵀ.mulVecLin, η ≠ 0 → 0 < η ⬝ᵥ (Yr *ᵥ η) := by
      intro η hη_ker hη_ne
      have hMη_ne : M *ᵥ η ≠ 0 := by
        intro hzero
        have hη_eq : η = K *ᵥ ((S.pinv * P * B) *ᵥ η) := by
          have hsub : η - K *ᵥ ((S.pinv * P * B) *ᵥ η) = 0 := by
            simpa only [M, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc] using hzero
          exact sub_eq_zero.mp hsub
        have hmem : η ∈ LinearMap.range K.mulVecLin ⊓ LinearMap.ker Kᵀ.mulVecLin :=
          ⟨⟨(S.pinv * P * B) *ᵥ η, hη_eq.symm⟩, hη_ker⟩
        rw [(isCompl_range_mulVecLin_ker_transpose K).disjoint.eq_bot, Submodule.mem_bot] at hmem
        exact hη_ne hmem
      rw [← hquad_eq η]
      simpa only [star_trivial] using hR.dotProduct_mulVec_pos hMη_ne
    have hYr_rank : Yr.rank = m - B.rank := by
      have hle : LinearMap.range Yr.mulVecLin ≤ LinearMap.ker Kᵀ.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hKtYr,
          zero_mulVec]
      have hdisj : LinearMap.ker Yr.mulVecLin ⊓ LinearMap.ker Kᵀ.mulVecLin = ⊥ := by
        rw [eq_bot_iff]; rintro η ⟨hηY, hηK⟩
        rw [Submodule.mem_bot]; by_contra hne
        have hpos := hYr_pos_ker η hηK hne
        rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hηY
        rw [hηY, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker Yr.mulVecLin) (LinearMap.ker Kᵀ.mulVecLin)
      rw [hdisj, finrank_bot, add_zero] at hdim_sum
      have hsup_le :=
        (Submodule.finrank_le (LinearMap.ker Yr.mulVecLin ⊔ LinearMap.ker Kᵀ.mulVecLin)).trans_eq
          (by rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin])
      have hkYr := Yr.mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hkYr
      have hle_rank : Yr.rank ≤ m - B.rank := by
        simpa only [Matrix.rank, hker_Kt_dim] using Submodule.finrank_mono hle
      omega
    obtain ⟨W, hW_inj, hWWT⟩ := posSemidef_factor_mul_transpose hYr_psd hYr_rank
    have hW_unit : IsUnit (Wᵀ * W) := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hW_inj
    have hKtW : Kᵀ * W = 0 := by
      calc Kᵀ * W = (Kᵀ * W) * ((Wᵀ * W) * (Wᵀ * W)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW_unit), Matrix.mul_one]
        _ = (Kᵀ * (W * Wᵀ)) * W * (Wᵀ * W)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hWWT, hKtYr, Matrix.zero_mul, Matrix.zero_mul]
    exact ⟨W, hW_inj, hKtW, by simp only [Yr] at hWWT; rw [hWWT, add_sub_cancel]⟩
  · rintro ⟨W, hW_inj, hKtW, rfl⟩
    have hWtK : Wᵀ * K = 0 := by
      calc Wᵀ * K = (Kᵀ * W)ᵀ := by rw [transpose_mul, transpose_transpose]
        _ = 0 := by rw [hKtW, transpose_zero]
    have hEq : Bᵀ * P = -(R₀ + W * Wᵀ) * K := by
      calc Bᵀ * P = -R₀ * K := hBtP₀
        _ = -(R₀ * K) := Matrix.neg_mul R₀ K
        _ = -((R₀ + W * Wᵀ) * K) := by
              rw [Matrix.add_mul, Matrix.mul_assoc, hWtK, Matrix.mul_zero, add_zero]
        _ = -(R₀ + W * Wᵀ) * K := (Matrix.neg_mul _ _).symm
    refine ⟨?_, hEq⟩
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hR₀_symm.add (by rw [IsSymm, transpose_mul, transpose_transpose]), fun x hx ↦ ?_⟩
    simp only [star_trivial, add_mulVec, dotProduct_add]
    have hnonneg1 : 0 ≤ x ⬝ᵥ (R₀ *ᵥ x) := by
      simpa only [star_trivial] using hR₀_psd.dotProduct_mulVec_nonneg x
    have hquadW : x ⬝ᵥ ((W * Wᵀ) *ᵥ x) = (Wᵀ *ᵥ x) ⬝ᵥ (Wᵀ *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_comm x _, transpose_mulVec_dotProduct, dotProduct_comm]
    have hnonneg2 : 0 ≤ x ⬝ᵥ ((W * Wᵀ) *ᵥ x) := by
      rw [hquadW]; exact dotProduct_self_star_nonneg (Wᵀ *ᵥ x)
    obtain ⟨⟨u, η⟩, ⟨⟨ρ, hu⟩, hη_ker, hx_eq⟩, _⟩ := existsUnique_add_range_ker_transpose K x
    simp only [mulVecLin_apply] at hu
    by_cases hη0 : η = 0
    · have hxK : K *ᵥ ρ = x := by rw [hx_eq, hη0, add_zero, hu]
      have hpos1 : 0 < x ⬝ᵥ (R₀ *ᵥ x) := by
        have hquad0 : x ⬝ᵥ (R₀ *ᵥ x) = ρ ⬝ᵥ ((-S) *ᵥ ρ) := by
          have hKSK : Kᵀ * R₀ * K = -S := by
            have hKBP : Kᵀ * Bᵀ * P = S := by
              rw [← hS_symm.eq]
              simp only [S, transpose_mul, hPsymm.eq, Matrix.mul_assoc]
            calc Kᵀ * R₀ * K = -(Kᵀ * Bᵀ * P) * S.pinv * (P * B * K) := by
                  simp only [R₀, particularRPosDef_def, S, Matrix.mul_neg, Matrix.neg_mul,
                    Matrix.mul_assoc]
              _ = -S * S.pinv * S := by rw [hKBP]
              _ = -(S * S.pinv * S) := by simp only [Matrix.neg_mul]
              _ = -S := by rw [mul_pinv_mul_self]
          calc x ⬝ᵥ (R₀ *ᵥ x) = (K *ᵥ ρ) ⬝ᵥ (R₀ *ᵥ (K *ᵥ ρ)) := by rw [hxK]
            _ = (R₀ *ᵥ (K *ᵥ ρ)) ⬝ᵥ (K *ᵥ ρ) := dotProduct_comm _ _
            _ = Kᵀ *ᵥ (R₀ *ᵥ (K *ᵥ ρ)) ⬝ᵥ ρ :=
                  (transpose_mulVec_dotProduct K (R₀ *ᵥ (K *ᵥ ρ)) ρ).symm
            _ = ρ ⬝ᵥ ((Kᵀ * R₀ * K) *ᵥ ρ) := by
                  rw [dotProduct_comm]; simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = ρ ⬝ᵥ ((-S) *ᵥ ρ) := by rw [hKSK]
        rw [hquad0]
        refine lt_of_le_of_ne (by simpa only [star_trivial] using hS_nsd.dotProduct_mulVec_nonneg ρ)
          fun hzero ↦ ?_
        have hSρ : S *ᵥ ρ = 0 := by
          have hneg : (-S) *ᵥ ρ = 0 := by
            simpa only [star_trivial] using
              hS_nsd.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hzero.symm)
          simpa only [neg_mulVec, neg_eq_zero] using hneg
        have hFBx : (P * B) *ᵥ x = 0 := by
          rw [← hxK, mulVec_mulVec]; exact hSρ
        have hKBx : (K * B) *ᵥ x = 0 := by
          have h1 : Bᵀ *ᵥ ((P * B) *ᵥ x) = 0 := by rw [hFBx, mulVec_zero]
          rw [mulVec_mulVec, ← Matrix.mul_assoc Bᵀ P B, hEq_star] at h1
          have h2 : R_star *ᵥ ((K * B) *ᵥ x) = 0 := by
            simpa only [Matrix.neg_mul, neg_mulVec, neg_eq_zero, Matrix.mul_assoc,
              mulVec_mulVec] using h1
          simpa only [mulVec_mulVec, ← Matrix.mul_assoc R_star⁻¹ R_star _,
            Matrix.nonsing_inv_mul _ hR_starunit, Matrix.one_mul, one_mulVec, mulVec_zero] using
              congrArg (R_star⁻¹ *ᵥ ·) h2
        have hker_KB : LinearMap.ker (K * B).mulVecLin = LinearMap.ker B.mulVecLin := by
          refine ker_mulVecLin_eq_of_le_of_rank_eq (fun v hv ↦ ?_) (hAdm.2.2.trans hKB_rank)
          rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
          rw [← mulVec_mulVec, hv, mulVec_zero]
        have hBx : B *ᵥ x = 0 := by
          have hv : x ∈ LinearMap.ker (K * B).mulVecLin := hKBx
          rwa [hker_KB, LinearMap.mem_ker, mulVecLin_apply] at hv
        have hker_BK : LinearMap.ker (B * K).mulVecLin = LinearMap.ker K.mulVecLin := by
          refine ker_mulVecLin_eq_of_le_of_rank_eq (fun v hv ↦ ?_)
            ((rank_mul_comm_of_isAdmissibleGainAt hAdm).trans hAdm.2.2)
          rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
          rw [← mulVec_mulVec, hv, mulVec_zero]
        have hBKρ : ρ ∈ LinearMap.ker (B * K).mulVecLin := by
          rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, hxK, hBx]
        rw [hker_BK, LinearMap.mem_ker, mulVecLin_apply, hxK] at hBKρ
        exact hx hBKρ
      linarith
    · have hWtx : Wᵀ *ᵥ x = Wᵀ *ᵥ η := by
        rw [hx_eq, mulVec_add, ← hu, mulVec_mulVec, hWtK, zero_mulVec, zero_add]
      have hrangeW : LinearMap.range W.mulVecLin = LinearMap.ker Kᵀ.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨c, rfl⟩
          rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hKtW,
            zero_mulVec]
        · rw [← Matrix.rank, hker_Kt_dim, W.rank_eq_card_iff_mulVec_injective.mpr hW_inj,
            Fintype.card_fin]
      have hη_mem : η ∈ LinearMap.range W.mulVecLin := hrangeW ▸ hη_ker
      obtain ⟨c, hc⟩ := hη_mem
      simp only [mulVecLin_apply] at hc
      have hWtη_ne : Wᵀ *ᵥ η ≠ 0 := by
        intro hzero
        have hdot0 : η ⬝ᵥ η = 0 := by
          calc η ⬝ᵥ η = η ⬝ᵥ (W *ᵥ c) := by rw [hc]
            _ = Wᵀ *ᵥ η ⬝ᵥ c := (transpose_mulVec_dotProduct W η c).symm
            _ = 0 := by rw [hzero, zero_dotProduct]
        exact hη0 (dotProduct_self_eq_zero.mp hdot0)
      have hpos2 : 0 < x ⬝ᵥ ((W * Wᵀ) *ᵥ x) := by
        rw [hquadW, hWtx]
        exact lt_of_le_of_ne (dotProduct_self_star_nonneg (Wᵀ *ᵥ η))
          (fun hzero ↦ hWtη_ne (dotProduct_self_eq_zero.mp hzero.symm))
      linarith

/-- **Theorem 3.5 (`jssc-module.tex:350-356`, Eq. (6))**:
when `P ≻ 0` and `Bᵀ * P = -R_star * K` is consistent for some `R_star ≻ 0`, the positive definite
solutions `R` of `Bᵀ * P = -R * K` are precisely `R = particularRPosDef B P K + W * Wᵀ` with
`W ∈ ℝ^{m × (m - r_b)}` of full column rank and `Kᵀ * W = 0`. -/
theorem posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosDef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * P = -R * K ↔
      ∃ W : Matrix (Fin m) (Fin (m - B.rank)) ℝ,
        Function.Injective W.mulVec ∧ Kᵀ * W = 0 ∧ R = particularRPosDef B P K + W * Wᵀ := by
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hStrict : IsStrictAdmissibleGainAt B K :=
    (exists_posDef_posDef_feedbackEq_iff B K).mp ⟨R_star, P, hR_star, hP, hEq_star⟩
  exact posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq hP.posSemidef
    ⟨R_star, hR_star, hEq_star⟩ hStrict.2 R

/-- Full-column-rank specialization (`K.rank = m`) of Theorem 3.5: when `P ≽ 0`,
`Bᵀ * P = -R_star * K` is consistent for some `R_star ≻ 0`, and `K.rank = m`, the unique positive
definite solution of `Bᵀ * P = -R * K` is `particularRPosDef B P K`. -/
theorem posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K)
    (hK : K.rank = m) (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * P = -R * K ↔ R = particularRPosDef B P K := by
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hR_starunit : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star.isUnit
  have hB : B.rank = m := by
    refine le_antisymm B.rank_le_width ?_
    calc m = K.rank := hK.symm
      _ = (-R_star * K).rank := by
            rw [Matrix.neg_mul, rank_neg, rank_mul_eq_right_of_isUnit_det R_star K hR_starunit]
      _ = (Bᵀ * P).rank := by rw [hEq_star]
      _ ≤ Bᵀ.rank := rank_mul_le_left Bᵀ P
      _ = B.rank := rank_transpose B
  rw [posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq hP
    ⟨R_star, hR_star, hEq_star⟩ (hK.trans hB.symm) R]
  constructor
  · rintro ⟨W, _, _, rfl⟩
    have hW0 : W * Wᵀ = 0 := by
      ext r c; simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ False.elim (by have hj := j.2; omega)
    rw [hW0, add_zero]
  · rintro rfl
    refine ⟨0, fun x y _ ↦ ?_, by simp, by simp⟩
    ext j; exact False.elim (by have hj := j.2; omega)

end Theorem2

/-! ### 3. Single-Snapshot and Multi-Snapshot Uniqueness for Problem 1(a) -/

section Problem1aPointwise

variable {n m : ℕ}

/-- **Proposition 3.6 (`jssc-module.tex:415-421`, Eq. (8))**: if `Q, F ≽ 0`, `K` is continuous on
`[t₀, t_f]`,
`problem1aSolutions A B Q F K t₀ t_f` is nonempty, and `(K t₁).rank = m` at some
`t₁ ∈ [t₀, t_f]`, then `B` has full column rank `m`, `backwardSylvesterSol A Q B K F t₀ t_f t₁`
is positive semidefinite, and `problem1aSolutions A B Q F K t₀ t_f` has a unique element given by
`particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁)`. -/
theorem problem1a_wellPosed_of_exists_rank_eq
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f t₁ : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty)
    (ht₁ : t₁ ∈ Set.Icc t₀ t_f) (hKt₁ : (K t₁).rank = m) :
    B.rank = m ∧ Function.Injective B.mulVec ∧
      (backwardSylvesterSol A Q B K F t₀ t_f t₁).PosSemidef ∧
      (∃! R, R ∈ problem1aSolutions A B Q F K t₀ t_f) ∧
      particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁) ∈
        problem1aSolutions A B Q F K t₀ t_f ∧
      ∀ R ∈ problem1aSolutions A B Q F K t₀ t_f,
        R = particularRPosDef B (backwardSylvesterSol A Q B K F t₀ t_f t₁) (K t₁) := by
  obtain ⟨R_star, hR_star⟩ := hne
  have hR_star_mem := mem_problem1aSolutions_iff.mp hR_star
  have hR_starunit : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star_mem.1.isUnit
  set P := backwardSylvesterSol A Q B K F t₀ t_f
  have hB_rank : B.rank = m := by
    refine le_antisymm B.rank_le_width ?_
    calc m = (K t₁).rank := hKt₁.symm
      _ = (-R_star * K t₁).rank := by
            rw [Matrix.neg_mul, rank_neg, rank_mul_eq_right_of_isUnit_det R_star _ hR_starunit]
      _ = (Bᵀ * P t₁).rank := by rw [hR_star_mem.2 t₁ ht₁]
      _ ≤ Bᵀ.rank := rank_mul_le_left Bᵀ (P t₁)
      _ = B.rank := rank_transpose B
  have hP_eq := eqOn_matrixDRESol_of_isBackwardSylvesterOn ht hQ hR_star_mem.1 hF
    (isBackwardSylvesterOn_backwardSylvesterSol ht hK) hR_star_mem.2 backwardSylvesterSol_end
  have hPt₁_psd : (P t₁).PosSemidef := by
    have h1 := hP_eq ht₁
    dsimp only [P]
    rw [h1]
    exact posSemidef_matrixDRESol ht hQ hR_star_mem.1 hF t₁ ht₁
  have huniq : ∀ R ∈ problem1aSolutions A B Q F K t₀ t_f,
      R = particularRPosDef B (P t₁) (K t₁) := by
    intro R hR
    have hRm := mem_problem1aSolutions_iff.mp hR
    exact (posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq hPt₁_psd
      ⟨R_star, hR_star_mem.1, hR_star_mem.2 t₁ ht₁⟩ hKt₁ R).mp ⟨hRm.1, hRm.2 t₁ ht₁⟩
  have hR₀_eq : particularRPosDef B (P t₁) (K t₁) = R_star := (huniq R_star hR_star).symm
  have hR₀_mem : particularRPosDef B (P t₁) (K t₁) ∈ problem1aSolutions A B Q F K t₀ t_f :=
    hR₀_eq ▸ hR_star
  exact ⟨hB_rank, B.rank_eq_card_iff_mulVec_injective.mp (by simpa using hB_rank), hPt₁_psd,
    ⟨particularRPosDef B (P t₁) (K t₁), hR₀_mem, huniq⟩, hR₀_mem, huniq⟩

/-- Horizontal concatenation `K_hat = [K(t₁), ..., K(t_s)] : Matrix (Fin m) (Fin s × Fin n) ℝ`
of feedback snapshots (Remark 3.7, `jssc-module.tex:436`). -/
@[expose] def stackedGainSnapshots {n m s : ℕ}
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t : Fin s → ℝ) :
    Matrix (Fin m) (Fin s × Fin n) ℝ :=
  Matrix.of fun r p ↦ K (t p.1) r p.2

/-- Definitional formula for `Papers.«arxiv-2510.04083».stackedGainSnapshots`. -/
theorem stackedGainSnapshots_def {n m s : ℕ}
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t : Fin s → ℝ) :
    stackedGainSnapshots K t = Matrix.of fun r p ↦ K (t p.1) r p.2 := rfl

/-- Vertical concatenation `P_hat` with `P_hatᵀ = [P(t₁)ᵀ, ..., P(t_s)ᵀ]` of backward Sylvester
snapshots (Remark 3.7, `jssc-module.tex:436`). -/
@[expose] noncomputable def stackedSylvesterSnapshots {n m s : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (t₀ t_f : ℝ) (t : Fin s → ℝ) : Matrix (Fin s × Fin n) (Fin n) ℝ :=
  Matrix.of fun p c ↦ backwardSylvesterSol A Q B K F t₀ t_f (t p.1) p.2 c

/-- Definitional formula for `Papers.«arxiv-2510.04083».stackedSylvesterSnapshots`. -/
theorem stackedSylvesterSnapshots_def {n m s : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (t₀ t_f : ℝ) (t : Fin s → ℝ) :
    stackedSylvesterSnapshots A Q B K F t₀ t_f t =
      Matrix.of fun p c ↦ backwardSylvesterSol A Q B K F t₀ t_f (t p.1) p.2 c := rfl

/-- **Remark 3.7 (`jssc-module.tex:436-438`)**: if `Q, F ≽ 0`, `K` is continuous on
`[t₀, t_f]`, and `s` snapshots `t i ∈ [t₀, t_f]` yield a full-row-rank stacked feedback matrix
`K_hat` (`K_hat.rank = m`), then `K_hat * K_hatᵀ` is invertible and any
`R ∈ problem1aSolutions A B Q F K t₀ t_f` is uniquely recovered by
`R = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B)`. -/
theorem eq_neg_inv_mul_stackedSnapshots_of_mem_problem1aSolutions {s : ℕ}
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {t : Fin s → ℝ}
    (ht_le : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (ht : ∀ i : Fin s, t i ∈ Set.Icc t₀ t_f)
    (hK_hat : (stackedGainSnapshots K t).rank = m) :
    let K_hat := stackedGainSnapshots K t
    let P_hat := stackedSylvesterSnapshots A Q B K F t₀ t_f t
    IsUnit (K_hat * K_hatᵀ) ∧
      (∀ R ∈ problem1aSolutions A B Q F K t₀ t_f,
        R = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B)) ∧
      (problem1aSolutions A B Q F K t₀ t_f).Subsingleton := by
  classical
  intro K_hat P_hat
  have hunit : IsUnit (K_hat * K_hatᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card K_hat).mpr (by simpa [K_hat] using hK_hat)
  have hdet : IsUnit (K_hat * K_hatᵀ).det := (isUnit_iff_isUnit_det _).mp hunit
  have hrec : ∀ R ∈ problem1aSolutions A B Q F K t₀ t_f,
      R = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B) := by
    intro R hR
    have hRm := mem_problem1aSolutions_iff.mp hR
    have hRsymm : R.IsSymm := hRm.1.isHermitian.isSymm
    have hP_eq := eqOn_matrixDRESol_of_isBackwardSylvesterOn ht_le hQ hRm.1 hF
      (isBackwardSylvesterOn_backwardSylvesterSol ht_le hK) hRm.2 backwardSylvesterSol_end
    have hPsymm : ∀ i : Fin s, (backwardSylvesterSol A Q B K F t₀ t_f (t i)).IsSymm := fun i ↦ by
      rw [hP_eq (ht i)]
      exact isSymm_matrixDRESol ht_le hQ hRm.1 hF (t i) (ht i)
    have hPB : ∀ i : Fin s,
        backwardSylvesterSol A Q B K F t₀ t_f (t i) * B = -(K (t i))ᵀ * R := fun i ↦ by
      calc backwardSylvesterSol A Q B K F t₀ t_f (t i) * B
          = (backwardSylvesterSol A Q B K F t₀ t_f (t i))ᵀ * B := by rw [(hPsymm i).eq]
        _ = (Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f (t i))ᵀ := by
              rw [transpose_mul, transpose_transpose]
        _ = (-R * K (t i))ᵀ := by rw [hRm.2 (t i) (ht i)]
        _ = -(K (t i))ᵀ * R := by
              rw [Matrix.neg_mul, transpose_neg, transpose_mul, hRsymm.eq, Matrix.neg_mul]
    have hKP_eq : K_hat * P_hat * B = -((K_hat * K_hatᵀ) * R) := by
      ext a d
      rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin s,
          (∑ c : Fin n, ∑ j : Fin n, K_hat a (i, j) * P_hat (i, j) c * B c d) =
          -(∑ x : Fin m, ∑ j : Fin n, K_hat a (i, j) * K_hatᵀ (i, j) x * R x d) := fun i ↦ by
        have h1 : (∑ c : Fin n, ∑ j : Fin n, K_hat a (i, j) * P_hat (i, j) c * B c d) =
            (K (t i) * (backwardSylvesterSol A Q B K F t₀ t_f (t i) * B)) a d := by
          simp only [Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          exact mul_assoc (K (t i) a j) _ (B c d)
        rw [h1, hPB i]
        have h2 : (K (t i) * (-(K (t i))ᵀ * R)) a d = -((K (t i) * (K (t i))ᵀ * R) a d) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_apply]
        rw [h2]
        congr 1
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]; rfl
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp_rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    have hKP_eq' : -(K_hat * K_hatᵀ) * R = K_hat * P_hat * B := by
      rw [Matrix.neg_mul, hKP_eq]
    calc R = ((K_hat * K_hatᵀ)⁻¹ * (K_hat * K_hatᵀ)) * R := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = -((K_hat * K_hatᵀ)⁻¹ * (-(K_hat * K_hatᵀ) * R)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B) := by
            rw [hKP_eq']; simp only [Matrix.mul_assoc]
  exact ⟨hunit, hrec, fun R₁ hR₁ R₂ hR₂ ↦ (hrec R₁ hR₁).trans (hrec R₂ hR₂).symm⟩

private lemma exists_stackedGainSnapshots_rank_eq_aux
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (hrow : ∀ v : Fin m → ℝ, (∀ t ∈ Set.Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0) → v = 0) :
    ∀ k : ℕ, ∀ (s : ℕ) (t : Fin s → ℝ),
      0 < s → (∀ i : Fin s, t i ∈ Set.Icc t₀ t_f) →
      m - (stackedGainSnapshots K t).rank ≤ k →
      ∃ (s' : ℕ) (t' : Fin s' → ℝ), 0 < s' ∧ (∀ i : Fin s', t' i ∈ Set.Icc t₀ t_f) ∧
        (stackedGainSnapshots K t').rank = m := by
  classical
  intro k
  induction k with
  | zero =>
    intro s t hs hmem hle
    have hle_m : (stackedGainSnapshots K t).rank ≤ m :=
      (stackedGainSnapshots K t).rank_le_card_height.trans (Fintype.card_fin m).le
    exact ⟨s, t, hs, hmem, le_antisymm hle_m (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hle))⟩
  | succ k ih =>
    intro s t hs hmem hle
    let K_hat := stackedGainSnapshots K t
    by_cases hfull : K_hat.rank = m
    · exact ⟨s, t, hs, hmem, hfull⟩
    · have hle_m : K_hat.rank ≤ m := K_hat.rank_le_card_height.trans (Fintype.card_fin m).le
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker K_hatᵀ.mulVecLin) := by
        have hdim := K_hatᵀ.mulVecLin.finrank_range_add_finrank_ker
        rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin] at hdim
        omega
      have hker_ne : LinearMap.ker K_hatᵀ.mulVecLin ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      obtain ⟨t_new, ht_new_mem, ht_new_ne⟩ :
          ∃ t_new ∈ Set.Icc t₀ t_f, (K t_new)ᵀ *ᵥ v ≠ 0 := by
        by_contra! hzero; exact hv_ne (hrow v hzero)
      let t' : Fin (s + 1) → ℝ := Fin.snoc t t_new
      have ht'_mem : ∀ i : Fin (s + 1), t' i ∈ Set.Icc t₀ t_f := fun i ↦
        Fin.lastCases (by simp [t', Fin.snoc_last, ht_new_mem])
          (fun j ↦ by simp [t', Fin.snoc_castSucc, hmem j]) i
      let K_hat' := stackedGainSnapshots K t'
      have hker_le : LinearMap.ker K_hat'ᵀ.mulVecLin ≤ LinearMap.ker K_hatᵀ.mulVecLin := by
        intro w hw; rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢; ext ⟨i, j⟩
        simpa [K_hat, K_hat', stackedGainSnapshots, mulVec, dotProduct, transpose_apply,
          t', Fin.snoc_castSucc] using congrFun hw (i.castSucc, j)
      have hv_not_ker' : v ∉ LinearMap.ker K_hat'ᵀ.mulVecLin := by
        intro hv'; rw [LinearMap.mem_ker, mulVecLin_apply] at hv'; apply ht_new_ne; ext j
        simpa [K_hat', stackedGainSnapshots, mulVec, dotProduct, transpose_apply,
          t', Fin.snoc_last] using congrFun hv' (Fin.last s, j)
      have hker_finrank_lt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hker_le fun heq ↦ hv_not_ker' (heq ▸ hv_ker))
      have hrank_lt : K_hat.rank < K_hat'.rank := by
        have h1 := K_hatᵀ.mulVecLin.finrank_range_add_finrank_ker
        have h2 := K_hat'ᵀ.mulVecLin.finrank_range_add_finrank_ker
        rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin] at h1 h2
        omega
      exact ih (s + 1) t' (Nat.succ_pos s) ht'_mem
        (by dsimp only [K_hat, K_hat'] at hrank_lt; omega)

/-- **Remark 3.7 (existential finite snapshot sequence, row-independence form)**
(`jssc-module.tex:436-438`): if `t₀ ≤ t_f` and the rows of `K(t)` are linearly independent over
`[t₀, t_f]`, then there exists a finite sequence `t : Fin s → ℝ` (`0 < s`) in `[t₀, t_f]` such
that `stackedGainSnapshots K t` has full row rank `m`. -/
theorem exists_stackedGainSnapshots_rank_eq_of_rowIndep
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht_le : t₀ ≤ t_f)
    (hrow : ∀ v : Fin m → ℝ, (∀ t ∈ Set.Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0) → v = 0) :
    ∃ (s : ℕ) (t : Fin s → ℝ), 0 < s ∧ (∀ i : Fin s, t i ∈ Set.Icc t₀ t_f) ∧
      (stackedGainSnapshots K t).rank = m :=
  exists_stackedGainSnapshots_rank_eq_aux hrow m 1 (fun _ ↦ t₀) Nat.one_pos
    (fun _ ↦ ⟨le_refl t₀, ht_le⟩) (Nat.sub_le m _)

/-- **Remark 3.7 (existential finite snapshot sequence from `L₁` nonsingularity)**
(`jssc-module.tex:436-438`): if `t₀ < t_f`, `K` is continuous on `[t₀, t_f]`, and
`L₁ = gramFeedback K t₀ t_f` is nonsingular, then there exists a finite sequence `t : Fin s → ℝ`
(`0 < s`) in `[t₀, t_f]` such that `K_hat = stackedGainSnapshots K t` has full row rank `m`. -/
theorem exists_stackedGainSnapshots_rank_eq_of_isUnit_gramFeedback
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hL₁ : IsUnit (gramFeedback K t₀ t_f)) :
    ∃ (s : ℕ) (t : Fin s → ℝ), 0 < s ∧ (∀ i : Fin s, t i ∈ Set.Icc t₀ t_f) ∧
      (stackedGainSnapshots K t).rank = m :=
  exists_stackedGainSnapshots_rank_eq_of_rowIndep ht.le
    ((isUnit_gramFeedback_iff ht hK).mp hL₁)

/-- **Remark 3.7 (full existential + multi-snapshot unique recovery from `L₁` nonsingularity)**
(`jssc-module.tex:436-438`): if `t₀ < t_f`, `Q, F ≽ 0`, `K` is continuous on `[t₀, t_f]`, and
`L₁ = gramFeedback K t₀ t_f` is nonsingular, then there exists a finite snapshot sequence
`t : Fin s → ℝ` (`0 < s`) in `[t₀, t_f]` such that `K_hat = stackedGainSnapshots K t` has full
row rank `m`, `K_hat * K_hatᵀ` is invertible, and any `R ∈ problem1aSolutions A B Q F K t₀ t_f`
is uniquely recovered by `R = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B)`. -/
theorem exists_stackedGainSnapshots_recovery_of_isUnit_gramFeedback
    {A Q F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.PosSemidef) (hF : F.PosSemidef)
    (hK : ContinuousOn K (Set.Icc t₀ t_f))
    (hL₁ : IsUnit (gramFeedback K t₀ t_f)) :
    ∃ (s : ℕ) (t : Fin s → ℝ), 0 < s ∧ (∀ i : Fin s, t i ∈ Set.Icc t₀ t_f) ∧
      let K_hat := stackedGainSnapshots K t
      let P_hat := stackedSylvesterSnapshots A Q B K F t₀ t_f t
      K_hat.rank = m ∧ IsUnit (K_hat * K_hatᵀ) ∧
        (∀ R ∈ problem1aSolutions A B Q F K t₀ t_f,
          R = -((K_hat * K_hatᵀ)⁻¹ * K_hat * P_hat * B)) ∧
        (problem1aSolutions A B Q F K t₀ t_f).Subsingleton := by
  obtain ⟨s, t, hs, ht_mem, hrank⟩ :=
    exists_stackedGainSnapshots_rank_eq_of_isUnit_gramFeedback ht hK hL₁
  obtain ⟨hunit, hrec, hsub⟩ :=
    eq_neg_inv_mul_stackedSnapshots_of_mem_problem1aSolutions ht.le hQ hF hK ht_mem hrank
  exact ⟨s, t, hs, ht_mem, hrank, hunit, hrec, hsub⟩

end Problem1aPointwise

/-! ### 4. Reconstruction When `P` Is Positive Semidefinite (Proposition 3.8 & Appendix B) -/

section Proposition3

variable {n m : ℕ}

/-- Particular symmetric solution
`R₂ = -Bᵀ * P * K† - (K†)ᵀ * P * B + (K†)ᵀ * Kᵀ * Bᵀ * P * K†` of `Bᵀ * P = -R * K` when `P ≽ 0`
(Eq. (9), `jssc-module.tex:455`). -/
@[expose] noncomputable def particularRPosSemidef (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -Bᵀ * P * K.pinv - K.pinvᵀ * P * B + K.pinvᵀ * Kᵀ * Bᵀ * P * K.pinv

/-- Definitional formula for `Papers.«arxiv-2510.04083».particularRPosSemidef`. -/
theorem particularRPosSemidef_def (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    particularRPosSemidef B P K =
      -Bᵀ * P * K.pinv - K.pinvᵀ * P * B + K.pinvᵀ * Kᵀ * Bᵀ * P * K.pinv := rfl

/-- **Appendix B (`jssc-module.tex:1128-1137`)**: when `P ≽ 0` and `Bᵀ * P = -R_star * K` is
consistent for some `R_star ≻ 0`, `R₂ = particularRPosSemidef B P K` is symmetric and satisfies
`Bᵀ * P = -R₂ * K`. -/
theorem particularRPosSemidef_props_of_feedbackEq
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K) :
    (particularRPosSemidef B P K).IsSymm ∧ Bᵀ * P = -(particularRPosSemidef B P K) * K := by
  obtain ⟨hPBK_symm, _⟩ := isSymm_and_neg_posSemidef_mul_mul_of_feedbackEq hP hCons
  obtain ⟨R_star, _, hEq_star⟩ := hCons
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hKtBtP : Kᵀ * Bᵀ * P = P * B * K := by
    calc Kᵀ * Bᵀ * P = (P * B * K)ᵀ := by
          simp only [transpose_mul, hPsymm.eq, Matrix.mul_assoc]
      _ = P * B * K := hPBK_symm.eq
  have hR₂_symm : (particularRPosSemidef B P K).IsSymm := by
    rw [particularRPosSemidef_def, IsSymm]
    simp only [transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose,
      hPsymm.eq, Matrix.neg_mul, Matrix.mul_assoc]
    have hterm3 : K.pinvᵀ * (P * (B * (K * K.pinv))) =
        K.pinvᵀ * (Kᵀ * (Bᵀ * (P * K.pinv))) := by
      calc K.pinvᵀ * (P * (B * (K * K.pinv)))
          = K.pinvᵀ * ((P * B * K) * K.pinv) := by simp only [Matrix.mul_assoc]
        _ = K.pinvᵀ * ((Kᵀ * Bᵀ * P) * K.pinv) := by rw [hKtBtP]
        _ = K.pinvᵀ * (Kᵀ * (Bᵀ * (P * K.pinv))) := by simp only [Matrix.mul_assoc]
    rw [hterm3]; abel
  have hR₂K : particularRPosSemidef B P K * K = -(Bᵀ * P) := by
    rw [particularRPosSemidef_def]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    have hterm3 : K.pinvᵀ * (Kᵀ * (Bᵀ * (P * (K.pinv * K)))) = K.pinvᵀ * (P * (B * K)) := by
      calc K.pinvᵀ * (Kᵀ * (Bᵀ * (P * (K.pinv * K))))
          = K.pinvᵀ * ((Kᵀ * Bᵀ * P) * (K.pinv * K)) := by simp only [Matrix.mul_assoc]
        _ = K.pinvᵀ * ((P * B * K) * (K.pinv * K)) := by rw [hKtBtP]
        _ = K.pinvᵀ * (P * (B * (K * K.pinv * K))) := by simp only [Matrix.mul_assoc]
        _ = K.pinvᵀ * (P * (B * K)) := by rw [mul_pinv_mul_self]
    rw [hterm3, sub_add_cancel]
    calc -(Bᵀ * (P * (K.pinv * K))) = -((Bᵀ * P) * (K.pinv * K)) := by simp only [Matrix.mul_assoc]
      _ = -((-R_star * K) * (K.pinv * K)) := by rw [hEq_star]
      _ = R_star * (K * K.pinv * K) := by
            simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = R_star * K := by rw [mul_pinv_mul_self]
      _ = -(Bᵀ * P) := by
            calc R_star * K = -(-R_star * K) := by rw [Matrix.neg_mul, neg_neg]
              _ = -(Bᵀ * P) := by rw [hEq_star]
  refine ⟨hR₂_symm, ?_⟩
  calc Bᵀ * P = -(-(Bᵀ * P)) := (neg_neg _).symm
    _ = -(particularRPosSemidef B P K * K) := by rw [hR₂K]
    _ = -(particularRPosSemidef B P K) * K := (Matrix.neg_mul _ _).symm

/-- **Proposition 3.8 (`jssc-module.tex:453-463`)** — symmetric
solution affine parametrization: when `P ≽ 0` and `Bᵀ * P = -R_star * K` is consistent for some
`R_star ≻ 0`, the symmetric solutions of `Bᵀ * P = -R * K` are precisely
`R = particularRPosSemidef B P K + Y` with `Y.IsSymm` and `Kᵀ * Y = 0`. -/
theorem isSymm_feedbackEq_iff_particularRPosSemidef_add
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    R.IsSymm ∧ Bᵀ * P = -R * K ↔
      ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.IsSymm ∧ Kᵀ * Y = 0 ∧
        R = particularRPosSemidef B P K + Y := by
  obtain ⟨hR₂_symm, hBtP₂⟩ := particularRPosSemidef_props_of_feedbackEq hP hCons
  set R₂ := particularRPosSemidef B P K
  constructor
  · rintro ⟨hR_symm, hEq⟩
    refine ⟨R - R₂, hR_symm.sub hR₂_symm, ?_, (add_sub_cancel R₂ R).symm⟩
    have hsubK : (R - R₂) * K = 0 := by
      have hRK : R * K = -(Bᵀ * P) := by
        calc R * K = -(-R * K) := by rw [Matrix.neg_mul, neg_neg]
          _ = -(Bᵀ * P) := by rw [hEq]
      have hR₂K : R₂ * K = -(Bᵀ * P) := by
        calc R₂ * K = -(-R₂ * K) := by rw [Matrix.neg_mul, neg_neg]
          _ = -(Bᵀ * P) := by rw [hBtP₂]
      simp only [Matrix.sub_mul, hRK, hR₂K, sub_self]
    calc Kᵀ * (R - R₂) = ((R - R₂) * K)ᵀ := by rw [transpose_mul, (hR_symm.sub hR₂_symm).eq]
      _ = 0 := by rw [hsubK, transpose_zero]
  · rintro ⟨Y, hY_symm, hKtY, rfl⟩
    have hYK : Y * K = 0 := by
      calc Y * K = (Kᵀ * Y)ᵀ := by rw [transpose_mul, hY_symm.eq, transpose_transpose]
        _ = 0 := by rw [hKtY, transpose_zero]
    refine ⟨hR₂_symm.add hY_symm, ?_⟩
    calc Bᵀ * P = -R₂ * K := hBtP₂
      _ = -((R₂ + Y) * K) := by rw [Matrix.neg_mul, Matrix.add_mul, hYK, add_zero]
      _ = -(R₂ + Y) * K := (Matrix.neg_mul _ _).symm

/-- **Proposition 3.8, Eq. (10) (`jssc-module.tex:459`)** — positive definite
solution set `𝒱_R`: when `P ≽ 0` and `Bᵀ * P = -R_star * K` is consistent for some `R_star ≻ 0`,
`R ≻ 0 ∧ Bᵀ * P = -R * K ↔
  R ≻ 0 ∧ ∃ Y, Y.IsSymm ∧ Kᵀ * Y = 0 ∧ R = particularRPosSemidef B P K + Y`. -/
theorem posDef_feedbackEq_iff_particularRPosSemidef_add
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : P.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * P = -R_star * K)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * P = -R * K ↔
      R.PosDef ∧ ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.IsSymm ∧ Kᵀ * Y = 0 ∧
        R = particularRPosSemidef B P K + Y := by
  constructor
  · rintro ⟨hR, hEq⟩
    exact ⟨hR, (isSymm_feedbackEq_iff_particularRPosSemidef_add hP hCons R).mp
      ⟨hR.isHermitian.isSymm, hEq⟩⟩
  · rintro ⟨hR, hEx⟩
    exact ⟨hR, ((isSymm_feedbackEq_iff_particularRPosSemidef_add hP hCons R).mpr hEx).2⟩

end Proposition3

/-! ### 5. Reconstruction of `R` from Terminal Cost `F` — Problem 1(b) (Proposition 3.9) -/

section Proposition4

variable {n m : ℕ}

/-- Rank-deficiency and full-rank characterization for `F * B` in Proposition 3.9
(`jssc-module.tex:487-499`):
1. In general, `B.rank = m ∧ F.PosDef → (F * B).rank = m`, and
   `(F * B).rank = m → B.rank = m ∧ K_f.rank = m`.
2. When `m = n`, `(F * B).rank = n ↔ B.rank = n ∧ F.PosDef`. -/
theorem rank_mul_eq_card_of_feedbackEq
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K_f : Matrix (Fin m) (Fin n) ℝ} (hF : F.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * F = -R_star * K_f) :
    (B.rank = m ∧ F.PosDef → (F * B).rank = m) ∧
      ((F * B).rank = m → B.rank = m ∧ K_f.rank = m) := by
  obtain ⟨R_star, hR_star, hEq_star⟩ := hCons
  have hFsymm : F.IsSymm := hF.isHermitian.isSymm
  have hR_starunit : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star.isUnit
  refine ⟨?_, ?_⟩
  · rintro ⟨hB, hFpd⟩
    have hFunit : IsUnit F.det := (isUnit_iff_isUnit_det F).mp hFpd.isUnit
    exact (rank_mul_eq_right_of_isUnit_det F B hFunit).trans hB
  · intro hFB
    have hB : B.rank = m :=
      le_antisymm B.rank_le_width (le_trans (le_of_eq hFB.symm) (rank_mul_le_right F B))
    have hKf : K_f.rank = m := by
      calc K_f.rank = (-R_star * K_f).rank := by
            rw [Matrix.neg_mul, rank_neg, rank_mul_eq_right_of_isUnit_det R_star K_f hR_starunit]
        _ = (Bᵀ * F).rank := by rw [hEq_star]
        _ = (F * B).rank := by
              rw [← rank_transpose, transpose_mul, hFsymm.eq, transpose_transpose]
        _ = m := hFB
    exact ⟨hB, hKf⟩

/-- Full-rank equivalence `(F * B).rank = n ↔ B.rank = n ∧ F.PosDef` when `m = n`
(Proposition 3.9, `jssc-module.tex:487`). -/
theorem rank_mul_eq_card_iff_rank_eq_and_posDef
    {B F K_f : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin n) (Fin n) ℝ, R_star.PosDef ∧ Bᵀ * F = -R_star * K_f) :
    (F * B).rank = n ↔ B.rank = n ∧ F.PosDef := by
  refine ⟨fun hFB ↦ ?_, (rank_mul_eq_card_of_feedbackEq hF hCons).1⟩
  have hB := ((rank_mul_eq_card_of_feedbackEq hF hCons).2 hFB).1
  have hFrank : F.rank = n :=
    le_antisymm F.rank_le_height (le_trans (le_of_eq hFB.symm) (rank_mul_le_left F B))
  have hFinj : Function.Injective F.mulVec :=
    F.rank_eq_card_iff_mulVec_injective.mp (by simpa using hFrank)
  exact ⟨hB, hF.posDef_iff_mulVec_injective.mpr hFinj⟩

/-- **Proposition 3.9, Case 1 (`jssc-module.tex:487-491`, Eq. (11))**: when `F ≽ 0`, `Bᵀ * F =
-R_star * K_f` is consistent for
some `R_star ≻ 0`, and `(F * B).rank = m`, `R = particularRPosDef B F K_f` is the unique positive
definite solution of `Bᵀ * F = -R * K_f`. -/
theorem problem1b_terminal_unique_of_rank_eq
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K_f : Matrix (Fin m) (Fin n) ℝ} (hF : F.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * F = -R_star * K_f)
    (hFB : (F * B).rank = m) (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * F = -R * K_f ↔ R = particularRPosDef B F K_f := by
  have hKf := ((rank_mul_eq_card_of_feedbackEq hF hCons).2 hFB).2
  exact posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq hF hCons hKf R

/-- **Proposition 3.9, Case 2 (`jssc-module.tex:494-497`, Eq. (12))**: when `F ≽ 0`, `Bᵀ * F =
-R_star * K_f` is consistent for
some `R_star ≻ 0`, `(F * B).rank < m`, and `K_f.rank = B.rank`, the positive definite solutions `R`
of `Bᵀ * F = -R * K_f` are precisely `R = particularRPosDef B F K_f + W * Wᵀ` with
`W ∈ ℝ^{m × (m - r_b)}` of full column rank and `K_fᵀ * W = 0`. -/
theorem problem1b_terminal_iff_of_rank_lt_of_rank_eq
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K_f : Matrix (Fin m) (Fin n) ℝ} (hF : F.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * F = -R_star * K_f)
    (_hFB : (F * B).rank < m) (hKf : K_f.rank = B.rank)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * F = -R * K_f ↔
      ∃ W : Matrix (Fin m) (Fin (m - B.rank)) ℝ,
        Function.Injective W.mulVec ∧ K_fᵀ * W = 0 ∧ R = particularRPosDef B F K_f + W * Wᵀ :=
  posDef_feedbackEq_iff_particularRPosDef_add_mul_transpose_of_rank_eq hF hCons hKf R

/-- **Proposition 3.9, Case 3 (`jssc-module.tex:498-499`)**: when `F ≽ 0`,
`Bᵀ * F = -R_star * K_f` is consistent for some `R_star ≻ 0`, `(F * B).rank < m`, and
`K_f.rank < B.rank`, the positive definite solutions `R` of `Bᵀ * F = -R * K_f` are precisely
`R = particularRPosSemidef B F K_f + Y` with `R ≻ 0`, `Y.IsSymm`, and `K_fᵀ * Y = 0`. -/
theorem problem1b_terminal_iff_of_rank_lt_of_rank_lt
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K_f : Matrix (Fin m) (Fin n) ℝ} (hF : F.PosSemidef)
    (hCons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.PosDef ∧ Bᵀ * F = -R_star * K_f)
    (_hFB : (F * B).rank < m) (_hKf : K_f.rank < B.rank)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    R.PosDef ∧ Bᵀ * F = -R * K_f ↔
      R.PosDef ∧ ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.IsSymm ∧ K_fᵀ * Y = 0 ∧
        R = particularRPosSemidef B F K_f + Y :=
  posDef_feedbackEq_iff_particularRPosSemidef_add hF hCons R

/-- Every `R ∈ problem1bSolutions A B F K t₀ t_f` (with `t₀ ≤ t_f`) satisfies `R.PosDef` and the
terminal boundary equation `Bᵀ * F = -R * K t_f`. -/
theorem mem_problem1bSolutions_imp_terminal_feedbackEq
    {A F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (ht : t₀ ≤ t_f) (hR : R ∈ problem1bSolutions A B F K t₀ t_f) :
    R.PosDef ∧ Bᵀ * F = -R * K t_f := by
  obtain ⟨Q, hGen⟩ := mem_problem1bSolutions_iff.mp hR
  rcases isGeneratedFeedback_iff.mp hGen with ⟨_, _, hRpd, hEq⟩
  have htf : t_f ∈ Set.Icc t₀ t_f := ⟨ht, le_refl t_f⟩
  have hAt := hEq t_f htf
  rw [matrixDRESol_end] at hAt
  exact ⟨hRpd, hAt⟩

/-- Unique recovery for Problem 1(b) when `(F * B).rank = m`: every
`R ∈ problem1bSolutions A B F K t₀ t_f` equals `particularRPosDef B F (K t_f)`. -/
theorem eq_particularRPosDef_of_mem_problem1bSolutions_of_rank_eq
    {A F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (ht : t₀ ≤ t_f) (hF : F.PosSemidef) (hFB : (F * B).rank = m)
    (hR : R ∈ problem1bSolutions A B F K t₀ t_f) :
    R = particularRPosDef B F (K t_f) := by
  have hterm := mem_problem1bSolutions_imp_terminal_feedbackEq ht hR
  exact (problem1b_terminal_unique_of_rank_eq hF ⟨R, hterm⟩ hFB R).mp hterm

end Proposition4

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finTwoProj_eq :
    Matrix.of ![![(1 : ℝ), 0], ![0, 0]] = diagonal ![(1 : ℝ), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rank_finTwoProj : (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).rank = 1 := by
  rw [finTwoProj_eq, Matrix.rank_diagonal, Fintype.card_subtype]
  have hs : (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : ℝ), 0] i) ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp
  rw [hs, Finset.card_singleton]

/-- Concrete `Fin 2` witnesses verifying Theorem 3.5 (both full-rank `r_b = 2` and rank-1 `r_b = 1`
with explicit `W`), Proposition 3.6 (single-time unique recovery for Problem 1a), Proposition 3.8
(`P ≽ 0` affine parametrization), and Proposition 3.9 (Problem 1b unique and rank-deficient terminal
regimes):
1. Theorem 3.5 (`r_b = 2`): `B = I₂`, `P = diag(2, 4)`, `K = diag(-1, -2)` recovers
   `particularRPosDef B P K = 2 • I₂` uniquely.
2. Theorem 3.5 (`r_b = 1`): `B = diag(1, 0)`, `P = I₂`, `K = diag(-1, 0)` yields
   `particularRPosDef B P K = diag(1, 0)` and `W = [0; 1]` with `Kᵀ * W = 0` and
   `particularRPosDef B P K + W * Wᵀ = I₂`.
3. Proposition 3.6: the closed-loop rotation trajectory on `[0, 1]` at `t₁ = 0` uniquely recovers
   `R = I₂` in `problem1aSolutions`.
4. Proposition 3.8: `B = I₂`, `P = diag(1, 0)`, `K = diag(-1, 0)` yields
   `particularRPosSemidef B P K = diag(1, 0)` and `Y = diag(0, 3)` yields `R = diag(1, 3)`.
5. Proposition 3.9: `(F * B).rank = 2` uniquely recovers `R = I₂` in `problem1bSolutions`, while
   `F = diag(1, 0)` with `B = I₂` and `K_f = diag(-1, 0)` falls in Case 3 (`K_f.rank < B.rank`). -/
theorem inverseLQR_pointwise_fin2_witnesses :
    let P_pd : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 4]
    let K_pd : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-1 : ℝ), -2]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
    let W₁ : Matrix (Fin 2) (Fin (2 - B₁.rank)) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let A_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let K_rot : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ -((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let Y₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 3]
    (particularRPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) P_pd K_pd = diagonal ![(2 : ℝ), 2] ∧
      ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
        R.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * P_pd = -R * K_pd ↔
          R = diagonal ![(2 : ℝ), 2]) ∧
    (particularRPosDef B₁ 1 K₁ = B₁ ∧ Function.Injective W₁.mulVec ∧ K₁ᵀ * W₁ = 0 ∧
      particularRPosDef B₁ 1 K₁ + W₁ * W₁ᵀ = 1) ∧
    ((∃! R, R ∈ problem1aSolutions A_rot 1 0 1 K_rot 0 1) ∧
      particularRPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (backwardSylvesterSol A_rot 0 1 K_rot 1 0 1 0) (K_rot 0) = 1) ∧
    (particularRPosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁ K₁ = B₁ ∧
      Y₃.IsSymm ∧ K₁ᵀ * Y₃ = 0 ∧
      (particularRPosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁ K₁ + Y₃).PosDef) ∧
    ((∀ R ∈ problem1bSolutions A_rot 1 1 K_rot 0 1, R = 1) ∧
      (B₁ * (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank < 2 ∧
      K₁.rank < (1 : Matrix (Fin 2) (Fin 2) ℝ).rank) := by
  intro P_pd K_pd B₁ K₁ W₁ A_rot K_rot Y₃
  have hP_pd : P_pd.PosDef := PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hR₂ : (diagonal ![(2 : ℝ), 2]).PosDef :=
    PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hEq_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * P_pd = -(diagonal ![(2 : ℝ), 2]) * K_pd := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_pd, K_pd]; norm_num
  have hThm2_full :
      particularRPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) P_pd K_pd = diagonal ![(2 : ℝ), 2] ∧
        ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
          R.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * P_pd = -R * K_pd ↔
            R = diagonal ![(2 : ℝ), 2] := by
    have hK_pd_rank : K_pd.rank = 2 := by
      have hunit : IsUnit K_pd := by
        rw [isUnit_iff_isUnit_det]
        have hdet : K_pd.det = 2 := by simp [K_pd]
        rw [hdet]; norm_num
      simpa using K_pd.rank_eq_card_iff_mulVec_injective.mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    have hiff := posDef_feedbackEq_iff_eq_particularRPosDef_of_rank_eq hP_pd.posSemidef
      ⟨diagonal ![(2 : ℝ), 2], hR₂, hEq_pd⟩ hK_pd_rank
    have hR₀ : particularRPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) P_pd K_pd =
        diagonal ![(2 : ℝ), 2] :=
      ((hiff (diagonal ![(2 : ℝ), 2])).mp ⟨hR₂, hEq_pd⟩).symm
    exact ⟨hR₀, fun R ↦ by rw [hiff R, hR₀]⟩
  have hB₁_rank : B₁.rank = 1 := rank_finTwoProj
  have hK₁_neg : K₁ = -B₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, K₁]
  have hK₁_pinv : K₁.pinv = K₁ := by
    rw [hK₁_neg, pinv_neg, show B₁.pinv = B₁ from pinv_fin_two_proj]
  have hR₀_rank1 : particularRPosDef B₁ 1 K₁ = B₁ := by
    have hPBK : (1 : Matrix (Fin 2) (Fin 2) ℝ) * B₁ * K₁ = K₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, K₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [particularRPosDef_def, hPBK, hK₁_pinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, K₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hdim1 : 2 - B₁.rank = 1 := by omega
  have hsub1 : ∀ k : Fin (2 - B₁.rank), k.1 = 0 := fun k ↦ by
    have hk : k.1 < 1 := hdim1 ▸ k.2
    omega
  have hW₁_inj : Function.Injective W₁.mulVec := by
    intro x y hxy; ext j
    have h1 := congrFun hxy 1
    simp only [W₁, mulVec, dotProduct, of_apply, ↓reduceIte, one_mul] at h1
    have huniq : ∀ k ∈ Finset.univ, k ≠ j → x k = 0 := fun k _ hk ↦
      False.elim (hk (Fin.ext ((hsub1 k).trans (hsub1 j).symm)))
    have huniq' : ∀ k ∈ Finset.univ, k ≠ j → y k = 0 := fun k _ hk ↦
      False.elim (hk (Fin.ext ((hsub1 k).trans (hsub1 j).symm)))
    rw [Finset.sum_eq_single j huniq (fun h ↦ False.elim (h (Finset.mem_univ j))),
      Finset.sum_eq_single j huniq' (fun h ↦ False.elim (h (Finset.mem_univ j)))] at h1
    exact h1
  have hK₁W₁ : K₁ᵀ * W₁ = 0 := by
    ext i j; fin_cases i <;> simp [K₁, W₁, Matrix.mul_apply]
  have hR₀W₁ : particularRPosDef B₁ 1 K₁ + W₁ * W₁ᵀ = 1 := by
    rw [hR₀_rank1]; ext i j
    let k₀ : Fin (2 - B₁.rank) := ⟨0, by omega⟩
    have hsum : (∑ k : Fin (2 - B₁.rank), W₁ i k * W₁ j k) = W₁ i k₀ * W₁ j k₀ :=
      Finset.sum_eq_single k₀
        (fun k _ hk ↦ False.elim (hk (Fin.ext ((hsub1 k).trans (hsub1 k₀).symm))))
        (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp_rw [transpose_apply]
    rw [hsum]
    simp only [W₁, of_apply]
    fin_cases i <;> fin_cases j <;> simp [B₁]
  have hCont_rot : ContinuousOn K_rot (Set.Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    exact (hinv.smul continuousOn_const).neg
  have hP1a_1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ problem1aSolutions A_rot 1 0 1 K_rot 0 1 := by
    obtain ⟨_, _, _, hEqDRE⟩ := Matrix.backwardSylvester_fin2_witness
    refine (mem_problem1aSolutions_iff_isGeneratedFeedback zero_le_one PosSemidef.zero
      PosDef.one.posSemidef hCont_rot).mpr ⟨PosSemidef.zero, PosDef.one.posSemidef, PosDef.one,
      fun t ht ↦ ?_⟩
    have hPeq := (hEqDRE ht).symm
    dsimp only at hPeq
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul, hPeq]
    simp [K_rot]
  have hK_rot0_rank : (K_rot 0).rank = 2 := by
    have hunit : IsUnit (K_rot 0) := by
      rw [isUnit_iff_isUnit_det]
      have hdet : (K_rot 0).det = (1 / 4 : ℝ) := by
        simp [K_rot, Matrix.det_fin_two]; norm_num
      rw [hdet]; norm_num
    simpa using (K_rot 0).rank_eq_card_iff_mulVec_injective.mpr
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  have hProp2 := problem1a_wellPosed_of_exists_rank_eq zero_le_one PosSemidef.zero
    PosDef.one.posSemidef hCont_rot ⟨1, hP1a_1⟩
    ⟨le_refl 0, zero_le_one⟩ hK_rot0_rank
  have hR₂_psd : particularRPosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁ K₁ = B₁ := by
    rw [particularRPosSemidef_def, hK₁_pinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, K₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hY₃_symm : Y₃.IsSymm := isSymm_diagonal _
  have hK₁Y₃ : K₁ᵀ * Y₃ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₁, Y₃, Matrix.mul_apply]
  have hProp3_pd : (particularRPosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁ K₁ + Y₃).PosDef := by
    rw [hR₂_psd]
    have heq : B₁ + Y₃ = diagonal ![(1 : ℝ), 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, Y₃]
    rw [heq]; exact PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hProp4_case1 : ∀ R ∈ problem1bSolutions A_rot 1 1 K_rot 0 1, R = 1 := by
    intro R hR
    have h1 := eq_particularRPosDef_of_mem_problem1bSolutions_of_rank_eq zero_le_one
      PosDef.one.posSemidef (by simp) hR
    have hK_rot1_unit : IsUnit (K_rot 1) := by
      rw [isUnit_iff_isUnit_det]
      have hdet : (K_rot 1).det = 1 := by simp [K_rot, Matrix.det_fin_two]; norm_num
      rw [hdet]; exact isUnit_one
    have hPBK1_unit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * K_rot 1) := by
      simpa using hK_rot1_unit
    have hR₀_1 : particularRPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (K_rot 1) = 1 := by
      rw [particularRPosDef_def, hPBK1_unit.pinv_eq_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [K_rot, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two] <;> norm_num
    exact h1.trans hR₀_1
  have hK₁_rank : K₁.rank = 1 := by rw [hK₁_neg, rank_neg, hB₁_rank]
  exact ⟨hThm2_full, ⟨hR₀_rank1, hW₁_inj, hK₁W₁, hR₀W₁⟩,
    ⟨hProp2.2.2.2.1, (hProp2.2.2.2.2.2 1 hP1a_1).symm⟩,
    ⟨hR₂_psd, hY₃_symm, hK₁Y₃, hProp3_pd⟩,
    ⟨hProp4_case1, by rw [Matrix.mul_one, hB₁_rank]; norm_num,
      by rw [hK₁_rank, Matrix.rank_one, Fintype.card_fin]; norm_num⟩⟩

/-- **Concrete `Fin 2` witness for Remark 3.7 (`jssc-module.tex:436-438`)**:
with $A = [[0, 0], [-1, 0]]$, $B = I_2$, $Q = 0$, $R = I_2$, and
$F = \frac{3}{5} [[1, 1], [1, 1]]$ on $[0, 1]$, the optimal gain
$K(t) = -(3 - t^3/3 - t)^{-1} [t; 1] [t, 1]$ has `(K t).rank = 1 < 2` at **every**
`t ∈ [0, 1]`, yet `gramFeedback K 0 1` is `IsUnit`, the existential theorem produces a
full-row-rank snapshot sequence, and `![0, 1]` explicitly recovers `R = I₂`. -/
theorem remark3_7_multiSnapshot_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![-1, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := (3 / 5 : ℝ) • Matrix.of ![![1, 1], ![1, 1]]
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      -((3 - t ^ 3 / 3 - t)⁻¹ • Matrix.of ![![t ^ 2, t], ![t, 1]])
    IsGeneratedFeedback A B Q F 1 K 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (K t).rank < 2) ∧
      IsUnit (gramFeedback K 0 1) ∧
      (stackedGainSnapshots K ![0, 1]).rank = 2 ∧
      (∃ (s : ℕ) (t : Fin s → ℝ), 0 < s ∧ (∀ i : Fin s, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (stackedGainSnapshots K t).rank = 2) ∧
      (∀ R ∈ problem1aSolutions A B Q F K 0 1, R = 1) := by
  intro A B Q F K
  let d : ℝ → ℝ := fun t ↦ 3 - t ^ 3 / 3 - t
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![t ^ 2, t], ![t, 1]]
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (d t)⁻¹ • M t
  have hd_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < d t := fun t ht ↦ by
    have h1 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
    dsimp only [d]; linarith [ht.2]
  have hd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≠ 0 := fun t ht ↦ (hd_pos t ht).ne'
  have hF_psd : F.PosSemidef := by
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hF_eq : F = (3 / 5 : ℝ) • (C * Cᴴ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F, C, Matrix.mul_apply]
    rw [hF_eq]
    exact (posSemidef_self_mul_conjTranspose C).smul (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have hP_end : P 1 = F := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, d, M, F] <;> norm_num
  have hK_cont : ContinuousOn K (Set.Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t ↦ (d t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub ((continuousOn_id.pow 3).div_const 3)).sub
        continuousOn_id).inv₀ hd_ne
    have hM : Continuous M := continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> (dsimp only [M]; fun_prop)
    exact (hinv.smul hM.continuousOn).neg
  have hSylv : IsBackwardSylvesterOn A Q B K P 0 1 := by
    rw [isBackwardSylvesterOn_iff]; intro t ht
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv
        (by change (1 : ℝ) * t + t * 1 = 2 * t; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [sq])
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
      ((((hasDerivAt_id t).mul h2).div_const (3 : ℝ)).congr_deriv
        (by change (1 * t ^ 2 + t * (2 * t)) / 3 = t ^ 2; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp; ring)
    have hd_deriv : HasDerivAt d (-t ^ 2 - 1) t :=
      (((hasDerivAt_const t (3 : ℝ)).sub h3).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun s ↦ (d s)⁻¹) ((t ^ 2 + 1) * (d t)⁻¹ ^ 2) t :=
      (hd_deriv.inv (hd_ne t ht)).congr_deriv (by rw [inv_pow]; ring)
    let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let E11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    open scoped Matrix.Norms.Elementwise in
    have hm : HasDerivAt M ((2 * t) • E00 + (1 : ℝ) • E01) t :=
      (((h2.smul_const E00).add ((hasDerivAt_id t).smul_const E01)).add_const
        E11).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, E00, E01, E11])
    open scoped Matrix.Norms.Elementwise in
    refine ((hinv.smul hm).hasDerivWithinAt).congr_deriv ?_
    have hK_def : K t = -((d t)⁻¹ • M t) := rfl
    rw [hK_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [-inv_pow, A, B, Q, P, M, E00, E01, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdre : Set.EqOn P (matrixDRESol A B Q 1 F 0 1) (Set.Icc 0 1) :=
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one hF_psd
      hSylv (fun t _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [B, K, P, M, d]) hP_end
  have hGen : IsGeneratedFeedback A B Q F 1 K 0 1 := by
    refine ⟨PosSemidef.zero, hF_psd, PosDef.one, fun t ht ↦ ?_⟩
    rw [← hdre ht]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, K, P, M, d]
  have hK_rank_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (K t).rank < 2 := fun t _ ↦ by
    let c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -(d t)⁻¹ * t else -(d t)⁻¹
    let r : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then t else 1
    have hK_eq : K t = c * r := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K, d, c, r, Matrix.mul_apply]; ring
    have hc_le : c.rank ≤ 1 := by simpa only [Fintype.card_fin] using c.rank_le_width
    have hle : (K t).rank ≤ 1 := hK_eq ▸ (rank_mul_le_left c r).trans hc_le
    omega
  have hL₁_unit : IsUnit (gramFeedback K 0 1) := by
    rw [isUnit_gramFeedback_iff zero_lt_one hK_cont]; intro v hv
    have h0_1 := congrFun (hv 0 ⟨le_refl 0, zero_le_one⟩) 1
    have h1_0 := congrFun (hv 1 ⟨zero_le_one, le_refl 1⟩) 0
    simp only [K, mulVec, dotProduct, transpose_apply, Matrix.neg_apply,
      Fin.sum_univ_two, Pi.zero_apply] at h0_1 h1_0
    norm_num at h0_1 h1_0
    have hv1 : v 1 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    ext i; fin_cases i <;> assumption
  have hsnap_rank : (stackedGainSnapshots K ![0, 1]).rank = 2 := by
    have hinj : Function.Injective (stackedGainSnapshots K ![0, 1])ᵀ.mulVec := by
      intro v w hvw; rw [← sub_eq_zero]
      have hsub : (stackedGainSnapshots K ![0, 1])ᵀ *ᵥ (v - w) = 0 := by
        rw [mulVec_sub, hvw, sub_self]
      have hz0 := congrFun hsub (0, 1); have hz1 := congrFun hsub (1, 0)
      simp only [stackedGainSnapshots, K, mulVec, dotProduct, transpose_apply, of_apply,
        Matrix.neg_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one, Pi.zero_apply] at hz0 hz1
      norm_num at hz0 hz1
      have h1 : (v - w) 1 = 0 := by rw [Pi.sub_apply]; linarith
      have h0 : (v - w) 0 = 0 := by rw [Pi.sub_apply]; linarith
      ext i; fin_cases i <;> assumption
    rw [← rank_transpose]
    have hr := (stackedGainSnapshots K ![0, 1])ᵀ.rank_eq_card_iff_mulVec_injective.mpr hinj
    simpa only [Fintype.card_fin] using hr
  obtain ⟨s, t, hs, ht_mem, hrank, _, hrec, _⟩ :=
    exists_stackedGainSnapshots_recovery_of_isUnit_gramFeedback zero_lt_one PosSemidef.zero
      hF_psd hK_cont hL₁_unit
  have hP1a_1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ problem1aSolutions A B Q F K 0 1 :=
    (mem_problem1aSolutions_iff_isGeneratedFeedback zero_le_one PosSemidef.zero hF_psd hK_cont).mpr
      hGen
  exact ⟨hGen, hK_rank_lt, hL₁_unit, hsnap_rank, ⟨s, t, hs, ht_mem, hrank⟩,
    fun R hR ↦ (hrec R hR).trans (hrec 1 hP1a_1).symm⟩

/-- **Counterexample to the rectangular `F ∈ 𝕊ⁿ₊₊` necessity claim in Proposition 3.9**:
for `n = 2`, `m = 1` (`1 ≤ m ≤ n`), `A = 0`, `B = [1; 0]`, `Q = 0`, `F = diag(1, 0) ∈ 𝕊²₊`,
`R = [1] ∈ 𝕊¹₊₊`, and `K(t) = [-(2 - t)⁻¹, 0]` on `[0, 1]`, all standing LQR assumptions hold
(`IsGeneratedFeedback A B Q F R K 0 1`) and `(F * B).rank = 1 = m`, yet `¬ F.PosDef`. -/
theorem proposition4_rankFB_posDef_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun t ↦ Matrix.of fun _ j ↦ if j = 0 then -(2 - t)⁻¹ else 0
    IsGeneratedFeedback A B Q F R K 0 1 ∧
      (F * B).rank = 1 ∧
      ¬ F.PosDef := by
  intro A B Q F R K
  have hF_psd : F.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • F
  have hP_end : P 1 = F := by dsimp [P]; norm_num
  have hSylv : IsBackwardSylvesterOn A Q B K P 0 1 := by
    rw [isBackwardSylvesterOn_iff]
    intro t ht
    have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - s) (-1) t := by
      convert (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · norm_num
    have hinv : HasDerivAt (fun s : ℝ ↦ (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2) t := by
      convert hsub.inv hne using 1
      field_simp
    open scoped Matrix.Norms.Elementwise in
    refine (hinv.hasDerivWithinAt.smul_const F).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, F, B, K, P, Matrix.mul_apply, of_apply, sq]
  have hdre : Set.EqOn P (matrixDRESol A B Q R F 0 1) (Set.Icc 0 1) :=
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one hF_psd
      hSylv (fun t _ ↦ by ext i j; fin_cases i; fin_cases j <;> simp [B, F, R, K, P, of_apply])
      hP_end
  have hGen : IsGeneratedFeedback A B Q F R K 0 1 := by
    refine ⟨PosSemidef.zero, hF_psd, PosDef.one, fun t ht ↦ ?_⟩
    rw [← hdre ht]
    ext i j; fin_cases i; fin_cases j <;> simp [B, F, R, K, P, of_apply]
  have hFB_eq : F * B = B := by
    ext i j; fin_cases i <;> (fin_cases j; simp [F, B, Matrix.mul_apply, of_apply])
  have hTB_eq : Bᵀ * B = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, of_apply]
  have hFB_rank : (F * B).rank = 1 := by
    rw [hFB_eq]
    refine le_antisymm B.rank_le_width ?_
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (Bᵀ * B).rank := by rw [hTB_eq]
      _ ≤ B.rank := rank_mul_le_right Bᵀ B
  have hF_not_pd : ¬ F.PosDef := fun hpd ↦ by
    have hpos := hpd.re_dotProduct_pos (x := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
    simp [F, mulVec, dotProduct, Fin.sum_univ_two] at hpos
  exact ⟨hGen, hFB_rank, hF_not_pd⟩

end Witnesses

end Papers.arxiv_2510_04083
