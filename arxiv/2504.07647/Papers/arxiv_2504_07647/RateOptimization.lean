module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Jesus Gutierrez,
   Mohammad Soleymani, Eduard Jorswieck, "Rate Analysis and Optimization of LoS Beyond Diagonal
   RIS-assisted MIMO Systems", arXiv:2504.07647 (v1), https://arxiv.org/abs/2504.07647v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TakagiFactorization.Alignment
public import Papers.arxiv_2504_07647.RankOneDeterminant

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Form Optimal BD-RIS Scattering and Achievable Rate Gain

This module formalizes Proposition 2, the closed-form BD-RIS rate
gain (Eq. (8) and Eq. (12)), general-rank Autonne–Takagi optimality, and the lossy rank-two
truncation (`Q_rot = 0`) in Section 3 of Santamaria, Gutierrez, Soleymani, and Jorswieck
(`arXiv:2504.07647v1`):

1. **Optimal BD-RIS rate upper bound (`\label{eq:DeltaBDRIS}`, Eq. (12))**:
   `optBdRisGainUpperBound`, `mimoAchievableRate_pureLoS_le_optBound_of_norm_le`, and
   `mimoAchievableRate_pureLoS_le_optBound`.
2. **Closed-form optimal BD-RIS scattering (`\label{prop:optCap}`, Eq. (8))**:
   `optBdRisMatrix`, `prop2_optimal_bdris_rate`, and general-rank `prop2_optimal_bdris_takagi`.
3. **Rank-two lossy BD-RIS truncation (`Q_rot = 0`, `Main.tex` L248–252)**:
   `prop2_lossy_truncation_rate`, plus the non-degenerate `2 × 2` MIMO / `4`-element ULA witness
   `prop2_two_by_two_fin_four_witness`.

## Source correspondence

- `Main.tex`, Section 3:
  - Proposition 2 (`\label{prop:optCap}`, Eq. (8), Eq. (12)): `optBdRisGainUpperBound`,
    `mimoAchievableRate_pureLoS_le_optBound`, `optBdRisMatrix`, `prop2_optimal_bdris_rate`,
    `prop2_optimal_bdris_takagi`.
  - Lossy rank-2 truncation (`Q_rot = 0`): `prop2_lossy_truncation_rate`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on Proposition 2 when
`T = f_d g_aᴴ + (f_d g_aᴴ)^T` has rank `< 2` (`prop2_optimal_bdris_takagi`) or when
`Rxx^{H/2} g_d = 0` (`Z = 0` rather than `Z > 0`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2504_07647

section Proposition2

/-- Closed-form optimal BD-RIS determinant increment
`Δ_{BD-RIS} = ‖fd‖₂² ‖ga‖₂² Z + 2 ‖fd‖₂ ‖ga‖₂ |γ₃|`. -/
noncomputable def optBdRisGainUpperBound {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT] (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) : ℝ :=
  let A := absorpMatrix σ Hd Rxx
  let g := absorpTxVec σ gd Rxx
  ‖WithLp.toLp 2 fd‖ ^ 2 * ‖WithLp.toLp 2 ga‖ ^ 2 * rankOneZ A fa g +
    2 * ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ * ‖rankOneGamma3 A fa g‖

/-- Definitional expansion of `optBdRisGainUpperBound`. -/
theorem optBdRisGainUpperBound_def {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT] (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) :
    optBdRisGainUpperBound σ Hd fa fd ga gd Rxx =
      ‖WithLp.toLp 2 fd‖ ^ 2 * ‖WithLp.toLp 2 ga‖ ^ 2 *
          rankOneZ (absorpMatrix σ Hd Rxx) fa (absorpTxVec σ gd Rxx) +
        2 * ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ *
          ‖rankOneGamma3 (absorpMatrix σ Hd Rxx) fa (absorpTxVec σ gd Rxx)‖ := rfl

/-- **Universal BD-RIS rate upper bound**: for `0 < σ` and every passive BD-RIS matrix `Θ`
satisfying `‖f_dᴴ Θ g_a‖ ≤ ‖f_d‖₂ ‖g_a‖₂`, the achievable rate is bounded above by
`mimoAchievableRate σ Hd Rxx + log(1 + Δ_{BD-RIS})`. -/
theorem mimoAchievableRate_pureLoS_le_optBound_of_norm_le {nR nT M : Type*} [Fintype nR]
    [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) {Θ : Matrix M M ℂ}
    (hnorm : ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖) :
    mimoAchievableRate σ
        (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga))
        Rxx ≤
      mimoAchievableRate σ Hd Rxx +
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  set H := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
    (pureLoSForwardChannel gd ga)
  set A := absorpMatrix σ Hd Rxx
  set g := absorpTxVec σ gd Rxx
  set z := star fd ⬝ᵥ (Θ *ᵥ ga)
  set Δ := rankOneZ A fa g * ‖z‖ ^ 2 + 2 * RCLike.re (z * rankOneGamma3 A fa g)
  have hH : H = Hd + z • Matrix.colOuterProduct fa gd :=
    mimoEquivalentChannel_pureLoS Hd fa fd ga gd Θ
  have hdet := det_one_add_mul_conjTranspose_add_smul_colOuterProduct A fa g z
  dsimp only at hdet
  have hdet' : (1 + (A + z • Matrix.colOuterProduct fa g) *
        (A + z • Matrix.colOuterProduct fa g)ᴴ).det =
      (1 + A * Aᴴ).det * ((1 + Δ : ℝ) : ℂ) := by
    rw [hdet]
    congr 2
    dsimp only [Δ]
    ring
  have hA := mimoReceiveGram_det_re_pos hσ Hd hRxx
  have hgram_Hd := (mimoReceiveGram_eq_one_add_absorp hσ Hd hRxx).2
  have hgram_H := (mimoReceiveGram_pureLoS_eq hσ Hd fa gd hRxx z).2
  have hB := mimoReceiveGram_det_re_pos hσ (Hd + z • Matrix.colOuterProduct fa gd) hRxx
  rw [hgram_Hd] at hA
  rw [hgram_H] at hB
  have hdet_re : (1 + (A + z • Matrix.colOuterProduct fa g) *
        (A + z • Matrix.colOuterProduct fa g)ᴴ).det.re = (1 + A * Aᴴ).det.re * (1 + Δ) := by
    have hre := congrArg Complex.re hdet'
    rwa [← hA.2, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have h1Δ_pos : 0 < 1 + Δ := by nlinarith [hA.1, hB.1, hdet_re]
  have hrate : mimoAchievableRate σ H Rxx = mimoAchievableRate σ Hd Rxx + Real.log (1 + Δ) := by
    rw [mimoAchievableRate_def, mimoAchievableRate_def, hH, hgram_H, hgram_Hd, hdet_re,
      Real.log_mul hA.1.ne' h1Δ_pos.ne']
  have hZ_nn : 0 ≤ rankOneZ A fa g := (prop1_rankOneDetExpansion A fa g 0 0).2.1.2.2.2
  have hnorm_sq : ‖z‖ ^ 2 ≤ ‖WithLp.toLp 2 fd‖ ^ 2 * ‖WithLp.toLp 2 ga‖ ^ 2 := by
    have hmul :=
      (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
    rwa [mul_pow] at hmul
  have hZ_term : rankOneZ A fa g * ‖z‖ ^ 2 ≤
      ‖WithLp.toLp 2 fd‖ ^ 2 * ‖WithLp.toLp 2 ga‖ ^ 2 * rankOneZ A fa g := by
    rw [mul_comm (‖WithLp.toLp 2 fd‖ ^ 2 * ‖WithLp.toLp 2 ga‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hnorm_sq hZ_nn
  have hre_le : RCLike.re (z * rankOneGamma3 A fa g) ≤
      ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ * ‖rankOneGamma3 A fa g‖ :=
    (RCLike.re_le_norm _).trans <| (norm_mul _ _).le.trans <|
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hΔ_le : Δ ≤ optBdRisGainUpperBound σ Hd fa fd ga gd Rxx := by
    rw [optBdRisGainUpperBound_def]; linarith
  rw [hrate]
  exact add_le_add_right (Real.log_le_log h1Δ_pos (by linarith)) _

/-- **BD-RIS rate upper bound over the reciprocal unitary manifold**: for `0 < σ` and every
`Θ ∈ bdRisFeasibleSet M`, `mimoAchievableRate σ (H(Θ)) Rxx` is at most
`mimoAchievableRate σ Hd Rxx + log(1 + Δ_{BD-RIS})`. -/
theorem mimoAchievableRate_pureLoS_le_optBound {nR nT M : Type*} [Fintype nR] [Fintype nT]
    [Fintype M] [DecidableEq nR] [DecidableEq nT] [DecidableEq M] {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) {Θ : Matrix M M ℂ}
    (hΘ : Θ ∈ bdRisFeasibleSet M) :
    mimoAchievableRate σ
        (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga))
        Rxx ≤
      mimoAchievableRate σ Hd Rxx +
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) :=
  mimoAchievableRate_pureLoS_le_optBound_of_norm_le hσ Hd fa fd ga gd hRxx
    (norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet fd ga hΘ)

/-- Closed-form optimal BD-RIS scattering matrix
`e^{j θ} (U₁ V₁ᴴ + V₂^* Q_{rot}^* Q_{rot}^H V₂^H)`. -/
noncomputable def optBdRisMatrix {M : ℕ} (hr : 2 ≤ M)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (θ : ℝ)
    (Qrot : Matrix.unitaryGroup (Fin (M - 2)) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Complex.exp (Complex.I * θ) •
    (Matrix.subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (Matrix.subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ +
      (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star *
        (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ).map star *
        (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ)ᴴ *
        (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ)

/-- Definitional expansion of `optBdRisMatrix`. -/
theorem optBdRisMatrix_def {M : ℕ} (hr : 2 ≤ M)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (θ : ℝ)
    (Qrot : Matrix.unitaryGroup (Fin (M - 2)) ℂ) :
    optBdRisMatrix hr U V θ Qrot =
      Complex.exp (Complex.I * θ) •
        (Matrix.subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
            (Matrix.subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ +
          (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star *
            (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ).map star *
            (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ)ᴴ *
            (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ) := rfl

private lemma prop2_rate_gain_of_polar_alignment {nR nT M : Type*} [Fintype nR] [Fintype nT]
    [Fintype M] [DecidableEq nR] [DecidableEq nT] [DecidableEq M] {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) {Θ Θ₀ : Matrix M M ℂ}
    (hΘ : Θ = Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) • Θ₀)
    (hdot : star fd ⬝ᵥ (Θ₀ *ᵥ ga) = ((‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ)) :
    let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
      (pureLoSForwardChannel gd ga)
    (∀ Θ' ∈ bdRisFeasibleSet M,
      mimoAchievableRate σ
        (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ'
          (pureLoSForwardChannel gd ga))
        Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
    mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
      Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  intro Hopt
  have hpol := mimoAchievableRate_pureLoS_polar hσ Hd fa fd ga gd hRxx hΘ hdot
  dsimp only at hpol
  obtain ⟨_, _, halign⟩ := optBdRisPhase_eq_neg_arg_gamma3 hσ Hd fa gd hRxx
  have hΔ : rankOneDelta (absorpMatrix σ Hd Rxx) fa (absorpTxVec σ gd Rxx)
      (‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖) (optBdRisPhase σ Hd fa gd Rxx) =
      optBdRisGainUpperBound σ Hd fa fd ga gd Rxx := by
    rw [rankOneDelta_def, optBdRisGainUpperBound_def, halign, mul_pow]; ring
  rw [hΔ] at hpol
  exact ⟨fun Θ' hΘ' ↦ hpol ▸ mimoAchievableRate_pureLoS_le_optBound hσ Hd fa fd ga gd hRxx hΘ',
    by linarith⟩

/-- **Closed-form rank-2 SVD optimal BD-RIS rate**: for `2 ≤ M` and rank-2 symmetrized outer
product `T = f_d g_aᴴ + (f_d g_aᴴ)^T = U Λ Vᴴ`, the closed-form BD-RIS
`Θ_opt = optBdRisMatrix hr U V (optBdRisPhase σ Hd fa gd Rxx) Qrot` lies in
`bdRisFeasibleSet (Fin M)`, maximizes `mimoAchievableRate` over `bdRisFeasibleSet (Fin M)`,
and attains the exact rate gain `log(1 + Δ_{BD-RIS})`. -/
theorem prop2_optimal_bdris_rate {nR nT : Type*} {M : ℕ} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] (hr : 2 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : Fin M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σsv : Fin M → ℝ}
    (hσsv : ∀ i, 0 ≤ σsv i) (hσsv_anti : Antitone σsv)
    (hSVD : Matrix.symmOuterProduct fd ga = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hrank : (Matrix.symmOuterProduct fd ga).rank = 2)
    (Qrot : Matrix.unitaryGroup (Fin (M - 2)) ℂ) :
    let θopt := optBdRisPhase σ Hd fa gd Rxx
    let Θopt := optBdRisMatrix hr U V θopt Qrot
    let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
      (pureLoSForwardChannel gd ga)
    Θopt ∈ bdRisFeasibleSet (Fin M) ∧
      (∀ Θ ∈ bdRisFeasibleSet (Fin M),
        mimoAchievableRate σ
          (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
            (pureLoSForwardChannel gd ga))
          Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
      mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  intro θopt Θopt Hopt
  obtain ⟨hmem_tilde, hdot⟩ :=
    Matrix.svd_nullspace_extension_dotProduct_mulVec_eq hr fd ga hσsv hσsv_anti hSVD hrank Qrot
  exact ⟨exp_smul_mem_bdRisFeasibleSet hmem_tilde θopt,
    prop2_rate_gain_of_polar_alignment hσ Hd fa fd ga gd hRxx
      (optBdRisMatrix_def hr U V θopt Qrot) hdot⟩

/-- **General-rank Takagi BD-RIS optimality**: for every finite index type `M` and arbitrary
steering vectors `fd, ga : M → ℂ` (including rank `≤ 1` when `fd = 0`, `ga = 0`, or `fd`,
`star ga` are collinear), there exists `Θopt ∈ bdRisFeasibleSet M` globally maximizing the
achievable rate and achieving the exact `log(1 + Δ_{BD-RIS})` gain. -/
theorem prop2_optimal_bdris_takagi {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT] [DecidableEq M] {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    ∃ Θopt ∈ bdRisFeasibleSet M,
      let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
        (pureLoSForwardChannel gd ga)
      (∀ Θ ∈ bdRisFeasibleSet M,
        mimoAchievableRate σ
          (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
            (pureLoSForwardChannel gd ga))
          Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
      mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  obtain ⟨Θ₀, hΘ₀_mem, hdot⟩ :=
    Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq fd ga
  let θopt := optBdRisPhase σ Hd fa gd Rxx
  let Θopt := Complex.exp (Complex.I * θopt) • Θ₀
  exact ⟨Θopt, exp_smul_mem_bdRisFeasibleSet hΘ₀_mem θopt,
    prop2_rate_gain_of_polar_alignment hσ Hd fa fd ga gd hRxx rfl hdot⟩

private lemma sum_fin_two_of_zero {M : ℕ} (hr : 2 ≤ M) (d : Fin M → ℝ)
    (hzero : ∀ i : Fin M, 2 ≤ i.1 → d i = 0) :
    ∑ i : Fin M, d i = ∑ i : Fin 2, d (Fin.castLE hr i) := by
  let e : Fin 2 ⊕ Fin (M - 2) ≃ Fin M :=
    { toFun := Sum.elim (Fin.castLE hr) (fun k : Fin (M - 2) ↦ ⟨2 + k.1, by omega⟩)
      invFun := fun a ↦ if ha : a.1 < 2 then Sum.inl ⟨a.1, ha⟩ else Sum.inr ⟨a.1 - 2, by omega⟩
      left_inv := by
        rintro (k | k)
        · simp [k.isLt]
        · have hnot : ¬ (2 + k.1 < 2) := by omega
          simp [hnot]
      right_inv := by
        intro a
        by_cases ha : a.1 < 2
        · simp [ha]
        · have hplus : 2 + (a.1 - 2) = a.1 := by omega
          simp [ha, hplus] }
  have h1 : (∑ x : Fin 2 ⊕ Fin (M - 2), d (e x)) = ∑ i : Fin M, d i :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hright : (∑ k : Fin (M - 2), d ⟨2 + k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hzero ⟨2 + k.1, by omega⟩ (by simp)
  rw [← h1, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  rw [hright, add_zero]

private lemma lossy_base_isSymm_psd_and_dot {M : ℕ} (hr : 2 ≤ M)
    (fd ga : Fin M → ℂ) {U V : Matrix.unitaryGroup (Fin M) ℂ} {σsv : Fin M → ℝ}
    (hσsv : ∀ i, 0 ≤ σsv i) (hσsv_anti : Antitone σsv)
    (hSVD : Matrix.symmOuterProduct fd ga = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hrank : (Matrix.symmOuterProduct fd ga).rank = 2) :
    let U₁ := Matrix.subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
    let V₁ := Matrix.subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
    let Θ₀ : Matrix (Fin M) (Fin M) ℂ := U₁ * V₁ᴴ
    Θ₀ᵀ = Θ₀ ∧
      ((1 : Matrix (Fin M) (Fin M) ℂ) - Θ₀ᴴ * Θ₀).PosSemidef ∧
      star fd ⬝ᵥ (Θ₀ *ᵥ ga) = ((‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := by
  intro U₁ V₁ Θ₀
  let T := Matrix.symmOuterProduct fd ga
  obtain ⟨W, d, hd_nn, hd_anti, hTak⟩ :=
    Matrix.exists_takagi_factorization T (Matrix.symmOuterProduct_transpose fd ga)
  have hsv : ∀ i : Fin M, (Matrix.toEuclideanLin T).singularValues i = d i :=
    Matrix.singularValues_toEuclideanLin_of_takagi T W d hd_nn hd_anti hTak
  obtain ⟨_, hpos, hzero⟩ :=
    Matrix.singularValues_pos_and_zero_of_rank_eq T hd_nn hsv hrank
  obtain ⟨hsymm, hpsd, htr⟩ :=
    Matrix.svd_signal_projection_isSymm_and_contractive hr T hσsv hσsv_anti hSVD
      hd_nn hd_anti hTak hpos hzero
  have hsum_d : (∑ i : Fin 2, (d (Fin.castLE hr i) : ℂ)) =
      ((2 * ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := by
    have hsplit : ∑ i : Fin M, d i = ∑ i : Fin 2, d (Fin.castLE hr i) :=
      sum_fin_two_of_zero hr d hzero
    have hsv_sum : ∑ i : Fin M, d i = 2 * ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ := by
      rw [← Finset.sum_congr rfl fun i _ ↦ hsv i]
      exact Matrix.sum_singularValues_symmOuterProduct fd ga
    rw [← Complex.ofReal_sum, ← hsplit, hsv_sum]
  have htr_fg : (Tᴴ * Θ₀).trace = 2 * (star fd ⬝ᵥ (Θ₀ *ᵥ ga)) :=
    Matrix.trace_conjTranspose_symmOuterProduct_mul fd ga hsymm
  have h2eq : (2 : ℂ) * (star fd ⬝ᵥ (Θ₀ *ᵥ ga)) =
      (2 : ℂ) * ((‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := by
    calc (2 : ℂ) * (star fd ⬝ᵥ (Θ₀ *ᵥ ga))
        = (Tᴴ * Θ₀).trace := htr_fg.symm
      _ = ∑ i : Fin 2, (d (Fin.castLE hr i) : ℂ) := htr
      _ = ((2 * ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := hsum_d
      _ = (2 : ℂ) * ((‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := by push_cast; ring
  exact ⟨hsymm, hpsd, mul_left_cancel₀ (by norm_num) h2eq⟩

/-- **Rank-2 passive lossy BD-RIS truncation (`Qrot = 0`)**: the truncated matrix
`Θ_lossy = e^{j θ_opt} (U₁ V₁ᴴ)` is complex symmetric (`Θ_lossyᵀ = Θ_lossy`), passive/contractive
(`(1 - Θ_lossyᴴ Θ_lossy).PosSemidef`, strictly lossy `1 - Θ_lossyᴴ Θ_lossy ≠ 0` when `2 < M`),
and attains the exact same maximum MIMO rate and `log(1 + Δ_{BD-RIS})` improvement as the unitary
solution. -/
theorem prop2_lossy_truncation_rate {nR nT : Type*} {M : ℕ} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] (hr : 2 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : Fin M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σsv : Fin M → ℝ}
    (hσsv : ∀ i, 0 ≤ σsv i) (hσsv_anti : Antitone σsv)
    (hSVD : Matrix.symmOuterProduct fd ga = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hrank : (Matrix.symmOuterProduct fd ga).rank = 2) :
    let θopt := optBdRisPhase σ Hd fa gd Rxx
    let U₁ := Matrix.subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
    let V₁ := Matrix.subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
    let Θ_lossy : Matrix (Fin M) (Fin M) ℂ := Complex.exp (Complex.I * θopt) • (U₁ * V₁ᴴ)
    let H_lossy := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_lossy
      (pureLoSForwardChannel gd ga)
    Θ_lossyᵀ = Θ_lossy ∧
      ((1 : Matrix (Fin M) (Fin M) ℂ) - Θ_lossyᴴ * Θ_lossy).PosSemidef ∧
      (2 < M → (1 : Matrix (Fin M) (Fin M) ℂ) - Θ_lossyᴴ * Θ_lossy ≠ 0) ∧
      (∀ Θ ∈ bdRisFeasibleSet (Fin M),
        mimoAchievableRate σ
          (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
            (pureLoSForwardChannel gd ga))
          Rxx ≤ mimoAchievableRate σ H_lossy Rxx) ∧
      mimoAchievableRate σ H_lossy Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  intro θopt U₁ V₁ Θ_lossy H_lossy
  obtain ⟨hsymm, hpsd, hdot⟩ :=
    lossy_base_isSymm_psd_and_dot hr fd ga hσsv hσsv_anti hSVD hrank
  have hexp_unit :
      star (Complex.exp (Complex.I * θopt)) * Complex.exp (Complex.I * θopt) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  have hsymm' : Θ_lossyᵀ = Θ_lossy := by
    rw [show Θ_lossy = Complex.exp (Complex.I * θopt) • (U₁ * V₁ᴴ) from rfl,
      Matrix.transpose_smul, hsymm]
  have hgram : Θ_lossyᴴ * Θ_lossy = (U₁ * V₁ᴴ)ᴴ * (U₁ * V₁ᴴ) := by
    rw [show Θ_lossy = Complex.exp (Complex.I * θopt) • (U₁ * V₁ᴴ) from rfl,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hexp_unit, one_smul]
  have hstrict : 2 < M → (1 : Matrix (Fin M) (Fin M) ℂ) - Θ_lossyᴴ * Θ_lossy ≠ 0 := by
    intro hM h0
    have hV₁V₁ : V₁ᴴ * V₁ = 1 := Matrix.subColsLeft_conjTranspose_mul_self hr V
    have hU₁U₁ : U₁ᴴ * U₁ = 1 := Matrix.subColsLeft_conjTranspose_mul_self hr U
    have hVVh : (U₁ * V₁ᴴ)ᴴ * (U₁ * V₁ᴴ) = V₁ * V₁ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U₁ᴴ, hU₁U₁, Matrix.one_mul]
    have htr2 : (Θ_lossyᴴ * Θ_lossy).trace = (2 : ℂ) := by
      rw [hgram, hVVh, Matrix.trace_mul_comm V₁ V₁ᴴ, hV₁V₁, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have htr0 := congrArg Matrix.trace h0
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr2, Matrix.trace_zero] at htr0
    have hre := congrArg Complex.re htr0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
    have h2 : ((2 : ℂ)).re = 2 := rfl
    have hMgt : (2 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  exact ⟨hsymm', by rwa [hgram], hstrict,
    prop2_rate_gain_of_polar_alignment hσ Hd fa fd ga gd hRxx rfl hdot⟩

end Proposition2

section Witness

/-- Non-degenerate `2 × 2` MIMO with `4`-element BD-RIS witness verifying rank-2 SVD BD-RIS
optimality: non-zero covariance `Rxx ≠ 0`, rank-2 symmetrized outer product
`T = fd * gaᴴ + (fd * gaᴴ)^T`, strict capacitance `0 < Z`, feasible unitary maximizer
`Θopt ∈ bdRisFeasibleSet (Fin 4)` with strict rate improvement over no-RIS, and passive lossy
truncation `Θ_lossy` achieving the exact same optimal rate with `1 - Θ_lossyᴴ Θ_lossy ≠ 0`. -/
theorem prop2_two_by_two_fin_four_witness :
    let Hd : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2]]
    let fa : Fin 2 → ℂ := ![1, Complex.I]
    let gd : Fin 2 → ℂ := ![1, -1]
    let fd : Fin 4 → ℂ := ulaSteeringVector 4 0
    let ga : Fin 4 → ℂ := ulaSteeringVector 4 (Real.pi / 6)
    let Rxx : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let σ : ℝ := 1
    let hr : 2 ≤ 4 := by decide
    let A := absorpMatrix σ Hd Rxx
    let g := absorpTxVec σ gd Rxx
    Rxx ≠ 0 ∧ (Matrix.symmOuterProduct fd ga).rank = 2 ∧ 0 < rankOneZ A fa g ∧
      ∃ (U V : Matrix.unitaryGroup (Fin 4) ℂ) (σsv : Fin 4 → ℝ),
        (∀ i, 0 ≤ σsv i) ∧ Antitone σsv ∧
        Matrix.symmOuterProduct fd ga = (U : Matrix (Fin 4) (Fin 4) ℂ) *
          Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ)ᴴ ∧
        let θopt := optBdRisPhase σ Hd fa gd Rxx
        let Θopt := optBdRisMatrix hr U V θopt (1 : Matrix.unitaryGroup (Fin (4 - 2)) ℂ)
        let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
          (pureLoSForwardChannel gd ga)
        let U₁ := Matrix.subColsLeft hr (U : Matrix (Fin 4) (Fin 4) ℂ)
        let V₁ := Matrix.subColsLeft hr (V : Matrix (Fin 4) (Fin 4) ℂ)
        let Θ_lossy : Matrix (Fin 4) (Fin 4) ℂ := Complex.exp (Complex.I * θopt) • (U₁ * V₁ᴴ)
        let H_lossy := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_lossy
          (pureLoSForwardChannel gd ga)
        Θopt ∈ bdRisFeasibleSet (Fin 4) ∧
          mimoAchievableRate σ Hd Rxx < mimoAchievableRate σ Hopt Rxx ∧
          (1 : Matrix (Fin 4) (Fin 4) ℂ) - Θ_lossyᴴ * Θ_lossy ≠ 0 ∧
          mimoAchievableRate σ H_lossy Rxx = mimoAchievableRate σ Hopt Rxx := by
  intro Hd fa gd fd ga Rxx σ hr A g
  have hRxx_ne : Rxx ≠ 0 := fun h0 ↦ by simpa [Rxx] using congrFun (congrFun h0 0) 0
  have hfa_ne : fa ≠ 0 := fun h ↦ by simpa [fa] using congrFun h 0
  have hgd_ne : gd ≠ 0 := fun h ↦ by simpa [gd] using congrFun h 0
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    CFC.sqrt_unique (a := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (mul_one 1) zero_le_one
  have hA_eq : A = Hd := by simp [A, absorpMatrix_def, σ, Rxx, hsqrt1]
  have hg_eq : g = gd := by simp [g, absorpTxVec_def, σ, Rxx, hsqrt1]
  have hZ_pos : 0 < rankOneZ A fa g := by
    rw [hA_eq, hg_eq]
    exact ((prop1_rankOneDetExpansion Hd fa gd 0 0).2.2.1 hfa_ne hgd_ne).2.2
  have hrank_le : (Matrix.symmOuterProduct fd ga).rank ≤ 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle : Submodule.span ℂ (Set.range (Matrix.symmOuterProduct fd ga).col) ≤
        Submodule.span ℂ {fd, star ga} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hcol : (Matrix.symmOuterProduct fd ga).col j = star (ga j) • fd + fd j • star ga := by
        ext i; simp [Matrix.symmOuterProduct_apply, mul_comm]
      rw [hcol]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hcard : ({fd, star ga} : Set (Fin 4 → ℂ)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans hcard)
  have hrank_ge : 2 ≤ (Matrix.symmOuterProduct fd ga).rank := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfd_val : ∀ k : Fin 4, fd k = ((1 / 2 : ℝ) : ℂ) := fun k ↦ by
      simp [fd, ulaSteeringVector_apply, hsqrt4]
    have hga0 : ga 0 = ((1 / 2 : ℝ) : ℂ) := by simp [ga, ulaSteeringVector_apply, hsqrt4]
    have hga2 : ga 2 = -((1 / 2 : ℝ) : ℂ) := by
      simp only [ga, ulaSteeringVector_apply, Fin.val_two, Nat.cast_ofNat, Real.sin_pi_div_six,
        hsqrt4]
      rw [show ((-Real.pi * (1 / 2) * (2 : ℝ) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) from
        by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hsub : (Matrix.symmOuterProduct fd ga).submatrix
        (![0, 2] : Fin 2 → Fin 4) (![0, 2] : Fin 2 → Fin 4) =
        Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0], ![0, -((1 / 2 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.symmOuterProduct_apply, hfd_val, hga0, hga2] <;> norm_num
    have hdet : ((Matrix.symmOuterProduct fd ga).submatrix
        (![0, 2] : Fin 2 → Fin 4) (![0, 2] : Fin 2 → Fin 4)).det ≠ 0 := by
      rw [hsub, Matrix.det_fin_two]; norm_num
    have hrank_sub : ((Matrix.symmOuterProduct fd ga).submatrix
        (![0, 2] : Fin 2 → Fin 4) (![0, 2] : Fin 2 → Fin 4)).rank = 2 := by
      simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    exact hrank_sub ▸ Matrix.rank_submatrix_le _ _ _
  have hrank : (Matrix.symmOuterProduct fd ga).rank = 2 := le_antisymm hrank_le hrank_ge
  obtain ⟨U, V, σsv, hσsv, hσsv_anti, hSVD⟩ :=
    Matrix.exists_ordered_svd (Matrix.symmOuterProduct fd ga)
  refine ⟨hRxx_ne, hrank, hZ_pos, U, V, σsv, hσsv, hσsv_anti, hSVD, ?_⟩
  intro θopt Θopt Hopt U₁ V₁ Θ_lossy H_lossy
  obtain ⟨hmem, _, hgain⟩ := prop2_optimal_bdris_rate hr zero_lt_one Hd fa fd ga gd
    Matrix.PosSemidef.one hσsv hσsv_anti hSVD hrank 1
  obtain ⟨_, _, hstrict_lossy, _, hgain_lossy⟩ := prop2_lossy_truncation_rate hr zero_lt_one
    Hd fa fd ga gd Matrix.PosSemidef.one hσsv hσsv_anti hSVD hrank
  have hΔ_pos : 0 < optBdRisGainUpperBound σ Hd fa fd ga gd Rxx := by
    rw [optBdRisGainUpperBound_def, norm_ulaSteeringVector (by decide) 0,
      norm_ulaSteeringVector (by decide) (Real.pi / 6)]
    nlinarith [norm_nonneg (rankOneGamma3 A fa g)]
  have hlog_pos : 0 < Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) :=
    Real.log_pos (by linarith)
  exact ⟨hmem, by linarith [hgain], hstrict_lossy (by decide), by linarith [hgain, hgain_lossy]⟩

end Witness

end Papers.arxiv_2504_07647
