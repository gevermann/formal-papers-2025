module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14670.TerminalDesign
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for the Unrepaired Terminal Cost Decrease Bound

This module constructs an explicit one-dimensional nonlinear MPC instance on genuine
`Fin 1 → ℝ` and `Matrix (Fin 1) (Fin 1) ℝ` carriers (`ceV`, `ceS`, `ceQ`, `ceR`, `ceK`,
`ceAhat`, `ceBhat`, `ceW`, `ceLamHat`, `ceSigma`, `ceDPhiHat`, `ceDTheta`, `ceL`, `ceNhat`,
`ceRhoHat`, `ceRMax`, `ceX0N`, `ceZN`, `ceβN` / `ceβN_def`, `ceX0N1`, `ceZN1`,
`ceβSeq` / `ceβSeq_def`, `ceβSeq'` / `ceβSeq'_def`) satisfying all standing assumptions of
Johannes Buerger and Mark Cannon, *Safe adaptive NMPC using ellipsoidal tubes*
(`arXiv:2501.14670`), proved in `counterexample_standing_hypotheses`. It then establishes
that the unrepaired terminal disturbance parameter `termSigmaHatPaper` violates the one-step
terminal cost decrease inequality (`counterexample_lemma5_paper_sigmaHat` and
`counterexample_terminal_decrease_paper_sigmaHat`), whereas the repaired parameter
`termSigmaHatCorr` restores it (`counterexample_repaired_by_sigmaHatCorr`). All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix

/-! ### 1. Concrete One-Dimensional System and Trajectory Parameters -/

/-- Terminal Lyapunov weight `V = I₁` for the one-dimensional counterexample. -/
@[expose] def ceV : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `ceV`. -/
theorem ceV_def : ceV = 1 := rfl

/-- Dual terminal Lyapunov matrix `S = V⁻¹ = I₁`. -/
@[expose] def ceS : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `ceS`. -/
theorem ceS_def : ceS = 1 := rfl

/-- Stage state cost weight `Q = (3 / 4) I₁`. -/
@[expose] noncomputable def ceQ : Matrix (Fin 1) (Fin 1) ℝ := (3 / 4 : ℝ) • 1

/-- Definitional unfolding of `ceQ`. -/
theorem ceQ_def : ceQ = (3 / 4 : ℝ) • 1 := rfl

/-- Stage control cost weight `R = I₁`. -/
@[expose] def ceR : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `ceR`. -/
theorem ceR_def : ceR = 1 := rfl

/-- Terminal feedback gain `K = 0`. -/
@[expose] def ceK : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `ceK`. -/
theorem ceK_def : ceK = 0 := rfl

/-- Terminal LDI state matrix `Â = 0`. -/
@[expose] def ceAhat : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `ceAhat`. -/
theorem ceAhat_def : ceAhat = 0 := rfl

/-- Terminal LDI input matrix `B̂ = 0`. -/
@[expose] def ceBhat : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `ceBhat`. -/
theorem ceBhat_def : ceBhat = 0 := rfl

/-- Additive disturbance vertex `w = (1)` with `‖w‖_V = σ = 1`. -/
@[expose] def ceW : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `ceW`. -/
theorem ceW_def : ceW = fun _ ↦ 1 := rfl

/-- Terminal contraction rate `λ̂ = 1 / 4`. -/
@[expose] noncomputable def ceLamHat : ℝ := 1 / 4

/-- Definitional unfolding of `ceLamHat`. -/
theorem ceLamHat_def : ceLamHat = 1 / 4 := rfl

/-- Terminal disturbance bound `σ = 1`. -/
@[expose] def ceSigma : ℝ := 1

/-- Definitional unfolding of `ceSigma`. -/
theorem ceSigma_def : ceSigma = 1 := rfl

/-- Terminal LDI diameter `d_{Φ̂} = 0`. -/
@[expose] def ceDPhiHat : ℝ := 0

/-- Definitional unfolding of `ceDPhiHat`. -/
theorem ceDPhiHat_def : ceDPhiHat = 0 := rfl

/-- Parameter set `ℓ₁`-diameter `d_Θ = 1`. -/
@[expose] def ceDTheta : ℝ := 1

/-- Definitional unfolding of `ceDTheta`. -/
theorem ceDTheta_def : ceDTheta = 1 := rfl

/-- Lipschitz constant `L = 1`. -/
@[expose] def ceL : ℝ := 1

/-- Definitional unfolding of `ceL`. -/
theorem ceL_def : ceL = 1 := rfl

/-- Terminal horizon `N̂ = 1`. -/
@[expose] def ceNhat : ℕ := 1

/-- Definitional unfolding of `ceNhat`. -/
theorem ceNhat_def : ceNhat = 1 := rfl

/-- Inscribed terminal constraint radius `ρ̂ = 1000`. -/
@[expose] def ceRhoHat : ℝ := 1000

/-- Definitional unfolding of `ceRhoHat`. -/
theorem ceRhoHat_def : ceRhoHat = 1000 := rfl

/-- Maximal terminal tube center norm `r_max = 0`. -/
@[expose] def ceRMax : ℝ := 0

/-- Definitional unfolding of `ceRMax`. -/
theorem ceRMax_def : ceRMax = 0 := rfl

/-- Nominal terminal state `x⁰_N = (100)` at step `N`. -/
@[expose] def ceX0N : Fin 1 → ℝ := fun _ ↦ 100

/-- Definitional unfolding of `ceX0N`. -/
theorem ceX0N_def : ceX0N = fun _ ↦ 100 := rfl

/-- Terminal tube center `z_N = (0)` at step `N`. -/
@[expose] def ceZN : Fin 1 → ℝ := 0

/-- Definitional unfolding of `ceZN`. -/
theorem ceZN_def : ceZN = 0 := rfl

/-- Terminal tube radius `β_N = 0` at step `N`. -/
@[expose] def ceβN : ℝ := 0

/-- Definitional unfolding of `ceβN`. -/
theorem ceβN_def : ceβN = 0 := rfl

/-- Successor nominal state `x⁰_{N+1} = (50)` with `‖x⁰_{N+1}‖_V = λ̂^{1/2} ‖x⁰_N‖_V = 50`. -/
@[expose] def ceX0N1 : Fin 1 → ℝ := fun _ ↦ 50

/-- Definitional unfolding of `ceX0N1`. -/
theorem ceX0N1_def : ceX0N1 = fun _ ↦ 50 := rfl

/-- Successor terminal tube center `z_{N+1} = (0)`. -/
@[expose] def ceZN1 : Fin 1 → ℝ := 0

/-- Definitional unfolding of `ceZN1`. -/
theorem ceZN1_def : ceZN1 = 0 := rfl

/-- Witness radius sequence `β_{N|N}, β_{N+1|N} = (0, 101)` at step `N`. -/
@[expose] def ceβSeq : Fin 2 → ℝ := ![0, 101]

/-- Definitional unfolding of `ceβSeq`. -/
theorem ceβSeq_def : ceβSeq = ![0, 101] := rfl

/-- Tight successor radius sequence `β'_{N+1|N+1}, β'_{N+2|N+1}` at step `N + 1`. -/
@[expose] noncomputable def ceβSeq' : Fin 2 → ℝ := ![101, Real.sqrt (1 / 4 * 101 ^ 2 + 1) + 50]

/-- Definitional unfolding of `ceβSeq'`. -/
theorem ceβSeq'_def : ceβSeq' = ![101, Real.sqrt (1 / 4 * 101 ^ 2 + 1) + 50] := rfl

/-! ### 2. Private Algebraic and Scalar Evaluation Helpers -/

private theorem rpow_quarter_half : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem rpow_quarter_one : (1 / 4 : ℝ) ^ (((1 + 1 : ℕ) : ℝ) / 2) = 1 / 4 := by
  have h : (((1 + 1 : ℕ) : ℝ) / 2) = (1 : ℝ) := by norm_num
  rw [h, Real.rpow_one]

private theorem ceQ_inv_eq : ceQ⁻¹ = (4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [ceQ_def, smul_mul_smul_comm, mul_one]
  norm_num

private theorem augStateCost_ce_eq :
    augStateCost ceQ ceR ceK = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  simp [augStateCost_def, ceQ_def, ceR_def, ceK_def]

private theorem quadNorm_ceV_apply (x : Fin 1 → ℝ) (hx : 0 ≤ x 0) :
    quadNorm ceV x = x 0 := by
  have hsq : quadNormSq ceV x = (x 0) ^ 2 := by
    simp [quadNormSq_def, ceV_def, dotProduct, Matrix.mulVec, sq]
  rw [quadNorm_def, hsq, Real.sqrt_sq hx]

private theorem quadNorm_ceX0N : quadNorm ceV ceX0N = 100 :=
  quadNorm_ceV_apply ceX0N (by simp [ceX0N_def])

private theorem quadNorm_ceZN : quadNorm ceV ceZN = 0 := by
  simp [ceZN_def]

private theorem quadNorm_ceX0N1 : quadNorm ceV ceX0N1 = 50 :=
  quadNorm_ceV_apply ceX0N1 (by simp [ceX0N1_def])

private theorem quadNorm_ceZN1 : quadNorm ceV ceZN1 = 0 := by
  simp [ceZN1_def]

private theorem quadNormSq_aug_ceX0N_add_ceZN :
    quadNormSq (augStateCost ceQ ceR ceK) (ceX0N + ceZN) = 7500 := by
  rw [augStateCost_ce_eq]
  simp [quadNormSq_def, ceX0N_def, ceZN_def, dotProduct, Matrix.mulVec]
  norm_num

private theorem termGamma_quarter : termGamma (1 / 4) = Real.sqrt 2 := by
  rw [termGamma_def]
  have h : 1 / (1 - Real.sqrt (1 / 4)) = (2 : ℝ) := by
    have hs : Real.sqrt (1 / 4) = 1 / 2 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [hs]; norm_num
  rw [h]

private theorem termGamma_quarter_sq : (termGamma (1 / 4)) ^ 2 = 2 := by
  rw [termGamma_quarter]
  exact Real.sq_sqrt (by norm_num)

private theorem termCostSeqSq_before :
    termCostSeqSq (1 / 4) 1 100 0 ceβSeq = 55602 := by
  rw [termCostSeqSq_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_succ,
    Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, Nat.cast_one, rpow_quarter_half,
    ceβSeq_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_pow,
    termGamma_quarter_sq]
  norm_num

private theorem termCostSeqSq_after :
    termCostSeqSq (1 / 4) 1 50 0 ceβSeq' =
      22801 + 2 * (25 + Real.sqrt (10205 / 4) + 50) ^ 2 := by
  rw [termCostSeqSq_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_succ,
    Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, Nat.cast_one, rpow_quarter_half,
    ceβSeq'_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_pow,
    termGamma_quarter_sq]
  norm_num
  ring

private theorem termSigmaHatPaper_ce_sq :
    (termSigmaHatPaper (1 / 4) 1 0 1 1 1 100 0) ^ 2 = 5202 := by
  rw [termSigmaHatPaper_def, mul_pow, termGamma_quarter_sq]
  simp only [Nat.cast_one, rpow_quarter_half]
  norm_num

/-! ### 3. Standing Assumptions Verification -/

/-- All standing matrix, contraction, feasibility, terminal-set, and horizon assumptions of
`arXiv:2501.14670` hold jointly on the one-dimensional counterexample instance. -/
theorem counterexample_standing_hypotheses :
    ceV.PosDef ∧
    ceQ.PosDef ∧
    ceR.PosDef ∧
    (ceV - augStateCost ceQ ceR ceK).PosSemidef ∧
    (terminalCostLMI ceS 0 (ceSigma ^ 2) ceAhat ceBhat ceW ceQ⁻¹ ceR⁻¹).PosSemidef ∧
    terminalContractionRate ceV (augStateCost ceQ ceR ceK) = 1 / 4 ∧
    ceSigma ^ 2 / (1 - ceLamHat) < ceRhoHat ^ 2 ∧
    inTerminalSet ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 100 0 0 ∧
    termHorizonCond ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 100 ∧
    inTerminalSet ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 50 0 101 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hV : ceV.PosDef := by rw [ceV_def]; exact Matrix.PosDef.one
  have hQ : ceQ.PosDef := by rw [ceQ_def]; exact Matrix.PosDef.one.smul (by norm_num)
  have hR : ceR.PosDef := by rw [ceR_def]; exact Matrix.PosDef.one
  have hVQ : (ceV - augStateCost ceQ ceR ceK).PosSemidef := by
    have hdiff : ceV - augStateCost ceQ ceR ceK =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [ceV_def, augStateCost_ce_eq]; ext i j; simp; ring
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hLMI : (terminalCostLMI ceS 0 (ceSigma ^ 2) ceAhat ceBhat ceW ceQ⁻¹ ceR⁻¹).PosSemidef := by
    have hR_inv : ceR⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [ceR_def, inv_one]
    have hA_herm :
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          (Matrix.of fun _ _ : Unit ↦ (1 : ℝ))).IsHermitian :=
      Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp) (by ext; rfl)
    have hD_herm :
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          (Matrix.fromBlocks ((4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1)).IsHermitian :=
      Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp)
        (Matrix.IsHermitian.fromBlocks
          ((Matrix.isHermitian_one (n := Fin 1)).smul (star_trivial (4 / 3 : ℝ))) (by simp)
          (Matrix.isHermitian_one (n := Fin 1)))
    have hsymm :
        (terminalCostLMI ceS 0 (ceSigma ^ 2) ceAhat ceBhat ceW ceQ⁻¹ ceR⁻¹).IsHermitian := by
      rw [terminalCostLMI_def, ceS_def, ceSigma_def, ceAhat_def, ceBhat_def, ceW_def,
        ceQ_inv_eq, hR_inv]
      norm_num
      exact Matrix.IsHermitian.fromBlocks hA_herm (by simp) hD_herm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊕ᵥ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (Sum.inl 0) 0 = 1 := rfl
    have h2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊕ᵥ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (Sum.inr 0) 0 = 0 := rfl
    set x₁ := v (Sum.inl (Sum.inl 0))
    set u₁ := v (Sum.inl (Sum.inr ()))
    set y₁ := v (Sum.inr (Sum.inl 0))
    set y₂ := v (Sum.inr (Sum.inr (Sum.inl 0)))
    set y₃ := v (Sum.inr (Sum.inr (Sum.inr 0)))
    suffices 0 ≤ x₁ * (x₁ + y₂) + u₁ * (u₁ + y₁) +
        (y₁ * (u₁ + y₁) + (y₂ * (x₁ + 4 / 3 * y₂) + y₃ * y₃)) by
      simpa [terminalCostLMI_def, ceS_def, ceSigma_def, ceAhat_def, ceBhat_def,
        ceW_def, ceQ_def, hR_inv, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        h1, h2, x₁, u₁, y₁, y₂, y₃]
    nlinarith [sq_nonneg (u₁ + y₁), sq_nonneg (x₁ + (4 / 3 : ℝ) * y₂),
      sq_nonneg x₁, sq_nonneg y₃]
  have hrate : terminalContractionRate ceV (augStateCost ceQ ceR ceK) = 1 / 4 := by
    rw [terminalContractionRate_def, quadOpNormSq_def]
    have hmem : (1 / 4 : ℝ) ∈ {c : ℝ | ∃ y : Fin 1 → ℝ, y ≠ 0 ∧
        c = quadNormSq (ceV - augStateCost ceQ ceR ceK) (1 *ᵥ y) / quadNormSq ceV y} := by
      refine ⟨fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
      simp [quadNormSq_def, ceV_def, augStateCost_ce_eq, dotProduct, Matrix.mulVec]
      norm_num
    refine le_antisymm (Real.sSup_le ?_ (by norm_num)) (le_csSup (quadOpNormSq_bddAbove
      hV hVQ 1) hmem)
    rintro c ⟨y, hy, rfl⟩
    have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
    have hy0_sq : (y 0) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
    have hnum : quadNormSq (ceV - augStateCost ceQ ceR ceK) (1 *ᵥ y) = (1 / 4) * (y 0) ^ 2 := by
      simp [quadNormSq_def, ceV_def, augStateCost_ce_eq, dotProduct, Matrix.mulVec]
      ring
    have hden : quadNormSq ceV y = (y 0) ^ 2 := by
      simp [quadNormSq_def, ceV_def, dotProduct, Matrix.mulVec, sq]
    rw [hnum, hden, mul_div_cancel_right₀ _ hy0_sq]
  have hfeas : ceSigma ^ 2 / (1 - ceLamHat) < ceRhoHat ^ 2 := by
    rw [ceSigma_def, ceLamHat_def, ceRhoHat_def]
    norm_num
  have hin0 : inTerminalSet ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 100 0 0 := by
    rw [inTerminalSet_def, ceLamHat_def, ceSigma_def, ceDPhiHat_def, ceDTheta_def, ceL_def,
      ceRhoHat_def, ceNhat_def]
    refine ⟨le_rfl, le_rfl, by norm_num, ceβSeq, rfl, fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, ceβSeq_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_div, Real.rpow_zero,
        one_mul]
      have hs1 : Real.sqrt (1 / 4 * 0 ^ 2 + 1 ^ 2) = 1 := by norm_num
      rw [hs1]; norm_num
    · fin_cases m
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one, ceβSeq_def, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_add, Nat.cast_one, rpow_quarter_half]
      norm_num
  have hhor : termHorizonCond ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 100 := by
    rw [termHorizonCond_def, ceLamHat_def, ceSigma_def, ceDPhiHat_def, ceDTheta_def, ceL_def,
      ceRhoHat_def, ceNhat_def]
    intro r βN βSeq hr hβN hβN_ub _ hlow hhigh
    have hl0 := hlow 0
    have hh0 := hhigh 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul,
      Fin.succ_zero_eq_one, zero_add, Nat.cast_one, rpow_quarter_half] at hl0 hh0
    have hβ1_nn : 0 ≤ βSeq 1 := by
      have hrt := Real.sqrt_nonneg (1 / 4 * (βSeq (0 : Fin 1).castSucc) ^ 2 + 1 ^ 2)
      linarith
    have hβ1_le : βSeq 1 ≤ 1000 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (r + 100) := by linarith
      linarith
    have hlast_sq : (βSeq (Fin.last 1)) ^ 2 ≤ 1000 ^ 2 := by
      rw [show Fin.last 1 = (1 : Fin 2) from rfl]
      exact pow_le_pow_left₀ hβ1_nn hβ1_le 2
    have hrt_le : Real.sqrt (1 / 4 * (βSeq (Fin.last 1)) ^ 2 + 1 ^ 2) ≤ 501 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    simp only [Nat.cast_one, rpow_quarter_half, rpow_quarter_one]
    linarith
  have hin1 : inTerminalSet ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceRhoHat ceNhat 50 0 101 := by
    rw [inTerminalSet_def, ceLamHat_def, ceSigma_def, ceDPhiHat_def, ceDTheta_def, ceL_def,
      ceRhoHat_def, ceNhat_def]
    refine ⟨le_rfl, by norm_num, by norm_num, ceβSeq', rfl, fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, ceβSeq'_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_div, Real.rpow_zero,
        one_mul]
      norm_num
    · fin_cases m
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one, ceβSeq'_def, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_add, Nat.cast_one, rpow_quarter_half]
      have hrt_le : Real.sqrt (1 / 4 * 101 ^ 2 + 1) ≤ 51 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
  exact ⟨hV, hQ, hR, hVQ, hLMI, hrate, hfeas, hin0, hhor, hin1⟩

/-! ### 4. Quantitative Refutation of the Paper's Terminal Cost Decrease Bound -/

/-- Exact numeric refutation of Lemma 5 (`lem:term_cost`) under the paper's `termSigmaHatPaper`:
the left-hand side terminal cost drop is strictly less than `1300.5`, whereas the right-hand
side lower bound is `7500 - 5202 = 2298`. -/
theorem counterexample_lemma5_paper_sigmaHat :
    termCostSeqSq (1 / 4) 1 100 0 ceβSeq - termCostSeqSq (1 / 4) 1 50 0 ceβSeq' <
      (quadNorm (augStateCost ceQ ceR ceK) (ceX0N + ceZN) +
        0 * Real.sqrt (invQuadNormSq ceV (augStateCost ceQ ceR ceK))) ^ 2 -
        (termSigmaHatPaper (1 / 4) 1 0 1 1 1 100 0) ^ 2 := by
  have hrt_gt : (50.5 : ℝ) < Real.sqrt (10205 / 4) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hstage_sq :
      (quadNorm (augStateCost ceQ ceR ceK) (ceX0N + ceZN) +
        0 * Real.sqrt (invQuadNormSq ceV (augStateCost ceQ ceR ceK))) ^ 2 = 7500 := by
    rw [zero_mul, add_zero, quadNorm_sq (augStateCost_posDef
      counterexample_standing_hypotheses.2.1 counterexample_standing_hypotheses.2.2.1.posSemidef
      ceK).posSemidef, quadNormSq_aug_ceX0N_add_ceZN]
  rw [termCostSeqSq_before, termCostSeqSq_after, hstage_sq, termSigmaHatPaper_ce_sq]
  nlinarith

/-- Formulation of the terminal cost decrease refutation directly in terms of the symbolic
counterexample parameters `ceLamHat`, `ceSigma`, `ceDPhiHat`, `ceDTheta`, `ceL`, `ceNhat`,
`ceRMax`, and quadratic norms of `ceX0N`, `ceZN`, `ceX0N1`, `ceZN1`. -/
theorem counterexample_terminal_decrease_paper_sigmaHat :
    termCostSeqSq ceLamHat ceNhat (quadNorm ceV ceX0N) (quadNorm ceV ceZN) ceβSeq -
      termCostSeqSq ceLamHat ceNhat (quadNorm ceV ceX0N1) (quadNorm ceV ceZN1) ceβSeq' <
        (quadNorm (augStateCost ceQ ceR ceK) (ceX0N + ceZN) +
          ceβN * Real.sqrt (invQuadNormSq ceV (augStateCost ceQ ceR ceK))) ^ 2 -
          (termSigmaHatPaper ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceNhat
            (quadNorm ceV ceX0N) ceRMax) ^ 2 := by
  rw [ceLamHat_def, quadNorm_ceX0N, quadNorm_ceZN, quadNorm_ceX0N1, quadNorm_ceZN1,
    ceβN_def, ceSigma_def, ceDPhiHat_def, ceDTheta_def, ceL_def, ceRMax_def]
  exact counterexample_lemma5_paper_sigmaHat

/-- With the repaired terminal disturbance parameter `termSigmaHatCorr`, the one-step terminal
cost decrease inequality holds on the exact same counterexample instance. -/
theorem counterexample_repaired_by_sigmaHatCorr :
    termCostSeqSq ceLamHat ceNhat (quadNorm ceV ceX0N) (quadNorm ceV ceZN) ceβSeq -
      termCostSeqSq ceLamHat ceNhat (quadNorm ceV ceX0N1) (quadNorm ceV ceZN1) ceβSeq' ≥
        (quadNorm (augStateCost ceQ ceR ceK) (ceX0N + ceZN) +
          ceβN * Real.sqrt (invQuadNormSq ceV (augStateCost ceQ ceR ceK))) ^ 2 -
          (termSigmaHatCorr ceLamHat ceSigma ceDPhiHat ceDTheta ceL ceNhat
            (quadNorm ceV ceX0N) ceRMax) ^ 2 := by
  rcases counterexample_standing_hypotheses with ⟨hV, hQ, hR, hVQ, _, _, _, _, _, _⟩
  rw [ceLamHat_def, quadNorm_ceX0N, quadNorm_ceZN, quadNorm_ceX0N1, quadNorm_ceZN1,
    ceβN_def, ceSigma_def, ceDPhiHat_def, ceDTheta_def, ceL_def, ceRMax_def]
  have hs4 : Real.sqrt (1 / 4) = 1 / 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine lemma5_term_cost_repaired (nx := Fin 1) (Nhat := 1) (V := ceV)
    (Qhat := augStateCost ceQ ceR ceK) (x0N := ceX0N) (zN := ceZN)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl le_rfl le_rfl rfl (fun m ↦ ?_) (by norm_num) (by rw [hs4]; norm_num)
    le_rfl (by simp) (by simp [ceβSeq'_def]; norm_num) (fun m ↦ ?_) hV hVQ
    (by rw [quadNorm_ceX0N]) (by rw [quadNorm_ceZN])
  · fin_cases m
    simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, ceβSeq_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_div, Real.rpow_zero,
      one_mul]
    have hs1 : Real.sqrt (1 / 4 * 0 ^ 2 + 1 ^ 2) = 1 := by norm_num
    rw [hs1]; norm_num
  · fin_cases m
    simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, ceβSeq'_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_div, Real.rpow_zero,
      one_mul]
    norm_num

end Papers.arxiv_2501_14670

end
