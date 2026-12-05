module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.AdamRates
public import Papers.arxiv_2502_04664.ExpLoss
public import Papers.arxiv_2502_04664.PairLogLoss

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses and Source Discrepancy Disproofs (`arXiv:2502.04664v1`)

Contains:
1. Joint non-vacuity witnesses (`data332` with `k = 3`, `n = 3`, `d = 2`) simultaneously
   satisfying `EachClassNonempty`, `AssSep`, `AssDataBound`, `AssLR1`, `AssLR2`,
   `AssAdamInit` (with `ω ≤ exp (-1)`), and explicit NSD, NMD, Exp-NSD, PLL-NSD, and Adam
   trajectories under standard Lean axioms (`joint_witness_nonvacuous`).
2. Standard-Lean-axioms disproof theorems for the repaired paper discrepancies logged in
   `README.md#formalization-notes` (`erratum_assLR2Lit_false`,
   `erratum_pll_fast_bound_false`, `erratum_pll_gradient_norm_false`, `erratum_pll_G_ratio_false`,
   `erratum_adam_intermediate_bound_step_false`, `erratum_nmd_omega_t0_false`,
   `erratum_adam_weight_coeff_false`, `erratum_ceLoss_taylor_not_littleO_cube`, and
   `erratum_pll_taylor_half_factor`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Joint Non-Vacuity Witness (`k = 3`, `n = 3`, `d = 2`) -/

section JointNonVacuity

private lemma lp1_fin2_norm (v : Fin 2 → ℝ) : ‖WithLp.toLp 1 v‖ = |v 0| + |v 1| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; rfl

private lemma lp1_fin4_norm (v : Fin 4 → ℝ) :
    ‖WithLp.toLp 1 v‖ = |v 0| + |v 1| + |v 2| + |v 3| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_four]; simp only [Real.norm_eq_abs]

/-- Non-degenerate 3-class linearly separable dataset (`n = 3`, `k = 3`, `d = 2`). -/
def witnessData : Dataset 3 3 2 where
  h := ![![2, 1], ![1, 2], ![-2, -2]]
  y := ![0, 1, 2]

/-- `witnessData` has at least one sample in each of the 3 classes. -/
theorem witnessData_eachClassNonempty : EachClassNonempty witnessData :=
  (eachClassNonempty_iff witnessData).mpr fun c ↦ by
    fin_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `witnessData` satisfies `AssDataBound witnessData 4`. -/
theorem witnessData_assDataBound : AssDataBound witnessData 4 :=
  (assDataBound_iff witnessData 4).mpr ⟨by norm_num, fun i ↦ by
    rw [lp1_fin2_norm]
    fin_cases i <;> simp [witnessData] <;> norm_num⟩

/-- `witnessData` is strictly linearly separable (`AssSep witnessData`). -/
theorem witnessData_assSep : AssSep witnessData := by
  refine (assSep_iff witnessData).mpr ⟨!![1, 0; 0, 1; -1, -1], fun i c hc ↦ ?_⟩
  fin_cases i <;> fin_cases c <;>
    simp_all [logitDiff_def, witnessData, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> norm_num

/-- `witnessData` at `W₀ = 0` satisfies `AssAdamInit witnessData 0 (4 / 81)` and
`4 / 81 ≤ exp (-1)`. -/
theorem witnessData_assAdamInit :
    AssAdamInit witnessData 0 (4 / 81) ∧ (4 / 81 : ℝ) ≤ Real.exp (-1) := by
  have hprob : ∀ (i : Fin 3) (c : Fin 3), ceProb witnessData 0 i c = 1 / 3 := fun i c ↦ by
    rw [ceProb_def, Finset.softmax_apply]
    have hlog0 : ∀ c', logit witnessData 0 i c' = 0 := fun c' ↦ by
      simp [logit_apply, Matrix.mulVec]
    simp_rw [hlog0, Real.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hgrad : ∀ c j, (4 / 81 : ℝ) ≤ (ceGrad witnessData 0 c j) ^ 2 := fun c j ↦ by
    rw [ceGrad_apply]
    simp_rw [hprob, Fin.sum_univ_three]
    fin_cases c <;> fin_cases j <;> simp [witnessData] <;> norm_num
  have hexp : (4 / 81 : ℝ) ≤ Real.exp (-1) := by
    have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := Real.add_one_le_exp (-1 / 4 : ℝ)
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg] at h
      have he : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by linarith
      calc (Real.exp (1 / 4 : ℝ)) = ((Real.exp (1 / 4 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
        _ = 4 / 3 := by norm_num
    have hexp1 : Real.exp 1 ≤ 81 / 4 := by
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp14 4
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.rpow_natCast, ← Real.exp_mul]; norm_num
      linarith [show (4 / 3 : ℝ) ^ 4 ≤ 81 / 4 by norm_num]
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (Real.exp_pos 1) hexp1).trans_eq' (by norm_num)
  exact ⟨(assAdamInit_iff witnessData 0 (4 / 81)).mpr ⟨by norm_num, hgrad⟩, hexp⟩

/-- Explicit NSD iterates on `witnessData` with `η_t = 1 / (t + 2)^(1/2)` and `signGDNorm`. -/
def witnessNsdW : ℕ → Matrix (Fin 3) (Fin 2) ℝ
  | 0 => 0
  | t + 1 => witnessNsdW t - powerLR 1 (1 / 2) t • signGDStep (ceGrad witnessData (witnessNsdW t))

/-- Explicit NSD update directions matching `witnessNsdW`. -/
def witnessNsdDelta (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ :=
  signGDStep (ceGrad witnessData (witnessNsdW t))

theorem witnessNsd_isTraj :
    IsNSDTraj MatrixNormKind.signGDNorm (ceGrad witnessData) (powerLR 1 (1 / 2))
      witnessNsdW witnessNsdDelta :=
  (isNSDTraj_iff _ _ _ _ _).mpr fun _ ↦ ⟨isSteepestStep_signGDStep _, rfl⟩

/-- Explicit coupled `(W, M)` state for NMD on `witnessData` (`β₁ = 1 / 4`). -/
def witnessNmdState : ℕ → Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ
  | 0 => (0, ((1 : ℝ) - 1 / 4) • ceGrad witnessData 0)
  | t + 1 =>
    let W := (witnessNmdState t).1
    let M := (witnessNmdState t).2
    let W' := W - powerLR 1 (1 / 2) t • signGDStep M
    (W', ((1 : ℝ) / 4) • M + ((1 : ℝ) - 1 / 4) • ceGrad witnessData W')

/-- NMD parameter iterate sequence on `witnessData`. -/
def witnessNmdW (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := (witnessNmdState t).1

/-- NMD first-moment iterate sequence on `witnessData`. -/
def witnessNmdM (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := (witnessNmdState t).2

/-- NMD normalized steepest-descent step sequence on `witnessData`. -/
def witnessNmdDelta (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := signGDStep (witnessNmdM t)

theorem witnessNmd_isTraj :
    IsNMDTraj MatrixNormKind.signGDNorm (ceGrad witnessData) (1 / 4) (powerLR 1 (1 / 2))
      witnessNmdW witnessNmdM witnessNmdDelta :=
  (isNMDTraj_iff _ _ _ _ _ _ _).mpr
    ⟨rfl, fun _ ↦ rfl, fun _ ↦ ⟨isSteepestStep_signGDStep _, rfl⟩⟩

/-- Explicit coupled `(W, M, V)` state for Adam on `witnessData` (`β₁ = 1 / 4`, `β₂ = 1 / 2`). -/
def witnessAdamState :
    ℕ → Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ
  | 0 => (0, ((1 : ℝ) - 1 / 4) • ceGrad witnessData 0,
      Matrix.of fun c j ↦ ((1 : ℝ) - 1 / 2) * (ceGrad witnessData 0 c j) ^ 2)
  | t + 1 =>
    let W := (witnessAdamState t).1
    let M := (witnessAdamState t).2.1
    let V := (witnessAdamState t).2.2
    let W' := W - powerLR 1 (1 / 2) t • Matrix.of fun c j ↦ M c j / Real.sqrt (V c j)
    (W', ((1 : ℝ) / 4) • M + ((1 : ℝ) - 1 / 4) • ceGrad witnessData W',
      Matrix.of fun c j ↦ (1 / 2 : ℝ) * V c j + (1 - 1 / 2 : ℝ) * (ceGrad witnessData W' c j) ^ 2)

/-- Adam parameter iterate sequence on `witnessData`. -/
def witnessAdamW (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := (witnessAdamState t).1

/-- Adam first-moment iterate sequence on `witnessData`. -/
def witnessAdamM (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := (witnessAdamState t).2.1

/-- Adam second-moment iterate sequence on `witnessData`. -/
def witnessAdamV (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ := (witnessAdamState t).2.2

theorem witnessAdam_isTraj :
    AdamTraj (ceGrad witnessData) (1 / 4) (1 / 2) (powerLR 1 (1 / 2))
      witnessAdamW witnessAdamM witnessAdamV :=
  (adamTraj_iff _ _ _ _ _ _ _).mpr ⟨rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩

/-- Explicit NSD iterates for exponential loss on `witnessData`. -/
def witnessExpNsdW : ℕ → Matrix (Fin 3) (Fin 2) ℝ
  | 0 => 0
  | t + 1 =>
      witnessExpNsdW t - powerLR 1 (1 / 2) t • signGDStep (expGrad witnessData (witnessExpNsdW t))

/-- Exponential-loss NSD normalized steepest-descent step sequence on `witnessData`. -/
def witnessExpNsdDelta (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ :=
  signGDStep (expGrad witnessData (witnessExpNsdW t))

theorem witnessExpNsd_isTraj :
    IsNSDTraj MatrixNormKind.signGDNorm (expGrad witnessData) (powerLR 1 (1 / 2))
      witnessExpNsdW witnessExpNsdDelta :=
  (isNSDTraj_iff _ _ _ _ _).mpr fun _ ↦ ⟨isSteepestStep_signGDStep _, rfl⟩

/-- Explicit NSD iterates for PairLogLoss on `witnessData`. -/
def witnessPllNsdW : ℕ → Matrix (Fin 3) (Fin 2) ℝ
  | 0 => 0
  | t + 1 =>
      witnessPllNsdW t - powerLR 1 (1 / 2) t • signGDStep (pllGrad witnessData (witnessPllNsdW t))

/-- PairLogLoss NSD normalized steepest-descent step sequence on `witnessData`. -/
def witnessPllNsdDelta (t : ℕ) : Matrix (Fin 3) (Fin 2) ℝ :=
  signGDStep (pllGrad witnessData (witnessPllNsdW t))

theorem witnessPllNsd_isTraj :
    IsNSDTraj MatrixNormKind.signGDNorm (pllGrad witnessData) (powerLR 1 (1 / 2))
      witnessPllNsdW witnessPllNsdDelta :=
  (isNSDTraj_iff _ _ _ _ _).mpr fun _ ↦ ⟨isSteepestStep_signGDStep _, rfl⟩

/-- Joint non-vacuity witness showing that all standing assumptions and main convergence theorems
(`nsd_main`, `nmd_marginGap_rate`, `expLoss_nsd_marginGap_rates`, `pllLoss_nsd_marginGap_rates`,
and `adam_marginGap_rates_of_small_init`) are simultaneously satisfied on non-degenerate 3-class
linearly separable data under standard Lean axioms. -/
theorem joint_witness_nonvacuous :
    EachClassNonempty witnessData ∧ AssSep witnessData ∧ AssDataBound witnessData 4 ∧
      AssLR1 (powerLR 1 (1 / 2)) ∧ AssLR2 (powerLR 1 (1 / 2)) ∧
      AssAdamInit witnessData (witnessAdamW 0) (4 / 81) ∧
      (∃ C T₀, 0 < C ∧ ∀ t ≥ T₀, 0 < Matrix.entryMaxNorm (witnessNsdW t) ∧
        maxMargin witnessData MatrixNormKind.signGDNorm -
            unnormMargin witnessData (witnessNsdW t) / Matrix.entryMaxNorm (witnessNsdW t) ≤
          C * (Real.log (t : ℝ) + 3) / (t : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∃ C T₀, 0 < C ∧ ∀ t ≥ T₀, 0 < Matrix.entryMaxNorm (witnessNmdW t) ∧
        |unnormMargin witnessData (witnessNmdW t) / Matrix.entryMaxNorm (witnessNmdW t) -
            maxMargin witnessData MatrixNormKind.signGDNorm| ≤
          C * (2 * Real.log (t : ℝ) + 2 * 3) / (t : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∃ C T₀, 0 < C ∧ ∀ t ≥ T₀, 0 < Matrix.entryMaxNorm (witnessExpNsdW t) ∧
        |unnormMargin witnessData (witnessExpNsdW t) / Matrix.entryMaxNorm (witnessExpNsdW t) -
            maxMargin witnessData MatrixNormKind.signGDNorm| ≤
          C * (Real.log (t : ℝ) + Real.log 3 + 1) / (t : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∃ C T₀, 0 < C ∧ ∀ t ≥ T₀, 0 < Matrix.entryMaxNorm (witnessPllNsdW t) ∧
        |unnormMargin witnessData (witnessPllNsdW t) / Matrix.entryMaxNorm (witnessPllNsdW t) -
            maxMargin witnessData MatrixNormKind.signGDNorm| ≤
          C * (Real.log (t : ℝ) + 3) / (t : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∃ C T₀, 0 < C ∧ ∀ t ≥ T₀, 0 < Matrix.entryMaxNorm (witnessAdamW t) ∧
        |unnormMargin witnessData (witnessAdamW t) / Matrix.entryMaxNorm (witnessAdamW t) -
            maxMargin witnessData MatrixNormKind.signGDNorm| ≤
          C * (2 * (t : ℝ) ^ (1 - 3 * (1 / 2 : ℝ) / 2) +
              3 * (2 : ℝ) ^ (2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) +
              3 * ceLoss witnessData (witnessAdamW 0) +
              (Real.log (1 / (4 / 81 : ℝ))) ^ (1 - (1 / 2 : ℝ))) /
            (t : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  have h1 := witnessData_eachClassNonempty
  have h2 := witnessData_assSep
  have h3 := witnessData_assDataBound
  have hlr1 := powerLR_satisfies_assLR1 (c := 1) (a := 1 / 2) one_pos (by norm_num) (by norm_num)
  have hlr2 := powerLR_satisfies_assLR2 (c := 1) (a := 1 / 2) one_pos (by norm_num) (by norm_num)
  obtain ⟨hω, hωs⟩ := witnessData_assAdamInit
  have hnsd := nsd_main (nk := MatrixNormKind.signGDNorm) (by decide) (by decide) h2 h3 one_pos
    witnessNsd_isTraj
  have hnmd := nmd_marginGap_rate (nk := MatrixNormKind.signGDNorm) (by decide) (by decide) h2 h3
    (by norm_num) (by norm_num) one_pos witnessNmd_isTraj
  have hexp := expLoss_nsd_marginGap_rates (nk := MatrixNormKind.signGDNorm) (by decide) (by decide)
    h2 h3 one_pos (by norm_num) (by norm_num) witnessExpNsd_isTraj
  have hpll := pllLoss_nsd_marginGap_rates (nk := MatrixNormKind.signGDNorm) (by decide) (by decide)
    h2 h3 one_pos (by norm_num) (by norm_num) witnessPllNsd_isTraj
  have hadam := adam_marginGap_rates_of_small_init (by decide) (by decide) h2 h3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hω hωs one_pos (by norm_num) (by norm_num)
    witnessAdam_isTraj
  simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    MatrixNormKind.signGDNorm_eval] at hnsd hnmd hexp hpll hadam
  simp only [show ¬ ((1 / 2 : ℝ) < 1 / 2) from lt_irrefl _, ↓reduceIte,
    show (1 / 2 : ℝ) < 2 / 3 by norm_num] at hexp hpll hadam
  exact ⟨h1, h2, h3, hlr1, hlr2, hω, hnsd, hnmd, hexp, hpll, hadam⟩

end JointNonVacuity

/-! ### 2. Case-1 Errata Counterexample Theorems (Standard Lean Axioms Only) -/

section ErrataDisproofs

/-- Erratum 1 (`ass:learning_rate_2`, `main.tex:286`): the literal schedule condition using
`η_{s - τ}` fails for `η_t = 1 / (t + 2)^(1/2)` (which satisfies `AssLR1` and repaired `AssLR2`),
because the `s = 1` summand is a positive constant while `c₂ * η_t → 0`. -/
theorem erratum_assLR2Lit_false :
    AssLR1 (powerLR 1 (1 / 2)) ∧ AssLR2 (powerLR 1 (1 / 2)) ∧ ¬ AssLR2Lit (powerLR 1 (1 / 2)) := by
  refine ⟨powerLR_satisfies_assLR1 one_pos (by norm_num) (by norm_num),
    powerLR_satisfies_assLR2 one_pos (by norm_num) (by norm_num), fun hlit ↦ ?_⟩
  rw [assLR2Lit_iff] at hlit
  obtain ⟨t₀, c₂, ht₀, hc₂, hbd⟩ := hlit (1 / 2) 1 (by norm_num) (by norm_num) one_pos
  have hterm_pos : 0 < (1 / 2 : ℝ) * (Real.exp (powerLR 1 (1 / 2) 0) - 1) := by
    have h0 := powerLR_pos one_pos (1 / 2 : ℝ) 0
    linarith [Real.one_lt_exp_iff.mpr h0]
  have hconst_le : ∀ t ≥ max t₀ 1,
      (1 / 2 : ℝ) * (Real.exp (powerLR 1 (1 / 2) 0) - 1) ≤ c₂ * powerLR 1 (1 / 2) t := fun t ht ↦ by
    have hs1 : 1 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun s ↦
        (1 / 2 : ℝ) ^ s * (Real.exp (1 * ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (s - τ)) - 1))
      (fun s _ ↦ mul_nonneg (by positivity) (by
        have hsum_nn : 0 ≤ 1 * ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (s - τ) :=
          mul_nonneg one_pos.le (Finset.sum_nonneg fun _ _ ↦ powerLR_nonneg zero_le_one _ _)
        linarith [Real.one_le_exp hsum_nn])) hs1
    have h1eq : (1 / 2 : ℝ) ^ 1 *
          (Real.exp (1 * ∑ τ ∈ Finset.Icc 1 1, powerLR 1 (1 / 2) (1 - τ)) - 1) =
        (1 / 2 : ℝ) * (Real.exp (powerLR 1 (1 / 2) 0) - 1) := by simp
    exact h1eq ▸ hsingle.trans (hbd t ((le_max_left _ _).trans ht))
  have htend : Filter.Tendsto (fun t ↦ c₂ * powerLR 1 (1 / 2) t) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (powerLR_tendsto 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c₂
  obtain ⟨t₁, ht₁⟩ := (htend.eventually (gt_mem_nhds hterm_pos)).exists_forall_of_atTop
  linarith [hconst_le (max (max t₀ 1) t₁) (le_max_left _ _),
    ht₁ (max (max t₀ 1) t₁) (le_max_right _ _)]

/-- Erratum 2 (`lem:l_pll_fast_bound`, `main.tex:1777-1783`): PairLogLoss Lipschitz constant `2 * B`
is missing a factor of `k - 1` (`2 * (k - 1) * B` is sharp). Witnessed with `k = 4`, `n = 4`,
`d = 4`, `B = 1`, `W₀ = 0`, and `W = (-10) • 1`. -/
theorem erratum_pll_fast_bound_false :
    ∃ (data : Dataset 4 4 4) (W W₀ : Matrix (Fin 4) (Fin 4) ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 ∧
      2 * (1 : ℝ) * MatrixNormKind.signGDNorm.eval (W - W₀) <
        |pllLoss data W - pllLoss data W₀| := by
  let data : Dataset 4 4 4 := ⟨fun i ↦ Pi.single i (1 : ℝ), fun i ↦ i⟩
  let W : Matrix (Fin 4) (Fin 4) ℝ := (-10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hne : EachClassNonempty data := (eachClassNonempty_iff data).mpr fun c ↦ ⟨c, rfl⟩
  have hsep : AssSep data := (assSep_iff data).mpr ⟨1, fun i c hc ↦ by
    fin_cases i <;> fin_cases c <;>
      simp_all [logitDiff_def, data, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hB : AssDataBound data 1 := (assDataBound_iff data 1).mpr ⟨one_pos, fun i ↦ by
    rw [lp1_fin4_norm]
    fin_cases i <;> simp [data]⟩
  have hL0 : pllLoss data 0 < 3 := by
    rw [pllLoss_zero_eq data (by decide)]
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    push_cast; norm_num at *; linarith
  have hLW : 30 < pllLoss data W := by
    have hterm : ∀ (i c : Fin 4), c ≠ data.y i →
        (10 : ℝ) < Real.log (1 + Real.exp (-logitDiff data W i c)) := fun i c hc ↦ by
      have hld : logitDiff data W i c = -10 := by
        fin_cases i <;> fin_cases c <;>
          simp_all [logitDiff_def, data, W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hld, neg_neg]
      calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
        _ < Real.log (1 + Real.exp 10) :=
            Real.log_lt_log (Real.exp_pos 10) (lt_one_add (Real.exp 10))
    rw [pllLoss_def]
    have hsum_gt : ∑ i : Fin 4, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        (10 : ℝ) < ∑ i : Fin 4, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.log (1 + Real.exp (-logitDiff data W i c)) :=
      Finset.sum_lt_sum (fun i _ ↦ (Finset.sum_lt_sum (fun c hc ↦
        (hterm i c (Finset.mem_filter.mp hc).2).le)
        ⟨if i = 0 then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          fin_cases i <;> decide⟩, hterm i _ (by fin_cases i <;> decide)⟩).le)
        ⟨0, Finset.mem_univ _, Finset.sum_lt_sum (fun c hc ↦
          (hterm 0 c (Finset.mem_filter.mp hc).2).le)
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
            hterm 0 1 (by decide)⟩⟩
    have hconst : ∑ i : Fin 4, ∑ c ∈ Finset.univ.filter (· ≠ data.y i), (10 : ℝ) = 120 := by
      have hcard : ∀ i : Fin 4, (Finset.univ.filter (· ≠ data.y i)).card = 3 := fun i ↦ by
        fin_cases i <;> decide
      simp [Finset.sum_const, hcard]; norm_num
    rw [hconst] at hsum_gt
    nlinarith
  have heval : MatrixNormKind.signGDNorm.eval (W - 0) ≤ 10 := by
    rw [sub_zero, MatrixNormKind.signGDNorm_eval, Matrix.entryMaxNorm_le_iff]
    refine ⟨by norm_num, fun c j ↦ ?_⟩
    by_cases hcj : c = j <;> simp [W, hcj]
  refine ⟨data, W, 0, hne, hsep, hB, ?_⟩
  have habs : 27 < |pllLoss data W - pllLoss data 0| :=
    lt_of_lt_of_le (by linarith) (le_abs_self _)
  linarith

/-- Erratum 4 (`lem:PLL G and gradient`, `main.tex:1680`): the lower bound fails when using the
primal norm `nk.eval (pllGrad data W)` instead of the dual norm `nk.dual.eval (pllGrad data W)`. -/
theorem erratum_pll_gradient_norm_false :
    ∃ (data : Dataset 2 2 4) (W : Matrix (Fin 2) (Fin 4) ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 4 ∧
      MatrixNormKind.signGDNorm.eval (pllGrad data W) <
        maxMargin data MatrixNormKind.signGDNorm * pllProxy data W := by
  let data : Dataset 2 2 4 := ⟨![![1, 1, 1, 1], ![-1, -1, -1, -1]], ![0, 1]⟩
  have hne : EachClassNonempty data := (eachClassNonempty_iff data).mpr fun c ↦ by
    fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  let W_sep : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 1, 1; -1, -1, -1, -1]
  have hsep : AssSep data := (assSep_iff data).mpr ⟨W_sep, fun i c hc ↦ by
    fin_cases i <;> fin_cases c <;>
      simp_all [logitDiff_def, data, W_sep, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> norm_num⟩
  have hB : AssDataBound data 4 := (assDataBound_iff data 4).mpr ⟨by norm_num, fun i ↦ by
    rw [lp1_fin4_norm]; fin_cases i <;> simp [data] <;> norm_num⟩
  have hW_eval : MatrixNormKind.signGDNorm.eval W_sep ≤ 1 := by
    rw [MatrixNormKind.signGDNorm_eval, Matrix.entryMaxNorm_le_iff]
    exact ⟨zero_le_one, fun c j ↦ by fin_cases c <;> fin_cases j <;> simp [W_sep]⟩
  have hW_mar : (8 : ℝ) ≤ unnormMargin data W_sep :=
    (le_unnormMargin_iff data W_sep (by decide) (by decide)).mpr fun i c hc ↦ by
      fin_cases i <;> fin_cases c <;>
        simp_all [logitDiff_def, data, W_sep, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] <;> norm_num
  have hγ : 8 ≤ maxMargin data MatrixNormKind.signGDNorm := by
    have hmul := unnormMargin_le_maxMargin_mul data MatrixNormKind.signGDNorm W_sep
      (by decide) (by decide)
    nlinarith [maxMargin_nonneg data MatrixNormKind.signGDNorm]
  have hf0 : Finset.univ.filter (· ≠ data.y 0) = ({1} : Finset (Fin 2)) := by decide
  have hf1 : Finset.univ.filter (· ≠ data.y 1) = ({0} : Finset (Fin 2)) := by decide
  have hG : pllProxy data 0 = 1 / 2 := by
    rw [pllProxy_def, Fin.sum_univ_two, hf0, hf1]
    simp [logitDiff_def]
    norm_num
  have heval_grad : MatrixNormKind.signGDNorm.eval (pllGrad data 0) ≤ 1 / 2 := by
    rw [MatrixNormKind.signGDNorm_eval, Matrix.entryMaxNorm_le_iff]
    refine ⟨by norm_num, fun c j ↦ ?_⟩
    rw [pllGrad_def, Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_two, hf0, hf1]
    fin_cases c <;> fin_cases j <;> simp [data, logitDiff_def] <;> norm_num
  refine ⟨data, 0, hne, hsep, hB, ?_⟩
  nlinarith

/-- Erratum 3 (`lem:G_ratio_pll`, `main.tex:1740`): dropping the step size `η` in
`exp (2 * B * ψ * ‖Δ‖)` fails when `η` is large and `W` has large positive margin. -/
theorem erratum_pll_G_ratio_false :
    ∃ (data : Dataset 2 2 1) (W Δ : Matrix (Fin 2) (Fin 1) ℝ) (ψ η : ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 ∧
      0 ≤ ψ ∧ ψ ≤ 1 ∧ 0 < η ∧
      (Real.exp (2 * 1 * ψ * MatrixNormKind.signGDNorm.eval Δ) + 2) * pllProxy data W <
        pllProxy data (W - (ψ * η) • Δ) := by
  let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
  let W : Matrix (Fin 2) (Fin 1) ℝ := !![20; -20]
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  have hne : EachClassNonempty data := (eachClassNonempty_iff data).mpr fun c ↦ by
    fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hsep : AssSep data := (assSep_iff data).mpr ⟨Δ, fun i c hc ↦ by
    fin_cases i <;> fin_cases c <;>
      simp_all [logitDiff_def, data, Δ, Matrix.mulVec, dotProduct]⟩
  have hB : AssDataBound data 1 := (assDataBound_iff data 1).mpr ⟨one_pos, fun i ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    fin_cases i <;> simp [data]⟩
  have hevalΔ : MatrixNormKind.signGDNorm.eval Δ = 1 := by
    rw [MatrixNormKind.signGDNorm_eval]
    refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun c j ↦ by
      fin_cases c <;> fin_cases j <;> simp [Δ]⟩) ?_
    simpa [Δ] using Matrix.abs_entry_le_entryMaxNorm Δ 0 0
  have hf0 : Finset.univ.filter (· ≠ data.y 0) = ({1} : Finset (Fin 2)) := by decide
  have hf1 : Finset.univ.filter (· ≠ data.y 1) = ({0} : Finset (Fin 2)) := by decide
  have hGW : pllProxy data W ≤ Real.exp (-40) := by
    have hld : ∀ i : Fin 2, ∀ c : Fin 2, c ≠ data.y i → logitDiff data W i c = 40 := fun i c hc ↦ by
      fin_cases i <;> fin_cases c <;>
        simp_all [logitDiff_def, data, W, Matrix.mulVec, dotProduct] <;> norm_num
    rw [pllProxy_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_singleton,
      hld 0 1 (by decide), hld 1 0 (by decide)]
    have hpt : Real.exp (-40) / (1 + Real.exp (-40)) ≤ Real.exp (-40) :=
      div_le_self (Real.exp_nonneg _) (by linarith [Real.exp_nonneg (-40 : ℝ)])
    push_cast; linarith
  have hGW' : (1 / 2 : ℝ) ≤ pllProxy data (W - (1 * 100 : ℝ) • Δ) := by
    have hld : ∀ i : Fin 2, ∀ c : Fin 2, c ≠ data.y i →
        logitDiff data (W - (1 * 100 : ℝ) • Δ) i c = -160 := fun i c hc ↦ by
      fin_cases i <;> fin_cases c <;>
        simp_all [logitDiff_def, data, W, Δ, Matrix.mulVec, dotProduct] <;> norm_num
    rw [pllProxy_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_singleton,
      hld 0 1 (by decide), hld 1 0 (by decide)]
    have h160 : (1 / 2 : ℝ) ≤ Real.exp 160 / (1 + Real.exp 160) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (1 : ℝ) ≤ Real.exp 160 by exact Real.one_le_exp (by norm_num)]
    push_cast; norm_num at *; linarith
  have hexp_small : (Real.exp 2 + 2) * Real.exp (-40) < 1 / 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h
      have he : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
      calc Real.exp (1 / 2 : ℝ) = ((Real.exp (1 / 2 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
        _ = 2 := by norm_num
    have he2 : Real.exp 2 ≤ 16 := by
      have hpow : (Real.exp (1 / 2 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4
      have h4 : (Real.exp (1 / 2 : ℝ)) ^ 4 = Real.exp 2 := by
        rw [← Real.rpow_natCast, ← Real.exp_mul]; norm_num
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have he40 : (100 : ℝ) < Real.exp 40 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have h2 : (2 : ℝ) ^ 40 < (Real.exp 1) ^ 40 := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hinv : Real.exp (-40) < 1 / 100 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he40
    nlinarith [Real.exp_pos (-40 : ℝ)]
  refine ⟨data, W, Δ, 1, 100, hne, hsep, hB, zero_le_one, le_rfl, by norm_num, ?_⟩
  rw [hevalΔ, mul_one, mul_one, mul_one]
  have hmon := mul_le_mul_of_nonneg_left hGW (by positivity : 0 ≤ Real.exp 2 + 2)
  exact (hmon.trans_lt hexp_small).trans_le (by simpa only [one_mul] using hGW')

/-- Erratum 5 (`lem:adam_intermediate_bound`, `main.tex:1955, 1997`): for `0 < β₁ < β₂ < 1` with
`β₁ = 1 / 100` and `β₂ = 1 / 2`, step `(e)` (`1 - √(1 - β₂^(t+1)) ≤ β₁^((t+1)/2)` and
`|1 - β₁^(t+1) - √(1 - β₂^(t+1))| ≤ 2 * √(β₁^(t+1))`) fails for every sufficiently large `t`. -/
theorem erratum_adam_intermediate_bound_step_false :
    ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < 1 ∧
      ∀ T : ℕ, ∃ t ≥ T,
        ¬ (1 - Real.sqrt (1 - β₂ ^ (t + 1)) ≤ β₁ ^ (((t : ℝ) + 1) / 2)) ∧
        ¬ (|1 - β₁ ^ (t + 1) - Real.sqrt (1 - β₂ ^ (t + 1))| ≤
            2 * Real.sqrt (β₁ ^ (t + 1))) := by
  refine ⟨1 / 100, 1 / 2, by norm_num, by norm_num, by norm_num, fun T ↦ ⟨max T 5, le_max_left _ _,
    ?_, ?_⟩⟩
  all_goals
    set t := max T 5
    have ht5 : 5 ≤ t := le_max_right T 5
    have hlb : (1 / 2 : ℝ) ^ (t + 1) / 2 ≤ 1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ (t + 1)) := by
      have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (t + 1) := by
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (n := t + 1)]
      have hrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ (t + 1)) ≤ 1 - (1 / 2 : ℝ) ^ (t + 1) / 2 := by
        rw [Real.sqrt_le_left (by
          have : (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith)]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (t + 1))]
      linarith
    have hpow_rt : Real.sqrt ((1 / 100 : ℝ) ^ (t + 1)) = (1 / 10 : ℝ) ^ (t + 1) := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul,
        Real.sqrt_sq (by positivity)]
    have hpow_half : ((1 / 100 : ℝ) ^ (((t : ℝ) + 1) / 2)) = (1 / 10 : ℝ) ^ (t + 1) := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 10),
        show (2 : ℝ) * (((t : ℝ) + 1) / 2) = ((t + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hpos : (0 : ℝ) < (1 / 10 : ℝ) ^ (t + 1) := by positivity
    have hgap : (4 : ℝ) * (1 / 10 : ℝ) ^ (t + 1) < (1 / 2 : ℝ) ^ (t + 1) / 2 := by
      have h5 : (5 : ℝ) ^ (t + 1) ≥ 5 ^ 6 := by
        gcongr; norm_num; omega
      have hmul : (1 / 2 : ℝ) ^ (t + 1) = (5 : ℝ) ^ (t + 1) * (1 / 10 : ℝ) ^ (t + 1) := by
        rw [← mul_pow]; norm_num
      rw [hmul]; nlinarith
  · rw [hpow_half]; linarith
  · have hβ1_small : (1 / 100 : ℝ) ^ (t + 1) ≤ (1 / 10 : ℝ) ^ (t + 1) := by gcongr; norm_num
    have hlt : 2 * Real.sqrt ((1 / 100 : ℝ) ^ (t + 1)) <
        1 - (1 / 100 : ℝ) ^ (t + 1) - Real.sqrt (1 - (1 / 2 : ℝ) ^ (t + 1)) := by
      rw [hpow_rt]; linarith
    exact not_le_of_gt (lt_of_lt_of_le hlt (le_abs_self _))

/-- Erratum 6 (`lem:adam_weight`, `main.tex:2068, 2077-2080`): using `4 * B^2 + α_V * η_0` instead
of `4 * B^2 + 4 * α_V^2 * η_0` strictly underestimates the threshold whenever `α_V ≥ 1` (`B > 0`,
`η_0 > 0`), and does not prevent `V_t > 1` on a concrete admissible upper bound. -/
theorem erratum_adam_weight_coeff_false :
    (∀ {B η₀ α_V : ℝ}, 0 < B → 0 < η₀ → 1 ≤ α_V →
      4 * B ^ 2 + α_V * η₀ < 4 * B ^ 2 + 4 * α_V ^ 2 * η₀) ∧
    (∃ (B η₀ α_V g L V : ℝ), 0 < B ∧ 0 < η₀ ∧ 0 < α_V ∧ 0 < L ∧
      |g| ≤ 2 * B * L ∧ L ≤ 1 / Real.sqrt (4 * B ^ 2 + α_V * η₀) ∧
      V = g ^ 2 + α_V ^ 2 * η₀ * (2 * L) ^ 2 ∧ 1 < V) := by
  refine ⟨fun {B η₀ α_V} hB hη hα ↦ ?_, ⟨1, 1, 2, 2 / Real.sqrt 6, 1 / Real.sqrt 6,
    (2 / Real.sqrt 6) ^ 2 + 2 ^ 2 * 1 * (2 * (1 / Real.sqrt 6)) ^ 2, one_pos, one_pos,
    by norm_num, div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)), ?_, ?_, rfl, ?_⟩⟩
  · have hlt : α_V < 4 * α_V ^ 2 := by nlinarith
    nlinarith
  · rw [abs_of_nonneg (by positivity), one_div, mul_one]; exact (div_eq_mul_inv _ _).le
  · norm_num
  · have hrt : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have heq : (2 / Real.sqrt 6) ^ 2 + 2 ^ 2 * 1 * (2 * (1 / Real.sqrt 6)) ^ 2 = 20 / 6 := by
      field_simp; rw [hrt]; norm_num
    rw [heq]; norm_num

private lemma modified_powerLR_assLR2_of {H₀ β c₁ : ℝ} (_hH : 1 ≤ H₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc₁ : 0 < c₁) {t₀₁ t₀₂ : ℕ} {c₂₁ c₂₂ : ℝ} (ht01 : 0 < t₀₁) (_ht02 : 0 < t₀₂)
    (_hc21 : 0 < c₂₁) (_hc22 : 0 < c₂₂)
    (hb1 : ∀ t ≥ t₀₁, ∑ s ∈ Finset.range (t + 1),
      β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (t - τ)) - 1) ≤
      c₂₁ * powerLR 1 (1 / 2) t)
    (hb2 : ∀ t ≥ t₀₂, ∑ s ∈ Finset.range (t + 1),
      (Real.sqrt β) ^ s *
        (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (t - τ)) - 1) ≤
      c₂₂ * powerLR 1 (1 / 2) t) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
      β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
        (if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ))) - 1) ≤
      (c₂₁ + c₂₂ + 1) * (if t = 0 then H₀ else powerLR 1 (1 / 2) t) := by
  let E := Real.exp (c₁ * H₀)
  have hE_pos : 0 < E := Real.exp_pos _
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsq_lt : Real.sqrt β < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hβ1)
  have ht1 : Filter.Tendsto (fun t : ℕ ↦ (Real.sqrt β) ^ t * E) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hsq_pos.le hsq_lt).mul_const E
  have ht2 : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) + 2) * β ^ t * E) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) * β ^ t + 2 * β ^ t)
        Filter.atTop (nhds (0 + 2 * 0)) :=
      (tendsto_self_mul_const_pow_of_lt_one hβ0.le hβ1).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul 2)
    have heq : (fun t : ℕ ↦ ((t : ℝ) + 2) * β ^ t * E) =
        fun t : ℕ ↦ ((t : ℝ) * β ^ t + 2 * β ^ t) * E := funext fun t ↦ by ring
    rw [heq]; simpa only [add_zero, mul_zero, zero_mul] using hmul.mul_const E
  obtain ⟨T₁, hT₁⟩ := (ht1.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  obtain ⟨T₂, hT₂⟩ := (ht2.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  refine ⟨max t₀₁ (max t₀₂ (max 1 (max T₁ T₂))), by positivity, fun t ht ↦ ?_⟩
  have h1t : 1 ≤ t := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))).trans ht
  have ht1_le : t₀₁ ≤ t := (le_max_left _ _).trans ht
  have ht2_le : t₀₂ ≤ t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans ht
  have hT1_le : T₁ ≤ t := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))).trans ht
  have hT2_le : T₂ ≤ t := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))).trans ht
  have hηt : (if t = 0 then H₀ else powerLR 1 (1 / 2) t) = powerLR 1 (1 / 2) t :=
    ite_eq_right (by omega)
  rw [hηt, Finset.sum_range_succ]
  have hpre : ∑ s ∈ Finset.range t, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
        if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) - 1) ≤
      c₂₁ * powerLR 1 (1 / 2) t := by
    have hcongr : ∑ s ∈ Finset.range t, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
          if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) - 1) =
        ∑ s ∈ Finset.range t, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
          powerLR 1 (1 / 2) (t - τ)) - 1) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s < t := Finset.mem_range.mp hs
      have hinner : ∑ τ ∈ Finset.Icc 1 s,
          (if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) =
          ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (t - τ) := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ite_eq_right ?_
        have hτs := (Finset.mem_Icc.mp hτ).2; omega
      rw [hinner]
    rw [hcongr]
    have hsub : ∑ s ∈ Finset.range t, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
          powerLR 1 (1 / 2) (t - τ)) - 1) ≤
        ∑ s ∈ Finset.range (t + 1), β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s,
          powerLR 1 (1 / 2) (t - τ)) - 1) := by
      rw [Finset.sum_range_succ]
      have hnn : 0 ≤ β ^ t * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t,
          powerLR 1 (1 / 2) (t - τ)) - 1) :=
        mul_nonneg (pow_nonneg hβ0.le _) (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ powerLR_nonneg zero_le_one _ _))))
      linarith
    exact hsub.trans (hb1 t ht1_le)
  have hlast : β ^ t * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t,
        if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) - 1) ≤
      (c₂₂ + 1) * powerLR 1 (1 / 2) t := by
    have hsum_le : ∑ τ ∈ Finset.Icc 1 t, (if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) ≤
        H₀ + ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ) := by
      have hpt : ∀ τ ∈ Finset.Icc 1 t,
          (if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) ≤
            (if τ = t then H₀ else 0) + powerLR 1 (1 / 2) (t - τ) := fun τ hτ ↦ by
        have hτt := (Finset.mem_Icc.mp hτ).2
        by_cases he : τ = t
        · subst he; simp [powerLR_nonneg zero_le_one]
        · rw [ite_eq_right (by omega), ite_eq_right he, zero_add]
      have hdelta : ∑ τ ∈ Finset.Icc 1 t, (if τ = t then H₀ else 0) = H₀ := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Icc, h1t]
      calc ∑ τ ∈ Finset.Icc 1 t, (if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ))
          ≤ ∑ τ ∈ Finset.Icc 1 t, ((if τ = t then H₀ else 0) + powerLR 1 (1 / 2) (t - τ)) :=
            Finset.sum_le_sum hpt
        _ = H₀ + ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ) := by
            rw [Finset.sum_add_distrib, hdelta]
    have hexp_le : Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t,
          if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) ≤
        E * Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ)) := by
      dsimp only [E]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsum_le hc₁.le).trans_eq
        (mul_add _ _ _))
    have hsingle : (Real.sqrt β) ^ t *
          (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ)) - 1) ≤
        c₂₂ * powerLR 1 (1 / 2) t := by
      have hm := Finset.single_le_sum (f := fun s ↦ (Real.sqrt β) ^ s *
          (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, powerLR 1 (1 / 2) (t - τ)) - 1))
        (fun s _ ↦ mul_nonneg (pow_nonneg hsq_pos.le _) (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ powerLR_nonneg zero_le_one _ _)))))
        (Finset.mem_range.mpr (Nat.lt_succ_self t))
      exact hm.trans (hb2 t ht2_le)
    have hβeq : β ^ t = (Real.sqrt β) ^ t * (Real.sqrt β) ^ t := by
      rw [← mul_pow, Real.mul_self_sqrt hβ0.le]
    have hE1 : (Real.sqrt β) ^ t * E ≤ 1 := (hT₁ t hT1_le).le
    have hE2 : β ^ t * E ≤ powerLR 1 (1 / 2) t := by
      have hp_ge : 1 / ((t : ℝ) + 2) ≤ powerLR 1 (1 / 2) t := by
        rw [powerLR_def]
        refine div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos (by positivity) _) ?_
        have h1 : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith
        exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)
      have h2 := (hT₂ t hT2_le).le
      have h3 : β ^ t * E ≤ 1 / ((t : ℝ) + 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact h3.trans hp_ge
    calc β ^ t * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t,
            if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) - 1)
        ≤ β ^ t * Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t,
            if t - τ = 0 then H₀ else powerLR 1 (1 / 2) (t - τ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (pow_nonneg hβ0.le _)
      _ ≤ β ^ t * (E * Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ))) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hβ0.le _)
      _ = ((Real.sqrt β) ^ t * E) * ((Real.sqrt β) ^ t *
            (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 t, powerLR 1 (1 / 2) (t - τ)) - 1)) +
          β ^ t * E := by rw [hβeq]; ring
      _ ≤ 1 * (c₂₂ * powerLR 1 (1 / 2) t) + powerLR 1 (1 / 2) t := by
          refine add_le_add (mul_le_mul hE1 hsingle (mul_nonneg (pow_nonneg hsq_pos.le _)
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc₁.le
              (Finset.sum_nonneg fun _ _ ↦ powerLR_nonneg zero_le_one _ _))))) zero_le_one) hE2
      _ = (c₂₂ + 1) * powerLR 1 (1 / 2) t := by ring
  linarith

private lemma data221_standing :
    let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
    EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 := by
  intro data
  refine ⟨(eachClassNonempty_iff data).mpr fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
    (assSep_iff data).mpr ⟨!![1; -1], fun i c hc ↦ by
      fin_cases i <;> fin_cases c <;>
        simp_all [logitDiff_def, data, Matrix.mulVec, dotProduct]⟩,
    (assDataBound_iff data 1).mpr ⟨one_pos, fun i ↦ by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_one]; fin_cases i <;> simp [data]⟩⟩

/-- Erratum 7 (`main.tex:461, 1551`): the NMD discrepancy bound
`‖Ω_t‖_{1,1} ≤ 2 B β₁^(t/2) G(W_t) + 2 B (1 - β₁) c₂ d η_t G(W_t)` requires `t ≥ t₀` (for the
`AssLR2` threshold `t₀`) and cannot hold unconditionally for all `t ≥ 0` on a concrete witness
`(t₀, c₂)` of `AssLR2`. -/
theorem erratum_nmd_omega_t0_false :
    ∃ (data : Dataset 2 2 1) (β₁ : ℝ) (η : ℕ → ℝ) (W M Δ : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
      (t₀ : ℕ) (c₂ : ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 ∧ 0 < β₁ ∧ β₁ < 1 ∧
      AssLR1 η ∧ AssLR2 η ∧ IsNMDTraj MatrixNormKind.signGDNorm (ceGrad data) β₁ η W M Δ ∧
      0 < t₀ ∧ 0 < c₂ ∧
      (∀ t ≥ t₀, ∑ s ∈ Finset.range (t + 1),
        β₁ ^ s * (Real.exp ((2 * 1) * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤ c₂ * η t) ∧
      2 * 1 * β₁ ^ ((1 : ℝ) / 2) * ceProxy data (W 1) +
          2 * (1 * (1 - β₁) * c₂) * (1 : ℝ) * η 1 * ceProxy data (W 1) <
        Matrix.entryL1Norm (M 1 - ceGrad data (W 1)) := by
  let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
  obtain ⟨hne, hsep, hB⟩ := data221_standing
  have hlr2_base := powerLR_satisfies_assLR2 (c := 1) (a := 1 / 2) one_pos (by norm_num)
    (by norm_num)
  obtain ⟨t₀₁, c₂₁, ht01, hc21, hb1⟩ :=
    assLR2_spec hlr2_base (β := 1 / 2) (c₁ := 2) (by norm_num) (by norm_num) two_pos
  obtain ⟨t₀₂, c₂₂, ht02, hc22, hb2⟩ := assLR2_spec hlr2_base (β := Real.sqrt (1 / 2)) (c₁ := 2)
    (Real.sqrt_pos.mpr (by norm_num))
    ((Real.sqrt_lt' one_pos).mpr (by norm_num : (1 / 2 : ℝ) < 1 ^ 2)) two_pos
  let c₂ : ℝ := c₂₁ + c₂₂ + 1
  have hc2 : 0 < c₂ := by positivity
  let H₀ : ℝ := max 10 (Real.log (16 * (2 + c₂)) + 1)
  have hH : 1 ≤ H₀ := le_trans (by norm_num) (le_max_left _ _)
  let η : ℕ → ℝ := fun s ↦ if s = 0 then H₀ else powerLR 1 (1 / 2) s
  have hη1 : AssLR1 η := by
    refine (assLR1_iff η).mpr ⟨fun a b hab ↦ ?_, ?_, ?_⟩
    · by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · simp [η, ha0, hb0]
      · simp only [η, ha0, hb0, ↓reduceIte]
        have hp := powerLR_antitone (c := 1) (a := 1 / 2) zero_le_one (by norm_num) (Nat.zero_le b)
        have hp0 : powerLR 1 (1 / 2) 0 ≤ 1 := by
          rw [powerLR_def]
          have h2 : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2 := by norm_num
          exact div_le_one_of_le₀ (Real.one_le_rpow h2 (by norm_num)) (by positivity)
        exact hp.trans (hp0.trans hH)
      · omega
      · simp only [η, ha0, hb0, ↓reduceIte]
        exact powerLR_antitone zero_le_one (by norm_num) hab
    · have ht_ev : (fun t ↦ powerLR 1 (1 / 2) t) =ᶠ[Filter.atTop] η :=
        (Filter.eventually_ge_atTop 1).mono fun t ht ↦ (ite_eq_right (Nat.ne_of_gt ht)).symm
      exact (powerLR_tendsto 1 (by norm_num : (0 : ℝ) < 1 / 2)).congr' ht_ev
    · intro hsum
      have hshift : Summable (fun t ↦ powerLR 1 (1 / 2) (t + 1)) := by
        have h1 : (fun t ↦ η (t + 1)) = fun t ↦ powerLR 1 (1 / 2) (t + 1) :=
          funext fun t ↦ ite_eq_right (Nat.succ_ne_zero t)
        exact h1 ▸ (summable_nat_add_iff 1).mpr hsum
      exact powerLR_not_summable (c := 1) (a := 1 / 2) one_pos (by norm_num)
        ((summable_nat_add_iff 1).mp hshift)
  have hη2 : AssLR2 η := (assLR2_iff η).mpr fun β c₁ hβ0 hβ1 hc₁ ↦ by
    obtain ⟨t₁, c₁', ht1, hc1', hb1'⟩ :=
      assLR2_spec hlr2_base (β := β) (c₁ := c₁) hβ0 hβ1 hc₁
    obtain ⟨t₂, c₂', ht2, hc2', hb2'⟩ :=
      assLR2_spec hlr2_base (β := Real.sqrt β) (c₁ := c₁)
        (Real.sqrt_pos.mpr hβ0) ((Real.sqrt_lt' one_pos).mpr (by simpa using hβ1)) hc₁
    obtain ⟨t₀', ht0', hbd'⟩ :=
      modified_powerLR_assLR2_of hH hβ0 hβ1 hc₁ ht1 ht2 hc1' hc2' hb1' hb2'
    exact ⟨t₀', c₁' + c₂' + 1, ht0', by positivity, hbd'⟩
  obtain ⟨t₀, ht₀, ht₀_bd⟩ := modified_powerLR_assLR2_of hH (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) two_pos ht01 ht02 hc21 hc22 hb1 hb2
  let state : ℕ → Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
    Nat.recOn t (0, ((1 : ℝ) - 1 / 2) • ceGrad data 0) fun s st ↦
      let W' := st.1 - η s • signGDStep st.2
      (W', ((1 : ℝ) / 2) • st.2 + ((1 : ℝ) - 1 / 2) • ceGrad data W')
  let W : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ (state t).1
  let M : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ (state t).2
  let Δ : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ signGDStep (M t)
  have hTraj : IsNMDTraj MatrixNormKind.signGDNorm (ceGrad data) (1 / 2) η W M Δ :=
    (isNMDTraj_iff _ _ _ _ _ _ _).mpr
      ⟨rfl, fun _ ↦ rfl, fun _ ↦ ⟨isSteepestStep_signGDStep _, rfl⟩⟩
  have hce0 : ceGrad data 0 = !![-(1 / 2 : ℝ); (1 / 2 : ℝ)] := by
    ext c j; rw [ceGrad_apply]
    have hp : ∀ (i : Fin 2) (c' : Fin 2), ceProb data 0 i c' = 1 / 2 := fun i c' ↦ by
      rw [ceProb_def, Finset.softmax_apply]
      have h0 : ∀ x, logit data 0 i x = 0 := fun x ↦ by simp [logit_apply, Matrix.mulVec]
      simp_rw [h0, Real.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    simp_rw [hp, Fin.sum_univ_two]
    fin_cases c <;> fin_cases j <;> simp [data]; norm_num
  have hΔ0 : Δ 0 = !![-(1 : ℝ); (1 : ℝ)] := by
    have hM0 : M 0 = !![-(1 / 4 : ℝ); (1 / 4 : ℝ)] := by
      change ((1 : ℝ) - 1 / 2) • ceGrad data 0 = _; rw [hce0]
      ext c j; fin_cases c <;> fin_cases j <;> simp <;> norm_num
    ext c j; change signGDStep (M 0) c j = _; rw [signGDStep_def, Matrix.entrySign_apply]
    fin_cases c <;> fin_cases j
    · change Real.sign (M 0 0 0) = -1
      rw [show M 0 0 0 = -(1 / 4 : ℝ) from by rw [hM0]; rfl]
      exact Real.sign_of_neg (by norm_num)
    · change Real.sign (M 0 1 0) = 1
      rw [show M 0 1 0 = (1 / 4 : ℝ) from by rw [hM0]; rfl]
      exact Real.sign_of_pos (by norm_num)
  have hW1 : W 1 = !![H₀; -H₀] := by
    have hη0 : η 0 = H₀ := rfl
    change W 0 - η 0 • Δ 0 = _; rw [show W 0 = 0 from rfl, hη0, hΔ0]
    ext c j; fin_cases c <;> fin_cases j <;> simp
  have hG1 : ceProxy data (W 1) ≤ Real.exp (-2 * H₀) := by
    have hp : ∀ (i : Fin 2) (c : Fin 2), c ≠ data.y i →
        ceProb data (W 1) i c ≤ Real.exp (-2 * H₀) := fun i c hc ↦ by
      rw [ceProb_def, Finset.softmax_apply]
      have hnum_div : Real.exp (logit data (W 1) i c) /
            ∑ c' : Fin 2, Real.exp (logit data (W 1) i c') ≤
          Real.exp (logit data (W 1) i c) / Real.exp (logit data (W 1) i (data.y i)) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _)
          (Finset.single_le_sum (f := fun x ↦ Real.exp (logit data (W 1) i x))
            (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ _))
      rw [← Real.exp_sub] at hnum_div
      have hdiff : logit data (W 1) i c - logit data (W 1) i (data.y i) = -2 * H₀ := by
        rw [hW1]
        fin_cases i <;> fin_cases c
        · exact absurd rfl hc
        · simp [logit_apply, data, Matrix.mulVec, dotProduct]; ring
        · simp [logit_apply, data, Matrix.mulVec, dotProduct]; ring
        · exact absurd rfl hc
      exact hdiff ▸ hnum_div
    have h0_eq : 1 - ceProb data (W 1) 0 (data.y 0) = ceProb data (W 1) 0 1 := by
      have hy : data.y 0 = 0 := rfl
      rw [hy, ceProb_def, ceProb_def, Finset.softmax_apply, Finset.softmax_apply,
        Fin.sum_univ_two]
      have hp0 : 0 < Real.exp (logit data (W 1) 0 0) + Real.exp (logit data (W 1) 0 1) := by
        positivity
      field_simp [hp0.ne']
      ring
    have h1_eq : 1 - ceProb data (W 1) 1 (data.y 1) = ceProb data (W 1) 1 0 := by
      have hy : data.y 1 = 1 := rfl
      rw [hy, ceProb_def, ceProb_def, Finset.softmax_apply, Finset.softmax_apply,
        Fin.sum_univ_two]
      have hp1 : 0 < Real.exp (logit data (W 1) 1 0) + Real.exp (logit data (W 1) 1 1) := by
        positivity
      field_simp [hp1.ne']
      ring
    rw [ceProxy_def, Fin.sum_univ_two, h0_eq, h1_eq]
    push_cast
    linarith [hp 0 1 (by decide), hp 1 0 (by decide)]
  have hM1_norm : (1 / 4 : ℝ) - Real.exp (-2 * H₀) ≤
      Matrix.entryL1Norm (M 1 - ceGrad data (W 1)) := by
    have heq : M 1 - ceGrad data (W 1) =
        (1 / 4 : ℝ) • ceGrad data 0 - (1 / 2 : ℝ) • ceGrad data (W 1) := by
      have hm1 : M 1 = (1 / 2 : ℝ) • M 0 + (1 - 1 / 2 : ℝ) • ceGrad data (W 1) := rfl
      have hm0 : M 0 = (1 - 1 / 2 : ℝ) • ceGrad data 0 := rfl
      rw [hm1, hm0]; ext c j; simp; ring
    have hg0_n : Matrix.entryL1Norm ((1 / 4 : ℝ) • ceGrad data 0) = 1 / 4 := by
      rw [Matrix.entryL1Norm_smul, abs_of_nonneg (by norm_num)]
      have hn0 : Matrix.entryL1Norm (ceGrad data 0) = 1 := by
        rw [Matrix.entryL1Norm_def, hce0, Fin.sum_univ_two]
        simp; norm_num
      rw [hn0, mul_one]
    have hg1_n : Matrix.entryL1Norm ((1 / 2 : ℝ) • ceGrad data (W 1)) ≤ Real.exp (-2 * H₀) := by
      rw [Matrix.entryL1Norm_smul, abs_of_nonneg (by norm_num)]
      have hd := dual_ceGrad_le_two_mul_ceProxy hB MatrixNormKind.signGDNorm (W 1)
      rw [MatrixNormKind.signGDNorm_dual_eval] at hd
      linarith [hG1]
    have htri := Matrix.entryL1Norm_add_le
      (M 1 - ceGrad data (W 1)) ((1 / 2 : ℝ) • ceGrad data (W 1))
    have heq' : (M 1 - ceGrad data (W 1)) + (1 / 2 : ℝ) • ceGrad data (W 1) =
        (1 / 4 : ℝ) • ceGrad data 0 := by rw [heq]; abel
    rw [heq', hg0_n] at htri; linarith
  have hexp_small : Real.exp (-2 * H₀) ≤ 1 / (16 * (2 + c₂)) := by
    have hle : Real.log (16 * (2 + c₂)) + 1 ≤ H₀ := le_max_right _ _
    have h2 : Real.log (16 * (2 + c₂)) ≤ 2 * H₀ := by linarith
    have hexp : 16 * (2 + c₂) ≤ Real.exp (2 * H₀) :=
      (Real.log_le_iff_le_exp (by positivity)).mp h2
    rw [show (-2 : ℝ) * H₀ = -(2 * H₀) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hexp
  have hη1_le : η 1 ≤ 1 := by
    change (if (1 : ℕ) = 0 then H₀ else powerLR 1 (1 / 2) 1) ≤ 1
    rw [ite_eq_right one_ne_zero, powerLR_def]
    exact div_le_one_of_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
      (Real.rpow_nonneg (by norm_num) _)
  have hβ1_rt : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hrhs_bd : 2 * 1 * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * ceProxy data (W 1) +
      2 * (1 * (1 - 1 / 2) * c₂) * 1 * η 1 * ceProxy data (W 1) ≤
      (2 + c₂) * Real.exp (-2 * H₀) := by
    have hGp := ceProxy_nonneg data (W 1)
    have h1 : 2 * 1 * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * ceProxy data (W 1) ≤
        2 * ceProxy data (W 1) := by
      nlinarith
    have h2 : 2 * (1 * (1 - (1 / 2 : ℝ)) * c₂) * 1 * η 1 * ceProxy data (W 1) ≤
        c₂ * ceProxy data (W 1) := by
      have : 2 * (1 * (1 - (1 / 2 : ℝ)) * c₂) * 1 = c₂ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc2.le hη1_le) hGp
    nlinarith [hG1]
  have hgap_num : (2 + c₂) * Real.exp (-2 * H₀) < 1 / 4 - Real.exp (-2 * H₀) := by
    have h1 : (2 + c₂) * Real.exp (-2 * H₀) ≤ 1 / 16 := by
      calc (2 + c₂) * Real.exp (-2 * H₀) ≤ (2 + c₂) * (1 / (16 * (2 + c₂))) :=
            mul_le_mul_of_nonneg_left hexp_small (by positivity)
        _ = 1 / 16 := by field_simp [(by positivity : 2 + c₂ ≠ 0)]
    have h2 : Real.exp (-2 * H₀) ≤ 1 / 32 := by
      calc Real.exp (-2 * H₀) ≤ 1 / (16 * (2 + c₂)) := hexp_small
        _ ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨data, 1 / 2, η, W, M, Δ, t₀, c₂, hne, hsep, hB, by norm_num, by norm_num, hη1, hη2,
    hTraj, ht₀, hc2, fun t ht ↦ ?_, by linarith⟩
  simpa only [mul_one, show (if t = 0 then H₀ else powerLR 1 (1 / 2) t) = η t from rfl] using
    ht₀_bd t ht

private lemma ceLoss_data221_line (s : ℝ) :
    let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
    let W : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Δ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    ceLoss data (W + s • Δ) = Real.log (1 + Real.exp (-(1 + s))) := by
  intro data W Δ
  rw [ceLoss_eq_log_one_add_sum_exp, Fin.sum_univ_two]
  have hld0 : logitDiff data (W + s • Δ) 0 1 = 1 + s := by
    simp [logitDiff_def, data, W, Δ, Matrix.mulVec, dotProduct]
  have hld1 : logitDiff data (W + s • Δ) 1 0 = 1 + s := by
    simp [logitDiff_def, data, W, Δ, Matrix.mulVec, dotProduct]
  have hf0 : Finset.univ.filter (· ≠ data.y 0) = ({1} : Finset (Fin 2)) := by decide
  have hf1 : Finset.univ.filter (· ≠ data.y 1) = ({0} : Finset (Fin 2)) := by decide
  rw [hf0, hf1, Finset.sum_singleton, Finset.sum_singleton, hld0, hld1]
  push_cast; ring

/-- Erratum 8 (`lem:hessian`, `main.tex:991` and `eq:loss taylor main`, `main.tex:298`): the
second-order Taylor remainder of `ceLoss` is `O(‖Δ‖^3)` (`ceLoss_taylor_isBigO_cube`) but NOT in
general `o(‖Δ‖^3)`, for every matrix norm `nk : MatrixNormKind` (including Frobenius `ngdNorm`,
entrywise `signGDNorm`, and spectral `spectralGDNorm`) on a dataset satisfying all standing
assumptions (`EachClassNonempty`, `AssSep`, `AssDataBound`). -/
theorem erratum_ceLoss_taylor_not_littleO_cube :
    ∃ (data : Dataset 2 2 1) (W : Matrix (Fin 2) (Fin 1) ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 ∧
      ∀ nk : MatrixNormKind,
        ¬ ((fun Δ' : Matrix (Fin 2) (Fin 1) ℝ ↦
              ceLoss data (W + Δ') - ceLoss data W -
                Matrix.frobeniusBilin (Fin 2) (Fin 1) (ceGrad data W) Δ' -
                (1 / (2 * (2 : ℝ))) * ∑ i : Fin 2,
                  (Δ' *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ' *ᵥ data.h i)))
            =o[nhds (0 : Matrix (Fin 2) (Fin 1) ℝ)]
            (fun Δ' : Matrix (Fin 2) (Fin 1) ℝ ↦ (nk.eval Δ') ^ 3)) := by
  let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
  let W : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  obtain ⟨hne, hsep, hB⟩ := data221_standing
  refine ⟨data, W, hne, hsep, hB, fun nk ho ↦ ?_⟩
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + Real.exp (-x))
  let φ₁ : ℝ → ℝ := fun x ↦ -(Real.exp (-x) / (1 + Real.exp (-x)))
  let φ₂ : ℝ → ℝ := fun x ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2
  let φ₃ : ℝ → ℝ := fun x ↦ Real.exp (-x) * (Real.exp (-x) - 1) / (1 + Real.exp (-x)) ^ 3
  have hd1 : ∀ x, HasDerivAt φ (φ₁ x) x := fun x ↦ by
    have h := (((hasDerivAt_neg x).exp).const_add 1).log (by positivity : 1 + Real.exp (-x) ≠ 0)
    convert h using 1; dsimp only [φ₁]; ring
  have hd2 : ∀ x, HasDerivAt φ₁ (φ₂ x) x := fun x ↦ by
    have he := (hasDerivAt_neg x).exp
    have hq := (he.div (he.const_add 1) (by positivity)).neg
    convert hq using 1; dsimp only [φ₂]; field_simp; ring
  have hd3 : ∀ x, HasDerivAt φ₂ (φ₃ x) x := fun x ↦ by
    have he := (hasDerivAt_neg x).exp
    have hd := (he.const_add 1).pow 2
    have hq := he.div hd (by simp only [Pi.pow_apply]; positivity)
    convert hq using 1; dsimp only [φ₃]; simp only [Pi.pow_apply]; field_simp; ring
  let c₀ : ℝ := Real.exp (-2) * (1 - Real.exp (-1)) / 8
  have hc₀ : 0 < c₀ := by
    have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hexp1)) (by norm_num)
  have hφ₃_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ₃ (1 + u) ≤ -c₀ := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu.1; have hu1 : u ≤ 1 := hu.2
    have he1 : Real.exp (-2) ≤ Real.exp (-(1 + u)) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-(1 + u)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (-(1 + u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum : Real.exp (-(1 + u)) * (Real.exp (-(1 + u)) - 1) ≤
        -(Real.exp (-2) * (1 - Real.exp (-1))) := by
      have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(1 + u)) := by linarith
      nlinarith [Real.exp_pos (-2 : ℝ), Real.exp_pos (-(1 + u))]
    have hden : (1 + Real.exp (-(1 + u))) ^ 3 ≤ 8 := by
      have h1 : 1 + Real.exp (-(1 + u)) ≤ 2 := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.exp (-(1 + u))) h1 3]
    have hden_pos : 0 < (1 + Real.exp (-(1 + u))) ^ 3 := by positivity
    calc φ₃ (1 + u)
        ≤ -(Real.exp (-2) * (1 - Real.exp (-1))) / (1 + Real.exp (-(1 + u))) ^ 3 :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ -(Real.exp (-2) * (1 - Real.exp (-1))) / 8 := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le
            (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])) hden_pos hden
      _ = -c₀ := by dsimp only [c₀]; ring
  let r : ℝ → ℝ := fun u ↦ φ (1 + u) - φ 1 - u * φ₁ 1 - (u ^ 2 / 2) * φ₂ 1
  let r₁ : ℝ → ℝ := fun u ↦ φ₁ (1 + u) - φ₁ 1 - u * φ₂ 1
  let r₂ : ℝ → ℝ := fun u ↦ φ₂ (1 + u) - φ₂ 1
  have hr2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, r₂ u ≤ -c₀ * u := fun u hu ↦ by
    let F₂ : ℝ → ℝ := fun x ↦ r₂ x + c₀ * x
    have hF₂_d : ∀ x : ℝ, HasDerivAt F₂ (φ₃ (1 + x) + c₀) x := fun x ↦
      (((((hd3 (1 + x)).comp x ((hasDerivAt_id x).const_add 1)).sub_const (φ₂ 1)).add
        ((hasDerivAt_id x).const_mul c₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [F₂, r₂]
          simp only [Pi.add_apply, Function.comp_apply, id_eq])).congr_deriv
        (by ring)
    have hF₂ : AntitoneOn F₂ (Set.Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 1) (fun x _ ↦ (hF₂_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF₂_d x).hasDerivWithinAt)
      (fun x hx ↦ by linarith [hφ₃_le x (interior_subset hx)])
    have hle := hF₂ (Set.left_mem_Icc.mpr zero_le_one) hu hu.1
    dsimp only [F₂, r₂] at hle ⊢; simp only [add_zero, sub_self, mul_zero] at hle
    linarith
  have hr1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, r₁ u ≤ -(c₀ / 2) * u ^ 2 := fun u hu ↦ by
    let F₁ : ℝ → ℝ := fun x ↦ r₁ x + (c₀ / 2) * x ^ 2
    have hF₁_d : ∀ x : ℝ, HasDerivAt F₁ (r₂ x + c₀ * x) x := fun x ↦
      ((((((hd2 (1 + x)).comp x ((hasDerivAt_id x).const_add 1)).sub_const (φ₁ 1)).sub
        ((hasDerivAt_id x).const_mul (φ₂ 1))).add
        ((hasDerivAt_pow 2 x).const_mul (c₀ / 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [F₁, r₁]
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]; ring)).congr_deriv
        (by dsimp only [r₂]; ring)
    have hF₁ : AntitoneOn F₁ (Set.Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 1) (fun x _ ↦ (hF₁_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF₁_d x).hasDerivWithinAt)
      (fun x hx ↦ by linarith [hr2 x (interior_subset hx)])
    have hle := hF₁ (Set.left_mem_Icc.mpr zero_le_one) hu hu.1
    dsimp only [F₁, r₁] at hle ⊢; simp only [add_zero, sub_self, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    linarith
  have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, r u ≤ -(c₀ / 6) * u ^ 3 := fun u hu ↦ by
    let F : ℝ → ℝ := fun x ↦ r x + (c₀ / 6) * x ^ 3
    have hF_d : ∀ x : ℝ, HasDerivAt F (r₁ x + (c₀ / 2) * x ^ 2) x := fun x ↦
      (((((((hd1 (1 + x)).comp x ((hasDerivAt_id x).const_add 1)).sub_const (φ 1)).sub
        ((hasDerivAt_id x).const_mul (φ₁ 1))).sub
        (((hasDerivAt_pow 2 x).div_const 2).mul_const (φ₂ 1))).add
        ((hasDerivAt_pow 3 x).const_mul (c₀ / 6))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [F, r]
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]; ring)).congr_deriv
        (by dsimp only [r₁]; ring)
    have hF : AntitoneOn F (Set.Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 1) (fun x _ ↦ (hF_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF_d x).hasDerivWithinAt)
      (fun x hx ↦ by linarith [hr1 x (interior_subset hx)])
    have hle := hF (Set.left_mem_Icc.mpr zero_le_one) hu hu.1
    dsimp only [F, r] at hle ⊢; simp only [add_zero, sub_self, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero] at hle
    linarith
  have hprob0 : ceProb data W 0 0 = 1 / (1 + Real.exp (-1)) ∧
      ceProb data W 0 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
    have hs : ∀ c : Fin 2, ceProb data W 0 c =
        Real.exp (logit data W 0 c) / (Real.exp 1 + 1) := fun c ↦ by
      rw [ceProb_def, Finset.softmax_apply, Fin.sum_univ_two]
      have h0 : logit data W 0 0 = 1 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
      have h1 : logit data W 0 1 = 0 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
      rw [h0, h1, Real.exp_zero]
    have h0' := hs 0; have h1' := hs 1
    have hlog0 : logit data W 0 0 = 1 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
    have hlog1 : logit data W 0 1 = 0 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
    rw [hlog0] at h0'; rw [hlog1, Real.exp_zero] at h1'
    have h1e : (Real.exp 1 + 1)⁻¹ = Real.exp (-1) / (1 + Real.exp (-1)) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    have h0e : Real.exp 1 / (Real.exp 1 + 1) = 1 / (1 + Real.exp (-1)) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    exact ⟨h0'.trans h0e, h1'.trans (by simpa [one_div] using h1e)⟩
  have hprob1 : ceProb data W 1 0 = Real.exp (-1) / (1 + Real.exp (-1)) ∧
      ceProb data W 1 1 = 1 / (1 + Real.exp (-1)) := by
    have hs : ∀ c : Fin 2, ceProb data W 1 c =
        Real.exp (logit data W 1 c) / (Real.exp (-1) + 1) := fun c ↦ by
      rw [ceProb_def, Finset.softmax_apply, Fin.sum_univ_two]
      have h0 : logit data W 1 0 = -1 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
      have h1 : logit data W 1 1 = 0 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
      rw [h0, h1, Real.exp_zero]
    have h0' := hs 0; have h1' := hs 1
    have hlog0 : logit data W 1 0 = -1 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
    have hlog1 : logit data W 1 1 = 0 := by simp [logit_apply, data, W, Matrix.mulVec, dotProduct]
    rw [hlog0] at h0'; rw [hlog1, Real.exp_zero] at h1'
    exact ⟨h0'.trans (by rw [add_comm (Real.exp (-1)) 1]),
      h1'.trans (by rw [add_comm (Real.exp (-1)) 1])⟩
  have hrem_eq : ∀ s : ℝ,
      ceLoss data (W + s • Δ) - ceLoss data W -
        Matrix.frobeniusBilin (Fin 2) (Fin 1) (ceGrad data W) (s • Δ) -
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin 2,
          ((s • Δ) *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ ((s • Δ) *ᵥ data.h i)) =
      r s := fun s ↦ by
    have hL0 : ceLoss data W = φ 1 := by
      have := ceLoss_data221_line 0; simp only [zero_smul, add_zero] at this; exact this
    have hLs : ceLoss data (W + s • Δ) = φ (1 + s) := ceLoss_data221_line s
    have h0 : ceGrad data W 0 0 = φ₁ 1 := by
      rw [ceGrad_apply, Fin.sum_univ_two]
      have hp : 1 + Real.exp (-1) ≠ 0 := by positivity
      simp [data, hprob0.1, hprob1.1, φ₁]; field_simp [hp]; ring
    have hgrad : Matrix.frobeniusBilin (Fin 2) (Fin 1) (ceGrad data W) (s • Δ) = s * φ₁ 1 := by
      rw [Matrix.frobeniusBilin_apply, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, Δ]
      rw [h0]
      simp; ring
    have hhess : (1 / (2 * (2 : ℝ))) * ∑ i : Fin 2,
        ((s • Δ) *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ ((s • Δ) *ᵥ data.h i)) =
        (s ^ 2 / 2) * φ₂ 1 := by
      have hv0 : (s • Δ) *ᵥ data.h 0 = ![s, 0] := by
        ext r; fin_cases r <;> simp [Δ, data, Matrix.mulVec, dotProduct]
      have hv1 : (s • Δ) *ᵥ data.h 1 = ![-s, 0] := by
        ext r; fin_cases r <;> simp [Δ, data, Matrix.mulVec, dotProduct]
      have hcov0 : ceProb data W 0 0 - ceProb data W 0 0 * ceProb data W 0 0 = φ₂ 1 := by
        rw [hprob0.1]; dsimp only [φ₂]; field_simp [(by positivity : 1 + Real.exp (-1) ≠ 0)]; ring
      have hcov1 : ceProb data W 1 0 - ceProb data W 1 0 * ceProb data W 1 0 = φ₂ 1 := by
        rw [hprob1.1]; dsimp only [φ₂]; field_simp [(by positivity : 1 + Real.exp (-1) ≠ 0)]; ring
      rw [Fin.sum_univ_two, hv0, hv1]
      simp only [dotProduct, Fin.sum_univ_two, softmaxCov_apply, Matrix.mulVec]
      simp [hcov0, hcov1]; ring
    rw [hLs, hL0, hgrad, hhess]
  have heval_s : ∀ s ≥ 0, nk.eval (s • Δ) = s := fun s hs ↦ by
    rw [nk.eval_smul, abs_of_nonneg hs]
    have hlo : (1 : ℝ) ≤ nk.eval Δ :=
      le_trans (by simpa [Δ] using Matrix.abs_entry_le_entryMaxNorm Δ 0 0)
        (nk.entryMaxNorm_le_eval Δ)
    have hhi : nk.eval Δ ≤ 1 := (nk.eval_le_entryL1Norm Δ).trans (by
      rw [Matrix.entryL1Norm_def, Fin.sum_univ_two]; simp [Δ])
    rw [le_antisymm hhi hlo, mul_one]
  rw [Asymptotics.isLittleO_iff] at ho
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • Δ)
      Filter.atTop (nhds (0 : Matrix (Fin 2) (Fin 1) ℝ)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using h0.smul_const Δ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (ho (by positivity : 0 < c₀ / 12)))
  let s : ℝ := 1 / ((N : ℝ) + 1)
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hmem := hN N le_rfl
  rw [hrem_eq s, heval_s s hs0.le] at hmem
  have hnorm1 : ‖r s‖ = |r s| := Real.norm_eq_abs _
  have hnorm2 : ‖s ^ 3‖ = s ^ 3 := by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0.le 3)]
  rw [hnorm1, hnorm2] at hmem
  have hr_abs : (c₀ / 6) * s ^ 3 ≤ |r s| := by
    have := hr s ⟨hs0.le, hs1⟩
    exact (by linarith : (c₀ / 6) * s ^ 3 ≤ -(r s)).trans (neg_le_abs (r s))
  nlinarith [pow_pos hs0 3]

/-- Erratum 9 (`eq:pll taylor`, `main.tex:1651`): the second-order Taylor expansion of `pllLoss`
is missing a `1 / 2` factor in front of the Hessian term, so omitting `1 / 2` leaves an error of
order `‖Δ‖^2` (neither `o(‖Δ‖^2)` nor `o(‖Δ‖^3)`) for every matrix norm `nk : MatrixNormKind` on a
dataset satisfying all standing assumptions (`EachClassNonempty`, `AssSep`, `AssDataBound`). -/
theorem erratum_pll_taylor_half_factor :
    ∃ (data : Dataset 2 2 1) (W : Matrix (Fin 2) (Fin 1) ℝ),
      EachClassNonempty data ∧ AssSep data ∧ AssDataBound data 1 ∧
      ∀ nk : MatrixNormKind,
        ¬ ((fun Δ' : Matrix (Fin 2) (Fin 1) ℝ ↦
              pllLoss data (W + Δ') - pllLoss data W -
                (1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
                  -(Real.exp (-logitDiff data W i c) /
                      (1 + Real.exp (-logitDiff data W i c))) *
                    ((Δ' *ᵥ data.h i) (data.y i) - (Δ' *ᵥ data.h i) c) -
                (1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
                  (Real.exp (-logitDiff data W i c) /
                      (1 + Real.exp (-logitDiff data W i c)) ^ 2) *
                    ((Δ' *ᵥ data.h i) (data.y i) - (Δ' *ᵥ data.h i) c) ^ 2)
            =o[nhds (0 : Matrix (Fin 2) (Fin 1) ℝ)]
            (fun Δ' : Matrix (Fin 2) (Fin 1) ℝ ↦ (nk.eval Δ') ^ 2)) := by
  let data : Dataset 2 2 1 := ⟨![![1], ![-1]], ![0, 1]⟩
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  obtain ⟨hne, hsep, hB⟩ := data221_standing
  refine ⟨data, 0, hne, hsep, hB, fun nk ho ↦ ?_⟩
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + Real.exp (-x))
  let φ₁ : ℝ → ℝ := fun x ↦ -(Real.exp (-x) / (1 + Real.exp (-x)))
  let φ₂ : ℝ → ℝ := fun x ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2
  have hd1 : ∀ x, HasDerivAt φ (φ₁ x) x := fun x ↦ by
    have h := (((hasDerivAt_neg x).exp).const_add 1).log (by positivity : 1 + Real.exp (-x) ≠ 0)
    convert h using 1; dsimp only [φ₁]; ring
  have hd2 : ∀ x, HasDerivAt φ₁ (φ₂ x) x := fun x ↦ by
    have he := (hasDerivAt_neg x).exp
    have hq := (he.div (he.const_add 1) (by positivity)).neg
    convert hq using 1; dsimp only [φ₂]; field_simp; ring
  have hφ₂_le : ∀ x : ℝ, φ₂ x ≤ 1 / 4 := fun x ↦ by
    have hsq : 4 * Real.exp (-x) ≤ (1 + Real.exp (-x)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-x) - 1)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let r : ℝ → ℝ := fun u ↦ φ u - Real.log 2 + u * (1 / 2) - u ^ 2 * (1 / 4)
  let r₁ : ℝ → ℝ := fun u ↦ φ₁ u + 1 / 2 - u * (1 / 2)
  have hr1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, r₁ u ≤ -(1 / 4 : ℝ) * u := fun u hu ↦ by
    let F₁ : ℝ → ℝ := fun x ↦ r₁ x + (1 / 4) * x
    have hF₁_d : ∀ x : ℝ, HasDerivAt F₁ (φ₂ x - 1 / 2 + 1 / 4) x := fun x ↦
      (((((hd2 x).add_const (1 / 2 : ℝ)).sub ((hasDerivAt_id x).const_mul (1 / 2))).add
        ((hasDerivAt_id x).const_mul (1 / 4))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [F₁, r₁]
          simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv
        (by ring)
    have hF₁ : AntitoneOn F₁ (Set.Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 1) (fun x _ ↦ (hF₁_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF₁_d x).hasDerivWithinAt)
      (fun x _ ↦ by linarith [hφ₂_le x])
    have hle := hF₁ (Set.left_mem_Icc.mpr zero_le_one) hu hu.1
    have h0 : φ₁ 0 = -(1 / 2 : ℝ) := by dsimp only [φ₁]; simp; norm_num
    dsimp only [F₁, r₁] at hle ⊢; rw [h0] at hle
    simp only [zero_mul] at hle
    linarith
  have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, r u ≤ -(1 / 8 : ℝ) * u ^ 2 := fun u hu ↦ by
    let F : ℝ → ℝ := fun x ↦ r x + (1 / 8) * x ^ 2
    have hF_d : ∀ x : ℝ, HasDerivAt F (r₁ x + (1 / 4) * x) x := fun x ↦
      ((((((hd1 x).sub_const (Real.log 2)).add ((hasDerivAt_id x).const_mul (1 / 2))).sub
        ((hasDerivAt_pow 2 x).mul_const (1 / 4))).add
        ((hasDerivAt_pow 2 x).const_mul (1 / 8))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [F, r]
          simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv
        (by dsimp only [r₁]; ring)
    have hF : AntitoneOn F (Set.Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 1) (fun x _ ↦ (hF_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF_d x).hasDerivWithinAt)
      (fun x hx ↦ by linarith [hr1 x (interior_subset hx)])
    have hle := hF (Set.left_mem_Icc.mpr zero_le_one) hu hu.1
    have h0 : φ 0 = Real.log 2 := by dsimp only [φ]; simp; norm_num
    dsimp only [F, r] at hle ⊢; rw [h0] at hle
    simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hle
    linarith
  have hrem_eq : ∀ s : ℝ,
      pllLoss data (0 + s • Δ) - pllLoss data 0 -
        (1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          -(Real.exp (-logitDiff data 0 i c) / (1 + Real.exp (-logitDiff data 0 i c))) *
            (((s • Δ) *ᵥ data.h i) (data.y i) - ((s • Δ) *ᵥ data.h i) c) -
        (1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          (Real.exp (-logitDiff data 0 i c) / (1 + Real.exp (-logitDiff data 0 i c)) ^ 2) *
            (((s • Δ) *ᵥ data.h i) (data.y i) - ((s • Δ) *ᵥ data.h i) c) ^ 2 =
      r s := fun s ↦ by
    have hf0 : Finset.univ.filter (· ≠ data.y 0) = ({1} : Finset (Fin 2)) := by decide
    have hf1 : Finset.univ.filter (· ≠ data.y 1) = ({0} : Finset (Fin 2)) := by decide
    have hL0 : pllLoss data 0 = Real.log 2 := by
      rw [pllLoss_zero_eq data (by decide)]; simp
    have hLs : pllLoss data (0 + s • Δ) = φ s := by
      rw [zero_add, pllLoss_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton,
        Finset.sum_singleton]
      have hld0 : logitDiff data (s • Δ) 0 1 = s := by
        simp [logitDiff_def, data, Δ, Matrix.mulVec, dotProduct]
      have hld1 : logitDiff data (s • Δ) 1 0 = s := by
        simp [logitDiff_def, data, Δ, Matrix.mulVec, dotProduct]
      rw [hld0, hld1]; dsimp only [φ]; push_cast; ring
    have hld00 : logitDiff data 0 0 1 = 0 := by simp [logitDiff_def]
    have hld01 : logitDiff data 0 1 0 = 0 := by simp [logitDiff_def]
    have hd0 : ((s • Δ) *ᵥ data.h 0) (data.y 0) - ((s • Δ) *ᵥ data.h 0) 1 = s := by
      simp [Δ, data, Matrix.mulVec, dotProduct]
    have hd1 : ((s • Δ) *ᵥ data.h 1) (data.y 1) - ((s • Δ) *ᵥ data.h 1) 0 = s := by
      simp [Δ, data, Matrix.mulVec, dotProduct]
    rw [hLs, hL0]
    simp only [Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, hld00, hld01, hd0, hd1]
    dsimp only [r, φ]; norm_num; ring
  have heval_s : ∀ s ≥ 0, nk.eval (s • Δ) = s := fun s hs ↦ by
    rw [nk.eval_smul, abs_of_nonneg hs]
    have hlo : (1 : ℝ) ≤ nk.eval Δ :=
      le_trans (by simpa [Δ] using Matrix.abs_entry_le_entryMaxNorm Δ 0 0)
        (nk.entryMaxNorm_le_eval Δ)
    have hhi : nk.eval Δ ≤ 1 := (nk.eval_le_entryL1Norm Δ).trans (by
      rw [Matrix.entryL1Norm_def, Fin.sum_univ_two]; simp [Δ])
    rw [le_antisymm hhi hlo, mul_one]
  rw [Asymptotics.isLittleO_iff] at ho
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • Δ)
      Filter.atTop (nhds (0 : Matrix (Fin 2) (Fin 1) ℝ)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using h0.smul_const Δ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (ho (by norm_num : (0 : ℝ) < 1 / 16)))
  let s : ℝ := 1 / ((N : ℝ) + 1)
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hmem := hN N le_rfl
  rw [hrem_eq s, heval_s s hs0.le] at hmem
  have hnorm1 : ‖r s‖ = |r s| := Real.norm_eq_abs _
  have hnorm2 : ‖s ^ 2‖ = s ^ 2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
  rw [hnorm1, hnorm2] at hmem
  have hr_abs : (1 / 8 : ℝ) * s ^ 2 ≤ |r s| := by
    have := hr s ⟨hs0.le, hs1⟩
    exact (by linarith : (1 / 8 : ℝ) * s ^ 2 ≤ -(r s)).trans (neg_le_abs (r s))
  nlinarith [sq_pos_of_pos hs0]

end ErrataDisproofs

end Papers.arxiv_2502_04664
