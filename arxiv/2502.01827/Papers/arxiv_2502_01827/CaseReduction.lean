module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2502_01827.DiffSidePolicy

/-!
# State-Relabeling Symmetry, Low-Side Reduction, and Errata Counterexamples

State-interchange symmetry (`0 ↔ 1`), invariance of $\mathbf{P1}$ and $\mathbf{P2}$ under state
relabeling, closed-form optimal policy for the low-probability quadrant $p_0, p_1 \le \frac{1}{2}$
(`arXiv:2502.01827v1`, Section III.B and Appendix C `\label{pf:cor1}`), and formal counterexamples
documenting the three printed formula discrepancies in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2502_01827.swapStateCMDP`, `Papers.arxiv_2502_01827.swapAction`,
  `Papers.arxiv_2502_01827.swapStateVec`: state-relabeling involution exchanging states `0` and
  `1` (`p'_0 = 1 - p_1`, `p'_1 = 1 - p_0`, `a'_0 = 1 - a_1`, `a'_1 = 1 - a_0`, Appendix C
  Eqs. (95)–(98)).
* `Papers.arxiv_2502_01827.p2Feasible_swapStateCMDP_iff`,
  `Papers.arxiv_2502_01827.isP2Optimal_swapStateCMDP_iff`,
  `Papers.arxiv_2502_01827.p2OptVal_swapStateCMDP`,
  `Papers.arxiv_2502_01827.p1OptVal_swapStateCMDP`: exact invariance of $\mathbf{P2}$ and
  $\mathbf{P1}$ feasibility, objectives, optimal values, and optimality under state relabeling.
* `Papers.arxiv_2502_01827.lowSideOptimalAction`,
  `Papers.arxiv_2502_01827.lowSideOptimalAction_isP2Optimal`,
  `Papers.arxiv_2502_01827.lowSideOptimalAction_isP1Optimal`,
  `Papers.arxiv_2502_01827.lowSideOptimalAction_unique_of_pos`: closed-form optimal policy and
  strict uniqueness for $p_0, p_1 \le \frac{1}{2}$ via reduction to Theorem 2 (Appendix C
  `\label{pf:cor1}`).
* `Papers.arxiv_2502_01827.erratum_eq32_printed_formula_infeasible`,
  `Papers.arxiv_2502_01827.erratum_appendixB2_unscaled_multipliers_not_stationary`,
  `Papers.arxiv_2502_01827.erratum_appendixC_swap_preserves_sticky_quadrant`: genuine-carrier
  counterexamples for Eq. (32), Appendix B.2, and Appendix C.

## Source correspondence

* Section III.B (line 749) and Appendix C (`\label{pf:cor1}`, Eqs. (95)–(98)):
  `swapStateCMDP`, `swapAction`, `swapStateVec`, `p2Feasible_swapStateCMDP_iff`,
  `isP2Optimal_swapStateCMDP_iff`, `lowSideOptimalAction`, `lowSideOptimalAction_isP2Optimal`,
  `lowSideOptimalAction_isP1Optimal`, `lowSideOptimalAction_unique_of_pos`.
* `README.md#formalization-notes`: `erratum_eq32_printed_formula_infeasible`,
  `erratum_appendixB2_unscaled_multipliers_not_stationary`,
  `erratum_appendixC_swap_preserves_sticky_quadrant`.

## Formalization Notes

Formal counterexamples are proved in this module for:
1. Eq. (32) (`\label{thm:2-2}`, line 768) and Appendix B.1 (line 1256), where $+\gamma p_1$ is
   omitted inside the parentheses (`erratum_eq32_printed_formula_infeasible`);
2. Appendix B.2 (lines 1313–1315 and 1367–1369), where the scaling factor $M$ is omitted from
   $\alpha_1, \beta_0$ (`erratum_appendixB2_unscaled_multipliers_not_stationary`);
3. Appendix C (line 1489), which asserts that state relabeling reduces
   $p_0 \ge \frac{1}{2} \ge p_1$ to Theorem 3, whereas $(1 - p_1, 1 - p_0)$ remains in the
   quadrant $p'_0 \ge \frac{1}{2} \ge p'_1$
   (`erratum_appendixC_swap_preserves_sticky_quadrant`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2502_01827

/-! ### State-Relabeling Involution (`0 ↔ 1`) -/

section StateRelabeling

/-- State-relabeled two-state steganography CMDP obtained by interchanging states `0` and `1`:
`p'_0 = 1 - p_1`, `p'_1 = 1 - p_0`, and `d'_0 = d_1, d'_1 = d_0` (Appendix C Eqs. (95)–(96)). -/
def swapStateCMDP (cmdp : TwoStateStegaCMDP) : TwoStateStegaCMDP where
  p := ![1 - cmdp.p 1, 1 - cmdp.p 0]
  hp := fun s ↦ by
    fin_cases s <;> dsimp <;>
      exact ⟨sub_nonneg.2 (cmdp.hp _).2, sub_le_self 1 (cmdp.hp _).1⟩
  initDist := twoStatePMF (cmdp.initProb 1) ⟨cmdp.initProb_nonneg 1, cmdp.initProb_le_one 1⟩
  γ := cmdp.γ
  hγ_nonneg := cmdp.hγ_nonneg
  hγ_lt_one := cmdp.hγ_lt_one

/-- Transition probability at state `0` in `swapStateCMDP cmdp` equals `1 - cmdp.p 1`. -/
@[simp] theorem swapStateCMDP_p_zero (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).p 0 = 1 - cmdp.p 1 := rfl

/-- Transition probability at state `1` in `swapStateCMDP cmdp` equals `1 - cmdp.p 0`. -/
@[simp] theorem swapStateCMDP_p_one (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).p 1 = 1 - cmdp.p 0 := rfl

/-- Discount factor of `swapStateCMDP cmdp` equals `cmdp.γ`. -/
@[simp] theorem swapStateCMDP_gamma (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).γ = cmdp.γ := rfl

/-- Initial state probability at state `0` in `swapStateCMDP cmdp` equals `cmdp.initProb 1`. -/
@[simp] theorem swapStateCMDP_initProb_zero (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).initProb 0 = cmdp.initProb 1 := by
  have hp1 : cmdp.initProb 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨cmdp.initProb_nonneg 1, cmdp.initProb_le_one 1⟩
  rw [TwoStateStegaCMDP.initProb_def]
  change (twoStatePMF (cmdp.initProb 1) hp1 0).toReal = cmdp.initProb 1
  rw [twoStatePMF_apply_zero, ENNReal.toReal_ofReal hp1.1]

/-- Initial state probability at state `1` in `swapStateCMDP cmdp` equals `cmdp.initProb 0`. -/
@[simp] theorem swapStateCMDP_initProb_one (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).initProb 1 = cmdp.initProb 0 := by
  have hsum := (swapStateCMDP cmdp).initProb_sum_eq_one
  rw [swapStateCMDP_initProb_zero] at hsum
  linarith [cmdp.initProb_sum_eq_one]

/-- Discounted initial weight at state `0` in `swapStateCMDP cmdp` equals
`cmdp.discountedInit 1`. -/
@[simp] theorem swapStateCMDP_discountedInit_zero (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).discountedInit 0 = cmdp.discountedInit 1 := by
  simp [TwoStateStegaCMDP.discountedInit_def]

/-- Discounted initial weight at state `1` in `swapStateCMDP cmdp` equals
`cmdp.discountedInit 0`. -/
@[simp] theorem swapStateCMDP_discountedInit_one (cmdp : TwoStateStegaCMDP) :
    (swapStateCMDP cmdp).discountedInit 1 = cmdp.discountedInit 0 := by
  simp [TwoStateStegaCMDP.discountedInit_def]

/-- `swapStateCMDP` is an involution (`swapStateCMDP (swapStateCMDP cmdp) = cmdp`). -/
@[simp] theorem swapStateCMDP_swapStateCMDP (cmdp : TwoStateStegaCMDP) :
    swapStateCMDP (swapStateCMDP cmdp) = cmdp := by
  ext s
  · fin_cases s <;> simp
  · fin_cases s
    · have h0 : (swapStateCMDP (swapStateCMDP cmdp)).initProb 0 = cmdp.initProb 0 := by simp
      simp only [TwoStateStegaCMDP.initProb_def] at h0
      exact (ENNReal.toReal_eq_toReal_iff'
        ((swapStateCMDP (swapStateCMDP cmdp)).initDist.apply_ne_top 0)
        (cmdp.initDist.apply_ne_top 0)).1 h0
    · have h1 : (swapStateCMDP (swapStateCMDP cmdp)).initProb 1 = cmdp.initProb 1 := by simp
      simp only [TwoStateStegaCMDP.initProb_def] at h1
      exact (ENNReal.toReal_eq_toReal_iff'
        ((swapStateCMDP (swapStateCMDP cmdp)).initDist.apply_ne_top 1)
        (cmdp.initDist.apply_ne_top 1)).1 h1
  · rfl

/-- Action involution `a' = ![1 - a 1, 1 - a 0]` induced by interchanging states `0` and `1`
(Appendix C Eqs. (97)–(98)). -/
def swapAction (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 - a 1, 1 - a 0]

/-- Definitional unfolding of `swapAction`. -/
lemma swapAction_def (a : Fin 2 → ℝ) : swapAction a = ![1 - a 1, 1 - a 0] := rfl

/-- Evaluation of `swapAction` at state `0`. -/
@[simp] theorem swapAction_zero (a : Fin 2 → ℝ) : swapAction a 0 = 1 - a 1 := rfl

/-- Evaluation of `swapAction` at state `1`. -/
@[simp] theorem swapAction_one (a : Fin 2 → ℝ) : swapAction a 1 = 1 - a 0 := rfl

/-- `swapAction` is an involution. -/
@[simp] theorem swapAction_swapAction (a : Fin 2 → ℝ) : swapAction (swapAction a) = a := by
  ext s; fin_cases s <;> simp

/-- State-vector transposition `d' = ![d 1, d 0]`. -/
def swapStateVec (d : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![d 1, d 0]

/-- Definitional unfolding of `swapStateVec`. -/
lemma swapStateVec_def (d : Fin 2 → ℝ) : swapStateVec d = ![d 1, d 0] := rfl

/-- Evaluation of `swapStateVec` at state `0`. -/
@[simp] theorem swapStateVec_zero (d : Fin 2 → ℝ) : swapStateVec d 0 = d 1 := rfl

/-- Evaluation of `swapStateVec` at state `1`. -/
@[simp] theorem swapStateVec_one (d : Fin 2 → ℝ) : swapStateVec d 1 = d 0 := rfl

/-- `swapStateVec` is an involution. -/
@[simp] theorem swapStateVec_swapStateVec (d : Fin 2 → ℝ) :
    swapStateVec (swapStateVec d) = d := by
  ext s; fin_cases s <;> simp

/-- `swapAction a` lies in `[0, 1]` componentwise if and only if `a` does. -/
theorem swapAction_mem_Icc_iff (a : Fin 2 → ℝ) :
    (∀ s : Fin 2, swapAction a s ∈ Icc (0 : ℝ) 1) ↔ (∀ s : Fin 2, a s ∈ Icc (0 : ℝ) 1) := by
  constructor <;> intro h s <;> fin_cases s <;> dsimp
  · have h1 := h 1; simp only [swapAction_one, mem_Icc] at h1; exact ⟨by linarith, by linarith⟩
  · have h0 := h 0; simp only [swapAction_zero, mem_Icc] at h0; exact ⟨by linarith, by linarith⟩
  · have h1 := h 1; simp only [mem_Icc] at h1; exact ⟨by linarith, by linarith⟩
  · have h0 := h 0; simp only [mem_Icc] at h0; exact ⟨by linarith, by linarith⟩

/-- Visitation distribution of `swapStateCMDP cmdp` under `swapAction a` equals
`swapStateVec (visitationDist cmdp a)`. -/
theorem visitationDist_swapStateCMDP (cmdp : TwoStateStegaCMDP) (a : Fin 2 → ℝ) :
    visitationDist (swapStateCMDP cmdp) (swapAction a) = swapStateVec (visitationDist cmdp a) := by
  have hden : 1 - cmdp.γ * (1 - a 1) + cmdp.γ * (1 - a 0) =
      1 - cmdp.γ * a 0 + cmdp.γ * a 1 := by ring
  ext s
  fin_cases s <;> dsimp
  · rw [hden]
    simp only [swapStateCMDP_discountedInit_zero]
    have hsum := cmdp.discountedInit_sum_eq_one_sub
    congr 1
    linarith
  · rw [hden]
    simp only [swapStateCMDP_discountedInit_zero]
    have hsum := cmdp.discountedInit_sum_eq_one_sub
    congr 1
    linarith

/-- $\mathbf{P2}$ objective is invariant under `(swapStateVec, swapAction)`. -/
theorem p2Objective_swapStateVec_swapAction (d a : Fin 2 → ℝ) :
    p2Objective (swapStateVec d) (swapAction a) = p2Objective d a := by
  rw [p2Objective_def, p2Objective_def, swapStateVec_zero, swapStateVec_one,
    swapAction_zero, swapAction_one, Real.binEntropy_one_sub, Real.binEntropy_one_sub, add_comm]

/-- $\mathbf{P2}$ feasibility is invariant under state relabeling. -/
theorem p2Feasible_swapStateCMDP_iff (cmdp : TwoStateStegaCMDP) (b : ℝ) (d a : Fin 2 → ℝ) :
    P2Feasible (swapStateCMDP cmdp) b (swapStateVec d) (swapAction a) ↔ P2Feasible cmdp b d a := by
  rw [p2Feasible_def, p2Feasible_def, swapAction_mem_Icc_iff]
  have hd_iff : (∀ s : Fin 2, 0 ≤ swapStateVec d s) ↔ (∀ s : Fin 2, 0 ≤ d s) := by
    constructor <;> intro h s <;> fin_cases s <;> dsimp
    · simpa using h 1
    · simpa using h 0
    · simpa using h 1
    · simpa using h 0
  have hsum_iff : swapStateVec d 0 + swapStateVec d 1 = 1 ↔ d 0 + d 1 = 1 := by
    simp [add_comm]
  have htv_eq : swapStateVec d 0 * stegaTV ((swapStateCMDP cmdp).p 0) (swapAction a 0) +
      swapStateVec d 1 * stegaTV ((swapStateCMDP cmdp).p 1) (swapAction a 1) =
      d 0 * stegaTV (cmdp.p 0) (a 0) + d 1 * stegaTV (cmdp.p 1) (a 1) := by
    simp only [swapStateVec_zero, swapStateVec_one, swapStateCMDP_p_zero, swapStateCMDP_p_one,
      swapAction_zero, swapAction_one, stegaTV_apply]
    have h0 : |1 - a 1 - (1 - cmdp.p 1)| = |a 1 - cmdp.p 1| := by
      have : 1 - a 1 - (1 - cmdp.p 1) = -(a 1 - cmdp.p 1) := by ring
      rw [this, abs_neg]
    have h1 : |1 - a 0 - (1 - cmdp.p 0)| = |a 0 - cmdp.p 0| := by
      have : 1 - a 0 - (1 - cmdp.p 0) = -(a 0 - cmdp.p 0) := by ring
      rw [this, abs_neg]
    rw [h0, h1]
    ring
  rw [hd_iff, hsum_iff, htv_eq]
  refine ⟨fun ⟨hflow, hsum, htv, hd, ha⟩ ↦ ⟨?_, hsum, htv, hd, ha⟩,
    fun ⟨hflow, hsum, htv, hd, ha⟩ ↦ ⟨?_, hsum, htv, hd, ha⟩⟩
  · simp only [swapStateCMDP_gamma, swapAction_zero, swapAction_one, swapStateVec_zero,
      swapStateVec_one, swapStateCMDP_discountedInit_zero] at hflow
    have hinit := cmdp.discountedInit_sum_eq_one_sub
    have hd1 : d 1 = 1 - d 0 := by linarith
    rw [hd1] at hflow ⊢
    linarith
  · simp only [swapStateCMDP_gamma, swapAction_zero, swapAction_one, swapStateVec_zero,
      swapStateVec_one, swapStateCMDP_discountedInit_zero]
    have hinit := cmdp.discountedInit_sum_eq_one_sub
    have hd1 : d 1 = 1 - d 0 := by linarith
    rw [hd1] at hflow ⊢
    linarith

/-- $\mathbf{P2}$ optimal value is invariant under `swapStateCMDP`. -/
theorem p2OptVal_swapStateCMDP (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    p2OptVal (swapStateCMDP cmdp) b = p2OptVal cmdp b := by
  have himg : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
      {p | P2Feasible (swapStateCMDP cmdp) b p.1 p.2} =
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
      {p | P2Feasible cmdp b p.1 p.2} := by
    ext y
    constructor
    · rintro ⟨⟨d', a'⟩, hfeas', rfl⟩
      have hfeas : P2Feasible cmdp b (swapStateVec d') (swapAction a') := by
        rw [← p2Feasible_swapStateCMDP_iff]
        simpa using hfeas'
      refine ⟨(swapStateVec d', swapAction a'), hfeas, ?_⟩
      exact p2Objective_swapStateVec_swapAction d' a'
    · rintro ⟨⟨d, a⟩, hfeas, rfl⟩
      refine ⟨(swapStateVec d, swapAction a),
        (p2Feasible_swapStateCMDP_iff cmdp b d a).2 hfeas, ?_⟩
      exact p2Objective_swapStateVec_swapAction d a
  rw [p2OptVal_def, p2OptVal_def, himg]

/-- $\mathbf{P2}$ optimality is invariant under state relabeling. -/
theorem isP2Optimal_swapStateCMDP_iff (cmdp : TwoStateStegaCMDP) {b : ℝ} {d a : Fin 2 → ℝ} :
    IsP2Optimal (swapStateCMDP cmdp) b (swapStateVec d) (swapAction a) ↔
      IsP2Optimal cmdp b d a := by
  rw [isP2Optimal_def, isP2Optimal_def, p2Feasible_swapStateCMDP_iff,
    p2Objective_swapStateVec_swapAction]
  refine ⟨fun ⟨hf, hmax⟩ ↦ ⟨hf, fun d' a' hf' ↦ ?_⟩,
    fun ⟨hf, hmax⟩ ↦ ⟨hf, fun d' a' hf' ↦ ?_⟩⟩
  · have h := hmax (swapStateVec d') (swapAction a')
      ((p2Feasible_swapStateCMDP_iff cmdp b d' a').2 hf')
    rwa [p2Objective_swapStateVec_swapAction] at h
  · have hf'' : P2Feasible cmdp b (swapStateVec d') (swapAction a') := by
      rw [← p2Feasible_swapStateCMDP_iff]
      simpa using hf'
    have h := hmax (swapStateVec d') (swapAction a') hf''
    rwa [p2Objective_swapStateVec_swapAction] at h

/-- $\mathbf{P1}$ optimal value is invariant under `swapStateCMDP`. -/
theorem p1OptVal_swapStateCMDP (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    p1OptVal (swapStateCMDP cmdp) b = p1OptVal cmdp b := by
  rw [p1_eq_p2_optVal, p1_eq_p2_optVal, p2OptVal_swapStateCMDP]

end StateRelabeling

/-! ### Closed-Form Optimal Policy for $p_0, p_1 \le \frac{1}{2}$ (Appendix C) -/

section LowSideReduction

/-- Closed-form optimal action pair `(a_0, a_1)` for $p_0, p_1 \le \frac{1}{2}$ obtained by
relabeling states (`0 ↔ 1`), applying Theorem 2 (`sameSideOptimalAction`), and inverting
`a_0 = 1 - a'_1, a_1 = 1 - a'_0` (Appendix C `\label{pf:cor1}`, Eqs. (97)–(98)). -/
def lowSideOptimalAction (cmdp : TwoStateStegaCMDP) (b : ℝ) : Fin 2 → ℝ :=
  swapAction (sameSideOptimalAction (swapStateCMDP cmdp) b)

/-- Definitional unfolding of `lowSideOptimalAction`. -/
lemma lowSideOptimalAction_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    lowSideOptimalAction cmdp b = swapAction (sameSideOptimalAction (swapStateCMDP cmdp) b) := rfl

private theorem visitationDist_swap_sameSide_eq (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    visitationDist (swapStateCMDP cmdp) (sameSideOptimalAction (swapStateCMDP cmdp) b) =
      swapStateVec (visitationDist cmdp (lowSideOptimalAction cmdp b)) := by
  have ha : sameSideOptimalAction (swapStateCMDP cmdp) b =
      swapAction (lowSideOptimalAction cmdp b) := (swapAction_swapAction _).symm
  rw [ha, visitationDist_swapStateCMDP]

/-- Membership in `[0, 1]` of `lowSideOptimalAction cmdp b` for all $p_0, p_1 \le \frac{1}{2}$ and
$b \ge 0$. -/
theorem lowSideOptimalAction_mem_Icc (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 ≤ 1 / 2) (hp1 : cmdp.p 1 ≤ 1 / 2) {b : ℝ} (hb : 0 ≤ b) (s : Fin 2) :
    lowSideOptimalAction cmdp b s ∈ Icc (0 : ℝ) 1 := by
  have hp0' : 1 / 2 ≤ (swapStateCMDP cmdp).p 0 := by simp; linarith
  have hp1' : 1 / 2 ≤ (swapStateCMDP cmdp).p 1 := by simp; linarith
  exact (swapAction_mem_Icc_iff _).2
    (sameSideOptimalAction_mem_Icc (swapStateCMDP cmdp) hp0' hp1' hb) s

/-- Primal $\mathbf{P2}$-feasibility of `(visitationDist cmdp a, a)` for
`a = lowSideOptimalAction cmdp b` whenever $p_0, p_1 \le \frac{1}{2}$ and $b \ge 0$. -/
theorem lowSideOptimalAction_p2Feasible (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 ≤ 1 / 2) (hp1 : cmdp.p 1 ≤ 1 / 2) {b : ℝ} (hb : 0 ≤ b) :
    P2Feasible cmdp b (visitationDist cmdp (lowSideOptimalAction cmdp b))
      (lowSideOptimalAction cmdp b) := by
  have hp0' : 1 / 2 ≤ (swapStateCMDP cmdp).p 0 := by simp; linarith
  have hp1' : 1 / 2 ≤ (swapStateCMDP cmdp).p 1 := by simp; linarith
  have hfeas' := sameSideOptimalAction_p2Feasible (swapStateCMDP cmdp) hp0' hp1' hb
  have ha : sameSideOptimalAction (swapStateCMDP cmdp) b =
      swapAction (lowSideOptimalAction cmdp b) := (swapAction_swapAction _).symm
  rw [visitationDist_swap_sameSide_eq, ha] at hfeas'
  exact (p2Feasible_swapStateCMDP_iff cmdp b
    (visitationDist cmdp (lowSideOptimalAction cmdp b))
    (lowSideOptimalAction cmdp b)).1 hfeas'

/-- **Reduction of low-side case** (`\label{pf:cor1}`, Appendix C): when
$p_0, p_1 \le \frac{1}{2}$ and $b \ge 0$, `lowSideOptimalAction cmdp b` and its induced visitation
distribution are globally optimal for $\mathbf{P2}$. -/
theorem lowSideOptimalAction_isP2Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 ≤ 1 / 2) (hp1 : cmdp.p 1 ≤ 1 / 2) {b : ℝ} (hb : 0 ≤ b) :
    IsP2Optimal cmdp b (visitationDist cmdp (lowSideOptimalAction cmdp b))
      (lowSideOptimalAction cmdp b) := by
  have hp0' : 1 / 2 ≤ (swapStateCMDP cmdp).p 0 := by simp; linarith
  have hp1' : 1 / 2 ≤ (swapStateCMDP cmdp).p 1 := by simp; linarith
  have hopt' := sameSideOptimalAction_isP2Optimal (swapStateCMDP cmdp) hp0' hp1' hb
  have ha : sameSideOptimalAction (swapStateCMDP cmdp) b =
      swapAction (lowSideOptimalAction cmdp b) := (swapAction_swapAction _).symm
  rw [visitationDist_swap_sameSide_eq, ha] at hopt'
  exact (isP2Optimal_swapStateCMDP_iff cmdp).1 hopt'

/-- Occupancy-measure form for $\mathbf{P1}$: when $p_0, p_1 \le \frac{1}{2}$ and $b \ge 0$, the
deterministic stationary policy `fun s ↦ Measure.dirac (lowSideOptimalAction cmdp b s)` induces an
optimal occupancy measure `occupancyOfPolicy` for $\mathbf{P1}$. -/
theorem lowSideOptimalAction_isP1Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 ≤ 1 / 2) (hp1 : cmdp.p 1 ≤ 1 / 2) {b : ℝ} (hb : 0 ≤ b) :
    IsP1Optimal cmdp b
      (occupancyOfPolicy cmdp (fun s ↦ Measure.dirac (lowSideOptimalAction cmdp b s))) := by
  rw [occupancyOfPolicy_dirac cmdp (lowSideOptimalAction_mem_Icc cmdp hp0 hp1 hb)]
  exact isP1Optimal_diracOccupancy cmdp (lowSideOptimalAction_isP2Optimal cmdp hp0 hp1 hb)

/-- Strict uniqueness of the optimal action pair for $p_0, p_1 \le \frac{1}{2}$ whenever both
states have positive visitation frequency
`0 < visitationDist cmdp (lowSideOptimalAction cmdp b) s`. -/
theorem lowSideOptimalAction_unique_of_pos (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 ≤ 1 / 2) (hp1 : cmdp.p 1 ≤ 1 / 2) {b : ℝ} (hb : 0 ≤ b)
    (hd0_pos : 0 < visitationDist cmdp (lowSideOptimalAction cmdp b) 0)
    (hd1_pos : 0 < visitationDist cmdp (lowSideOptimalAction cmdp b) 1)
    {d' a' : Fin 2 → ℝ} (hfeas' : P2Feasible cmdp b d' a')
    (heq' : p2Objective d' a' =
      p2Objective (visitationDist cmdp (lowSideOptimalAction cmdp b))
        (lowSideOptimalAction cmdp b)) :
    d' = visitationDist cmdp (lowSideOptimalAction cmdp b) ∧
      a' = lowSideOptimalAction cmdp b := by
  have hp0' : 1 / 2 ≤ (swapStateCMDP cmdp).p 0 := by simp; linarith
  have hp1' : 1 / 2 ≤ (swapStateCMDP cmdp).p 1 := by simp; linarith
  have hd_swap := visitationDist_swap_sameSide_eq cmdp b
  have ha_swap : sameSideOptimalAction (swapStateCMDP cmdp) b =
      swapAction (lowSideOptimalAction cmdp b) := (swapAction_swapAction _).symm
  have hd0_swap : 0 < visitationDist (swapStateCMDP cmdp)
      (sameSideOptimalAction (swapStateCMDP cmdp) b) 0 := by
    rw [hd_swap, swapStateVec_zero]; exact hd1_pos
  have hd1_swap : 0 < visitationDist (swapStateCMDP cmdp)
      (sameSideOptimalAction (swapStateCMDP cmdp) b) 1 := by
    rw [hd_swap, swapStateVec_one]; exact hd0_pos
  have hfeas_swap := (p2Feasible_swapStateCMDP_iff cmdp b d' a').2 hfeas'
  have heq_swap : p2Objective (swapStateVec d') (swapAction a') =
      p2Objective (visitationDist (swapStateCMDP cmdp)
        (sameSideOptimalAction (swapStateCMDP cmdp) b))
        (sameSideOptimalAction (swapStateCMDP cmdp) b) := by
    rw [p2Objective_swapStateVec_swapAction, heq', hd_swap, ha_swap,
      p2Objective_swapStateVec_swapAction]
  obtain ⟨hd_eq, ha_eq⟩ := sameSideOptimalAction_unique_of_pos (swapStateCMDP cmdp) hp0' hp1' hb
    hd0_swap hd1_swap hfeas_swap heq_swap
  refine ⟨?_, ?_⟩
  · have h1 := congrArg swapStateVec hd_eq
    rwa [swapStateVec_swapStateVec, hd_swap, swapStateVec_swapStateVec] at h1
  · have h2 := congrArg swapAction ha_eq
    rwa [swapAction_swapAction] at h2

end LowSideReduction

/-! ### Genuine-Carrier Counterexamples for Printed Formula Discrepancies
(`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample** (Eq. (32) `\label{thm:2-2}`, line 768, and Appendix B.1,
line 1256): on `benchmarkSameSideCMDP` (`p = (7/10, 9/10)`, `initDist = (4/5, 1/5)`, `γ = 1/2`) at
budget `b = 3/10 ∈ [b_l, b_h) = [1/10, 27/50)`, the printed intermediate-regime expression
`-M * (b / 2 - d_0^γ * p_0 - d_1^γ * p_1)` omits `+ γ * p_1`, yielding `aPrinted = 1/5 < 1/2`,
which overshoots `1/2` and incurs total variation divergence `6/5 > 3/10 = b` (infeasible for
$\mathbf{P2}$), whereas `sameSideOptimalAction benchmarkSameSideCMDP (3/10)` produces
`a_0 = a_1 = 67/110` with exact budget `3/10`. -/
theorem erratum_eq32_printed_formula_infeasible :
    let cmdp := benchmarkSameSideCMDP
    let b : ℝ := 3 / 10
    let aPrinted : ℝ :=
      -scaleM cmdp * (b / 2 - cmdp.discountedInit 0 * cmdp.p 0 - cmdp.discountedInit 1 * cmdp.p 1)
    sameSideLowThreshold cmdp ≤ b ∧
      b < sameSideHighThreshold cmdp ∧
      aPrinted = 1 / 5 ∧
      ¬ P2Feasible cmdp b (visitationDist cmdp ![aPrinted, aPrinted]) ![aPrinted, aPrinted] ∧
      sameSideOptimalAction cmdp b = ![67 / 110, 67 / 110] ∧
      P2Feasible cmdp b (visitationDist cmdp ![67 / 110, 67 / 110]) ![67 / 110, 67 / 110] := by
  dsimp only
  have hp0_eq : benchmarkSameSideCMDP.p 0 = 7 / 10 := rfl
  have hp1_eq : benchmarkSameSideCMDP.p 1 = 9 / 10 := rfl
  have hγ_eq : benchmarkSameSideCMDP.γ = 1 / 2 := rfl
  have hinit0 : benchmarkSameSideCMDP.discountedInit 0 = 2 / 5 :=
    benchmarkSameSideCMDP_eq_and_init.1
  have hinit1 : benchmarkSameSideCMDP.discountedInit 1 = 1 / 10 := by
    have hsum := benchmarkSameSideCMDP.discountedInit_sum_eq_one_sub
    rw [hinit0, hγ_eq] at hsum
    linarith
  have hM : scaleM benchmarkSameSideCMDP = 10 / 11 := by
    rw [scaleM_def, hp0_eq, hp1_eq, hγ_eq]; norm_num
  have hbl : sameSideLowThreshold benchmarkSameSideCMDP = 1 / 10 :=
    benchmarkSameSideCMDP_optimal.1
  have hbh : sameSideHighThreshold benchmarkSameSideCMDP = 27 / 50 :=
    benchmarkSameSideCMDP_optimal.2.1
  have hapr : -scaleM benchmarkSameSideCMDP *
      ((3 / 10 : ℝ) / 2 - benchmarkSameSideCMDP.discountedInit 0 * benchmarkSameSideCMDP.p 0 -
        benchmarkSameSideCMDP.discountedInit 1 * benchmarkSameSideCMDP.p 1) = 1 / 5 := by
    rw [hM, hinit0, hinit1, hp0_eq, hp1_eq]; norm_num
  have hopt_eq : sameSideOptimalAction benchmarkSameSideCMDP (3 / 10) = ![67 / 110, 67 / 110] :=
    benchmarkSameSideCMDP_optimal.2.2.2.1
  refine ⟨by linarith [hbl], by linarith [hbh], hapr, ?_, hopt_eq, ?_⟩
  · rw [hapr]
    rintro ⟨_, _, htv, _, _⟩
    rw [visitationDist_zero, visitationDist_one, stegaTV_apply, stegaTV_apply, hinit0, hp0_eq,
      hp1_eq, hγ_eq] at htv
    dsimp at htv
    rw [abs_of_nonpos (by norm_num), abs_of_nonpos (by norm_num)] at htv
    norm_num at htv
  · rw [← hopt_eq]
    exact sameSideOptimalAction_p2Feasible benchmarkSameSideCMDP
      (by rw [hp0_eq]; norm_num) (by rw [hp1_eq]; norm_num) (by norm_num)

/-- **Erratum 2 counterexample** (Appendix B.2, lines 1313–1315 and 1367–1369): on
`benchmarkDiffSideCMDP` (`p = (3/10, 9/10)`, `initDist = (4/5, 1/5)`, `γ = 1/2`) at budget
`b = 1/20 ∈ [0, b_l')` (where `|1/2 - p_1| ≥ |1/2 - p_0|` and `a_0 = 3/10`, `a_1 = 307/370`), the
printed dual assignments `α_0 = -M * Ψ_{p_0}(a_1)` (Eq. (85)) and unscaled `α_1 = z_1(a_0, a_1)`,
`β_0 = -z_0(a_0, a_1)` (Eqs. (86)–(87)) violate the stationarity compatibility identity
`α_0 = α_1 - β_0` (Eqs. (50)–(51) with `β_1 = 0`), because `M = 10/13 ≠ 1` and
`Ψ_{p_0}(a_1) ≠ 0`. -/
theorem erratum_appendixB2_unscaled_multipliers_not_stationary :
    let cmdp := benchmarkDiffSideCMDP
    let a0 : ℝ := 3 / 10
    let a1 : ℝ := 307 / 370
    let alpha0 : ℝ := -scaleM cmdp * psiP0 cmdp a1
    let alpha1Printed : ℝ := auxZ1 cmdp a0 a1
    let beta0Printed : ℝ := -auxZ0 cmdp a0 a1
    scaleM cmdp = 10 / 13 ∧
      alpha0 ≠ alpha1Printed - beta0Printed ∧
      alpha0 = scaleM cmdp * alpha1Printed - scaleM cmdp * beta0Printed := by
  dsimp only
  have hp0_eq : benchmarkDiffSideCMDP.p 0 = 3 / 10 := rfl
  have hp1_eq : benchmarkDiffSideCMDP.p 1 = 9 / 10 := rfl
  have hγ_eq : benchmarkDiffSideCMDP.γ = 1 / 2 := rfl
  have hM : scaleM benchmarkDiffSideCMDP = 10 / 13 := by
    rw [scaleM_def, hp0_eq, hp1_eq, hγ_eq]; norm_num
  have hsum : auxZ1 benchmarkDiffSideCMDP (3 / 10) (307 / 370) -
      (-auxZ0 benchmarkDiffSideCMDP (3 / 10) (307 / 370)) =
      -psiP0 benchmarkDiffSideCMDP (307 / 370) := by
    rw [sub_neg_eq_add, add_comm,
      auxZ0_add_auxZ1_eq_neg_sub benchmarkDiffSideCMDP (by norm_num) (by norm_num), psiP0_def,
      hp0_eq]
  have hpsi_ne : psiP0 benchmarkDiffSideCMDP (307 / 370) ≠ 0 := by
    intro hzero
    have hphi_eq : phiMinus benchmarkDiffSideCMDP (307 / 370) =
        phiPlus benchmarkDiffSideCMDP (benchmarkDiffSideCMDP.p 0) := by
      rw [psiP0_def] at hzero
      linarith
    have hpsi1_eq : (307 / 370 : ℝ) = psiOne benchmarkDiffSideCMDP :=
      eq_psiOne_of benchmarkDiffSideCMDP (by rw [hp0_eq]; norm_num)
        (by rw [hp0_eq, hp1_eq]; norm_num) (by norm_num) hphi_eq
    have hlt := benchmarkDiffSideCMDP_optimal.2.1
    rw [diffSideLowThreshold_def, hp0_eq, hp1_eq, hγ_eq] at hlt
    have hnot_lt : ¬((3 / 10 : ℝ) + 9 / 10 < 1) := by norm_num
    have hgt : (1 : ℝ) < 3 / 10 + 9 / 10 := by norm_num
    simp only [hnot_lt, hgt, ↓reduceIte] at hlt
    rw [← hpsi1_eq] at hlt
    have hinit0 : benchmarkDiffSideCMDP.discountedInit 0 = 2 / 5 := by
      rw [TwoStateStegaCMDP.discountedInit_def, hγ_eq]
      have hi0 : benchmarkDiffSideCMDP.initProb 0 = 4 / 5 := by
        rw [TwoStateStegaCMDP.initProb_def]
        change (twoStatePMF (4 / 5) (by norm_num) 0).toReal = 4 / 5
        rw [twoStatePMF_apply_zero, ENNReal.toReal_ofReal (by norm_num)]
      rw [hi0]; norm_num
    rw [hinit0] at hlt
    norm_num at hlt
  refine ⟨hM, ?_, ?_⟩
  · rw [hsum, hM]
    intro heq
    have hmul : (3 / 13 : ℝ) * psiP0 benchmarkDiffSideCMDP (307 / 370) = 0 := by linarith
    exact hpsi_ne ((mul_eq_zero.1 hmul).resolve_left (by norm_num))
  · rw [← mul_sub, sub_neg_eq_add, add_comm,
      auxZ0_add_auxZ1_eq_neg_sub benchmarkDiffSideCMDP (by norm_num) (by norm_num), psiP0_def,
      hp0_eq]
    ring

/-- **Erratum 3 counterexample** (Section III.B line 749 and Appendix C `\label{pf:cor1}`,
line 1489): whenever `cmdp` lies in the strict fourth quadrant `1/2 < cmdp.p 0` and
`cmdp.p 1 < 1/2` (for instance `p = (9/10, 3/10)`), the state-relabeled CMDP
`swapStateCMDP cmdp` has `(swapStateCMDP cmdp).p 0 = 1 - cmdp.p 1 > 1/2` and
`(swapStateCMDP cmdp).p 1 = 1 - cmdp.p 0 < 1/2`, so it remains in the quadrant
`p'_0 > 1/2 > p'_1` rather than reducing to Theorem 3 (`p'_1 ≥ 1/2 > p'_0`) or Theorem 2
(`p'_0, p'_1 ≥ 1/2`). -/
theorem erratum_appendixC_swap_preserves_sticky_quadrant (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 < cmdp.p 0) (hp1 : cmdp.p 1 < 1 / 2) :
    1 / 2 < (swapStateCMDP cmdp).p 0 ∧ (swapStateCMDP cmdp).p 1 < 1 / 2 := by
  simp only [swapStateCMDP_p_zero, swapStateCMDP_p_one]
  exact ⟨by linarith, by linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2502_01827
