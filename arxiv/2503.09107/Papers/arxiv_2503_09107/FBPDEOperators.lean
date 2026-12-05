module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gökçe Dayanıklı, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2503_09107.ContractionMap

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Pointwise Backward HJB and Forward KFP Solution Operators

This module develops the agent-level backward Hamilton-Jacobi-Bellman (HJB) solution operator
`hjbAgentTrajectory` and forward Kolmogorov-Fokker-Planck (KFP) stability and equicontinuity
results needed for the Schauder fixed-point proof of Theorem III.3 in `arXiv:2503.09107`.
(Agent-index measurability `measurable_hjbAgentTrajectory` and `measurable_agentStateTrajectory`
is proved in `AgentMeasurability.lean`.) All results are proved under standard Lean axioms.

## Main declarations

- `IsAgentHjbTrajectory`, `hjbAgentTrajectory`, `hjbAgentTrajectory_spec`,
  `hjbAgentTrajectory_unique`: well-posedness and uniqueness on `[0, G.horizon]` of agent `x`'s
  backward HJB ODE system driven by `clampedOptRate`.
- `abs_hjbAgentTrajectory_le`: the uniform a priori value-function bound
  `|u^x(t, e)| ≤ (T - t) * runningCostBound lamKBar lamIBar Abar + cBar` (Eq. `(8)`).
- `abs_hjbAgentTrajectory_sub_le`, `abs_agentStateTrajectory_sub_le`: uniform time-Lipschitz
  equicontinuity estimates for backward HJB costates and forward KFP distributions.
- `norm_hjbAgentTrajectory_sub_le`, `norm_agentStateTrajectory_sub_le`: forward and backward
  Grönwall perturbation stability bounds (Eqs. `(12)`--`(14)` in Appendix A).

## Source correspondence

Formalizes the backward HJB / forward KFP Cauchy-Lipschitz-Picard well-posedness, the a priori
costate bound Eq. `(8)`, equicontinuity, and Grönwall stability bounds Eqs. `(12)`--`(14)` in
Section III (Theorem III.3) and Appendix A of `arXiv:2503.09107`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Pointwise Backward HJB ODE Well-Posedness -/

/-- Backward Hamilton-Jacobi-Bellman (HJB) ODE satisfied on `[0, G.horizon]` by agent `x`'s
costate trajectory `u : ℝ → SKIRState → ℝ` given aggregate curves `zK`, `zI`. -/
def IsAgentHjbTrajectory (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (u : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ u t e) (Icc 0 G.horizon)) ∧
  (∀ e, u G.horizon e = terminalCost (G.terminalPenalty x) e) ∧
  (∀ t ∈ Ioo 0 G.horizon, ∀ e,
    HasDerivAt (fun s ↦ u s e)
      (hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
        (zK t) (zI t) (u t)
        (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
          (zK t) (zI t) (u t))) t)

/-- Defining equality for `IsAgentHjbTrajectory`. -/
theorem isAgentHjbTrajectory_def (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (u : ℝ → SKIRState → ℝ) :
    IsAgentHjbTrajectory G x zK zI u =
      ((∀ e, ContinuousOn (fun t ↦ u t e) (Icc 0 G.horizon)) ∧
      (∀ e, u G.horizon e = terminalCost (G.terminalPenalty x) e) ∧
      (∀ t ∈ Ioo 0 G.horizon, ∀ e,
        HasDerivAt (fun s ↦ u s e)
          (hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
            (zK t) (zI t) (u t)
            (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
              (zK t) (zI t) (u t))) t)) := rfl

private noncomputable def hjbAgentField (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (t : ℝ) (u : EuclideanSpace ℝ SKIRState) : EuclideanSpace ℝ SKIRState :=
  WithLp.toLp 2 (fun e ↦
    hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
      (zK t) (zI t) u
      (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
        (zK t) (zI t) u))

private lemma abs_transitionRate_le_of_bounds {βS βK βI μK μI βBar μBar Abar α zK zI : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI) (hμK0 : 0 ≤ μK) (hμI0 : 0 ≤ μI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar) (hμK : μK ≤ μBar) (hμI : μI ≤ μBar)
    (hα : α ∈ Icc 0 Abar) (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS βK βI μK μI α zK zI e₁ e₂| ≤ 2 * βBar * Abar ^ 2 + μBar := by
  have hβBar : 0 ≤ βBar := hβS0.trans hβS
  have hμBar : 0 ≤ μBar := hμK0.trans hμK
  have hA : 0 ≤ Abar := hα.1.trans hα.2
  have h1 : βS * α * zK ≤ βBar * Abar ^ 2 := by
    have : βS * α ≤ βBar * Abar := by nlinarith [hα.1, hα.2]
    nlinarith [mul_nonneg hβS0 hα.1, hzK.1, hzK.2]
  have h2 : βS * α * zI ≤ βBar * Abar ^ 2 := by
    have : βS * α ≤ βBar * Abar := by nlinarith [hα.1, hα.2]
    nlinarith [mul_nonneg hβS0 hα.1, hzI.1, hzI.2]
  have h3 : βK * α * zI ≤ βBar * Abar ^ 2 := by
    have : βK * α ≤ βBar * Abar := by nlinarith [hα.1, hα.2]
    nlinarith [mul_nonneg hβK0 hα.1, hzI.1, hzI.2]
  have h4 : βI * α * zK ≤ βBar * Abar ^ 2 := by
    have : βI * α ≤ βBar * Abar := by nlinarith [hα.1, hα.2]
    nlinarith [mul_nonneg hβI0 hα.1, hzK.1, hzK.2]
  have hnn1 : 0 ≤ βS * α * zK := mul_nonneg (mul_nonneg hβS0 hα.1) hzK.1
  have hnn2 : 0 ≤ βS * α * zI := mul_nonneg (mul_nonneg hβS0 hα.1) hzI.1
  have hnn3 : 0 ≤ βK * α * zI := mul_nonneg (mul_nonneg hβK0 hα.1) hzI.1
  have hnn4 : 0 ≤ βI * α * zK := mul_nonneg (mul_nonneg hβI0 hα.1) hzK.1
  have hsq_nn : 0 ≤ βBar * Abar ^ 2 := by positivity
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, abs_zero, abs_neg]
  all_goals first
    | exact by positivity
    | (rw [abs_of_nonneg (by linarith)]; linarith)

private lemma abs_hjbDrift_opt_sub_le {Abar βS βK βI μK μI βBar μBar : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI) (hμK0 : 0 ≤ μK) (hμI0 : 0 ≤ μI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar) (hμK : μK ≤ μBar) (hμI : μI ≤ μBar)
    (hA : 0 ≤ Abar) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    {zK zI : ℝ} (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (u₁ u₂ : EuclideanSpace ℝ SKIRState) :
    |hjbDrift βS βK βI μK μI lamK lamI t e zK zI u₁
        (clampedOptRate Abar βS βK βI lamI t e zK zI u₁) -
      hjbDrift βS βK βI μK μI lamK lamI t e zK zI u₂
        (clampedOptRate Abar βS βK βI lamI t e zK zI u₂)| ≤
      4 * (2 * βBar * Abar ^ 2 + μBar) * ‖u₁ - u₂‖ := by
  let φ₁ := clampedOptRate Abar βS βK βI lamI t e zK zI u₁
  let φ₂ := clampedOptRate Abar βS βK βI lamI t e zK zI u₂
  have hφ₁ : φ₁ ∈ Icc 0 Abar := clampedOptRate_mem_Icc hA βS βK βI lamI t e zK zI u₁
  have hφ₂ : φ₂ ∈ Icc 0 Abar := clampedOptRate_mem_Icc hA βS βK βI lamI t e zK zI u₂
  let M : ℝ := 2 * βBar * Abar ^ 2 + μBar
  have hM0 : 0 ≤ M := by
    have : 0 ≤ βBar := hβS0.trans hβS
    have : 0 ≤ μBar := hμK0.trans hμK
    positivity
  have hopt1 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₁ ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₂ := by
    have hsq := hamiltonian_clampedOptRate_add_sq_le hA βS βK βI μK μI lamK lamI t e zK zI u₁ hφ₂
    have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₂ - φ₁) ^ 2 := by positivity
    linarith
  have hopt2 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₂ ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₁ := by
    have hsq := hamiltonian_clampedOptRate_add_sq_le hA βS βK βI μK μI lamK lamI t e zK zI u₂ hφ₁
    have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₁ - φ₂) ^ 2 := by positivity
    linarith
  have hpair : ∀ (φ : ℝ), φ ∈ Icc 0 Abar →
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ ≤ 4 * M * ‖u₁ - u₂‖ := by
    intro φ hφ
    have hdiff : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ =
        ∑ e' : SKIRState, transitionRate βS βK βI μK μI φ zK zI e e' * (u₁ e' - u₂ e') := by
      simp only [hamiltonian_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    calc ∑ e' : SKIRState, transitionRate βS βK βI μK μI φ zK zI e e' * (u₁ e' - u₂ e')
      _ ≤ ∑ e' : SKIRState, |transitionRate βS βK βI μK μI φ zK zI e e' * (u₁ e' - u₂ e')| :=
          Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ _e' : SKIRState, M * ‖u₁ - u₂‖ := by
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul
            (abs_transitionRate_le_of_bounds hβS0 hβK0 hβI0 hμK0 hμI0 hβS hβK hβI hμK hμI hφ hzK hzI
              e e')
            ?_ (abs_nonneg _) hM0
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u₁ - u₂) e'
      _ = 4 * M * ‖u₁ - u₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; push_cast; ring
  have hub1 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₁ -
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₂ ≤ 4 * M * ‖u₁ - u₂‖ := by
    linarith [hpair φ₂ hφ₂]
  have hub2 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₂ -
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₁ ≤ 4 * M * ‖u₁ - u₂‖ := by
    have h1 := hpair φ₁ hφ₁
    have hdiff_rev : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₁ -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₁ =
        ∑ e' : SKIRState, transitionRate βS βK βI μK μI φ₁ zK zI e e' * (u₂ e' - u₁ e') := by
      simp only [hamiltonian_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    have hrev_le : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₂ φ₁ -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u₁ φ₁ ≤ 4 * M * ‖u₁ - u₂‖ := by
      rw [hdiff_rev]
      calc ∑ e' : SKIRState, transitionRate βS βK βI μK μI φ₁ zK zI e e' * (u₂ e' - u₁ e')
        _ ≤ ∑ e' : SKIRState, |transitionRate βS βK βI μK μI φ₁ zK zI e e' * (u₂ e' - u₁ e')| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ _e' : SKIRState, M * ‖u₁ - u₂‖ := by
            refine Finset.sum_le_sum fun e' _ ↦ ?_
            rw [abs_mul, abs_sub_comm]
            refine mul_le_mul
              (abs_transitionRate_le_of_bounds hβS0 hβK0 hβI0 hμK0 hμI0 hβS hβK hβI hμK hμI hφ₁
                hzK hzI e e')
              ?_ (abs_nonneg _) hM0
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u₁ - u₂) e'
        _ = 4 * M * ‖u₁ - u₂‖ := by
            rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
            push_cast; ring
    linarith
  rw [hjbDrift_def, hjbDrift_def, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem continuousOn_hjbAgentField (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK : ContinuousOn zK (Icc 0 G.horizon)) (hzI : ContinuousOn zI (Icc 0 G.horizon))
    (u : EuclideanSpace ℝ SKIRState) :
    ContinuousOn (fun t ↦ hjbAgentField G x zK zI t u) (Icc 0 G.horizon) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro e
  have hunc : ContinuousOn (fun t ↦
      unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) u)
      (Icc 0 G.horizon) := by
    cases e <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K, unconstrainedOptRate_I,
      unconstrainedOptRate_R]
    · exact (continuousOn_const.add ((continuousOn_const.mul hzK).mul continuousOn_const)).add
        ((continuousOn_const.mul hzI).mul continuousOn_const)
    · exact continuousOn_const.add ((continuousOn_const.mul hzI).mul continuousOn_const)
    · exact continuousOn_const.mul
        ((hG.2.2.1.add continuousOn_const).add
          ((continuousOn_const.mul hzK).mul continuousOn_const))
    · exact continuousOn_const
  have hcl : ContinuousOn (fun t ↦
      clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) u)
      (Icc 0 G.horizon) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc
  have htr : ∀ e', ContinuousOn (fun t ↦
      transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
        (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) u)
        (zK t) (zI t) e e') (Icc 0 G.horizon) := by
    intro e'
    cases e <;> cases e' <;> simp only [transitionRate_def]
    all_goals first
      | exact continuousOn_const
      | exact ((continuousOn_const.mul hcl).mul hzK).add
          ((continuousOn_const.mul hcl).mul hzI) |>.neg
      | exact (continuousOn_const.mul hcl).mul hzK
      | exact (continuousOn_const.mul hcl).mul hzI
      | exact (((continuousOn_const.mul hcl).mul hzI).add continuousOn_const).neg
      | exact (((continuousOn_const.mul hcl).mul hzK).add continuousOn_const).neg
  simp_rw [hjbDrift_def, hamiltonian_def, SKIRState.sum_eq]
  refine (ContinuousOn.add ?_ ?_).neg
  · exact ((((htr .S).mul continuousOn_const).add ((htr .K).mul continuousOn_const)).add
      ((htr .I).mul continuousOn_const)).add ((htr .R).mul continuousOn_const)
  · cases e <;> simp only [runningCost_S, runningCost_K, runningCost_I, runningCost_R]
    · exact continuousOn_const.mul ((continuousOn_const.sub hcl).pow 2)
    · exact hG.2.2.2.1.neg.add (continuousOn_const.mul ((continuousOn_const.sub hcl).pow 2))
    · exact (continuousOn_const.mul ((hG.2.2.1.sub hcl).pow 2)).add
        (continuousOn_const.mul ((continuousOn_const.sub hcl).pow 2))
    · exact continuousOn_const.mul ((continuousOn_const.sub hcl).pow 2)

private theorem lipschitzWith_hjbAgentField {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound) :
    ∀ t ∈ Icc 0 G.horizon,
      LipschitzWith ((8 * (2 * βBar * G.controlBound ^ 2 + μBar)).toNNReal)
        (hjbAgentField G x zK zI t) := by
  have hx := hII.1.2.2.2.2.1 x
  have hβx := hII.2.2.2.2.2.2.2.2.2.2.1 x
  have hμx := hII.2.2.2.2.2.2.2.2.2.2.2 x
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  have hA0 : 0 ≤ G.controlBound := hII.1.2.1
  let L : ℝ := 8 * (2 * βBar * G.controlBound ^ 2 + μBar)
  have hL0 : 0 ≤ L := by positivity
  intro t ht
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord (e : SKIRState) :
      |hjbAgentField G x zK zI t u₁ e - hjbAgentField G x zK zI t u₂ e| ≤
        (4 * (2 * βBar * G.controlBound ^ 2 + μBar)) * ‖u₁ - u₂‖ :=
    abs_hjbDrift_opt_sub_le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
      hβx.1 hβx.2.1 hβx.2.2 hμx.1 hμx.2 hA0 G.lamK G.lamI t e (hzK t ht) (hzI t ht) u₁ u₂
  calc ∑ e : SKIRState, (hjbAgentField G x zK zI t u₁ e - hjbAgentField G x zK zI t u₂ e) ^ 2
    _ ≤ ∑ _e : SKIRState, ((4 * (2 * βBar * G.controlBound ^ 2 + μBar)) * ‖u₁ - u₂‖) ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (hjbAgentField G x zK zI t u₁ e -
          hjbAgentField G x zK zI t u₂ e), hcoord e]) (hcoord e)
    _ = 4 * ((4 * (2 * βBar * G.controlBound ^ 2 + μBar)) * ‖u₁ - u₂‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
    _ ≤ L ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
        dsimp only [L]; ring_nf; linarith [sq_nonneg (βBar * G.controlBound ^ 2 * ‖u₁ - u₂‖),
          sq_nonneg (μBar * ‖u₁ - u₂‖), mul_nonneg (sq_nonneg (βBar * G.controlBound ^ 2))
            (mul_nonneg hμBar0 (sq_nonneg ‖u₁ - u₂‖))]

/-- Global existence and uniqueness on `[0, G.horizon]` for agent `x`'s backward HJB ODE. -/
theorem existsUnique_hjbAgentTrajectory {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound) :
    ∃ u : ℝ → SKIRState → ℝ,
      IsAgentHjbTrajectory G x zK zI u ∧
      ∀ v : ℝ → SKIRState → ℝ, IsAgentHjbTrajectory G x zK zI v →
        ∀ t ∈ Icc 0 G.horizon, ∀ e, v t e = u t e := by
  have hT : 0 ≤ G.horizon := hII.1.1.le
  let T := G.horizon
  let uT : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (terminalCost (G.terminalPenalty x))
  let vRev : ℝ → EuclideanSpace ℝ SKIRState → EuclideanSpace ℝ SKIRState :=
    fun s w ↦ -hjbAgentField G x zK zI (T - s) w
  have hmap_rev : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hvRev_cont : ∀ w, ContinuousOn (fun s ↦ vRev s w) (Icc 0 T) := fun w ↦
    ((continuousOn_hjbAgentField G hII.1 x hzK_cont hzI_cont w).comp
      (continuous_const.sub continuous_id).continuousOn hmap_rev).neg
  have hvRev_lip : ∀ s ∈ Icc 0 T,
      LipschitzWith ((8 * (2 * βBar * G.controlBound ^ 2 + μBar)).toNNReal) (vRev s) :=
    fun s hs ↦ (lipschitzWith_hjbAgentField hII x hzK_mem hzI_mem (T - s) (hmap_rev hs)).neg
  obtain ⟨q, hq_cont, hq_0, hq_dIcc, -, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hT hvRev_cont hvRev_lip uT
  let u : ℝ → SKIRState → ℝ := fun t e ↦ q (T - t) e
  have hu_cont : ∀ e, ContinuousOn (fun t ↦ u t e) (Icc 0 T) := fun e ↦
    (PiLp.continuous_apply 2 _ e).comp_continuousOn
      (hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_rev)
  have hu_T : ∀ e, u T e = terminalCost (G.terminalPenalty x) e := fun e ↦ by
    change q (T - T) e = terminalCost (G.terminalPenalty x) e
    rw [sub_self, hq_0]
  have hu_deriv : ∀ t ∈ Ioo 0 T, ∀ e,
      HasDerivAt (fun s ↦ u s e)
        (hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
          (zK t) (zI t) (u t)
          (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
            (zK t) (zI t) (u t))) t := fun t ht e ↦ by
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1 : ℝ) (Icc 0 T) t :=
      (by simpa only [zero_sub] using (hasDerivAt_id' t).const_sub T :
        HasDerivAt (fun r : ℝ ↦ T - r) (-1 : ℝ) t).hasDerivWithinAt
    have hd_within : HasDerivWithinAt (fun s ↦ q (T - s))
        (hjbAgentField G x zK zI t (q (T - t))) (Icc 0 T) t := by
      simpa only [Function.comp_def, vRev, sub_sub_cancel, neg_one_smul, neg_neg] using
        (hq_dIcc (T - t) (hmap_rev (Ioo_subset_Icc_self ht))).scomp t hsub_d hmap_rev
    have hd_at : HasDerivAt (fun s ↦ q (T - s)) (hjbAgentField G x zK zI t (q (T - t))) t :=
      hd_within.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hpi := (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).hasFDerivAt.comp_hasDerivAt t hd_at
    exact (hasDerivAt_pi.mp hpi) e
  refine ⟨u, ⟨hu_cont, hu_T, hu_deriv⟩, fun v hv t ht e ↦ ?_⟩
  let w₁ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (v s)
  let w₂ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (u s)
  have hw₁_cont : ContinuousOn w₁ (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hv.1)
  have hw₂_cont : ContinuousOn w₂ (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hu_cont)
  have hw₁_T : w₁ T = uT := by ext e; exact hv.2.1 e
  have hw₂_T : w₂ T = uT := by ext e; exact hu_T e
  have hw₁_d : ∀ s ∈ Ioo 0 T, HasDerivAt w₁ (hjbAgentField G x zK zI s (w₁ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hv.2.2 s hs))
  have hw₂_d : ∀ s ∈ Ioo 0 T, HasDerivAt w₂ (hjbAgentField G x zK zI s (w₂ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hu_deriv s hs))
  have hlip := lipschitzWith_hjbAgentField hII x hzK_mem hzI_mem
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  have hA0 : 0 ≤ G.controlBound := hII.1.2.1
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := hjbAgentField G x zK zI) (v₂ := hjbAgentField G x zK zI) (s := fun _ ↦ univ)
    (L := 8 * (2 * βBar * G.controlBound ^ 2 + μBar)) (δ := 0)
    hw₁_cont hw₁_d (fun _ _ ↦ mem_univ _) hw₂_cont hw₂_d (fun _ _ ↦ mem_univ _)
    (fun s hs y _ z _ ↦ by
      have h1 := (hlip s (Ioo_subset_Icc_self hs)).norm_sub_le y z
      rwa [Real.coe_toNNReal _ (by positivity)] at h1)
    (fun _ _ ↦ by simp) t ht
  rw [hw₁_T, hw₂_T, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact congrFun (congrArg WithLp.ofLp (sub_eq_zero.mp (norm_le_zero_iff.mp hgr))) e

/-- Canonical backward HJB trajectory `u^{zK, zI, x}` for agent `x` driven by `clampedOptRate`. -/
def hjbAgentTrajectory (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ) : ℝ → SKIRState → ℝ := by
  classical
  exact if h : ∃ u, IsAgentHjbTrajectory G x zK zI u
  then Classical.choose h
  else fun _ ↦ terminalCost (G.terminalPenalty x)

/-- Under `HasStandingBoundsII`, `hjbAgentTrajectory` solves `IsAgentHjbTrajectory`. -/
theorem hjbAgentTrajectory_spec {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound) :
    IsAgentHjbTrajectory G x zK zI (hjbAgentTrajectory G x zK zI) := by
  classical
  obtain ⟨u, hu, -⟩ := existsUnique_hjbAgentTrajectory hII x hzK_cont hzI_cont hzK_mem hzI_mem
  have hex : ∃ u', IsAgentHjbTrajectory G x zK zI u' := ⟨u, hu⟩
  have hdef : hjbAgentTrajectory G x zK zI = Classical.choose hex := by
    rw [hjbAgentTrajectory, dite_eq_left hex]
  rw [hdef]
  exact Classical.choose_spec hex

/-- Uniqueness of `hjbAgentTrajectory`: any solution of `IsAgentHjbTrajectory` coincides with
`hjbAgentTrajectory` on `[0, G.horizon]`. -/
theorem hjbAgentTrajectory_unique {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {v : ℝ → SKIRState → ℝ} (hv : IsAgentHjbTrajectory G x zK zI v) :
    ∀ t ∈ Icc 0 G.horizon, ∀ e, v t e = hjbAgentTrajectory G x zK zI t e := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_hjbAgentTrajectory hII x hzK_cont hzI_cont hzK_mem hzI_mem
  have hspec := hjbAgentTrajectory_spec hII x hzK_cont hzI_cont hzK_mem hzI_mem
  intro t ht e
  rw [huniq v hv t ht e, huniq _ hspec t ht e]

/-! ## A Priori Costate Bound (Eq. `\label{ubound}`) and Time Equicontinuity -/

/-- Uniform a priori value-function bound (Eq. `\label{ubound}` in Appendix
`\label{app:exproofdetail}`):
`|u^x(t, e)| ≤ (G.horizon - t) * runningCostBound lamKBar lamIBar G.controlBound + cBar`. -/
theorem abs_hjbAgentTrajectory_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon) (e₀ : SKIRState) :
    |hjbAgentTrajectory G x zK zI t₀ e₀| ≤
      (G.horizon - t₀) * runningCostBound lamKBar lamIBar G.controlBound + cBar := by
  have hG := hII.1
  let u := hjbAgentTrajectory G x zK zI
  have hu_spec := hjbAgentTrajectory_spec hII x hzK_cont hzI_cont hzK_mem hzI_mem
  let φ : ℝ → SKIRState → ℝ := fun t e ↦
    clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) (u t)
  have hφ_cont : ∀ e, ContinuousOn (fun t ↦ φ t e) (Icc 0 G.horizon) := by
    intro e
    have hunc : ContinuousOn (fun t ↦
        unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) (u t))
        (Icc 0 G.horizon) := by
      cases e <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K, unconstrainedOptRate_I,
        unconstrainedOptRate_R]
      · exact (continuousOn_const.add ((continuousOn_const.mul hzK_cont).mul
          ((hu_spec.1 .S).sub (hu_spec.1 .K)))).add
          ((continuousOn_const.mul hzI_cont).mul ((hu_spec.1 .S).sub (hu_spec.1 .I)))
      · exact continuousOn_const.add
          ((continuousOn_const.mul hzI_cont).mul ((hu_spec.1 .K).sub (hu_spec.1 .I)))
      · exact continuousOn_const.mul ((hG.2.2.1.add continuousOn_const).add
          ((continuousOn_const.mul hzK_cont).mul ((hu_spec.1 .I).sub (hu_spec.1 .K))))
      · exact continuousOn_const
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc
  have hadm : IsAdmissibleControl G φ :=
    ⟨hφ_cont, fun _ _ _ ↦ clampedOptRate_mem_Icc hG.2.1 _ _ _ _ _ _ _ _ _⟩
  let p := agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) zK zI φ
  have hp_spec := agentStateTrajectoryFrom_spec hG x ht₀ (diracStateDist_isStateDist e₀)
    hzK_cont hzI_cont (fun t ht ↦ (hzK_mem t ht).1) (fun t ht ↦ (hzI_mem t ht).1) hadm
  have hsub : Icc t₀ G.horizon ⊆ Icc 0 G.horizon := Icc_subset_Icc_left ht₀.1
  have hsub_oo : Ioo t₀ G.horizon ⊆ Ioo 0 G.horizon := Ioo_subset_Ioo_left ht₀.1
  have hval := hjb_value_eq_cost_of_eq ht₀.2 (hG.2.2.2.1.mono hsub) (hG.2.2.1.mono hsub)
    (hzK_cont.mono hsub) (hzI_cont.mono hsub) (fun e ↦ (hu_spec.1 e).mono hsub)
    hp_spec.1.1 (fun e ↦ (hφ_cont e).mono hsub) (fun e ↦ (hφ_cont e).mono hsub)
    hu_spec.2.1 hp_spec.1.2.2 (fun t ht e ↦ hu_spec.2.2 t (hsub_oo ht) e) (fun _ _ _ ↦ rfl)
  have hdirac : ∑ e : SKIRState, p t₀ e * u t₀ e = u t₀ e₀ := by
    have hc : ∀ e, p t₀ e * u t₀ e = diracStateDist e₀ e * u t₀ e := fun e ↦ by
      change agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) zK zI φ t₀ e * u t₀ e =
        diracStateDist e₀ e * u t₀ e
      rw [hp_spec.1.2.1 e]
    simp_rw [hc, SKIRState.sum_eq]; cases e₀ <;> simp [diracStateDist_def]
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]
    rw [runningCostBound_def]
    have h1 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + G.controlBound) ^ 2) lamKBar :=
      le_max_of_le_right hII.2.2.1.le
    positivity
  have hrun_le :
      |∫ t in t₀..G.horizon, ∑ e : SKIRState, p t e * runningCost G.lamK G.lamI t e (φ t e)| ≤
        (G.horizon - t₀) * Lf := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in t₀..G.horizon, ∑ e : SKIRState, p t e * runningCost G.lamK G.lamI t e (φ t e)‖
      _ ≤ Lf * |G.horizon - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          have hsub_t : uIoc t₀ G.horizon ⊆ Icc t₀ G.horizon :=
            uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, ht₀.2⟩ ⟨ht₀.2, le_rfl⟩)
          have ht' : t ∈ Icc 0 G.horizon := hsub (hsub_t ht)
          have hpt_dist := hp_spec.2 t (hsub_t ht)
          rw [Real.norm_eq_abs]
          calc |∑ e : SKIRState, p t e * runningCost G.lamK G.lamI t e (φ t e)|
            _ ≤ ∑ e : SKIRState, |p t e * runningCost G.lamK G.lamI t e (φ t e)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ e : SKIRState, p t e * Lf := by
                refine Finset.sum_le_sum fun e _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hpt_dist.nonneg e)]
                exact mul_le_mul_of_nonneg_left
                  (abs_runningCost_le hII.2.2.1.le (hII.2.2.2.2.2.2.2.2.1 t ht').1
                    (hII.2.2.2.2.2.2.2.2.1 t ht').2 (hadm.2 t ht' e) e) (hpt_dist.nonneg e)
            _ = (∑ e : SKIRState, p t e) * Lf := (Finset.sum_mul _ _ _).symm
            _ = Lf := by rw [hpt_dist.sum_eq_one, one_mul]
      _ = (G.horizon - t₀) * Lf := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2), mul_comm]
  have hterm_le :
      |∑ e : SKIRState, p G.horizon e * terminalCost (G.terminalPenalty x) e| ≤ cBar := by
    have hpT := hp_spec.2 G.horizon ⟨ht₀.2, le_rfl⟩
    calc |∑ e : SKIRState, p G.horizon e * terminalCost (G.terminalPenalty x) e|
      _ ≤ ∑ e : SKIRState, |p G.horizon e * terminalCost (G.terminalPenalty x) e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : SKIRState, p G.horizon e * cBar := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hpT.nonneg e)]
          refine mul_le_mul_of_nonneg_left ?_ (hpT.nonneg e)
          cases e <;> simp only [terminalCost_S, terminalCost_K, terminalCost_I, terminalCost_R,
            abs_zero]
          · exact hII.2.2.2.2.1.le
          · exact hII.2.2.2.2.1.le
          · rw [abs_of_nonneg (hG.2.2.2.2.1 x).2.2.2.2.2]
            exact hII.2.2.2.2.2.2.2.2.2.1 x
          · exact hII.2.2.2.2.1.le
      _ = (∑ e : SKIRState, p G.horizon e) * cBar := (Finset.sum_mul _ _ _).symm
      _ = cBar := by rw [hpT.sum_eq_one, one_mul]
  change |u t₀ e₀| ≤ _
  rw [← hdirac, hval]
  exact (abs_add_le _ _).trans (add_le_add hrun_le hterm_le)

/-- Uniform time-Lipschitz constant for `hjbAgentTrajectory` on `[0, G.horizon]`. -/
def hjbTimeLipConst (T Abar lamKBar lamIBar cBar βBar μBar : ℝ) : ℝ :=
  4 * (2 * βBar * Abar ^ 2 + μBar) * (T * runningCostBound lamKBar lamIBar Abar + cBar) +
    runningCostBound lamKBar lamIBar Abar

/-- Defining equality for `hjbTimeLipConst`. -/
theorem hjbTimeLipConst_def (T Abar lamKBar lamIBar cBar βBar μBar : ℝ) :
    hjbTimeLipConst T Abar lamKBar lamIBar cBar βBar μBar =
      4 * (2 * βBar * Abar ^ 2 + μBar) * (T * runningCostBound lamKBar lamIBar Abar + cBar) +
        runningCostBound lamKBar lamIBar Abar := rfl

private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf_bound : ∀ t ∈ Ioo a b, |f' t| ≤ M) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    |f t₁ - f t₂| ≤ M * |t₁ - t₂| := by
  have hmono1 : MonotoneOn (fun t ↦ M * t - f t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ M * 1 - f' t) (convex_Icc a b)
      ((continuousOn_const.mul continuousOn_id).sub hf_cont) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).const_mul M).sub (hf_deriv t ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      linarith [(abs_le.mp (hf_bound t ht)).2]
  have hmono2 : MonotoneOn (fun t ↦ M * t + f t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ M * 1 + f' t) (convex_Icc a b)
      ((continuousOn_const.mul continuousOn_id).add hf_cont) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).const_mul M).add (hf_deriv t ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      linarith [(abs_le.mp (hf_bound t ht)).1]
  rcases le_total t₁ t₂ with hle | hle
  · have h1 := hmono1 ht₁ ht₂ hle
    have h2 := hmono2 ht₁ ht₂ hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_le]
    exact ⟨by linarith, by linarith⟩
  · have h1 := hmono1 ht₂ ht₁ hle
    have h2 := hmono2 ht₂ ht₁ hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Uniform time-Lipschitz continuity of `hjbAgentTrajectory` on `[0, G.horizon]`. -/
theorem abs_hjbAgentTrajectory_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 G.horizon) (ht₂ : t₂ ∈ Icc 0 G.horizon) (e : SKIRState) :
    |hjbAgentTrajectory G x zK zI t₁ e - hjbAgentTrajectory G x zK zI t₂ e| ≤
      hjbTimeLipConst G.horizon G.controlBound lamKBar lamIBar cBar βBar μBar * |t₁ - t₂| := by
  let u := hjbAgentTrajectory G x zK zI
  have hu_spec := hjbAgentTrajectory_spec hII x hzK_cont hzI_cont hzK_mem hzI_mem
  have hx := hII.1.2.2.2.2.1 x
  have hβx := hII.2.2.2.2.2.2.2.2.2.2.1 x
  have hμx := hII.2.2.2.2.2.2.2.2.2.2.2 x
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]
    rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hUmax_nn : 0 ≤ Umax := add_nonneg (mul_nonneg hII.1.1.le hLf_nn) hII.2.2.2.2.1.le
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  have hQmax_nn : 0 ≤ Qmax := by
    have : 0 ≤ βBar := hII.2.2.2.2.2.1.le
    have : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
    positivity
  refine abs_sub_le_of_hasDerivAt_bound (hu_spec.1 e) (fun t ht ↦ hu_spec.2.2 t ht e)
    (fun t ht ↦ ?_) ht₁ ht₂
  have ht' : t ∈ Icc 0 G.horizon := Ioo_subset_Icc_self ht
  let φ := clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK t) (zI t) (u t)
  have hφ : φ ∈ Icc 0 G.controlBound :=
    clampedOptRate_mem_Icc hII.1.2.1 _ _ _ _ _ _ _ _ _
  have hu_bd : ∀ e', |u t e'| ≤ Umax := fun e' ↦ by
    have h1 := abs_hjbAgentTrajectory_le hII x hzK_cont hzI_cont hzK_mem hzI_mem ht' e'
    have h2 : (G.horizon - t) * Lf ≤ G.horizon * Lf :=
      mul_le_mul_of_nonneg_right (by linarith [ht'.1]) hLf_nn
    exact h1.trans (by linarith)
  rw [hjbDrift_def, abs_neg, hjbTimeLipConst_def]
  calc |∑ e' : SKIRState, transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
          φ (zK t) (zI t) e e' * u t e' + runningCost G.lamK G.lamI t e φ|
    _ ≤ (∑ e' : SKIRState, |transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
          φ (zK t) (zI t) e e' * u t e'|) + |runningCost G.lamK G.lamI t e φ| :=
        (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ (∑ _e' : SKIRState, Qmax * Umax) + Lf := by
        refine add_le_add (Finset.sum_le_sum fun e' _ ↦ ?_)
          (abs_runningCost_le hII.2.2.1.le (hII.2.2.2.2.2.2.2.2.1 t ht').1
            (hII.2.2.2.2.2.2.2.2.1 t ht').2 hφ e)
        rw [abs_mul]
        exact mul_le_mul
          (abs_transitionRate_le_of_bounds hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
            hβx.1 hβx.2.1 hβx.2.2 hμx.1 hμx.2 hφ (hzK_mem t ht') (hzI_mem t ht') e e')
          (hu_bd e') (abs_nonneg _) hQmax_nn
    _ = 4 * Qmax * Umax + Lf := by
        rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; push_cast; ring

/-- Uniform time-Lipschitz continuity of `agentStateTrajectory` on `[0, G.horizon]`. -/
theorem abs_agentStateTrajectory_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 G.horizon) (ht₂ : t₂ ∈ Icc 0 G.horizon) (e : SKIRState) :
    |agentStateTrajectory G x zK zI ctrl t₁ e - agentStateTrajectory G x zK zI ctrl t₂ e| ≤
      4 * (2 * βBar * G.controlBound ^ 2 + μBar) * |t₁ - t₂| := by
  have hG := hII.1
  have hx := hG.2.2.2.2.1 x
  have hβx := hII.2.2.2.2.2.2.2.2.2.2.1 x
  have hμx := hII.2.2.2.2.2.2.2.2.2.2.2 x
  have hspec := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    (hG.2.2.2.2.2.1 x) hzK_cont hzI_cont (fun t ht ↦ (hzK_mem t ht).1)
    (fun t ht ↦ (hzI_mem t ht).1) hctrl
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  have hQmax_nn : 0 ≤ Qmax := by
    have : 0 ≤ βBar := hII.2.2.2.2.2.1.le
    have : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
    positivity
  refine abs_sub_le_of_hasDerivAt_bound (hspec.1.1 e) (fun t ht ↦ hspec.1.2.2 t ht e)
    (fun t ht ↦ ?_) ht₁ ht₂
  have ht' : t ∈ Icc 0 G.horizon := Ioo_subset_Icc_self ht
  have hp_dist := hspec.2 t ht'
  rw [kolmogorovDrift_def]
  calc |∑ e' : SKIRState, agentStateTrajectory G x zK zI ctrl t e' *
          transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
            (ctrl t e') (zK t) (zI t) e' e|
    _ ≤ ∑ e' : SKIRState, |agentStateTrajectory G x zK zI ctrl t e' *
          transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
            (ctrl t e') (zK t) (zI t) e' e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e' : SKIRState, 1 * Qmax := by
        refine Finset.sum_le_sum fun e' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp_dist.nonneg e')]
        exact mul_le_mul (hp_dist.le_one e')
          (abs_transitionRate_le_of_bounds hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
            hβx.1 hβx.2.1 hβx.2.2 hμx.1 hμx.2 (hctrl.2 t ht' e')
            (hzK_mem t ht') (hzI_mem t ht') e' e) (abs_nonneg _) zero_le_one
    _ = 4 * Qmax := by
        rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; push_cast; ring

/-! ## Grönwall Perturbation Stability Bounds (Eqs. `(12)`--`(15)`) -/

private lemma abs_transitionRate_sub_z_le {βS βK βI Abar α zK₁ zI₁ zK₂ zI₂ : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI) (hα0 : 0 ≤ α) (hαA : α ≤ Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS βK βI 0 0 α zK₁ zI₁ e₁ e₂ -
      transitionRate βS βK βI 0 0 α zK₂ zI₂ e₁ e₂| ≤
      max βS (max βK βI) * Abar * (|zK₁ - zK₂| + |zI₁ - zI₂|) := by
  let βB := max βS (max βK βI)
  have hβB0 : 0 ≤ βB := hβS0.trans (le_max_left _ _)
  have hβS : βS ≤ βB := le_max_left _ _
  have hβK : βK ≤ βB := (le_max_left _ _).trans (le_max_right _ _)
  have hβI : βI ≤ βB := (le_max_right _ _).trans (le_max_right _ _)
  have hA0 : 0 ≤ Abar := hα0.trans hαA
  have hS_K : |βS * α * zK₁ - βS * α * zK₂| ≤ βB * Abar * |zK₁ - zK₂| := by
    rw [show βS * α * zK₁ - βS * α * zK₂ = βS * α * (zK₁ - zK₂) by ring, abs_mul, abs_mul,
      abs_of_nonneg hβS0, abs_of_nonneg hα0]
    gcongr
  have hS_I : |βS * α * zI₁ - βS * α * zI₂| ≤ βB * Abar * |zI₁ - zI₂| := by
    rw [show βS * α * zI₁ - βS * α * zI₂ = βS * α * (zI₁ - zI₂) by ring, abs_mul, abs_mul,
      abs_of_nonneg hβS0, abs_of_nonneg hα0]
    gcongr
  have hK_I : |βK * α * zI₁ - βK * α * zI₂| ≤ βB * Abar * |zI₁ - zI₂| := by
    rw [show βK * α * zI₁ - βK * α * zI₂ = βK * α * (zI₁ - zI₂) by ring, abs_mul, abs_mul,
      abs_of_nonneg hβK0, abs_of_nonneg hα0]
    gcongr
  have hI_K : |βI * α * zK₁ - βI * α * zK₂| ≤ βB * Abar * |zK₁ - zK₂| := by
    rw [show βI * α * zK₁ - βI * α * zK₂ = βI * α * (zK₁ - zK₂) by ring, abs_mul, abs_mul,
      abs_of_nonneg hβI0, abs_of_nonneg hα0]
    gcongr
  have hnnK : 0 ≤ βB * Abar * |zK₁ - zK₂| := by positivity
  have hnnI : 0 ≤ βB * Abar * |zI₁ - zI₂| := by positivity
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, sub_self, abs_zero]
  all_goals
    try linarith
  · have heq : -(βS * α * zK₁ + βS * α * zI₁) - -(βS * α * zK₂ + βS * α * zI₂) =
        -((βS * α * zK₁ - βS * α * zK₂) + (βS * α * zI₁ - βS * α * zI₂)) := by ring
    rw [heq, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  · have heq : -(βK * α * zI₁ + 0) - -(βK * α * zI₂ + 0) = -(βK * α * zI₁ - βK * α * zI₂) := by
      ring
    rw [heq, abs_neg]; linarith
  · have heq : -(βI * α * zK₁ + 0) - -(βI * α * zK₂ + 0) = -(βI * α * zK₁ - βI * α * zK₂) := by
      ring
    rw [heq, abs_neg]; linarith

private lemma abs_transitionRate_sub_mu_same {βS βK βI μK μI α zK₁ zI₁ zK₂ zI₂ : ℝ}
    (e₁ e₂ : SKIRState) :
    transitionRate βS βK βI μK μI α zK₁ zI₁ e₁ e₂ -
      transitionRate βS βK βI μK μI α zK₂ zI₂ e₁ e₂ =
      transitionRate βS βK βI 0 0 α zK₁ zI₁ e₁ e₂ -
        transitionRate βS βK βI 0 0 α zK₂ zI₂ e₁ e₂ := by
  cases e₁ <;> cases e₂ <;> simp [transitionRate_def]

private lemma abs_transitionRate_sub_alpha_le {βS βK βI μK μI βBar Abar α₁ α₂ zK zI : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar)
    (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS βK βI μK μI α₁ zK zI e₁ e₂ -
      transitionRate βS βK βI μK μI α₂ zK zI e₁ e₂| ≤
      2 * βBar * Abar * |α₁ - α₂| := by
  have hβBar0 : 0 ≤ βBar := hβS0.trans hβS
  have hA0 : 0 ≤ Abar := hzK.1.trans hzK.2
  have h1 : βS * zK ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2]
  have h2 : βS * zI ≤ 2 * βBar * Abar := by nlinarith [hzI.1, hzI.2]
  have h3 : βK * zI ≤ 2 * βBar * Abar := by nlinarith [hzI.1, hzI.2]
  have h4 : βI * zK ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2]
  have h5 : βS * (zK + zI) ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2, hzI.1, hzI.2]
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, sub_self, abs_zero]
  all_goals try positivity
  · rw [show -(βS * α₁ * zK + βS * α₁ * zI) - -(βS * α₂ * zK + βS * α₂ * zI) =
      -(βS * (zK + zI) * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 (add_nonneg hzK.1 hzI.1))]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  · rw [show βS * α₁ * zK - βS * α₂ * zK = βS * zK * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · rw [show βS * α₁ * zI - βS * α₂ * zI = βS * zI * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · rw [show -(βK * α₁ * zI + μK) - -(βK * α₂ * zI + μK) =
      -(βK * zI * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβK0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · rw [show βK * α₁ * zI - βK * α₂ * zI = βK * zI * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβK0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · rw [show βI * α₁ * zK - βI * α₂ * zK = βI * zK * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβI0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  · rw [show -(βI * α₁ * zK + μI) - -(βI * α₂ * zK + μI) =
      -(βI * zK * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβI0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

/-- Backward Grönwall perturbation bound for `hjbAgentTrajectory` (Eqs. `(14)`--`(15)` in Appendix
`\label{app:exproofdetail}`): if `|zK₁ s - zK₂ s| + |zI₁ s - zI₂ s| ≤ DZ` on `Icc 0 G.horizon`,
then `‖WithLp.toLp 2 (u₁ t) - WithLp.toLp 2 (u₂ t)‖ ≤ C * DZ` uniformly on `Icc 0 G.horizon`. -/
theorem norm_hjbAgentTrajectory_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK₁ zI₁ zK₂ zI₂ : ℝ → ℝ}
    (hzK₁_cont : ContinuousOn zK₁ (Icc 0 G.horizon))
    (hzI₁_cont : ContinuousOn zI₁ (Icc 0 G.horizon))
    (hzK₁_mem : ∀ t ∈ Icc 0 G.horizon, zK₁ t ∈ Icc 0 G.controlBound)
    (hzI₁_mem : ∀ t ∈ Icc 0 G.horizon, zI₁ t ∈ Icc 0 G.controlBound)
    (hzK₂_cont : ContinuousOn zK₂ (Icc 0 G.horizon))
    (hzI₂_cont : ContinuousOn zI₂ (Icc 0 G.horizon))
    (hzK₂_mem : ∀ t ∈ Icc 0 G.horizon, zK₂ t ∈ Icc 0 G.controlBound)
    (hzI₂_mem : ∀ t ∈ Icc 0 G.horizon, zI₂ t ∈ Icc 0 G.controlBound)
    {DZ : ℝ} (hDZ0 : 0 ≤ DZ)
    (hDZ : ∀ s ∈ Icc 0 G.horizon, |zK₁ s - zK₂ s| + |zI₁ s - zI₂ s| ≤ DZ)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) :
    ‖(WithLp.toLp 2 (hjbAgentTrajectory G x zK₁ zI₁ t) : EuclideanSpace ℝ SKIRState) -
      WithLp.toLp 2 (hjbAgentTrajectory G x zK₂ zI₂ t)‖ ≤
      (32 * βBar * G.controlBound *
        (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) *
        Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)) * DZ := by
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hx := hG.2.2.2.2.1 x
  have hβx := hII.2.2.2.2.2.2.2.2.2.2.1 x
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  let u₁ := hjbAgentTrajectory G x zK₁ zI₁
  let u₂ := hjbAgentTrajectory G x zK₂ zI₂
  have hspec₁ := hjbAgentTrajectory_spec hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem
  have hspec₂ := hjbAgentTrajectory_spec hII x hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem
  let w₁ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (u₁ s)
  let w₂ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (u₂ s)
  have hw₁_cont : ContinuousOn w₁ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₁.1)
  have hw₂_cont : ContinuousOn w₂ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₂.1)
  have hw₁_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt w₁ (hjbAgentField G x zK₁ zI₁ s (w₁ s)) s :=
    fun s hs ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₁.2.2 s hs))
  have hw₂_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt w₂ (hjbAgentField G x zK₂ zI₂ s (w₂ s)) s :=
    fun s hs ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₂.2.2 s hs))
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]
    rw [runningCostBound_def]
    have h1 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + G.controlBound) ^ 2) lamKBar :=
      le_max_of_le_right hII.2.2.1.le
    positivity
  have hUmax_nn : 0 ≤ Umax := add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  let L_HJB := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
  have hL_pos : 0 < L_HJB := by dsimp [L_HJB]; positivity
  let δ := 32 * βBar * G.controlBound * Umax * DZ
  have hδ0 : 0 ≤ δ := by positivity
  have hpert : ∀ s ∈ Ioo 0 G.horizon,
      ‖hjbAgentField G x zK₁ zI₁ s (w₂ s) - hjbAgentField G x zK₂ zI₂ s (w₂ s)‖ ≤ δ := by
    intro s hs
    have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
    have hu₂_bd : ∀ e', |u₂ s e'| ≤ Umax := fun e' ↦ by
      have h1 := abs_hjbAgentTrajectory_le hII x hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem hs' e'
      have h2 : (G.horizon - s) * Lf ≤ G.horizon * Lf :=
        mul_le_mul_of_nonneg_right (by linarith [hs'.1]) hLf_nn
      exact h1.trans (by linarith)
    have hcoord (e : SKIRState) :
        |hjbAgentField G x zK₁ zI₁ s (w₂ s) e - hjbAgentField G x zK₂ zI₂ s (w₂ s) e| ≤
          16 * βBar * G.controlBound * Umax * DZ := by
      let φ₁ := clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e
        (zK₁ s) (zI₁ s) (u₂ s)
      let φ₂ := clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e
        (zK₂ s) (zI₂ s) (u₂ s)
      have hφ₁ : φ₁ ∈ Icc 0 G.controlBound :=
        clampedOptRate_mem_Icc hG.2.1 _ _ _ _ _ _ _ _ _
      have hφ₂ : φ₂ ∈ Icc 0 G.controlBound :=
        clampedOptRate_mem_Icc hG.2.1 _ _ _ _ _ _ _ _ _
      have hopt1 : hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₁ s) (zI₁ s) (u₂ s) φ₁ ≤
          hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
            (zK₁ s) (zI₁ s) (u₂ s) φ₂ := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hG.2.1 (G.βS x) (G.βK x) (G.βI x)
          (G.μK x) (G.μI x) G.lamK G.lamI s e (zK₁ s) (zI₁ s) (u₂ s) hφ₂
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₂ - φ₁) ^ 2 := by positivity
        linarith
      have hopt2 : hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₂ s) (zI₂ s) (u₂ s) φ₂ ≤
          hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
            (zK₂ s) (zI₂ s) (u₂ s) φ₁ := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hG.2.1 (G.βS x) (G.βK x) (G.βI x)
          (G.μK x) (G.μI x) G.lamK G.lamI s e (zK₂ s) (zI₂ s) (u₂ s) hφ₁
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₁ - φ₂) ^ 2 := by positivity
        linarith
      have hpair : ∀ (φ : ℝ), φ ∈ Icc 0 G.controlBound →
          |hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
              (zK₁ s) (zI₁ s) (u₂ s) φ -
            hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
              (zK₂ s) (zI₂ s) (u₂ s) φ| ≤
            4 * βBar * G.controlBound * Umax * DZ := by
        intro φ hφ
        have hdiff :
            hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
                (zK₁ s) (zI₁ s) (u₂ s) φ -
              hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
                (zK₂ s) (zI₂ s) (u₂ s) φ =
              ∑ e' : SKIRState,
                (transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₁ s) (zI₁ s) e e' -
                  transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₂ s) (zI₂ s) e e') *
                  u₂ s e' := by
          simp only [hamiltonian_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
            ← sub_mul, abs_transitionRate_sub_mu_same]
        rw [hdiff]
        have hmaxβ : max (G.βS x) (max (G.βK x) (G.βI x)) ≤ βBar :=
          max_le hβx.1 (max_le hβx.2.1 hβx.2.2)
        calc |∑ e' : SKIRState,
                (transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₁ s) (zI₁ s) e e' -
                  transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₂ s) (zI₂ s) e e') *
                  u₂ s e'|
          _ ≤ ∑ e' : SKIRState,
                |(transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₁ s) (zI₁ s) e e' -
                  transitionRate (G.βS x) (G.βK x) (G.βI x) 0 0 φ (zK₂ s) (zI₂ s) e e') *
                  u₂ s e'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e' : SKIRState, (βBar * G.controlBound * DZ) * Umax := by
              refine Finset.sum_le_sum fun e' _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul ?_ (hu₂_bd e') (abs_nonneg _) (by positivity)
              exact (abs_transitionRate_sub_z_le hx.1 hx.2.1 hx.2.2.1 hφ.1 hφ.2 e e').trans
                (by gcongr; exact hDZ s hs')
          _ = 4 * βBar * G.controlBound * Umax * DZ := by
              rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
              push_cast; ring
      have hub1 : hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₁ s) (zI₁ s) (u₂ s) φ₁ -
          hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
            (zK₂ s) (zI₂ s) (u₂ s) φ₂ ≤ 16 * βBar * G.controlBound * Umax * DZ := by
        have h1 := (abs_le.mp (hpair φ₂ hφ₂)).2
        have hnn : 0 ≤ 12 * βBar * G.controlBound * Umax * DZ := by positivity
        linarith
      have hub2 : hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₂ s) (zI₂ s) (u₂ s) φ₂ -
          hamiltonian (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
            (zK₁ s) (zI₁ s) (u₂ s) φ₁ ≤ 16 * βBar * G.controlBound * Umax * DZ := by
        have h1 := (abs_le.mp (hpair φ₁ hφ₁)).1
        have hnn : 0 ≤ 12 * βBar * G.controlBound * Umax * DZ := by positivity
        linarith
      change |hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₁ s) (zI₁ s) (u₂ s) φ₁ -
        hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI s e
          (zK₂ s) (zI₂ s) (u₂ s) φ₂| ≤ 16 * βBar * G.controlBound * Umax * DZ
      rw [hjbDrift_def, hjbDrift_def, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hδ0, EuclideanSpace.real_norm_sq_eq]
    calc ∑ e : SKIRState,
          (hjbAgentField G x zK₁ zI₁ s (w₂ s) e - hjbAgentField G x zK₂ zI₂ s (w₂ s) e) ^ 2
      _ ≤ ∑ _e : SKIRState, (16 * βBar * G.controlBound * Umax * DZ) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (hjbAgentField G x zK₁ zI₁ s (w₂ s) e -
            hjbAgentField G x zK₂ zI₂ s (w₂ s) e), hcoord e]) (hcoord e)
      _ = 4 * (16 * βBar * G.controlBound * Umax * DZ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
      _ = δ ^ 2 := by dsimp [δ]; ring
  have hlip := lipschitzWith_hjbAgentField hII x hzK₁_mem hzI₁_mem
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := hjbAgentField G x zK₁ zI₁) (v₂ := hjbAgentField G x zK₂ zI₂) (s := fun _ ↦ univ)
    (L := L_HJB) (δ := δ) hw₁_cont hw₁_d (fun _ _ ↦ mem_univ _) hw₂_cont hw₂_d
    (fun _ _ ↦ mem_univ _) (fun s hs y _ z _ ↦ by
      have h1 := (hlip s (Ioo_subset_Icc_self hs)).norm_sub_le y z
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [L_HJB]; linarith) (norm_nonneg _)))
    hpert t ht
  have hwT : w₁ G.horizon = w₂ G.horizon := by
    ext e; exact (hspec₁.2.1 e).trans (hspec₂.2.1 e).symm
  rw [hwT, sub_self, norm_zero, gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr
  have hexp_le : Real.exp (L_HJB * (G.horizon - t)) - 1 ≤ Real.exp (L_HJB * G.horizon) := by
    have h1 : L_HJB * (G.horizon - t) ≤ L_HJB * G.horizon :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL_pos.le
    linarith [Real.exp_le_exp.mpr h1]
  have hdiv_le : δ / L_HJB ≤ δ := by
    rw [div_le_iff₀ hL_pos]
    have hL1 : (1 : ℝ) ≤ L_HJB := by
      dsimp [L_HJB]; linarith [show 0 ≤ 8 * (2 * βBar * G.controlBound ^ 2 + μBar) by positivity]
    nlinarith
  calc ‖w₁ t - w₂ t‖
    _ ≤ 0 * Real.exp (L_HJB * (G.horizon - t)) +
          δ / L_HJB * (Real.exp (L_HJB * (G.horizon - t)) - 1) := hgr
    _ = δ / L_HJB * (Real.exp (L_HJB * (G.horizon - t)) - 1) := by ring
    _ ≤ δ * Real.exp (L_HJB * G.horizon) := by
        have hnn : 0 ≤ Real.exp (L_HJB * (G.horizon - t)) - 1 := by
          have : 0 ≤ L_HJB * (G.horizon - t) := mul_nonneg hL_pos.le (sub_nonneg.mpr ht.2)
          linarith [Real.one_le_exp this]
        exact mul_le_mul hdiv_le hexp_le hnn hδ0
    _ = (32 * βBar * G.controlBound * Umax * Real.exp (L_HJB * G.horizon)) * DZ := by
        dsimp [δ]; ring

/-- Forward Grönwall perturbation bound for `agentStateTrajectory` under `clampedOptRate`
(Eqs. `(12)`--`(13)` in Appendix `\label{app:exproofdetail}`). -/
theorem norm_agentStateTrajectory_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK₁ zI₁ zK₂ zI₂ : ℝ → ℝ}
    (hzK₁_cont : ContinuousOn zK₁ (Icc 0 G.horizon))
    (hzI₁_cont : ContinuousOn zI₁ (Icc 0 G.horizon))
    (hzK₁_mem : ∀ t ∈ Icc 0 G.horizon, zK₁ t ∈ Icc 0 G.controlBound)
    (hzI₁_mem : ∀ t ∈ Icc 0 G.horizon, zI₁ t ∈ Icc 0 G.controlBound)
    (hzK₂_cont : ContinuousOn zK₂ (Icc 0 G.horizon))
    (hzI₂_cont : ContinuousOn zI₂ (Icc 0 G.horizon))
    (hzK₂_mem : ∀ t ∈ Icc 0 G.horizon, zK₂ t ∈ Icc 0 G.controlBound)
    (hzI₂_mem : ∀ t ∈ Icc 0 G.horizon, zI₂ t ∈ Icc 0 G.controlBound)
    {u₁ u₂ : ℝ → SKIRState → ℝ}
    (hu₁_cont : ∀ e, ContinuousOn (fun t ↦ u₁ t e) (Icc 0 G.horizon))
    (hu₂_cont : ∀ e, ContinuousOn (fun t ↦ u₂ t e) (Icc 0 G.horizon))
    {M : ℝ} (hM0 : 0 ≤ M) (hu₁_bd : ∀ t ∈ Icc 0 G.horizon, ∀ e, |u₁ t e| ≤ M)
    {DZ DU : ℝ} (hDZ0 : 0 ≤ DZ) (hDU0 : 0 ≤ DU)
    (hDZ : ∀ s ∈ Icc 0 G.horizon, |zK₁ s - zK₂ s| + |zI₁ s - zI₂ s| ≤ DZ)
    (hDU : ∀ s ∈ Icc 0 G.horizon,
      max (max |u₁ s .S - u₂ s .S| |u₁ s .K - u₂ s .K|) |u₁ s .I - u₂ s .I| ≤ DU)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) :
    let φ₁ : ℝ → SKIRState → ℝ := fun s e ↦
      clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e (zK₁ s) (zI₁ s) (u₁ s)
    let φ₂ : ℝ → SKIRState → ℝ := fun s e ↦
      clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e (zK₂ s) (zI₂ s) (u₂ s)
    ‖(WithLp.toLp 2 (agentStateTrajectory G x zK₁ zI₁ φ₁ t) : EuclideanSpace ℝ SKIRState) -
      WithLp.toLp 2 (agentStateTrajectory G x zK₂ zI₂ φ₂ t)‖ ≤
      (16 * (βBar * G.controlBound + 2 * βBar ^ 2 * G.controlBound * M) *
          Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)) * DZ +
        (64 * βBar ^ 2 * G.controlBound ^ 2 *
          Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)) * DU := by
  have hG := hII.1
  have hx := hG.2.2.2.2.1 x
  have hβx := hII.2.2.2.2.2.2.2.2.2.2.1 x
  have hμx := hII.2.2.2.2.2.2.2.2.2.2.2 x
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  let φ₁ : ℝ → SKIRState → ℝ := fun s e ↦
    clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e (zK₁ s) (zI₁ s) (u₁ s)
  let φ₂ : ℝ → SKIRState → ℝ := fun s e ↦
    clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e (zK₂ s) (zI₂ s) (u₂ s)
  have hφ_cont : ∀ (zK zI : ℝ → ℝ) (u : ℝ → SKIRState → ℝ),
      ContinuousOn zK (Icc 0 G.horizon) → ContinuousOn zI (Icc 0 G.horizon) →
      (∀ e, ContinuousOn (fun s ↦ u s e) (Icc 0 G.horizon)) →
      IsAdmissibleControl G (fun s e ↦
        clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e
          (zK s) (zI s) (u s)) := by
    intro zK zI u hzc1 hzc2 huc
    refine ⟨fun e ↦ ?_, fun _ _ _ ↦ clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _⟩
    have hunc : ContinuousOn (fun s ↦
        unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI s e (zK s) (zI s) (u s))
        (Icc 0 G.horizon) := by
      cases e <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K, unconstrainedOptRate_I,
        unconstrainedOptRate_R]
      · exact (continuousOn_const.add ((continuousOn_const.mul hzc1).mul
          ((huc .S).sub (huc .K)))).add
          ((continuousOn_const.mul hzc2).mul ((huc .S).sub (huc .I)))
      · exact continuousOn_const.add ((continuousOn_const.mul hzc2).mul ((huc .K).sub (huc .I)))
      · exact continuousOn_const.mul ((hG.2.2.1.add continuousOn_const).add
          ((continuousOn_const.mul hzc1).mul ((huc .I).sub (huc .K))))
      · exact continuousOn_const
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc
  have hadm₁ := hφ_cont zK₁ zI₁ u₁ hzK₁_cont hzI₁_cont hu₁_cont
  have hadm₂ := hφ_cont zK₂ zI₂ u₂ hzK₂_cont hzI₂_cont hu₂_cont
  let p₁ := agentStateTrajectory G x zK₁ zI₁ φ₁
  let p₂ := agentStateTrajectory G x zK₂ zI₂ φ₂
  have hspec₁ := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    (hG.2.2.2.2.2.1 x) hzK₁_cont hzI₁_cont (fun s hs ↦ (hzK₁_mem s hs).1)
    (fun s hs ↦ (hzI₁_mem s hs).1) hadm₁
  have hspec₂ := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    (hG.2.2.2.2.2.1 x) hzK₂_cont hzI₂_cont (fun s hs ↦ (hzK₂_mem s hs).1)
    (fun s hs ↦ (hzI₂_mem s hs).1) hadm₂
  let q₁ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (p₁ s)
  let q₂ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (p₂ s)
  let v₁ : ℝ → EuclideanSpace ℝ SKIRState → EuclideanSpace ℝ SKIRState := fun s q ↦
    WithLp.toLp 2 (kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
      (φ₁ s) (zK₁ s) (zI₁ s) q)
  let v₂ : ℝ → EuclideanSpace ℝ SKIRState → EuclideanSpace ℝ SKIRState := fun s q ↦
    WithLp.toLp 2 (kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
      (φ₂ s) (zK₂ s) (zI₂ s) q)
  have hq₁_cont : ContinuousOn q₁ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₁.1.1)
  have hq₂_cont : ContinuousOn q₂ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₂.1.1)
  have hq₁_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt q₁ (v₁ s (q₁ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₁.1.2.2 s hs))
  have hq₂_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt q₂ (v₂ s (q₂ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₂.1.2.2 s hs))
  let L_KFP := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
  have hL_pos : 0 < L_KFP := by dsimp [L_KFP]; positivity
  let C_Z := 16 * (βBar * G.controlBound + 2 * βBar ^ 2 * G.controlBound * M)
  let C_U := 64 * βBar ^ 2 * G.controlBound ^ 2
  let δ := C_Z * DZ + C_U * DU
  have hδ0 : 0 ≤ δ := by dsimp [δ, C_Z, C_U]; positivity
  have hpert : ∀ s ∈ Ioo 0 G.horizon, ‖v₁ s (q₂ s) - v₂ s (q₂ s)‖ ≤ δ := by
    intro s hs
    have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
    have hp₂_dist := hspec₂.2 s hs'
    have hcoord (e : SKIRState) :
        |v₁ s (q₂ s) e - v₂ s (q₂ s) e| ≤ (C_Z / 2) * DZ + (C_U / 2) * DU := by
      have hdiff : v₁ s (q₂ s) e - v₂ s (q₂ s) e =
          ∑ e' : SKIRState, p₂ s e' *
            (transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                (φ₁ s e') (zK₁ s) (zI₁ s) e' e -
              transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                (φ₂ s e') (zK₂ s) (zI₂ s) e' e) := by
        dsimp only [v₁, v₂, q₂]
        simp only [kolmogorovDrift_def, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hdiff]
      calc |∑ e' : SKIRState, p₂ s e' *
              (transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₁ s e') (zK₁ s) (zI₁ s) e' e -
                transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₂ s e') (zK₂ s) (zI₂ s) e' e)|
        _ ≤ ∑ e' : SKIRState, |p₂ s e' *
              (transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₁ s e') (zK₁ s) (zI₁ s) e' e -
                transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₂ s e') (zK₂ s) (zI₂ s) e' e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e' : SKIRState, ((C_Z / 8) * DZ + (C_U / 8) * DU) := by
            refine Finset.sum_le_sum fun e' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hp₂_dist.nonneg e')]
            refine (mul_le_of_le_one_left (abs_nonneg _) (hp₂_dist.le_one e')).trans ?_
            let qA := transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
              (φ₁ s e') (zK₁ s) (zI₁ s) e' e
            let qB := transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
              (φ₁ s e') (zK₂ s) (zI₂ s) e' e
            let qC := transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
              (φ₂ s e') (zK₂ s) (zI₂ s) e' e
            have hqAB : |qA - qB| ≤ βBar * G.controlBound * DZ := by
              dsimp only [qA, qB]
              rw [abs_transitionRate_sub_mu_same]
              have hmaxβ : max (G.βS x) (max (G.βK x) (G.βI x)) ≤ βBar :=
                max_le hβx.1 (max_le hβx.2.1 hβx.2.2)
              exact (abs_transitionRate_sub_z_le hx.1 hx.2.1 hx.2.2.1
                (hadm₁.2 s hs' e').1 (hadm₁.2 s hs' e').2 e' e).trans
                (by gcongr; exact hDZ s hs')
            have hφ_diff : |φ₁ s e' - φ₂ s e'| ≤
                2 * βBar * M * DZ + 4 * βBar * G.controlBound * DU := by
              have h1 := abs_clampedOptRate_sub_le_bounds hx.1 hx.2.1 hx.2.2.1
                hβx.1 hβx.2.1 hβx.2.2 hA0 hM0 G.lamI s e'
                (zK₁ := zK₁ s) (zI₁ := zI₁ s)
                (by rw [abs_of_nonneg (hzK₂_mem s hs').1]; exact (hzK₂_mem s hs').2)
                (by rw [abs_of_nonneg (hzI₂_mem s hs').1]; exact (hzI₂_mem s hs').2)
                (hu₁_bd s hs') (u₂ := u₂ s)
              have hnn1 : 0 ≤ 2 * βBar * M := by positivity
              have hnn2 : 0 ≤ 4 * βBar * G.controlBound := by positivity
              have h2 := mul_le_mul_of_nonneg_left (hDZ s hs') hnn1
              have h3 := mul_le_mul_of_nonneg_left (hDU s hs') hnn2
              linarith
            have hqBC : |qB - qC| ≤ 2 * βBar * G.controlBound * |φ₁ s e' - φ₂ s e'| :=
              abs_transitionRate_sub_alpha_le hx.1 hx.2.1 hx.2.2.1 hβx.1 hβx.2.1 hβx.2.2
                (hzK₂_mem s hs') (hzI₂_mem s hs') e' e
            have htri := abs_sub_le qA qB qC
            have hmul_φ : 2 * βBar * G.controlBound * |φ₁ s e' - φ₂ s e'| ≤
                2 * βBar * G.controlBound * (2 * βBar * M * DZ + 4 * βBar * G.controlBound * DU) :=
              mul_le_mul_of_nonneg_left hφ_diff (by positivity)
            have hnn_z : 0 ≤ βBar * G.controlBound * DZ := by positivity
            dsimp only [C_Z, C_U]
            ring_nf at hmul_φ ⊢
            linarith
        _ = (C_Z / 2) * DZ + (C_U / 2) * DU := by
            rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
            push_cast; ring
    rw [← sq_le_sq₀ (norm_nonneg _) hδ0, EuclideanSpace.real_norm_sq_eq]
    calc ∑ e : SKIRState, (v₁ s (q₂ s) e - v₂ s (q₂ s) e) ^ 2
      _ ≤ ∑ _e : SKIRState, ((C_Z / 2) * DZ + (C_U / 2) * DU) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v₁ s (q₂ s) e - v₂ s (q₂ s) e), hcoord e])
            (hcoord e)
      _ = 4 * ((C_Z / 2) * DZ + (C_U / 2) * DU) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
      _ = δ ^ 2 := by dsimp [δ]; ring
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  have hQmax0 : 0 ≤ Qmax := by positivity
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := v₁) (v₂ := v₂) (s := fun _ ↦ ODE.boxCube SKIRState 0 1)
    (L := L_KFP) (δ := δ) hq₁_cont hq₁_d
    (fun s hs e ↦ ⟨(hspec₁.2 s (Ioo_subset_Icc_self hs)).nonneg e,
      (hspec₁.2 s (Ioo_subset_Icc_self hs)).le_one e⟩)
    hq₂_cont hq₂_d
    (fun s hs e ↦ ⟨(hspec₂.2 s (Ioo_subset_Icc_self hs)).nonneg e,
      (hspec₂.2 s (Ioo_subset_Icc_self hs)).le_one e⟩)
    (fun s hs a _ b _ ↦ by
      have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
      have hcoord (e : SKIRState) : |v₁ s a e - v₁ s b e| ≤ 4 * Qmax * ‖a - b‖ := by
        have hdiff : v₁ s a e - v₁ s b e =
            ∑ e' : SKIRState, (a e' - b e') *
              transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                (φ₁ s e') (zK₁ s) (zI₁ s) e' e := by
          simp only [v₁, kolmogorovDrift_def, ← Finset.sum_sub_distrib, ← sub_mul]
        rw [hdiff]
        calc |∑ e' : SKIRState, (a e' - b e') *
                transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₁ s e') (zK₁ s) (zI₁ s) e' e|
          _ ≤ ∑ e' : SKIRState, |(a e' - b e') *
                transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
                  (φ₁ s e') (zK₁ s) (zI₁ s) e' e| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e' : SKIRState, ‖a - b‖ * Qmax := by
              refine Finset.sum_le_sum fun e' _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul ?_
                (abs_transitionRate_le_of_bounds hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
                  hβx.1 hβx.2.1 hβx.2.2 hμx.1 hμx.2 (hadm₁.2 s hs' e')
                  (hzK₁_mem s hs') (hzI₁_mem s hs') e' e)
                (abs_nonneg _) (norm_nonneg _)
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) e'
          _ = 4 * Qmax * ‖a - b‖ := by
              rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
              push_cast; ring
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg _)), mul_pow,
        EuclideanSpace.real_norm_sq_eq]
      calc ∑ e : SKIRState, (v₁ s a e - v₁ s b e) ^ 2
        _ ≤ ∑ _e : SKIRState, (4 * Qmax * ‖a - b‖) ^ 2 := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (v₁ s a e - v₁ s b e), hcoord e]) (hcoord e)
        _ = 4 * (4 * Qmax * ‖a - b‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
        _ ≤ L_KFP ^ 2 * ‖a - b‖ ^ 2 := by
            have hle : 8 * Qmax ≤ L_KFP := by dsimp [L_KFP, Qmax]; linarith
            nlinarith [sq_nonneg (Qmax * ‖a - b‖), sq_nonneg ‖a - b‖])
    hpert t ht
  have hq0 : q₁ 0 = q₂ 0 := by
    ext e; exact (hspec₁.1.2.1 e).trans (hspec₂.1.2.1 e).symm
  rw [hq0, sub_self, norm_zero, gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr
  have hexp_le : Real.exp (L_KFP * (t - 0)) - 1 ≤ Real.exp (L_KFP * G.horizon) := by
    have h1 : L_KFP * (t - 0) ≤ L_KFP * G.horizon :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL_pos.le
    linarith [Real.exp_le_exp.mpr h1]
  have hdiv_le : δ / L_KFP ≤ δ := by
    rw [div_le_iff₀ hL_pos]
    have hL1 : (1 : ℝ) ≤ L_KFP := by
      dsimp [L_KFP]; linarith [show 0 ≤ 8 * (2 * βBar * G.controlBound ^ 2 + μBar) by positivity]
    nlinarith
  calc ‖q₁ t - q₂ t‖
    _ ≤ 0 * Real.exp (L_KFP * (t - 0)) + δ / L_KFP * (Real.exp (L_KFP * (t - 0)) - 1) := hgr
    _ = δ / L_KFP * (Real.exp (L_KFP * (t - 0)) - 1) := by ring
    _ ≤ δ * Real.exp (L_KFP * G.horizon) := by
        have hnn : 0 ≤ Real.exp (L_KFP * (t - 0)) - 1 := by
          have : 0 ≤ L_KFP * (t - 0) := mul_nonneg hL_pos.le (sub_nonneg.mpr ht.1)
          linarith [Real.one_le_exp this]
        exact mul_le_mul hdiv_le hexp_le hnn hδ0
    _ = (C_Z * Real.exp (L_KFP * G.horizon)) * DZ + (C_U * Real.exp (L_KFP * G.horizon)) * DU := by
        dsimp [δ]; ring

end Papers.arxiv_2503_09107
