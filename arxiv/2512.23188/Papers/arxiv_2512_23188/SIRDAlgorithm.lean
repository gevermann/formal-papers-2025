module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2512_23188.SIRDVerification
public import Papers.arxiv_2512_23188.DiscreteAlgorithm

import Mathlib.Tactic.FinCases

/-!
# Discrete SIRD Euler Algorithm, Fixed-Point Termination, and Mortality Comparison Metrics

Euler discretization of the forward-backward SIRD mean-field ODE system with terminal mortality
cost `u_T^k(D) = D^k`, discrete optimal box-projected controls, simplex preservation and
nonnegativity under CFL bounds, abstract contraction and finite `while`-loop termination,
positive-mortality sweep and fixed-point witnesses, and SIRD mortality/infection comparison
metrics for Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı,
*Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease
Control* (`arXiv:2512.23188`, Main text lines 334--345; SI Section 3, lines 671--698; SI Section 6,
lines 955, 958).

## Main declarations

* `sirdDiscreteAggregateZ`, `sirdUnclippedDiscreteAlphaS`, `sirdUnclippedDiscreteNu`,
  `sirdDiscreteOptAlphaS`, `sirdDiscreteOptAlpha`, `sirdDiscreteOptNuBounded`: discrete SIRD
  aggregate infection pressure and box-projected optimal controls.
* `eulerForwardSIRDStep`, `eulerForwardSIRDSweep`, `eulerBackwardSIRDStep`,
  `eulerBackwardSIRDSweep`, `eulerForwardSIRDSweep_mem_massSimplex`,
  `eulerBackwardSIRDSweep_nonneg`, `eulerBackwardSIRDSweep_le`: four-compartment forward/backward
  Euler sweeps with terminal condition `sirdTerminalValue P k`, simplex preservation, and bounds.
* `DiscreteSIRDState`, `algoVaccSIRDStep`, `existsUnique_fixedPoint_algoVaccSIRD`,
  `algoVaccSIRD_finite_termination`: discrete SIRD sweep operator, Banach convergence, and finite
  `while`-loop termination.
* `witness_calibrated_discreteSIRDSweep`, `exists_discrete_algoVaccSIRD_fixedPoint`: calibrated
  and positive-mortality discrete SIRD fixed-point witnesses.
* `deceasedEndDiff`, `discreteDeceasedEndDiff`, `mortalityGroupDisparity`,
  `discreteMortalityGroupDisparity`, `sirdInfectionPeakDiff`, `discreteSIRDInfectionPeakDiff`,
  `sirdInfectionGroupDisparity`, `discreteSIRDInfectionGroupDisparity`,
  `witness_sird_analysis_metrics`: SIRD mortality and infection comparison metrics.

## Source correspondence

* Main text Numerical Algorithm & Experiment Metrics (lines 334--345) of `arXiv:2512.23188`:
  `sirdInfectionPeakDiff`, `sirdInfectionGroupDisparity`, `deceasedEndDiff`,
  `mortalityGroupDisparity`, and discrete grid counterparts.
* SI Section 3 (`\label{subsec:alg}`, lines 671--698) & SI Section 6
  (lines 955, 958: SIRD extension of `\label{algo:vacc}`) & Assumption `\label{assu:fbode}` (with
  `\bar{\lambda} <= 1`) of `arXiv:2512.23188`: `eulerForwardSIRDSweep`, `eulerBackwardSIRDSweep`,
  `algoVaccSIRDStep`, `existsUnique_fixedPoint_algoVaccSIRD`, `algoVaccSIRD_finite_termination`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Discrete SIRD Pressure, Optimal Controls, and Forward/Backward Euler Sweeps -/

/-- Discrete weighted infected-socialization aggregate `Z_n^k` at grid step `n` for SIRD. -/
def sirdDiscreteAggregateZ (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (dt : ℝ) (p : PopulationGroup → ℕ → SIRDStateVec) (k : PopulationGroup) (n : ℕ) : ℝ :=
  ∑ l : PopulationGroup,
    P.base.w k l * desiredSocialization P.base lam l .I (gridTime dt n) * p l n .I * P.base.m l
lemma sirdDiscreteAggregateZ_def (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (dt : ℝ) (p : PopulationGroup → ℕ → SIRDStateVec) (k : PopulationGroup) (n : ℕ) :
    sirdDiscreteAggregateZ P lam dt p k n = ∑ l : PopulationGroup,
      P.base.w k l * desiredSocialization P.base lam l .I (gridTime dt n) * p l n .I *
        P.base.m l := by rfl
/-- Applied formula for `sirdDiscreteAggregateZ`. -/
@[simp, grind =] theorem sirdDiscreteAggregateZ_apply (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ)
    (p : PopulationGroup → ℕ → SIRDStateVec) (k : PopulationGroup) (n : ℕ) :
    sirdDiscreteAggregateZ P lam dt p k n = ∑ l : PopulationGroup,
      P.base.w k l * desiredSocialization P.base lam l .I (gridTime dt n) * p l n .I *
        P.base.m l := by rfl

/-- Nonnegativity of `sirdDiscreteAggregateZ` when infected masses are nonnegative. -/
theorem sirdDiscreteAggregateZ_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T dt : ℝ} (hlam : IsContinuousPolicy lam T)
    {p : PopulationGroup → ℕ → SIRDStateVec} (k : PopulationGroup) {n : ℕ}
    (hn : gridTime dt n ∈ Icc 0 T) (hp : ∀ l, 0 ≤ p l n .I) :
    0 ≤ sirdDiscreteAggregateZ P lam dt p k n :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (hP.base_admissible.w_nonneg k l)
    (desiredSocialization_mem_Icc hP.base_admissible hlam l .I hn).1) (hp l))
    (hP.base_admissible.m_nonneg l)

/-- Upper bound `sirdDiscreteAggregateZ ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem sirdDiscreteAggregateZ_le_one {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T dt : ℝ} (hlam : IsContinuousPolicy lam T)
    {p : PopulationGroup → ℕ → SIRDStateVec} (k : PopulationGroup) {n : ℕ}
    (hn : gridTime dt n ∈ Icc 0 T) (hp : ∀ l, p l n ∈ ODE.massSimplex SIRDState 1) :
    sirdDiscreteAggregateZ P lam dt p k n ≤ 1 := by
  rw [sirdDiscreteAggregateZ_apply, ← hP.base_admissible.sum_m_eq_one]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hd := desiredSocialization_mem_Icc hP.base_admissible hlam l .I hn
  have hw := (mul_le_mul (hP.base_admissible.w_le_one k l) hd.2 hd.1 zero_le_one).trans_eq
    (mul_one _)
  have hp' := (mul_le_mul hw (ODE.coord_le_of_mem_massSimplex (hp l) .I) ((hp l).1 .I)
    zero_le_one).trans_eq (mul_one _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' (hP.base_admissible.m_nonneg l)

section SIRDDiscreteControls
variable (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)

/-- Unclipped discrete optimal susceptible SIRD socialization formula at `(t, z, u)`. -/
noncomputable def sirdUnclippedDiscreteAlphaS (t z : ℝ) (u : SIRDStateVec) : ℝ :=
  desiredSocialization P.base lam k .S t + P.base.beta k * z * (u .S - u .I) / (2 * P.base.cLam k)
lemma sirdUnclippedDiscreteAlphaS_def (t z : ℝ) (u : SIRDStateVec) :
    sirdUnclippedDiscreteAlphaS P lam k t z u = desiredSocialization P.base lam k .S t +
      P.base.beta k * z * (u .S - u .I) / (2 * P.base.cLam k) := by rfl

/-- Unclipped discrete optimal SIRD vaccination formula at `u`. -/
noncomputable def sirdUnclippedDiscreteNu (u : SIRDStateVec) : ℝ :=
  P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k)
lemma sirdUnclippedDiscreteNu_def (u : SIRDStateVec) :
    sirdUnclippedDiscreteNu P k u = P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k) := by rfl

/-- Box-projected discrete optimal SIRD susceptible socialization in `[0, 1]`. -/
noncomputable def sirdDiscreteOptAlphaS (t z : ℝ) (u : SIRDStateVec) : ℝ :=
  Dynamics.quadControlMinimizer zero_le_one (P.base.cLam k)
    (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
      P.base.beta k * z * (u .S - u .I))
lemma sirdDiscreteOptAlphaS_def (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlphaS P lam k t z u = Dynamics.quadControlMinimizer zero_le_one
      (P.base.cLam k) (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
        P.base.beta k * z * (u .S - u .I)) := by rfl
/-- Applied formula for `sirdDiscreteOptAlphaS`. -/
@[simp, grind =] theorem sirdDiscreteOptAlphaS_apply (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlphaS P lam k t z u = Dynamics.quadControlMinimizer zero_le_one
      (P.base.cLam k) (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
        P.base.beta k * z * (u .S - u .I)) := by rfl
/-- Box-projected `sirdDiscreteOptAlphaS` always belongs to `[0, 1]`. -/
theorem sirdDiscreteOptAlphaS_mem_Icc (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1 :=
  Dynamics.quadControlMinimizer_mem_Icc zero_le_one _ _
/-- Agreement between `sirdDiscreteOptAlphaS` and `sirdOptAlphaS`. -/
theorem sirdDiscreteOptAlphaS_eq_sirdOptAlphaS (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlphaS P lam k t z u = sirdOptAlphaS P lam k t z u := by
  rw [sirdDiscreteOptAlphaS_apply, sirdOptAlphaS_def]

/-- Box-projected discrete optimal SIRD socialization for `e ∈ {S, I, R}` in `[0, 1]`. -/
noncomputable def sirdDiscreteOptAlpha (t z : ℝ) (u : SIRDStateVec) (e : SIRState) : ℝ :=
  if e = .S then sirdDiscreteOptAlphaS P lam k t z u else desiredSocialization P.base lam k e t
lemma sirdDiscreteOptAlpha_def (t z : ℝ) (u : SIRDStateVec) (e : SIRState) :
    sirdDiscreteOptAlpha P lam k t z u e =
      if e = .S then sirdDiscreteOptAlphaS P lam k t z u
      else desiredSocialization P.base lam k e t := by rfl
/-- Susceptible component of `sirdDiscreteOptAlpha`. -/
@[simp, grind =] theorem sirdDiscreteOptAlpha_S (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlpha P lam k t z u .S = sirdDiscreteOptAlphaS P lam k t z u := by rfl
/-- Infected component of `sirdDiscreteOptAlpha`. -/
@[simp, grind =] theorem sirdDiscreteOptAlpha_I (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlpha P lam k t z u .I = desiredSocialization P.base lam k .I t := by
  simp [sirdDiscreteOptAlpha]
/-- Recovered component of `sirdDiscreteOptAlpha`. -/
@[simp, grind =] theorem sirdDiscreteOptAlpha_R (t z : ℝ) (u : SIRDStateVec) :
    sirdDiscreteOptAlpha P lam k t z u .R = desiredSocialization P.base lam k .R t := by
  simp [sirdDiscreteOptAlpha]

/-- Box-projected discrete optimal SIRD vaccination rate in `[0, V]`. -/
noncomputable def sirdDiscreteOptNuBounded {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) : ℝ :=
  Dynamics.quadControlMinimizer hV (P.base.cNu k) (P.base.kappa k * (u .S - u .R))
lemma sirdDiscreteOptNuBounded_def {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) :
    sirdDiscreteOptNuBounded P k hV u =
      Dynamics.quadControlMinimizer hV (P.base.cNu k) (P.base.kappa k * (u .S - u .R)) := by rfl
/-- Applied formula for `sirdDiscreteOptNuBounded`. -/
@[simp, grind =] theorem sirdDiscreteOptNuBounded_apply {V : ℝ} (hV : 0 ≤ V)
    (u : SIRDStateVec) : sirdDiscreteOptNuBounded P k hV u =
      Dynamics.quadControlMinimizer hV (P.base.cNu k) (P.base.kappa k * (u .S - u .R)) := by rfl
/-- Box-projected `sirdDiscreteOptNuBounded` always belongs to `[0, V]`. -/
theorem sirdDiscreteOptNuBounded_mem_Icc {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) :
    sirdDiscreteOptNuBounded P k hV u ∈ Icc (0 : ℝ) V :=
  Dynamics.quadControlMinimizer_mem_Icc hV _ _
/-- Agreement between `sirdDiscreteOptNuBounded` and `sirdOptNuBounded`. -/
theorem sirdDiscreteOptNuBounded_eq_sirdOptNuBounded {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) :
    sirdDiscreteOptNuBounded P k hV u = sirdOptNuBounded P k hV u := by
  rw [sirdDiscreteOptNuBounded_apply, sirdOptNuBounded_def]

end SIRDDiscreteControls

private lemma sirdQuadMin_eq_of_mem {V c a v : ℝ} (hV : 0 ≤ V) (hc : 0 < c)
    (heq : a = 2 * c * v) (hm : v ∈ Icc (0 : ℝ) V) :
    Dynamics.quadControlMinimizer hV c a = v := by
  have hm' : a ∈ Icc (2 * c * 0) (2 * c * V) :=
    heq ▸ ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  rw [Dynamics.quadControlMinimizer_eq_div_of_mem hV hc hm', heq,
    mul_div_cancel_left₀ _ (by linarith)]

/-- When `sirdUnclippedDiscreteAlphaS` lies in `[0, 1]`, `sirdDiscreteOptAlphaS` agrees. -/
theorem sirdDiscreteOptAlphaS_eq_unclipped {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (t z : ℝ)
    (u : SIRDStateVec)
    (hm : sirdUnclippedDiscreteAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1) :
    sirdDiscreteOptAlphaS P lam k t z u = sirdUnclippedDiscreteAlphaS P lam k t z u :=
  sirdQuadMin_eq_of_mem zero_le_one (hP.base_admissible.cLam_pos k)
    (by have := (hP.base_admissible.cLam_pos k).ne'
        rw [sirdUnclippedDiscreteAlphaS_def]; field_simp) hm

/-- Every state component of `sirdDiscreteOptAlpha` lies in `[0, 1]` on `[0, T]`. -/
theorem sirdDiscreteOptAlpha_mem_Icc {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ) (u : SIRDStateVec)
    (e : SIRState) : sirdDiscreteOptAlpha P lam k t z u e ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact sirdDiscreteOptAlphaS_mem_Icc P lam k t z u
  · simpa only [sirdDiscreteOptAlpha_I] using
      desiredSocialization_mem_Icc hP.base_admissible hlam k .I ht
  · simpa only [sirdDiscreteOptAlpha_R] using
      desiredSocialization_mem_Icc hP.base_admissible hlam k .R ht

/-- When `sirdUnclippedDiscreteNu` lies in `[0, V]`, `sirdDiscreteOptNuBounded` agrees. -/
theorem sirdDiscreteOptNuBounded_eq_unclipped {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec)
    (hm : sirdUnclippedDiscreteNu P k u ∈ Icc (0 : ℝ) V) :
    sirdDiscreteOptNuBounded P k hV u = sirdUnclippedDiscreteNu P k u :=
  sirdQuadMin_eq_of_mem hV (hP.base_admissible.cNu_pos k)
    (by have := (hP.base_admissible.cNu_pos k).ne'
        rw [sirdUnclippedDiscreteNu_def]; field_simp) hm

section SIRDEulerSteps
variable (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
  (dt t z alphaS nu : ℝ)

/-- Explicit forward Euler SIRD state-distribution update step for group `k`. -/
noncomputable def eulerForwardSIRDStep (p : SIRDStateVec) : SIRDStateVec :=
  p + dt • controlledSIRDDrift P k z alphaS nu p
lemma eulerForwardSIRDStep_def (p : SIRDStateVec) :
    eulerForwardSIRDStep P k dt z alphaS nu p =
      p + dt • controlledSIRDDrift P k z alphaS nu p := by rfl
/-- Coordinatewise application of `eulerForwardSIRDStep`. -/
theorem eulerForwardSIRDStep_apply (p : SIRDStateVec) (e : SIRDState) :
    eulerForwardSIRDStep P k dt z alphaS nu p e =
      p e + dt * controlledSIRDDrift P k z alphaS nu p e := by rfl
/-- Susceptible coordinate of `eulerForwardSIRDStep`. -/
@[simp, grind =] theorem eulerForwardSIRDStep_S (p : SIRDStateVec) :
    eulerForwardSIRDStep P k dt z alphaS nu p .S = p .S + dt *
      (-(P.base.beta k * alphaS * z) * p .S - P.base.kappa k * nu * p .S + P.base.eta k * p .R) :=
  by simp only [eulerForwardSIRDStep_apply, controlledSIRDDrift_apply]
/-- Infected coordinate of `eulerForwardSIRDStep`. -/
@[simp, grind =] theorem eulerForwardSIRDStep_I (p : SIRDStateVec) :
    eulerForwardSIRDStep P k dt z alphaS nu p .I =
      p .I + dt * (P.base.beta k * alphaS * z * p .S - P.base.gamma k * p .I) := by
  simp only [eulerForwardSIRDStep_apply, controlledSIRDDrift_apply]
/-- Recovered coordinate of `eulerForwardSIRDStep`. -/
@[simp, grind =] theorem eulerForwardSIRDStep_R (p : SIRDStateVec) :
    eulerForwardSIRDStep P k dt z alphaS nu p .R = p .R + dt *
      ((1 - P.rho k) * P.base.gamma k * p .I + P.base.kappa k * nu * p .S -
        P.base.eta k * p .R) := by
  simp only [eulerForwardSIRDStep_apply, controlledSIRDDrift_apply]
/-- Deceased coordinate of `eulerForwardSIRDStep`. -/
@[simp, grind =] theorem eulerForwardSIRDStep_D (p : SIRDStateVec) :
    eulerForwardSIRDStep P k dt z alphaS nu p .D =
      p .D + dt * (P.rho k * P.base.gamma k * p .I) := by
  simp only [eulerForwardSIRDStep_apply, controlledSIRDDrift_apply]

/-- Exact probability mass conservation for a single forward Euler SIRD step. -/
theorem sum_eulerForwardSIRDStep (p : SIRDStateVec) :
    ∑ e : SIRDState, eulerForwardSIRDStep P k dt z alphaS nu p e = ∑ e : SIRDState, p e := by
  simp only [sum_SIRDState, eulerForwardSIRDStep_S, eulerForwardSIRDStep_I,
    eulerForwardSIRDStep_R, eulerForwardSIRDStep_D]
  ring

/-- Explicit backward Euler SIRD HJB value-function update step for group `k`. -/
noncomputable def eulerBackwardSIRDStep (uNext : SIRDStateVec) : SIRDStateVec :=
  WithLp.toLp 2 fun e ↦ uNext e + dt *
    (∑ e' : SIRDState, controlledSIRDGenerator P k z alphaS nu e e' * uNext e' +
      sirdRunningCost P lam k t e
        (match e with
          | .S => alphaS
          | .I => desiredSocialization P.base lam k .I t
          | .R => desiredSocialization P.base lam k .R t
          | .D => 0) nu)
lemma eulerBackwardSIRDStep_def (uNext : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext = WithLp.toLp 2 fun e ↦ uNext e + dt *
      (∑ e' : SIRDState, controlledSIRDGenerator P k z alphaS nu e e' * uNext e' +
        sirdRunningCost P lam k t e
          (match e with
            | .S => alphaS
            | .I => desiredSocialization P.base lam k .I t
            | .R => desiredSocialization P.base lam k .R t
            | .D => 0) nu) := by rfl
/-- Susceptible coordinate of `eulerBackwardSIRDStep`. -/
@[simp, grind =] theorem eulerBackwardSIRDStep_S (uNext : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext .S = uNext .S + dt *
      (P.base.beta k * alphaS * z * (uNext .I - uNext .S) +
        P.base.kappa k * nu * (uNext .R - uNext .S) +
        P.base.cLam k * (desiredSocialization P.base lam k .S t - alphaS) ^ 2 +
        P.base.cNu k * nu ^ 2) := by
  simp only [eulerBackwardSIRDStep, PiLp.toLp_apply, sum_SIRDState, controlledSIRDGenerator_apply,
    sirdRunningCost_apply, runningCost_S]
  ring
/-- Infected coordinate of `eulerBackwardSIRDStep`. -/
@[simp, grind =] theorem eulerBackwardSIRDStep_I (uNext : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext .I = uNext .I + dt *
      ((1 - P.rho k) * P.base.gamma k * (uNext .R - uNext .I) +
        P.rho k * P.base.gamma k * (uNext .D - uNext .I) + P.base.cI k) := by
  simp only [eulerBackwardSIRDStep, PiLp.toLp_apply, sum_SIRDState, controlledSIRDGenerator_apply,
    sirdRunningCost_apply, runningCost_I, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  ring
/-- Recovered coordinate of `eulerBackwardSIRDStep`. -/
@[simp, grind =] theorem eulerBackwardSIRDStep_R (uNext : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext .R =
      uNext .R + dt * (P.base.eta k * (uNext .S - uNext .R)) := by
  simp only [eulerBackwardSIRDStep, PiLp.toLp_apply, sum_SIRDState, controlledSIRDGenerator_apply,
    sirdRunningCost_apply, runningCost_R, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  ring
/-- Deceased coordinate of `eulerBackwardSIRDStep` remains constant. -/
@[simp, grind =] theorem eulerBackwardSIRDStep_D (uNext : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext .D = uNext .D := by
  simp only [eulerBackwardSIRDStep, PiLp.toLp_apply, sum_SIRDState, controlledSIRDGenerator_apply,
    sirdRunningCost_apply]
  ring

end SIRDEulerSteps

/-- Simplex preservation of `eulerForwardSIRDStep` under admissible parameters and CFL bounds. -/
theorem eulerForwardSIRDStep_mem_massSimplex {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {dt z alphaS nu : ℝ} (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS)
    (hnu : 0 ≤ nu) {p : SIRDStateVec} (hp : p ∈ ODE.massSimplex SIRDState 1)
    (hcfl : dt * (P.base.beta k * alphaS * z + P.base.kappa k * nu) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1) :
    eulerForwardSIRDStep P k dt z alphaS nu p ∈ ODE.massSimplex SIRDState 1 := by
  refine ⟨fun e ↦ ?_, (sum_eulerForwardSIRDStep P k dt z alphaS nu p).trans hp.2⟩
  cases e
  · rw [eulerForwardSIRDStep_S]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.1) (hp.1 .S),
      mul_nonneg hdt (mul_nonneg (hP.base_admissible.eta_nonneg k) (hp.1 .R))]
  · rw [eulerForwardSIRDStep_I]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.1) (hp.1 .I), mul_nonneg hdt
      (mul_nonneg (mul_nonneg (mul_nonneg (hP.base_admissible.beta_nonneg k) ha) hz) (hp.1 .S))]
  · rw [eulerForwardSIRDStep_R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.2) (hp.1 .R), mul_nonneg hdt
      (mul_nonneg (mul_nonneg (hP.one_sub_rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
        (hp.1 .I)),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.base_admissible.kappa_nonneg k) hnu) (hp.1 .S))]
  · rw [eulerForwardSIRDStep_D]
    nlinarith [hp.1 .D, mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.rho_nonneg k)
      (hP.base_admissible.gamma_nonneg k)) (hp.1 .I))]

/-- Forward Euler SIRD sweep iterating from initial state `P.p0SIRD k` across `n : Fin (N + 1)`.
-/
noncomputable def eulerForwardSIRDSweep (N : ℕ) (P : SIRDParams) (k : PopulationGroup)
    (dt : ℝ) (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : SIRDStateVec :=
  Nat.rec (P.p0SIRD k) (fun m prev ↦ if hm : m < N + 1 then
    eulerForwardSIRDStep P k dt (z ⟨m, hm⟩) (alphaS ⟨m, hm⟩) (nu ⟨m, hm⟩) prev else 0) n.1
lemma eulerForwardSIRDSweep_def (N : ℕ) (P : SIRDParams) (k : PopulationGroup)
    (dt : ℝ) (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    eulerForwardSIRDSweep N P k dt z alphaS nu n =
      Nat.rec (P.p0SIRD k) (fun m prev ↦ if hm : m < N + 1 then
        eulerForwardSIRDStep P k dt (z ⟨m, hm⟩) (alphaS ⟨m, hm⟩) (nu ⟨m, hm⟩) prev else 0) n.1 :=
  by rfl
/-- Initial condition `n = 0` of `eulerForwardSIRDSweep`. -/
@[simp, grind =] theorem eulerForwardSIRDSweep_zero (N : ℕ) (P : SIRDParams)
    (k : PopulationGroup) (dt : ℝ) (z alphaS nu : Fin (N + 1) → ℝ) :
    eulerForwardSIRDSweep N P k dt z alphaS nu 0 = P.p0SIRD k := by rfl
/-- Step recurrence `n + 1` of `eulerForwardSIRDSweep`. -/
theorem eulerForwardSIRDSweep_succ (N : ℕ) (P : SIRDParams) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) {n : ℕ} (hn : n < N) :
    eulerForwardSIRDSweep N P k dt z alphaS nu ⟨n + 1, by omega⟩ = eulerForwardSIRDStep P k dt
      (z ⟨n, by omega⟩) (alphaS ⟨n, by omega⟩) (nu ⟨n, by omega⟩)
      (eulerForwardSIRDSweep N P k dt z alphaS nu ⟨n, by omega⟩) := by
  rw [eulerForwardSIRDSweep_def, eulerForwardSIRDSweep_def]
  change (if hm : n < N + 1 then _ else 0) = _
  split_ifs with hm; exacts [rfl, by omega]

/-- Forward Euler SIRD sweep preserves `ODE.massSimplex SIRDState 1` at every grid point `n`. -/
theorem eulerForwardSIRDSweep_mem_massSimplex {N : ℕ} {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (k : PopulationGroup) {dt : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n)
    (hcfl : ∀ n, dt * (P.base.beta k * alphaS n * z n + P.base.kappa k * nu n) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1) (n : Fin (N + 1)) :
    eulerForwardSIRDSweep N P k dt z alphaS nu n ∈ ODE.massSimplex SIRDState 1 := by
  rcases n with ⟨m, hm⟩
  induction m with
  | zero => simpa only [Fin.zero_eta, eulerForwardSIRDSweep_zero] using hP.p0SIRD_mem k
  | succ m ih =>
      rw [eulerForwardSIRDSweep_succ N P k dt z alphaS nu (Nat.succ_lt_succ_iff.mp hm)]
      exact eulerForwardSIRDStep_mem_massSimplex hP k hdt (hz ⟨m, by omega⟩) (ha ⟨m, by omega⟩)
        (hnu ⟨m, by omega⟩) (ih (by omega)) (hcfl ⟨m, by omega⟩)

/-- Coordinatewise monotonicity of `eulerBackwardSIRDStep` in `uNext` under the CFL condition. -/
theorem eulerBackwardSIRDStep_mono {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.base.beta k * alphaS * z + P.base.kappa k * nu) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1)
    {u₁ u₂ : SIRDStateVec} (hle : ∀ e, u₁ e ≤ u₂ e) (e : SIRDState) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu u₁ e ≤
      eulerBackwardSIRDStep P lam k dt t z alphaS nu u₂ e := by
  cases e
  · rw [eulerBackwardSIRDStep_S, eulerBackwardSIRDStep_S]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.1) (sub_nonneg.mpr (hle .S)),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (mul_nonneg (hP.base_admissible.beta_nonneg k) ha) hz)
        (sub_nonneg.mpr (hle .I))),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.base_admissible.kappa_nonneg k) hnu)
        (sub_nonneg.mpr (hle .R)))]
  · rw [eulerBackwardSIRDStep_I, eulerBackwardSIRDStep_I]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.1) (sub_nonneg.mpr (hle .I)),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.one_sub_rho_nonneg k)
        (hP.base_admissible.gamma_nonneg k)) (sub_nonneg.mpr (hle .R))),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.rho_nonneg k)
        (hP.base_admissible.gamma_nonneg k)) (sub_nonneg.mpr (hle .D)))]
  · rw [eulerBackwardSIRDStep_R, eulerBackwardSIRDStep_R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.2) (sub_nonneg.mpr (hle .R)),
      mul_nonneg hdt (mul_nonneg (hP.base_admissible.eta_nonneg k) (sub_nonneg.mpr (hle .S)))]
  · rw [eulerBackwardSIRDStep_D, eulerBackwardSIRDStep_D]; exact hle .D

/-- Nonnegativity preservation of `eulerBackwardSIRDStep` under the CFL condition. -/
theorem eulerBackwardSIRDStep_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.base.beta k * alphaS * z + P.base.kappa k * nu) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1)
    {uNext : SIRDStateVec} (hu : ∀ e, 0 ≤ uNext e) (e : SIRDState) :
    0 ≤ eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext e := by
  refine le_trans ?_ (eulerBackwardSIRDStep_mono hP lam k hdt hz ha hnu hcfl (u₁ := 0) hu e)
  cases e
  · rw [eulerBackwardSIRDStep_S]; simp only [PiLp.zero_apply, sub_zero, mul_zero, zero_add]
    exact mul_nonneg hdt (add_nonneg
      (mul_nonneg (hP.base_admissible.cLam_pos k).le (sq_nonneg _))
      (mul_nonneg (hP.base_admissible.cNu_pos k).le (sq_nonneg _)))
  · rw [eulerBackwardSIRDStep_I]
    simp [mul_nonneg hdt (hP.base_admissible.cI_nonneg k)]
  · rw [eulerBackwardSIRDStep_R]; simp
  · rw [eulerBackwardSIRDStep_D]; simp

/-- Upper bound for a single `eulerBackwardSIRDStep` in terms of `M` and the running cost. -/
theorem eulerBackwardSIRDStep_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu M : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.base.beta k * alphaS * z + P.base.kappa k * nu) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1)
    {uNext : SIRDStateVec} (hu : ∀ e, uNext e ≤ M) (e : SIRDState) :
    eulerBackwardSIRDStep P lam k dt t z alphaS nu uNext e ≤
      M + dt * max (sirdRunningCost P lam k t .S alphaS nu) (P.base.cI k) := by
  refine (eulerBackwardSIRDStep_mono hP lam k hdt hz ha hnu hcfl
    (u₂ := WithLp.toLp 2 fun _ ↦ M) hu e).trans ?_
  have hmax : 0 ≤ max (sirdRunningCost P lam k t .S alphaS nu) (P.base.cI k) :=
    le_max_of_le_right (hP.base_admissible.cI_nonneg k)
  cases e
  · rw [eulerBackwardSIRDStep_S]; simp only [sub_self, mul_zero, add_zero, zero_add]
    have hS : sirdRunningCost P lam k t .S alphaS nu =
        P.base.cLam k * (desiredSocialization P.base lam k .S t - alphaS) ^ 2 +
          P.base.cNu k * nu ^ 2 := by simp [sirdRunningCost_apply, runningCost_S]
    nlinarith [mul_le_mul_of_nonneg_left
      (le_max_left (sirdRunningCost P lam k t .S alphaS nu) (P.base.cI k)) hdt]
  · rw [eulerBackwardSIRDStep_I]; simp only [sub_self, mul_zero, add_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left
      (le_max_right (sirdRunningCost P lam k t .S alphaS nu) (P.base.cI k)) hdt]
  · rw [eulerBackwardSIRDStep_R]; simp only [sub_self, mul_zero, add_zero]; nlinarith
  · rw [eulerBackwardSIRDStep_D]; change M ≤ M + _; nlinarith

/-- Backward Euler SIRD sweep solving backward from terminal value `sirdTerminalValue P k`. -/
noncomputable def eulerBackwardSIRDSweep (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : SIRDStateVec :=
  Nat.rec (sirdTerminalValue P k) (fun d prev ↦
    if h : N - (d + 1) < N + 1 then eulerBackwardSIRDStep P lam k dt
      (gridTime dt (N - (d + 1))) (z ⟨N - (d + 1), h⟩) (alphaS ⟨N - (d + 1), h⟩)
      (nu ⟨N - (d + 1), h⟩) prev else 0) (N - n.1)
lemma eulerBackwardSIRDSweep_def (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    eulerBackwardSIRDSweep N P lam k dt z alphaS nu n =
      Nat.rec (sirdTerminalValue P k) (fun d prev ↦
        if h : N - (d + 1) < N + 1 then eulerBackwardSIRDStep P lam k dt
          (gridTime dt (N - (d + 1))) (z ⟨N - (d + 1), h⟩) (alphaS ⟨N - (d + 1), h⟩)
          (nu ⟨N - (d + 1), h⟩) prev else 0) (N - n.1) := by rfl
/-- Terminal value condition `n = N` of `eulerBackwardSIRDSweep`. -/
@[simp, grind =] theorem eulerBackwardSIRDSweep_last (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) :
    eulerBackwardSIRDSweep N P lam k dt z alphaS nu ⟨N, Nat.lt_succ_self N⟩ =
      sirdTerminalValue P k := by
  rw [eulerBackwardSIRDSweep_def]; simp only [Nat.sub_self]; rfl
/-- Backward step recurrence relating `n` and `n + 1` in `eulerBackwardSIRDSweep`. -/
theorem eulerBackwardSIRDSweep_step (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) {n : ℕ} (hn : n < N) :
    eulerBackwardSIRDSweep N P lam k dt z alphaS nu ⟨n, by omega⟩ = eulerBackwardSIRDStep P lam k
      dt (gridTime dt n) (z ⟨n, by omega⟩) (alphaS ⟨n, by omega⟩) (nu ⟨n, by omega⟩)
        (eulerBackwardSIRDSweep N P lam k dt z alphaS nu ⟨n + 1, by omega⟩) := by
  rw [eulerBackwardSIRDSweep_def, eulerBackwardSIRDSweep_def,
    show N - n = (N - (n + 1)) + 1 by omega]
  change (if h : N - (N - (n + 1) + 1) < N + 1 then _ else 0) = _
  split_ifs with h
  · simp only [show N - ((N - (n + 1)) + 1) = n by omega]
  · omega

/-- Backward induction principle for `eulerBackwardSIRDSweep` starting from `sirdTerminalValue`. -/
theorem eulerBackwardSIRDSweep_ind {N : ℕ} {P : SIRDParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {k : PopulationGroup} {dt : ℝ}
    {z alphaS nu : Fin (N + 1) → ℝ} (Q : ℕ → SIRDStateVec → Prop)
    (h0 : Q 0 (sirdTerminalValue P k))
    (hstep : ∀ d < N, ∀ u, Q d u → Q (d + 1) (eulerBackwardSIRDStep P lam k dt
      (gridTime dt (N - (d + 1))) (z ⟨N - (d + 1), by omega⟩) (alphaS ⟨N - (d + 1), by omega⟩)
      (nu ⟨N - (d + 1), by omega⟩) u)) (n : Fin (N + 1)) :
    Q (N - n.1) (eulerBackwardSIRDSweep N P lam k dt z alphaS nu n) := by
  rcases n with ⟨m, hm⟩
  have hind : ∀ d ≤ N,
      Q d (eulerBackwardSIRDSweep N P lam k dt z alphaS nu ⟨N - d, by omega⟩) := by
    intro d hd
    induction d with
    | zero => simpa only [Nat.sub_zero, eulerBackwardSIRDSweep_last] using h0
    | succ d ih =>
        rw [eulerBackwardSIRDSweep_step N P lam k dt z alphaS nu (n := N - (d + 1)) (by omega),
          show (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hstep d (by omega) _ (ih (by omega))
  simpa [Fin.ext_iff, show N - (N - m) = m by omega] using hind (N - m) (Nat.sub_le N m)

/-- Backward Euler SIRD sweep preserves nonnegativity at every grid point under CFL bounds. -/
theorem eulerBackwardSIRDSweep_nonneg {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n)
    (hcfl : ∀ n, dt * (P.base.beta k * alphaS n * z n + P.base.kappa k * nu n) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1) (n : Fin (N + 1)) (e : SIRDState) :
    0 ≤ eulerBackwardSIRDSweep N P lam k dt z alphaS nu n e :=
  eulerBackwardSIRDSweep_ind (fun _ u ↦ ∀ e', 0 ≤ u e')
    (fun e' ↦ by rw [sirdTerminalValue_apply]; split_ifs; exacts [hP.deathCost_nonneg k, le_rfl])
    (fun d _ _ hu e' ↦ eulerBackwardSIRDStep_nonneg hP lam k hdt (hz ⟨N - (d + 1), by omega⟩)
      (ha ⟨N - (d + 1), by omega⟩) (hnu ⟨N - (d + 1), by omega⟩)
      (hcfl ⟨N - (d + 1), by omega⟩) hu e') n e

/-- Uniform horizon bound on `eulerBackwardSIRDSweep` accounting for `P.deathCost k`. -/
theorem eulerBackwardSIRDSweep_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt C : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n)
    (hcfl : ∀ n, dt * (P.base.beta k * alphaS n * z n + P.base.kappa k * nu n) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1)
    (hC : ∀ n : Fin (N + 1),
      max (sirdRunningCost P lam k (gridTime dt n.1) .S (alphaS n) (nu n)) (P.base.cI k) ≤ C)
    (n : Fin (N + 1)) (e : SIRDState) :
    eulerBackwardSIRDSweep N P lam k dt z alphaS nu n e ≤
      P.deathCost k + ((N - n.1 : ℕ) : ℝ) * dt * C :=
  eulerBackwardSIRDSweep_ind (fun d u ↦ ∀ e', u e' ≤ P.deathCost k + (d : ℝ) * dt * C)
    (fun e' ↦ by
      rw [sirdTerminalValue_apply]; simp only [Nat.cast_zero, zero_mul, add_zero]
      split_ifs; exacts [le_rfl, hP.deathCost_nonneg k])
    (fun d _ _ hu e' ↦ by
      have hs := eulerBackwardSIRDStep_le hP lam k (t := gridTime dt (N - (d + 1))) hdt
        (hz ⟨N - (d + 1), by omega⟩) (ha ⟨N - (d + 1), by omega⟩)
        (hnu ⟨N - (d + 1), by omega⟩) (hcfl ⟨N - (d + 1), by omega⟩) hu e'
      have hc := mul_le_mul_of_nonneg_left (hC ⟨N - (d + 1), by omega⟩) hdt
      dsimp only at hc; push_cast; linarith) n e

/-! ### 2. Discrete SIRD Fixed-Point Algorithm, Termination, and Concrete Witnesses -/

/-- Discrete SIRD state-value grid pair `(p, u)` over `6` groups and `N + 1` time points. -/
abbrev DiscreteSIRDState (N : ℕ) : Type :=
  (PopulationGroup → Fin (N + 1) → SIRDStateVec) ×
    (PopulationGroup → Fin (N + 1) → SIRDStateVec)

/-- Single forward-backward SIRD sweep step on `DiscreteSIRDState N`. -/
noncomputable def algoVaccSIRDStep (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ) {V : ℝ} (hV : 0 ≤ V)
    (x : DiscreteSIRDState N) : DiscreteSIRDState N :=
  let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin (N + 1)) ↦ sirdDiscreteAggregateZ P lam dt pNat k n.1
  let aS := fun k n ↦ sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  let nu := fun k n ↦ sirdDiscreteOptNuBounded P k hV (x.2 k n)
  (fun k ↦ eulerForwardSIRDSweep N P k dt (z k) (aS k) (nu k),
   fun k ↦ eulerBackwardSIRDSweep N P lam k dt (z k) (aS k) (nu k))
lemma algoVaccSIRDStep_def (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ) {V : ℝ} (hV : 0 ≤ V)
    (x : DiscreteSIRDState N) :
    algoVaccSIRDStep N P lam dt hV x =
      let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
      let z := fun k (n : Fin (N + 1)) ↦ sirdDiscreteAggregateZ P lam dt pNat k n.1
      let aS := fun k n ↦ sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x.2 k n)
      let nu := fun k n ↦ sirdDiscreteOptNuBounded P k hV (x.2 k n)
      (fun k ↦ eulerForwardSIRDSweep N P k dt (z k) (aS k) (nu k),
       fun k ↦ eulerBackwardSIRDSweep N P lam k dt (z k) (aS k) (nu k)) := by rfl
/-- Forward state sweep component of `algoVaccSIRDStep`. -/
theorem algoVaccSIRDStep_fst (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ) {V : ℝ} (hV : 0 ≤ V)
    (x : DiscreteSIRDState N) (k : PopulationGroup) :
    (algoVaccSIRDStep N P lam dt hV x).1 k =
      let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
      let z := fun (n : Fin (N + 1)) ↦ sirdDiscreteAggregateZ P lam dt pNat k n.1
      let aS := fun n ↦ sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z n) (x.2 k n)
      let nu := fun n ↦ sirdDiscreteOptNuBounded P k hV (x.2 k n)
      eulerForwardSIRDSweep N P k dt z aS nu := by rfl
/-- Backward value sweep component of `algoVaccSIRDStep`. -/
theorem algoVaccSIRDStep_snd (N : ℕ) (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ) {V : ℝ} (hV : 0 ≤ V)
    (x : DiscreteSIRDState N) (k : PopulationGroup) :
    (algoVaccSIRDStep N P lam dt hV x).2 k =
      let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
      let z := fun (n : Fin (N + 1)) ↦ sirdDiscreteAggregateZ P lam dt pNat k n.1
      let aS := fun n ↦ sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z n) (x.2 k n)
      let nu := fun n ↦ sirdDiscreteOptNuBounded P k hV (x.2 k n)
      eulerBackwardSIRDSweep N P lam k dt z aS nu := by rfl

/-- Banach contraction, uniqueness, and geometric convergence on `DiscreteSIRDState N`. -/
theorem existsUnique_fixedPoint_algoVaccSIRD {N : ℕ} {K : Set (DiscreteSIRDState N)}
    (hK : IsClosed K) (hKne : K.Nonempty)
    {Φ : DiscreteSIRDState N → DiscreteSIRDState N} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    ∃ x_star ∈ K, Φ x_star = x_star ∧ (∀ y ∈ K, Φ y = y → y = x_star) ∧
      ∀ x₀ ∈ K, (∀ j : ℕ, dist (Φ^[j] x₀) x_star ≤ L ^ j * dist x₀ x_star) ∧
        Tendsto (fun j ↦ Φ^[j] x₀) atTop (𝓝 x_star) :=
  let ⟨x_star, ⟨hx_star, hfix⟩, huniq⟩ :=
    Dynamics.existsUnique_fixedPoint_fbsm hK hKne hMaps hLip hL0 hL1
  ⟨x_star, hx_star, hfix, fun y hyK hyfix ↦ huniq y ⟨hyK, hyfix⟩, fun _ hx₀ ↦
    ⟨Dynamics.dist_iterate_fbsm_le hMaps hLip hL0 hx₀ hx_star hfix,
      Dynamics.tendsto_iterate_fbsm hMaps hLip hL0 hL1 hx₀ hx_star hfix⟩⟩

/-- Explicit finite termination of a contractive discrete SIRD fixed-point iteration. -/
theorem algoVaccSIRD_finite_termination {N : ℕ} {K : Set (DiscreteSIRDState N)}
    {Φ : DiscreteSIRDState N → DiscreteSIRDState N} {L eps : ℝ} (hMaps : MapsTo Φ K K)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (heps : 0 < eps) {x₀ : DiscreteSIRDState N} (hx₀ : x₀ ∈ K) :
    ∃ J : ℕ, L ^ J * dist (Φ x₀) x₀ ≤ eps ∧ ∀ j ≥ J, ∀ k : PopulationGroup,
      dist ((Φ^[j + 1] x₀).1 k) ((Φ^[j] x₀).1 k) ≤ eps ∧
      dist ((Φ^[j + 1] x₀).2 k) ((Φ^[j] x₀).2 k) ≤ eps := by
  have htend : Tendsto (fun j : ℕ ↦ L ^ j * dist (Φ x₀) x₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).mul_const _
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds heps))
  refine ⟨J, hJ J le_rfl, fun j hj k ↦ ?_⟩
  have hinc := (algoVacc_dist_iterate_succ_le hMaps hLip hL0 hx₀ j).trans (hJ j hj)
  exact ⟨(dist_le_pi_dist _ _ k).trans ((le_max_left _ _).trans hinc),
    (dist_le_pi_dist _ _ k).trans ((le_max_right _ _).trans hinc)⟩

/-- Concrete `N = 2` SIRD sweep witness on `calibratedSIRDParams` (`dt = 1`, `V = 1`,
`permissivePolicy`): simplex invariance, nonnegativity, positive infected value, and terminal
mortality value `80`. -/
theorem witness_calibrated_discreteSIRDSweep :
    let x₀ : DiscreteSIRDState 2 := (fun k _ ↦ calibratedSIRDParams.p0SIRD k, fun _ _ ↦ 0)
    let x₁ := algoVaccSIRDStep 2 calibratedSIRDParams permissivePolicy 1 zero_le_one x₀
    (∀ k n, x₁.1 k n ∈ ODE.massSimplex SIRDState 1) ∧
    (∀ k n e, 0 ≤ x₁.2 k n e) ∧ (∀ k, 0 < x₁.2 k ⟨1, by decide⟩ .I) ∧
    (∀ k, x₁.2 k ⟨2, by decide⟩ .D = 80) := by
  intro x₀ x₁
  have hP := isAdmissibleSIRDParams_calibratedSIRDParams
  have hlam := isContinuousPolicy_permissivePolicy 2
  let pNat := fun l m ↦ if h : m < 3 then x₀.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin 3) ↦
    sirdDiscreteAggregateZ calibratedSIRDParams permissivePolicy 1 pNat k n.1
  let aS := fun k n ↦ sirdDiscreteOptAlphaS calibratedSIRDParams permissivePolicy k
    (gridTime 1 n.1) (z k n) (x₀.2 k n)
  let nu := fun k n ↦ sirdDiscreteOptNuBounded calibratedSIRDParams k zero_le_one (x₀.2 k n)
  have hgn (n : Fin 3) : gridTime 1 n.1 ∈ Icc (0 : ℝ) 2 := ⟨gridTime_nonneg zero_le_one n.1,
    (gridTime_le zero_le_one (Nat.lt_succ_iff.mp n.2)).trans (by norm_num)⟩
  have hp_mem (n : Fin 3) (l : PopulationGroup) : pNat l n.1 ∈ ODE.massSimplex SIRDState 1 := by
    dsimp only [pNat]; split_ifs with h; exacts [hP.p0SIRD_mem l, absurd n.2 h]
  have hz_nn (k : PopulationGroup) (n : Fin 3) :=
    sirdDiscreteAggregateZ_nonneg hP hlam k (hgn n) fun l ↦ (hp_mem n l).1 .I
  have hcfl (k : PopulationGroup) (n : Fin 3) :
      1 * (calibratedSIRDParams.base.beta k * aS k n * z k n +
        calibratedSIRDParams.base.kappa k * nu k n) ≤ 1 ∧
      1 * calibratedSIRDParams.base.gamma k ≤ 1 ∧
      1 * calibratedSIRDParams.base.eta k ≤ 1 := by
    have hb : calibratedSIRDParams.base.beta k ≤ 0.4 := by cases k <;> norm_num
    have ha := sirdDiscreteOptAlphaS_mem_Icc calibratedSIRDParams permissivePolicy k
      (gridTime 1 n.1) (z k n) (x₀.2 k n)
    have hnu := sirdDiscreteOptNuBounded_mem_Icc calibratedSIRDParams k zero_le_one (x₀.2 k n)
    have h2 := mul_le_mul (mul_le_mul hb ha.2 ha.1 (by norm_num))
      (sirdDiscreteAggregateZ_le_one hP hlam k (hgn n) (hp_mem n)) (hz_nn k n) (by norm_num)
    simp only [calibratedSIRDParams_base, calibratedSIRParams_kappa, calibratedSIRParams_gamma,
      calibratedSIRParams_eta] at h2 ⊢
    exact ⟨by linarith [hnu.2], by norm_num, by norm_num⟩
  refine ⟨fun k n ↦ ?_, fun k n e ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [algoVaccSIRDStep_fst]
    exact eulerForwardSIRDSweep_mem_massSimplex hP k zero_le_one (hz_nn k)
      (fun _ ↦ (sirdDiscreteOptAlphaS_mem_Icc _ _ _ _ _ _).1)
      (fun _ ↦ (sirdDiscreteOptNuBounded_mem_Icc _ _ _ _).1) (hcfl k) n
  · rw [algoVaccSIRDStep_snd]
    exact eulerBackwardSIRDSweep_nonneg hP permissivePolicy k zero_le_one (hz_nn k)
      (fun _ ↦ (sirdDiscreteOptAlphaS_mem_Icc _ _ _ _ _ _).1)
      (fun _ ↦ (sirdDiscreteOptNuBounded_mem_Icc _ _ _ _).1) (hcfl k) n e
  · rw [algoVaccSIRDStep_snd]
    rw [eulerBackwardSIRDSweep_step 2 calibratedSIRDParams permissivePolicy k 1 _ _ _ (by decide),
      show (⟨1 + 1, (by decide : 1 + 1 < 3)⟩ : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ from rfl,
      eulerBackwardSIRDSweep_last, eulerBackwardSIRDStep_I]
    simp only [sirdTerminalValue_apply, reduceCtorEq, ↓reduceIte, sub_self, mul_zero, zero_add,
      one_mul]
    cases k <;> norm_num
  · rw [algoVaccSIRDStep_snd,
      show (⟨2, (by decide : 2 < 3)⟩ : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ from rfl,
      eulerBackwardSIRDSweep_last, sirdTerminalValue_apply]
    simp

/-- Genuine positive-mortality (`0 < P.rho k`, `0 < P.deathCost k`) `N = 2` fixed-point witness
for `algoVaccSIRDStep`. -/
theorem exists_discrete_algoVaccSIRD_fixedPoint :
    ∃ P lam, IsAdmissibleSIRDParams P ∧ IsContinuousPolicy lam 2 ∧
      (∀ k, 0 < P.rho k ∧ 0 < P.deathCost k) ∧
      ∃ x_star : DiscreteSIRDState 2,
        (∀ k n, x_star.1 k n ∈ ODE.massSimplex SIRDState 1) ∧
        (∀ k, 0 < x_star.2 k ⟨1, by decide⟩ .I ∧ x_star.2 k ⟨2, by decide⟩ .D = 80) ∧
        algoVaccSIRDStep 2 P lam 1 zero_le_one x_star = x_star := by
  let P : SIRDParams := { calibratedSIRDParams with p0SIRD := fun _ ↦ sirdBasisVec .S }
  have h0 := isAdmissibleSIRDParams_calibratedSIRDParams
  have hP : IsAdmissibleSIRDParams P := (isAdmissibleSIRDParams_iff P).mpr
    ⟨h0.base_admissible, h0.rho_mem, h0.deathCost_nonneg,
      fun _ ↦ sirdBasisVec_mem_massSimplex .S⟩
  let lam : PopulationGroup → SIRState → ℝ → ℝ := fun _ _ _ ↦ 1
  have hlam : IsContinuousPolicy lam 2 :=
    ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let p_star : PopulationGroup → Fin 3 → SIRDStateVec := fun _ _ ↦ sirdBasisVec .S
  let u_star : PopulationGroup → Fin 3 → SIRDStateVec :=
    fun k n ↦ eulerBackwardSIRDSweep 2 P lam k 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) n
  let x_star : DiscreteSIRDState 2 := (p_star, u_star)
  have huSR (k : PopulationGroup) (n : Fin 3) : u_star k n .S = 0 ∧ u_star k n .R = 0 := by
    refine eulerBackwardSIRDSweep_ind (fun _ u ↦ u .S = 0 ∧ u .R = 0)
      ⟨by simp [sirdTerminalValue_apply], by simp [sirdTerminalValue_apply]⟩
      (fun _ _ u ⟨huS, huR⟩ ↦ ⟨?_, ?_⟩) n
    · simp only [eulerBackwardSIRDStep_S, huS, mul_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rcases hk : k.authority with _ | _ <;>
        simp [lam, desiredSocialization_follower, desiredSocialization_indifferent_S, hk]
    · simp only [eulerBackwardSIRDStep_R, huS, huR, sub_self, mul_zero, add_zero]
  let pNat := fun l m ↦ if h : m < 3 then x_star.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin 3) ↦ sirdDiscreteAggregateZ P lam 1 pNat k n.1
  let aS := fun k n ↦ sirdDiscreteOptAlphaS P lam k (gridTime 1 n.1) (z k n) (x_star.2 k n)
  let nu := fun k n ↦ sirdDiscreteOptNuBounded P k zero_le_one (x_star.2 k n)
  have hz : ∀ k n, z k n = 0 := fun k n ↦ Finset.sum_eq_zero fun l _ ↦ by
    dsimp only [pNat]; split_ifs <;> simp [x_star, p_star, sirdBasisVec_apply]
  have ha : ∀ k n, aS k n = 1 := fun k n ↦ by
    dsimp only [aS]
    rw [hz, sirdDiscreteOptAlphaS_eq_unclipped hP] <;>
      · rcases hk : k.authority with _ | _ <;> simp [sirdUnclippedDiscreteAlphaS, x_star, lam,
          desiredSocialization_follower, desiredSocialization_indifferent_S, hk]
  have hnu : ∀ k n, nu k n = 0 := fun k n ↦ by
    dsimp only [nu]
    rw [sirdDiscreteOptNuBounded_eq_unclipped hP] <;>
      simp [sirdUnclippedDiscreteNu, x_star, (huSR k n).1, (huSR k n).2]
  have hfwd (k : PopulationGroup) (n : Fin 3) :
      eulerForwardSIRDSweep 2 P k 1 (z k) (aS k) (nu k) n = p_star k n := by
    fin_cases n
    · exact eulerForwardSIRDSweep_zero 2 P k 1 (z k) (aS k) (nu k)
    · rw [eulerForwardSIRDSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide)]
      ext e; cases e <;> simp [P, p_star, hz, hnu, sirdBasisVec_apply]
    · rw [eulerForwardSIRDSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide),
        eulerForwardSIRDSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide)]
      ext e; cases e <;> simp [P, p_star, hz, hnu, sirdBasisVec_apply]
  have hbwd (k : PopulationGroup) (n : Fin 3) :
      eulerBackwardSIRDSweep 2 P lam k 1 (z k) (aS k) (nu k) n = u_star k n := by
    simp only [u_star, show z k = fun _ ↦ 0 from funext (hz k),
      show aS k = fun _ ↦ 1 from funext (ha k), show nu k = fun _ ↦ 0 from funext (hnu k)]
  have huI (k : PopulationGroup) : 0 < u_star k ⟨1, by decide⟩ .I := by
    dsimp only [u_star]
    rw [eulerBackwardSIRDSweep_step 2 P lam k 1 _ _ _ (by decide),
      show (⟨1 + 1, (by decide : 1 + 1 < 3)⟩ : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ from rfl,
      eulerBackwardSIRDSweep_last, eulerBackwardSIRDStep_I]
    simp only [sirdTerminalValue_apply, reduceCtorEq, ↓reduceIte, sub_self, mul_zero, zero_add,
      one_mul, P, calibratedSIRDParams_rho, calibratedSIRDParams_deathCost,
      calibratedSIRDParams_base]
    cases k <;> norm_num
  have huD (k : PopulationGroup) : u_star k ⟨2, by decide⟩ .D = 80 := by
    dsimp only [u_star]
    rw [show (⟨2, (by decide : 2 < 3)⟩ : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ from rfl,
      eulerBackwardSIRDSweep_last, sirdTerminalValue_apply]
    simp [P]
  exact ⟨P, lam, hP, hlam, fun k ↦ ⟨by simp [P]; norm_num, by simp [P]⟩,
    x_star, fun _ _ ↦ sirdBasisVec_mem_massSimplex .S, fun k ↦ ⟨huI k, huD k⟩,
    Prod.ext (funext fun k ↦ funext fun n ↦ (algoVaccSIRDStep_fst 2 P lam 1 zero_le_one x_star k ▸
      hfwd k n)) (funext fun k ↦ funext fun n ↦
        (algoVaccSIRDStep_snd 2 P lam 1 zero_le_one x_star k ▸ hbwd k n))⟩

/-! ### 3. SIRD Mortality and Infection Comparison Metrics -/

/-- Terminal deceased proportion difference `|p1 T .D - p2 T .D|` between two SIRD profiles. -/
noncomputable def deceasedEndDiff (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) : ℝ :=
  |p1 T .D - p2 T .D|
lemma deceasedEndDiff_def (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) :
    deceasedEndDiff p1 p2 T = |p1 T .D - p2 T .D| := by rfl
/-- Applied formula for `deceasedEndDiff`. -/
@[simp, grind =] theorem deceasedEndDiff_apply (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) :
    deceasedEndDiff p1 p2 T = |p1 T .D - p2 T .D| := by rfl
/-- Symmetry of `deceasedEndDiff`. -/
theorem deceasedEndDiff_symm (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) :
    deceasedEndDiff p1 p2 T = deceasedEndDiff p2 p1 T := abs_sub_comm _ _
/-- Triangle inequality for `deceasedEndDiff`. -/
theorem deceasedEndDiff_triangle (p1 p2 p3 : ℝ → SIRDStateVec) (T : ℝ) :
    deceasedEndDiff p1 p3 T ≤ deceasedEndDiff p1 p2 T + deceasedEndDiff p2 p3 T :=
  abs_sub_le _ _ _
/-- Upper bound `deceasedEndDiff ≤ 1` when both terminal states lie in the probability simplex. -/
theorem deceasedEndDiff_le_one {p1 p2 : ℝ → SIRDStateVec} {T : ℝ}
    (hp1 : p1 T ∈ ODE.massSimplex SIRDState 1) (hp2 : p2 T ∈ ODE.massSimplex SIRDState 1) :
    deceasedEndDiff p1 p2 T ≤ 1 := by
  rw [deceasedEndDiff_apply]
  exact abs_le.mpr
    ⟨by linarith [hp1.1 .D, ODE.coord_le_of_mem_massSimplex hp2 .D],
     by linarith [ODE.coord_le_of_mem_massSimplex hp1 .D, hp2.1 .D]⟩

/-- Discrete terminal deceased proportion difference on `Fin (N + 1)`. -/
noncomputable def discreteDeceasedEndDiff (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) : ℝ :=
  |p1 ⟨N, Nat.lt_succ_self N⟩ .D - p2 ⟨N, Nat.lt_succ_self N⟩ .D|
lemma discreteDeceasedEndDiff_def (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    discreteDeceasedEndDiff N p1 p2 =
      |p1 ⟨N, Nat.lt_succ_self N⟩ .D - p2 ⟨N, Nat.lt_succ_self N⟩ .D| := by rfl
/-- Applied formula for `discreteDeceasedEndDiff`. -/
@[simp, grind =] theorem discreteDeceasedEndDiff_apply (N : ℕ)
    (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    discreteDeceasedEndDiff N p1 p2 =
      |p1 ⟨N, Nat.lt_succ_self N⟩ .D - p2 ⟨N, Nat.lt_succ_self N⟩ .D| := by rfl
/-- Symmetry of `discreteDeceasedEndDiff`. -/
theorem discreteDeceasedEndDiff_symm (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    discreteDeceasedEndDiff N p1 p2 = discreteDeceasedEndDiff N p2 p1 := abs_sub_comm _ _
/-- Triangle inequality for `discreteDeceasedEndDiff`. -/
theorem discreteDeceasedEndDiff_triangle (N : ℕ) (p1 p2 p3 : Fin (N + 1) → SIRDStateVec) :
    discreteDeceasedEndDiff N p1 p3 ≤
      discreteDeceasedEndDiff N p1 p2 + discreteDeceasedEndDiff N p2 p3 :=
  abs_sub_le _ _ _
/-- Upper bound `discreteDeceasedEndDiff ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem discreteDeceasedEndDiff_le_one (N : ℕ) {p1 p2 : Fin (N + 1) → SIRDStateVec}
    (hp1 : p1 ⟨N, Nat.lt_succ_self N⟩ ∈ ODE.massSimplex SIRDState 1)
    (hp2 : p2 ⟨N, Nat.lt_succ_self N⟩ ∈ ODE.massSimplex SIRDState 1) :
    discreteDeceasedEndDiff N p1 p2 ≤ 1 := by
  rw [discreteDeceasedEndDiff_apply]
  exact abs_le.mpr
    ⟨by linarith [hp1.1 .D, ODE.coord_le_of_mem_massSimplex hp2 .D],
     by linarith [ODE.coord_le_of_mem_massSimplex hp1 .D, hp2.1 .D]⟩

/-- Mortality group disparity `sup_{t ∈ [0, T]} (p^k(t, D) - p^l(t, D))`. -/
noncomputable def mortalityGroupDisparity (p : PopulationGroup → ℝ → SIRDStateVec)
    (k l : PopulationGroup) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ p k t .D - p l t .D) '' Icc 0 T)
lemma mortalityGroupDisparity_def (p : PopulationGroup → ℝ → SIRDStateVec)
    (k l : PopulationGroup) (T : ℝ) :
    mortalityGroupDisparity p k l T = sSup ((fun t ↦ p k t .D - p l t .D) '' Icc 0 T) := by rfl

/-- Discrete mortality group disparity `max_n (p^k_n(D) - p^l_n(D))` on `Fin (N + 1)`. -/
noncomputable def discreteMortalityGroupDisparity (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l : PopulationGroup) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ p k n .D - p l n .D
lemma discreteMortalityGroupDisparity_def (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l : PopulationGroup) :
    discreteMortalityGroupDisparity N p k l =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ p k n .D - p l n .D := by rfl

private lemma sird_sSup_diff_self {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) :
    sSup ((fun t ↦ f t - f t) '' Icc 0 T) = 0 := by
  have himg : (fun t ↦ f t - f t) '' Icc 0 T = {0} := by
    ext y; simp only [sub_self, mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨0, left_mem_Icc.mpr hT, rfl⟩⟩
  rw [himg, csSup_singleton]

private lemma sird_sSup_diff_triangle {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hh : ContinuousOn h (Icc 0 T)) :
    sSup ((fun t ↦ f t - h t) '' Icc 0 T) ≤
      sSup ((fun t ↦ f t - g t) '' Icc 0 T) + sSup ((fun t ↦ g t - h t) '' Icc 0 T) :=
  csSup_le ⟨f 0 - h 0, 0, left_mem_Icc.mpr hT, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ by
    have h1 := le_csSup (isCompact_Icc.image_of_continuousOn (hf.sub hg)).bddAbove ⟨t, ht, rfl⟩
    have h2 := le_csSup (isCompact_Icc.image_of_continuousOn (hg.sub hh)).bddAbove ⟨t, ht, rfl⟩
    simp only [Pi.sub_apply] at h1 h2; dsimp only; linarith

/-- Vanishing of `mortalityGroupDisparity` on identical groups. -/
theorem mortalityGroupDisparity_self (p : PopulationGroup → ℝ → SIRDStateVec)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) :
    mortalityGroupDisparity p k k T = 0 := by
  rw [mortalityGroupDisparity_def]; exact sird_sSup_diff_self hT

/-- Upper bound `mortalityGroupDisparity ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem mortalityGroupDisparity_le_one {p : PopulationGroup → ℝ → SIRDStateVec}
    (k l : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ∀ t ∈ Icc 0 T, p g t ∈ ODE.massSimplex SIRDState 1) :
    mortalityGroupDisparity p k l T ≤ 1 := by
  rw [mortalityGroupDisparity_def]
  exact csSup_le ⟨p k 0 .D - p l 0 .D, 0, left_mem_Icc.mpr hT, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦
    hy ▸ by linarith [ODE.coord_le_of_mem_massSimplex (hp k t ht) .D, (hp l t ht).1 .D]

/-- Triangle inequality for `mortalityGroupDisparity`. -/
theorem mortalityGroupDisparity_triangle {p : PopulationGroup → ℝ → SIRDStateVec}
    (k l m : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ContinuousOn (fun t ↦ p g t .D) (Icc 0 T)) :
    mortalityGroupDisparity p k m T ≤
      mortalityGroupDisparity p k l T + mortalityGroupDisparity p l m T := by
  rw [mortalityGroupDisparity_def, mortalityGroupDisparity_def, mortalityGroupDisparity_def]
  exact sird_sSup_diff_triangle hT (hp k) (hp l) (hp m)

/-- Vanishing of `discreteMortalityGroupDisparity` on identical groups. -/
theorem discreteMortalityGroupDisparity_self (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k : PopulationGroup) :
    discreteMortalityGroupDisparity N p k k = 0 := by
  rw [discreteMortalityGroupDisparity_def]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (le_trans (by simp) (Finset.le_sup' (fun n ↦ p k n .D - p k n .D) (Finset.mem_univ 0)))

/-- Upper bound `discreteMortalityGroupDisparity ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem discreteMortalityGroupDisparity_le_one (N : ℕ)
    {p : PopulationGroup → Fin (N + 1) → SIRDStateVec} (k l : PopulationGroup)
    (hp : ∀ g n, p g n ∈ ODE.massSimplex SIRDState 1) :
    discreteMortalityGroupDisparity N p k l ≤ 1 := by
  rw [discreteMortalityGroupDisparity_def]
  exact Finset.sup'_le _ _ fun n _ ↦ by
    linarith [ODE.coord_le_of_mem_massSimplex (hp k n) .D, (hp l n).1 .D]

/-- Triangle inequality for `discreteMortalityGroupDisparity`. -/
theorem discreteMortalityGroupDisparity_triangle (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l m : PopulationGroup) :
    discreteMortalityGroupDisparity N p k m ≤
      discreteMortalityGroupDisparity N p k l + discreteMortalityGroupDisparity N p l m := by
  rw [discreteMortalityGroupDisparity_def, discreteMortalityGroupDisparity_def,
    discreteMortalityGroupDisparity_def]
  exact Finset.sup'_le _ _ fun _ hn ↦ by
    linarith [Finset.le_sup' (fun x ↦ p k x .D - p l x .D) hn,
      Finset.le_sup' (fun x ↦ p l x .D - p m x .D) hn]

/-- SIRD infection peak difference `|sup_t p1(t, I) - sup_t p2(t, I)|` on `[0, T]`. -/
noncomputable def sirdInfectionPeakDiff (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) : ℝ :=
  |sSup ((fun t ↦ p1 t .I) '' Icc 0 T) - sSup ((fun t ↦ p2 t .I) '' Icc 0 T)|
lemma sirdInfectionPeakDiff_def (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) :
    sirdInfectionPeakDiff p1 p2 T =
      |sSup ((fun t ↦ p1 t .I) '' Icc 0 T) - sSup ((fun t ↦ p2 t .I) '' Icc 0 T)| := by rfl
/-- Symmetry of `sirdInfectionPeakDiff`. -/
theorem sirdInfectionPeakDiff_symm (p1 p2 : ℝ → SIRDStateVec) (T : ℝ) :
    sirdInfectionPeakDiff p1 p2 T = sirdInfectionPeakDiff p2 p1 T := abs_sub_comm _ _
/-- Triangle inequality for `sirdInfectionPeakDiff`. -/
theorem sirdInfectionPeakDiff_triangle (p1 p2 p3 : ℝ → SIRDStateVec) (T : ℝ) :
    sirdInfectionPeakDiff p1 p3 T ≤
      sirdInfectionPeakDiff p1 p2 T + sirdInfectionPeakDiff p2 p3 T := abs_sub_le _ _ _
/-- Upper bound `sirdInfectionPeakDiff ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem sirdInfectionPeakDiff_le_one {p1 p2 : ℝ → SIRDStateVec} {T : ℝ} (hT : 0 ≤ T)
    (hp1 : ∀ t ∈ Icc 0 T, p1 t ∈ ODE.massSimplex SIRDState 1)
    (hp2 : ∀ t ∈ Icc 0 T, p2 t ∈ ODE.massSimplex SIRDState 1) :
    sirdInfectionPeakDiff p1 p2 T ≤ 1 := by
  have hm (p : ℝ → SIRDStateVec) (hp : ∀ t ∈ Icc 0 T, p t ∈ ODE.massSimplex SIRDState 1) :
      sSup ((fun t ↦ p t .I) '' Icc 0 T) ∈ Icc (0 : ℝ) 1 :=
    ⟨(hp 0 (left_mem_Icc.mpr hT)).1 .I |>.trans (le_csSup ⟨1, by
        rintro _ ⟨t, ht, rfl⟩; exact ODE.coord_le_of_mem_massSimplex (hp t ht) .I⟩
      ⟨0, left_mem_Icc.mpr hT, rfl⟩), csSup_le ⟨p 0 .I, 0, left_mem_Icc.mpr hT, rfl⟩
        fun _ ⟨t, ht, hy⟩ ↦ hy ▸ ODE.coord_le_of_mem_massSimplex (hp t ht) .I⟩
  rw [sirdInfectionPeakDiff_def]
  exact abs_le.mpr ⟨by linarith [(hm p1 hp1).1, (hm p2 hp2).2],
    by linarith [(hm p1 hp1).2, (hm p2 hp2).1]⟩

/-- Discrete SIRD infection peak difference on `Fin (N + 1)`. -/
noncomputable def discreteSIRDInfectionPeakDiff (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    ℝ :=
  |Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p1 n .I) -
    Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p2 n .I)|
lemma discreteSIRDInfectionPeakDiff_def (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    discreteSIRDInfectionPeakDiff N p1 p2 =
      |Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p1 n .I) -
        Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p2 n .I)| := by rfl
/-- Symmetry of `discreteSIRDInfectionPeakDiff`. -/
theorem discreteSIRDInfectionPeakDiff_symm (N : ℕ) (p1 p2 : Fin (N + 1) → SIRDStateVec) :
    discreteSIRDInfectionPeakDiff N p1 p2 = discreteSIRDInfectionPeakDiff N p2 p1 :=
  abs_sub_comm _ _
/-- Triangle inequality for `discreteSIRDInfectionPeakDiff`. -/
theorem discreteSIRDInfectionPeakDiff_triangle (N : ℕ)
    (p1 p2 p3 : Fin (N + 1) → SIRDStateVec) :
    discreteSIRDInfectionPeakDiff N p1 p3 ≤
      discreteSIRDInfectionPeakDiff N p1 p2 + discreteSIRDInfectionPeakDiff N p2 p3 :=
  abs_sub_le _ _ _
/-- Upper bound `discreteSIRDInfectionPeakDiff ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem discreteSIRDInfectionPeakDiff_le_one (N : ℕ) {p1 p2 : Fin (N + 1) → SIRDStateVec}
    (hp1 : ∀ n, p1 n ∈ ODE.massSimplex SIRDState 1)
    (hp2 : ∀ n, p2 n ∈ ODE.massSimplex SIRDState 1) :
    discreteSIRDInfectionPeakDiff N p1 p2 ≤ 1 := by
  have hm (p : Fin (N + 1) → SIRDStateVec) (hp : ∀ n, p n ∈ ODE.massSimplex SIRDState 1) :
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p n .I) ∈ Icc (0 : ℝ) 1 :=
    ⟨(hp 0).1 .I |>.trans (Finset.le_sup' (fun n ↦ p n .I) (Finset.mem_univ 0)),
      Finset.sup'_le _ _ fun n _ ↦ ODE.coord_le_of_mem_massSimplex (hp n) .I⟩
  rw [discreteSIRDInfectionPeakDiff_def]
  exact abs_le.mpr ⟨by linarith [(hm p1 hp1).1, (hm p2 hp2).2],
    by linarith [(hm p1 hp1).2, (hm p2 hp2).1]⟩

/-- SIRD infection group disparity `sup_{t ∈ [0, T]} (p^k(t, I) - p^l(t, I))`. -/
noncomputable def sirdInfectionGroupDisparity (p : PopulationGroup → ℝ → SIRDStateVec)
    (k l : PopulationGroup) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ p k t .I - p l t .I) '' Icc 0 T)
lemma sirdInfectionGroupDisparity_def (p : PopulationGroup → ℝ → SIRDStateVec)
    (k l : PopulationGroup) (T : ℝ) :
    sirdInfectionGroupDisparity p k l T = sSup ((fun t ↦ p k t .I - p l t .I) '' Icc 0 T) := by rfl

/-- Discrete SIRD infection group disparity on `Fin (N + 1)`. -/
noncomputable def discreteSIRDInfectionGroupDisparity (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l : PopulationGroup) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ p k n .I - p l n .I
lemma discreteSIRDInfectionGroupDisparity_def (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l : PopulationGroup) :
    discreteSIRDInfectionGroupDisparity N p k l =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ p k n .I - p l n .I := by rfl

/-- Vanishing of `sirdInfectionGroupDisparity` on identical groups. -/
theorem sirdInfectionGroupDisparity_self (p : PopulationGroup → ℝ → SIRDStateVec)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) :
    sirdInfectionGroupDisparity p k k T = 0 := by
  rw [sirdInfectionGroupDisparity_def]; exact sird_sSup_diff_self hT

/-- Upper bound `sirdInfectionGroupDisparity ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem sirdInfectionGroupDisparity_le_one {p : PopulationGroup → ℝ → SIRDStateVec}
    (k l : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ∀ t ∈ Icc 0 T, p g t ∈ ODE.massSimplex SIRDState 1) :
    sirdInfectionGroupDisparity p k l T ≤ 1 := by
  rw [sirdInfectionGroupDisparity_def]
  exact csSup_le ⟨p k 0 .I - p l 0 .I, 0, left_mem_Icc.mpr hT, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦
    hy ▸ by linarith [ODE.coord_le_of_mem_massSimplex (hp k t ht) .I, (hp l t ht).1 .I]

/-- Triangle inequality for `sirdInfectionGroupDisparity`. -/
theorem sirdInfectionGroupDisparity_triangle {p : PopulationGroup → ℝ → SIRDStateVec}
    (k l m : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ContinuousOn (fun t ↦ p g t .I) (Icc 0 T)) :
    sirdInfectionGroupDisparity p k m T ≤
      sirdInfectionGroupDisparity p k l T + sirdInfectionGroupDisparity p l m T := by
  rw [sirdInfectionGroupDisparity_def, sirdInfectionGroupDisparity_def,
    sirdInfectionGroupDisparity_def]
  exact sird_sSup_diff_triangle hT (hp k) (hp l) (hp m)

/-- Vanishing of `discreteSIRDInfectionGroupDisparity` on identical groups. -/
theorem discreteSIRDInfectionGroupDisparity_self (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k : PopulationGroup) :
    discreteSIRDInfectionGroupDisparity N p k k = 0 := by
  rw [discreteSIRDInfectionGroupDisparity_def]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (le_trans (by simp) (Finset.le_sup' (fun n ↦ p k n .I - p k n .I) (Finset.mem_univ 0)))

/-- Upper bound `discreteSIRDInfectionGroupDisparity ≤ 1` on `ODE.massSimplex SIRDState 1`. -/
theorem discreteSIRDInfectionGroupDisparity_le_one (N : ℕ)
    {p : PopulationGroup → Fin (N + 1) → SIRDStateVec} (k l : PopulationGroup)
    (hp : ∀ g n, p g n ∈ ODE.massSimplex SIRDState 1) :
    discreteSIRDInfectionGroupDisparity N p k l ≤ 1 := by
  rw [discreteSIRDInfectionGroupDisparity_def]
  exact Finset.sup'_le _ _ fun n _ ↦ by
    linarith [ODE.coord_le_of_mem_massSimplex (hp k n) .I, (hp l n).1 .I]

/-- Triangle inequality for `discreteSIRDInfectionGroupDisparity`. -/
theorem discreteSIRDInfectionGroupDisparity_triangle (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → SIRDStateVec) (k l m : PopulationGroup) :
    discreteSIRDInfectionGroupDisparity N p k m ≤
      discreteSIRDInfectionGroupDisparity N p k l +
        discreteSIRDInfectionGroupDisparity N p l m := by
  rw [discreteSIRDInfectionGroupDisparity_def, discreteSIRDInfectionGroupDisparity_def,
    discreteSIRDInfectionGroupDisparity_def]
  exact Finset.sup'_le _ _ fun _ hn ↦ by
    linarith [Finset.le_sup' (fun x ↦ p k x .I - p l x .I) hn,
      Finset.le_sup' (fun x ↦ p l x .I - p m x .I) hn]

/-- Concrete verified evaluation of discrete and continuous SIRD mortality and infection metrics.
-/
theorem witness_sird_analysis_metrics :
    let p₁ : PopulationGroup → Fin 2 → SIRDStateVec := fun k n ↦
      WithLp.toLp 2 fun e ↦ match e with
        | .I => if k = .LI then if n = 0 then 3 / 10 else 1 / 10
                else if n = 1 then 2 / 10 else 1 / 10
        | .D => if k = .LI then if n = 1 then 3 / 100 else 1 / 100
                else if n = 1 then 1 / 100 else 0
        | _ => 0
    discreteDeceasedEndDiff 1 (p₁ .LI) (p₁ .HF) = 1 / 50 ∧
    discreteMortalityGroupDisparity 1 p₁ .LI .HF = 1 / 50 ∧
    discreteSIRDInfectionPeakDiff 1 (p₁ .LI) (p₁ .HF) = 1 / 10 ∧
    discreteSIRDInfectionGroupDisparity 1 p₁ .LI .HF = 2 / 10 ∧
    deceasedEndDiff (fun _ ↦ (3 / 100 : ℝ) • sirdBasisVec .D)
      (fun _ ↦ (1 / 100 : ℝ) • sirdBasisVec .D) 1 = 1 / 50 := by
  intro p₁
  have hsup2 (f : Fin 2 → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  have hLI_I (n : Fin 2) : p₁ .LI n .I = if n = 0 then 3 / 10 else 1 / 10 := by
    fin_cases n <;> rfl
  have hHF_I (n : Fin 2) : p₁ .HF n .I = if n = 1 then 2 / 10 else 1 / 10 := by
    fin_cases n <;> rfl
  have hLI_D (n : Fin 2) : p₁ .LI n .D = if n = 1 then 3 / 100 else 1 / 100 := by
    fin_cases n <;> rfl
  have hHF_D (n : Fin 2) : p₁ .HF n .D = if n = 1 then 1 / 100 else 0 := by
    fin_cases n <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [discreteDeceasedEndDiff_apply, hLI_D, hHF_D]; norm_num
  · simp only [discreteMortalityGroupDisparity_def, hsup2, hLI_D, hHF_D]; norm_num
  · simp only [discreteSIRDInfectionPeakDiff_def, hsup2, hLI_I, hHF_I]; norm_num
  · simp only [discreteSIRDInfectionGroupDisparity_def, hsup2, hLI_I, hHF_I]; norm_num
  · simp only [deceasedEndDiff_apply, PiLp.smul_apply, smul_eq_mul, sirdBasisVec_apply,
      ↓reduceIte, mul_one]; norm_num

end Papers.arxiv_2512_23188
