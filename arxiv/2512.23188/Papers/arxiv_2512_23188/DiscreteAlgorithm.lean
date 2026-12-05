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
public import Papers.arxiv_2512_23188.EquilibriumGame
public import Papers.arxiv_2512_23188.SurveyCalibration

import Mathlib.Tactic.FinCases

/-!
# Discrete Euler Algorithm, Fixed-Point Termination, and Epidemic Comparison Metrics

Euler discretization of the forward-backward SIR mean-field ODE system, discrete optimal controls
via `Dynamics.quadControlMinimizer`, simplex preservation and nonnegativity under CFL bounds,
contraction convergence and finite `while`-loop termination for Algorithm 1,
and continuous/discrete epidemic metrics (peak difference, peak time span, group disparity) from
Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı,
*Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease
Control* (`arXiv:2512.23188`, Main text lines 334--345; SI Section 3, lines 671--698).

## Main declarations

* `gridTime`, `discreteAggregateZ`, `discreteOptAlphaS`, `discreteOptAlpha`,
  `discreteOptNuBounded`: discrete time mesh, aggregate infection pressure, and box-projected
  optimal controls.
* `eulerForwardSIRStep`, `eulerForwardSIRSweep`, `eulerBackwardSIRStep`, `eulerBackwardSIRSweep`,
  `eulerForwardSIRSweep_mem_massSimplex`, `eulerBackwardSIRSweep_nonneg`,
  `eulerBackwardSIRSweep_le`: forward/backward Euler sweeps, simplex preservation, and bounds.
* `algoVaccStep`, `existsUnique_fixedPoint_algoVacc`, `algoVacc_finite_termination`: Algorithm 1
  sweep operator, Banach fixed-point convergence, and explicit `while`-loop finite termination.
* `infectionPeakDiff`, `socializationPeakDiff`, `vaccinationPeakDiff`, `peakTimeSpan`,
  `infectionGroupDisparity`, `socializationGroupDisparity`, `vaccinationGroupDisparity` (and
  discrete counterparts): epidemic comparison metrics and metric properties.

## Source correspondence

* Main text Numerical Algorithm & Experiment Metrics (lines 334--345) of `arXiv:2512.23188`:
  `infectionPeakDiff`, `socializationPeakDiff`, `vaccinationPeakDiff`, `peakTimeSpan`,
  `infectionGroupDisparity`, `socializationGroupDisparity`, `vaccinationGroupDisparity`, and their
  discrete grid counterparts.
* SI Section 3 (`\label{subsec:alg}`, lines 671--698): `eulerForwardSIRSweep`,
  `eulerBackwardSIRSweep`, `algoVaccStep`, `existsUnique_fixedPoint_algoVacc`,
  `algoVacc_finite_termination`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_23188

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Discrete Time Grid, Optimal Controls, and Forward/Backward Euler Sweeps -/

/-- Discrete grid time `t_n = n * dt` on the uniform Euler mesh. -/
def gridTime (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt
@[simp, grind =] theorem gridTime_apply (dt : ℝ) (n : ℕ) : gridTime dt n = (n : ℝ) * dt := rfl
@[grind =] theorem gridTime_zero (dt : ℝ) : gridTime dt 0 = 0 := by simp [gridTime_apply]
theorem gridTime_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) : 0 ≤ gridTime dt n :=
  mul_nonneg (Nat.cast_nonneg n) hdt
theorem gridTime_le {N : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) {n : ℕ} (hn : n ≤ N) :
    gridTime dt n ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt

/-- Discrete weighted infected-socialization aggregate `Z_n^k` at grid step `n`. -/
def discreteAggregateZ (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ)
    (p : PopulationGroup → ℕ → EuclideanSpace ℝ SIRState) (k : PopulationGroup) (n : ℕ) : ℝ :=
  ∑ l : PopulationGroup,
    P.w k l * desiredSocialization P lam l .I (gridTime dt n) * p l n .I * P.m l
@[simp, grind =] theorem discreteAggregateZ_apply (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ)
    (p : PopulationGroup → ℕ → EuclideanSpace ℝ SIRState) (k : PopulationGroup) (n : ℕ) :
    discreteAggregateZ P lam dt p k n = ∑ l : PopulationGroup,
      P.w k l * desiredSocialization P lam l .I (gridTime dt n) * p l n .I * P.m l := rfl
theorem discreteAggregateZ_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T dt : ℝ} (hlam : IsContinuousPolicy lam T)
    {p : PopulationGroup → ℕ → EuclideanSpace ℝ SIRState} (k : PopulationGroup) {n : ℕ}
    (hn : gridTime dt n ∈ Icc 0 T) (hp : ∀ l, 0 ≤ p l n .I) :
    0 ≤ discreteAggregateZ P lam dt p k n :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hP.w_nonneg k l)
    (desiredSocialization_mem_Icc hP hlam l .I hn).1) (hp l)) (hP.m_nonneg l)
theorem discreteAggregateZ_le_one {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T dt : ℝ} (hlam : IsContinuousPolicy lam T)
    {p : PopulationGroup → ℕ → EuclideanSpace ℝ SIRState} (k : PopulationGroup) {n : ℕ}
    (hn : gridTime dt n ∈ Icc 0 T) (hp : ∀ l, p l n ∈ ODE.massSimplex SIRState 1) :
    discreteAggregateZ P lam dt p k n ≤ 1 := by
  rw [discreteAggregateZ_apply, ← hP.sum_m_eq_one]; refine Finset.sum_le_sum fun l _ ↦ ?_
  have hd := desiredSocialization_mem_Icc hP hlam l .I hn
  have hw := (mul_le_mul (hP.w_le_one k l) hd.2 hd.1 zero_le_one).trans_eq (mul_one _)
  have hp' := (mul_le_mul hw (ODE.coord_le_of_mem_massSimplex (hp l) .I) ((hp l).1 .I)
    zero_le_one).trans_eq (mul_one _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' (hP.m_nonneg l)
section DiscreteControls
variable (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)

/-- Unclipped optimal susceptible socialization formula at `(t, z, u)`. -/
noncomputable def unclippedDiscreteAlphaS (t z : ℝ) (u : EuclideanSpace ℝ SIRState) : ℝ :=
  desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I) / (2 * P.cLam k)
/-- Unclipped optimal vaccination formula at `u`. -/
noncomputable def unclippedDiscreteNu (u : EuclideanSpace ℝ SIRState) : ℝ :=
  P.kappa k * (u .S - u .R) / (2 * P.cNu k)
/-- Box-projected optimal susceptible socialization `\hat{\alpha}_t^k(S) ∈ [0, 1]`. -/
noncomputable def discreteOptAlphaS (t z : ℝ) (u : EuclideanSpace ℝ SIRState) : ℝ :=
  Dynamics.quadControlMinimizer zero_le_one (P.cLam k)
    (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I))
@[simp, grind =] theorem discreteOptAlphaS_apply (t z : ℝ) (u : EuclideanSpace ℝ SIRState) :
    discreteOptAlphaS P lam k t z u = Dynamics.quadControlMinimizer zero_le_one (P.cLam k)
      (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I)) := rfl
theorem discreteOptAlphaS_mem_Icc (t z : ℝ) (u : EuclideanSpace ℝ SIRState) :
    discreteOptAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1 :=
  Dynamics.quadControlMinimizer_mem_Icc zero_le_one _ _
/-- Box-projected optimal socialization `\hat{\alpha}_t^k(e) ∈ [0, 1]` for `e ∈ {S, I, R}`. -/
noncomputable def discreteOptAlpha (t z : ℝ) (u : EuclideanSpace ℝ SIRState) (e : SIRState) : ℝ :=
  if e = .S then discreteOptAlphaS P lam k t z u else desiredSocialization P lam k e t
@[simp, grind =] theorem discreteOptAlpha_S (t z : ℝ) (u : EuclideanSpace ℝ SIRState) :
    discreteOptAlpha P lam k t z u .S = discreteOptAlphaS P lam k t z u := rfl
@[simp, grind =] theorem discreteOptAlpha_I (t z : ℝ) (u : EuclideanSpace ℝ SIRState) :
    discreteOptAlpha P lam k t z u .I = desiredSocialization P lam k .I t := by
  simp [discreteOptAlpha]
@[simp, grind =] theorem discreteOptAlpha_R (t z : ℝ) (u : EuclideanSpace ℝ SIRState) :
    discreteOptAlpha P lam k t z u .R = desiredSocialization P lam k .R t := by
  simp [discreteOptAlpha]
/-- Box-projected optimal vaccination rate `\hat{\nu}_t^k ∈ [0, V]` (`0 ≤ V`). -/
noncomputable def discreteOptNuBounded {V : ℝ} (hV : 0 ≤ V) (u : EuclideanSpace ℝ SIRState) : ℝ :=
  Dynamics.quadControlMinimizer hV (P.cNu k) (P.kappa k * (u .S - u .R))
@[simp, grind =] theorem discreteOptNuBounded_apply {V : ℝ} (hV : 0 ≤ V)
    (u : EuclideanSpace ℝ SIRState) : discreteOptNuBounded P k hV u =
    Dynamics.quadControlMinimizer hV (P.cNu k) (P.kappa k * (u .S - u .R)) := rfl
theorem discreteOptNuBounded_mem_Icc {V : ℝ} (hV : 0 ≤ V) (u : EuclideanSpace ℝ SIRState) :
    discreteOptNuBounded P k hV u ∈ Icc (0 : ℝ) V := Dynamics.quadControlMinimizer_mem_Icc hV _ _
end DiscreteControls
private lemma quadControlMinimizer_eq_of_mem {V c a v : ℝ} (hV : 0 ≤ V) (hc : 0 < c)
    (heq : a = 2 * c * v) (hm : v ∈ Icc (0 : ℝ) V) :
    Dynamics.quadControlMinimizer hV c a = v := by
  have hm' : a ∈ Icc (2 * c * 0) (2 * c * V) :=
    heq ▸ ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  rw [Dynamics.quadControlMinimizer_eq_div_of_mem hV hc hm', heq,
    mul_div_cancel_left₀ _ (by linarith)]
theorem discreteOptAlphaS_eq_unclipped {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (t z : ℝ)
    (u : EuclideanSpace ℝ SIRState) (hm : unclippedDiscreteAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1) :
    discreteOptAlphaS P lam k t z u = unclippedDiscreteAlphaS P lam k t z u :=
  quadControlMinimizer_eq_of_mem zero_le_one (hP.cLam_pos k)
    (by have := (hP.cLam_pos k).ne'; dsimp [unclippedDiscreteAlphaS]; field_simp) hm
theorem discreteOptAlpha_mem_Icc {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ) (u : EuclideanSpace ℝ SIRState)
    (e : SIRState) : discreteOptAlpha P lam k t z u e ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact discreteOptAlphaS_mem_Icc P lam k t z u
  · simpa only [discreteOptAlpha_I] using desiredSocialization_mem_Icc hP hlam k .I ht
  · simpa only [discreteOptAlpha_R] using desiredSocialization_mem_Icc hP hlam k .R ht
theorem discreteOptNuBounded_eq_unclipped {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (u : EuclideanSpace ℝ SIRState)
    (hm : unclippedDiscreteNu P k u ∈ Icc (0 : ℝ) V) :
    discreteOptNuBounded P k hV u = unclippedDiscreteNu P k u :=
  quadControlMinimizer_eq_of_mem hV (hP.cNu_pos k)
    (by have := (hP.cNu_pos k).ne'; dsimp [unclippedDiscreteNu]; field_simp) hm
section EulerSteps
variable (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
  (dt t z alphaS nu : ℝ)

/-- Explicit forward Euler state-distribution update step for group `k`. -/
noncomputable def eulerForwardSIRStep (p : EuclideanSpace ℝ SIRState) :
    EuclideanSpace ℝ SIRState := p + dt • controlledSIRDrift P k z alphaS nu p
@[simp, grind =] theorem eulerForwardSIRStep_apply (p : EuclideanSpace ℝ SIRState)
    (e : SIRState) : eulerForwardSIRStep P k dt z alphaS nu p e =
    p e + dt * controlledSIRDrift P k z alphaS nu p e := rfl
@[simp, grind =] theorem eulerForwardSIRStep_S (p : EuclideanSpace ℝ SIRState) :
    eulerForwardSIRStep P k dt z alphaS nu p .S = p .S +
      dt * (-(P.beta k * alphaS * z) * p .S - P.kappa k * nu * p .S + P.eta k * p .R) := rfl
@[simp, grind =] theorem eulerForwardSIRStep_I (p : EuclideanSpace ℝ SIRState) :
    eulerForwardSIRStep P k dt z alphaS nu p .I =
      p .I + dt * (P.beta k * alphaS * z * p .S - P.gamma k * p .I) := rfl
@[simp, grind =] theorem eulerForwardSIRStep_R (p : EuclideanSpace ℝ SIRState) :
    eulerForwardSIRStep P k dt z alphaS nu p .R =
      p .R + dt * (P.gamma k * p .I + P.kappa k * nu * p .S - P.eta k * p .R) := rfl
/-- Exact probability mass conservation for a single forward Euler step. -/
theorem sum_eulerForwardSIRStep (p : EuclideanSpace ℝ SIRState) :
    ∑ e : SIRState, eulerForwardSIRStep P k dt z alphaS nu p e = ∑ e : SIRState, p e := by
  simp only [sum_SIRState, eulerForwardSIRStep_S, eulerForwardSIRStep_I, eulerForwardSIRStep_R]
  ring
/-- Explicit backward Euler HJB value-function update step for group `k`. -/
noncomputable def eulerBackwardSIRStep (uNext : EuclideanSpace ℝ SIRState) :
    EuclideanSpace ℝ SIRState := WithLp.toLp 2 fun e ↦
  uNext e + dt * (∑ e' : SIRState, controlledSIRGenerator P k z alphaS nu e e' * uNext e' +
    runningCost P lam k t e (if e = .S then alphaS else desiredSocialization P lam k e t) nu)
@[simp, grind =] theorem eulerBackwardSIRStep_S (uNext : EuclideanSpace ℝ SIRState) :
    eulerBackwardSIRStep P lam k dt t z alphaS nu uNext .S = uNext .S + dt *
      (P.beta k * alphaS * z * (uNext .I - uNext .S) + P.kappa k * nu * (uNext .R - uNext .S) +
        P.cLam k * (desiredSocialization P lam k .S t - alphaS) ^ 2 + P.cNu k * nu ^ 2) := by
  simp only [eulerBackwardSIRStep, PiLp.toLp_apply, ↓reduceIte, sum_SIRState,
    controlledSIRGenerator_S_S, controlledSIRGenerator_S_I, controlledSIRGenerator_S_R,
    runningCost_S]; ring
@[simp, grind =] theorem eulerBackwardSIRStep_I (uNext : EuclideanSpace ℝ SIRState) :
    eulerBackwardSIRStep P lam k dt t z alphaS nu uNext .I =
      uNext .I + dt * (P.gamma k * (uNext .R - uNext .I) + P.cI k) := by
  simp only [eulerBackwardSIRStep, PiLp.toLp_apply, reduceCtorEq, ↓reduceIte, sum_SIRState,
    controlledSIRGenerator_I_S, controlledSIRGenerator_I_I, controlledSIRGenerator_I_R,
    runningCost_I, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]; ring
@[simp, grind =] theorem eulerBackwardSIRStep_R (uNext : EuclideanSpace ℝ SIRState) :
    eulerBackwardSIRStep P lam k dt t z alphaS nu uNext .R =
      uNext .R + dt * (P.eta k * (uNext .S - uNext .R)) := by
  simp only [eulerBackwardSIRStep, PiLp.toLp_apply, reduceCtorEq, ↓reduceIte, sum_SIRState,
    controlledSIRGenerator_R_S, controlledSIRGenerator_R_I, controlledSIRGenerator_R_R,
    runningCost_R, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]; ring
end EulerSteps
/-- Simplex preservation of `eulerForwardSIRStep` under admissible parameters and CFL bounds. -/
theorem eulerForwardSIRStep_mem_massSimplex {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {dt z alphaS nu : ℝ} (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS)
    (hnu : 0 ≤ nu) {p : EuclideanSpace ℝ SIRState} (hp : p ∈ ODE.massSimplex SIRState 1)
    (hcfl : dt * (P.beta k * alphaS * z + P.kappa k * nu) ≤ 1 ∧ dt * P.gamma k ≤ 1 ∧
      dt * P.eta k ≤ 1) :
    eulerForwardSIRStep P k dt z alphaS nu p ∈ ODE.massSimplex SIRState 1 := by
  refine ⟨fun e ↦ ?_, (sum_eulerForwardSIRStep P k dt z alphaS nu p).trans hp.2⟩
  cases e
  · rw [eulerForwardSIRStep_S]; nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.1) (hp.1 .S),
      mul_nonneg hdt (mul_nonneg (hP.eta_nonneg k) (hp.1 .R))]
  · rw [eulerForwardSIRStep_I]; nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.1) (hp.1 .I),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (mul_nonneg (hP.beta_nonneg k) ha) hz) (hp.1 .S))]
  · rw [eulerForwardSIRStep_R]; nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.2) (hp.1 .R),
      mul_nonneg hdt (mul_nonneg (hP.gamma_nonneg k) (hp.1 .I)),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.kappa_nonneg k) hnu) (hp.1 .S))]
/-- Forward Euler sweep iterating from initial state `P.p0 k` across `n : Fin (N + 1)`. -/
noncomputable def eulerForwardSIRSweep (N : ℕ) (P : EpidemicParams) (k : PopulationGroup)
    (dt : ℝ) (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : EuclideanSpace ℝ SIRState :=
  Nat.rec (P.p0 k) (fun m prev ↦ if hm : m < N + 1 then
    eulerForwardSIRStep P k dt (z ⟨m, hm⟩) (alphaS ⟨m, hm⟩) (nu ⟨m, hm⟩) prev else 0) n.1
@[simp, grind =] theorem eulerForwardSIRSweep_zero (N : ℕ) (P : EpidemicParams)
    (k : PopulationGroup) (dt : ℝ) (z alphaS nu : Fin (N + 1) → ℝ) :
    eulerForwardSIRSweep N P k dt z alphaS nu 0 = P.p0 k := rfl
theorem eulerForwardSIRSweep_succ (N : ℕ) (P : EpidemicParams) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) {n : ℕ} (hn : n < N) :
    eulerForwardSIRSweep N P k dt z alphaS nu ⟨n + 1, by omega⟩ = eulerForwardSIRStep P k dt
      (z ⟨n, by omega⟩) (alphaS ⟨n, by omega⟩) (nu ⟨n, by omega⟩)
      (eulerForwardSIRSweep N P k dt z alphaS nu ⟨n, by omega⟩) := by
  change (if hm : n < N + 1 then _ else 0) = _; split_ifs with hm; exacts [rfl, by omega]
/-- Forward Euler sweep preserves `ODE.massSimplex SIRState 1` at every grid point `n`. -/
theorem eulerForwardSIRSweep_mem_massSimplex {N : ℕ} {P : EpidemicParams}
    (hP : IsAdmissibleParams P) (k : PopulationGroup) {dt : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n) (hcfl : ∀ n, dt * (P.beta k * alphaS n * z n + P.kappa k * nu n) ≤ 1 ∧
      dt * P.gamma k ≤ 1 ∧ dt * P.eta k ≤ 1) (n : Fin (N + 1)) :
    eulerForwardSIRSweep N P k dt z alphaS nu n ∈ ODE.massSimplex SIRState 1 := by
  rcases n with ⟨m, hm⟩; induction m with
  | zero => simpa only [Fin.zero_eta, eulerForwardSIRSweep_zero] using hP.p0_mem k
  | succ m ih =>
      rw [eulerForwardSIRSweep_succ N P k dt z alphaS nu (Nat.succ_lt_succ_iff.mp hm)]
      exact eulerForwardSIRStep_mem_massSimplex hP k hdt (hz ⟨m, by omega⟩) (ha ⟨m, by omega⟩)
        (hnu ⟨m, by omega⟩) (ih (by omega)) (hcfl ⟨m, by omega⟩)
/-- Coordinatewise monotonicity of `eulerBackwardSIRStep` in `uNext` under the CFL condition. -/
theorem eulerBackwardSIRStep_mono {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.beta k * alphaS * z + P.kappa k * nu) ≤ 1 ∧ dt * P.gamma k ≤ 1 ∧
      dt * P.eta k ≤ 1) {u₁ u₂ : EuclideanSpace ℝ SIRState} (hle : ∀ e, u₁ e ≤ u₂ e)
    (e : SIRState) : eulerBackwardSIRStep P lam k dt t z alphaS nu u₁ e ≤
      eulerBackwardSIRStep P lam k dt t z alphaS nu u₂ e := by
  cases e
  · rw [eulerBackwardSIRStep_S, eulerBackwardSIRStep_S]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.1) (sub_nonneg.mpr (hle .S)),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (mul_nonneg (hP.beta_nonneg k) ha) hz)
        (sub_nonneg.mpr (hle .I))),
      mul_nonneg hdt (mul_nonneg (mul_nonneg (hP.kappa_nonneg k) hnu) (sub_nonneg.mpr (hle .R)))]
  · rw [eulerBackwardSIRStep_I, eulerBackwardSIRStep_I]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.1) (sub_nonneg.mpr (hle .I)),
      mul_nonneg hdt (mul_nonneg (hP.gamma_nonneg k) (sub_nonneg.mpr (hle .R)))]
  · rw [eulerBackwardSIRStep_R, eulerBackwardSIRStep_R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcfl.2.2) (sub_nonneg.mpr (hle .R)),
      mul_nonneg hdt (mul_nonneg (hP.eta_nonneg k) (sub_nonneg.mpr (hle .S)))]
/-- Nonnegativity preservation of `eulerBackwardSIRStep` under the CFL condition. -/
theorem eulerBackwardSIRStep_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.beta k * alphaS * z + P.kappa k * nu) ≤ 1 ∧ dt * P.gamma k ≤ 1 ∧
      dt * P.eta k ≤ 1) {uNext : EuclideanSpace ℝ SIRState} (hu : ∀ e, 0 ≤ uNext e)
    (e : SIRState) : 0 ≤ eulerBackwardSIRStep P lam k dt t z alphaS nu uNext e := by
  refine le_trans ?_ (eulerBackwardSIRStep_mono hP lam k hdt hz ha hnu hcfl (u₁ := 0) hu e)
  cases e
  · rw [eulerBackwardSIRStep_S]; simp only [PiLp.zero_apply, sub_zero, mul_zero, zero_add]
    exact mul_nonneg hdt (add_nonneg (mul_nonneg (hP.cLam_pos k).le (sq_nonneg _))
      (mul_nonneg (hP.cNu_pos k).le (sq_nonneg _)))
  · rw [eulerBackwardSIRStep_I]; simp [mul_nonneg hdt (hP.cI_nonneg k)]
  · rw [eulerBackwardSIRStep_R]; simp
/-- Upper bound for a single `eulerBackwardSIRStep` in terms of `M` and the step running cost. -/
theorem eulerBackwardSIRStep_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt t z alphaS nu M : ℝ}
    (hdt : 0 ≤ dt) (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu)
    (hcfl : dt * (P.beta k * alphaS * z + P.kappa k * nu) ≤ 1 ∧ dt * P.gamma k ≤ 1 ∧
      dt * P.eta k ≤ 1) {uNext : EuclideanSpace ℝ SIRState} (hu : ∀ e, uNext e ≤ M)
    (e : SIRState) : eulerBackwardSIRStep P lam k dt t z alphaS nu uNext e ≤
      M + dt * max (runningCost P lam k t .S alphaS nu) (P.cI k) := by
  refine (eulerBackwardSIRStep_mono hP lam k hdt hz ha hnu hcfl
    (u₂ := WithLp.toLp 2 fun _ ↦ M) hu e).trans ?_
  have hmax : 0 ≤ max (runningCost P lam k t .S alphaS nu) (P.cI k) :=
    le_max_of_le_right (hP.cI_nonneg k)
  cases e
  · rw [eulerBackwardSIRStep_S]; simp only [sub_self, mul_zero, add_zero, zero_add]
    nlinarith [runningCost_S P lam k t alphaS nu,
      mul_le_mul_of_nonneg_left (le_max_left (runningCost P lam k t .S alphaS nu) (P.cI k)) hdt]
  · rw [eulerBackwardSIRStep_I]; simp only [sub_self, mul_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (runningCost P lam k t .S alphaS nu)
      (P.cI k)) hdt]
  · rw [eulerBackwardSIRStep_R]; simp only [sub_self, mul_zero]; nlinarith
/-- Backward Euler sweep solving backward from terminal condition `u_N = 0`. -/
noncomputable def eulerBackwardSIRSweep (N : ℕ) (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : EuclideanSpace ℝ SIRState :=
  Nat.rec (0 : EuclideanSpace ℝ SIRState) (fun d prev ↦
    if h : N - (d + 1) < N + 1 then eulerBackwardSIRStep P lam k dt
      (gridTime dt (N - (d + 1))) (z ⟨N - (d + 1), h⟩) (alphaS ⟨N - (d + 1), h⟩)
      (nu ⟨N - (d + 1), h⟩) prev else 0) (N - n.1)
@[simp, grind =] theorem eulerBackwardSIRSweep_last (N : ℕ) (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) :
    eulerBackwardSIRSweep N P lam k dt z alphaS nu ⟨N, Nat.lt_succ_self N⟩ = 0 := by
  dsimp only [eulerBackwardSIRSweep]; rw [Nat.sub_self]; rfl
theorem eulerBackwardSIRSweep_step (N : ℕ) (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (dt : ℝ)
    (z alphaS nu : Fin (N + 1) → ℝ) {n : ℕ} (hn : n < N) :
    eulerBackwardSIRSweep N P lam k dt z alphaS nu ⟨n, by omega⟩ = eulerBackwardSIRStep P lam k
      dt (gridTime dt n) (z ⟨n, by omega⟩) (alphaS ⟨n, by omega⟩) (nu ⟨n, by omega⟩)
        (eulerBackwardSIRSweep N P lam k dt z alphaS nu ⟨n + 1, by omega⟩) := by
  dsimp only [eulerBackwardSIRSweep]; rw [show N - n = (N - (n + 1)) + 1 by omega]
  change (if h : N - (N - (n + 1) + 1) < N + 1 then _ else 0) = _
  split_ifs with h; exacts [by simp only [show N - ((N - (n + 1)) + 1) = n by omega], by omega]

private lemma eulerBackwardSIRSweep_ind {N : ℕ} {P : EpidemicParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {k : PopulationGroup} {dt : ℝ}
    {z alphaS nu : Fin (N + 1) → ℝ} (Q : ℕ → EuclideanSpace ℝ SIRState → Prop) (h0 : Q 0 0)
    (hstep : ∀ d < N, ∀ u, Q d u → Q (d + 1) (eulerBackwardSIRStep P lam k dt
      (gridTime dt (N - (d + 1))) (z ⟨N - (d + 1), by omega⟩) (alphaS ⟨N - (d + 1), by omega⟩)
      (nu ⟨N - (d + 1), by omega⟩) u)) (n : Fin (N + 1)) :
    Q (N - n.1) (eulerBackwardSIRSweep N P lam k dt z alphaS nu n) := by
  rcases n with ⟨m, hm⟩
  have hind : ∀ d ≤ N,
      Q d (eulerBackwardSIRSweep N P lam k dt z alphaS nu ⟨N - d, by omega⟩) := by
    intro d hd; induction d with
    | zero => simpa only [Nat.sub_zero, eulerBackwardSIRSweep_last] using h0
    | succ d ih =>
        rw [eulerBackwardSIRSweep_step N P lam k dt z alphaS nu (n := N - (d + 1)) (by omega),
          show (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hstep d (by omega) _ (ih (by omega))
  simpa [Fin.ext_iff, show N - (N - m) = m by omega] using hind (N - m) (Nat.sub_le N m)

/-- Backward Euler sweep preserves nonnegativity at every grid point under the CFL condition. -/
theorem eulerBackwardSIRSweep_nonneg {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n) (hcfl : ∀ n, dt * (P.beta k * alphaS n * z n + P.kappa k * nu n) ≤ 1 ∧
      dt * P.gamma k ≤ 1 ∧ dt * P.eta k ≤ 1) (n : Fin (N + 1)) (e : SIRState) :
    0 ≤ eulerBackwardSIRSweep N P lam k dt z alphaS nu n e :=
  eulerBackwardSIRSweep_ind (fun _ u ↦ ∀ e', 0 ≤ u e') (fun _ ↦ le_rfl)
    (fun d _ _ hu e' ↦ eulerBackwardSIRStep_nonneg hP lam k hdt (hz ⟨N - (d + 1), by omega⟩)
      (ha ⟨N - (d + 1), by omega⟩) (hnu ⟨N - (d + 1), by omega⟩)
      (hcfl ⟨N - (d + 1), by omega⟩) hu e') n e

/-- Uniform horizon bound on the backward Euler sweep under the CFL condition. -/
theorem eulerBackwardSIRSweep_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) {dt C : ℝ} (hdt : 0 ≤ dt)
    {z alphaS nu : Fin (N + 1) → ℝ} (hz : ∀ n, 0 ≤ z n) (ha : ∀ n, 0 ≤ alphaS n)
    (hnu : ∀ n, 0 ≤ nu n) (hcfl : ∀ n, dt * (P.beta k * alphaS n * z n + P.kappa k * nu n) ≤ 1 ∧
      dt * P.gamma k ≤ 1 ∧ dt * P.eta k ≤ 1) (hC : ∀ n : Fin (N + 1),
      max (runningCost P lam k (gridTime dt n.1) .S (alphaS n) (nu n)) (P.cI k) ≤ C)
    (n : Fin (N + 1)) (e : SIRState) :
    eulerBackwardSIRSweep N P lam k dt z alphaS nu n e ≤ ((N - n.1 : ℕ) : ℝ) * dt * C :=
  eulerBackwardSIRSweep_ind (fun d u ↦ ∀ e', u e' ≤ (d : ℝ) * dt * C) (by simp)
    (fun d _ _ hu e' ↦ by
      have hs := eulerBackwardSIRStep_le hP lam k (t := gridTime dt (N - (d + 1))) hdt
        (hz ⟨N - (d + 1), by omega⟩) (ha ⟨N - (d + 1), by omega⟩)
        (hnu ⟨N - (d + 1), by omega⟩) (hcfl ⟨N - (d + 1), by omega⟩) hu e'
      have hc := mul_le_mul_of_nonneg_left (hC ⟨N - (d + 1), by omega⟩) hdt
      dsimp only at hc; push_cast; linarith) n e

/-! ### 2. Fixed-Point Algorithm `algo:vacc`, Convergence, and Finite Termination -/

/-- Discrete state-value grid pair `(p, u)` over `6` groups and `N + 1` time points. -/
abbrev DiscreteSIRState (N : ℕ) : Type :=
  (PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) ×
    (PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState)

/-- Single forward-backward sweep step on `DiscreteSIRState N` updating `p` forward and `u`
backward via optimal box-projected controls. -/
noncomputable def algoVaccStep (N : ℕ) (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (dt : ℝ) {V : ℝ} (hV : 0 ≤ V)
    (x : DiscreteSIRState N) : DiscreteSIRState N :=
  let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin (N + 1)) ↦ discreteAggregateZ P lam dt pNat k n.1
  let aS := fun k n ↦ discreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  let nu := fun k n ↦ discreteOptNuBounded P k hV (x.2 k n)
  (fun k ↦ eulerForwardSIRSweep N P k dt (z k) (aS k) (nu k),
   fun k ↦ eulerBackwardSIRSweep N P lam k dt (z k) (aS k) (nu k))
/-- Banach contraction, uniqueness, and geometric convergence on `DiscreteSIRState N`. -/
theorem existsUnique_fixedPoint_algoVacc {N : ℕ} {K : Set (DiscreteSIRState N)}
    (hK : IsClosed K) (hKne : K.Nonempty) {Φ : DiscreteSIRState N → DiscreteSIRState N} {L : ℝ}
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

/-- Geometric decay of successive iterate increments `dist (Φ^[j + 1] x₀) (Φ^[j] x₀)`. -/
theorem algoVacc_dist_iterate_succ_le {M : Type*} [MetricSpace M] {K : Set M} {Φ : M → M} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) {x₀ : M} (hx₀ : x₀ ∈ K) (j : ℕ) :
    dist (Φ^[j + 1] x₀) (Φ^[j] x₀) ≤ L ^ j * dist (Φ x₀) x₀ := by
  induction j with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply' Φ (k + 1) x₀, pow_succ', mul_assoc]
    nth_rw 2 [Function.iterate_succ_apply' Φ k x₀]
    exact (hLip _ (hMaps.iterate (k + 1) hx₀) _ (hMaps.iterate k hx₀)).trans
      (mul_le_mul_of_nonneg_left ih hL0)

/-- Explicit finite termination of a contractive discrete fixed-point iteration: for every
`eps > 0` and `x₀ ∈ K`, some `J` (`L ^ J * dist (Φ x₀) x₀ ≤ eps`) bounds all increments
`j ≥ J`. -/
theorem algoVacc_finite_termination {N : ℕ} {K : Set (DiscreteSIRState N)}
    {Φ : DiscreteSIRState N → DiscreteSIRState N} {L eps : ℝ} (hMaps : MapsTo Φ K K)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (heps : 0 < eps) {x₀ : DiscreteSIRState N} (hx₀ : x₀ ∈ K) :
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

/-- Concrete `N = 2` sweep witness on `calibratedSIRParams` (`dt = 1`, `V = 1`,
`permissivePolicy`): `algoVaccStep` preserves `massSimplex` and gives positive infected value. -/
theorem witness_calibrated_discreteSweep :
    let x₀ : DiscreteSIRState 2 := (fun k _ ↦ calibratedSIRParams.p0 k, fun _ _ ↦ 0)
    let x₁ := algoVaccStep 2 calibratedSIRParams permissivePolicy 1 zero_le_one x₀
    (∀ k n, x₁.1 k n ∈ ODE.massSimplex SIRState 1) ∧
    (∀ k n e, 0 ≤ x₁.2 k n e) ∧ (∀ k, 0 < x₁.2 k ⟨1, by decide⟩ .I) := by
  intro x₀ x₁; have hP := isAdmissibleParams_calibratedSIRParams
  have hlam := isContinuousPolicy_permissivePolicy 2
  let pNat := fun l m ↦ if h : m < 3 then x₀.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin 3) ↦
    discreteAggregateZ calibratedSIRParams permissivePolicy 1 pNat k n.1
  let aS := fun k n ↦ discreteOptAlphaS calibratedSIRParams permissivePolicy k
    (gridTime 1 n.1) (z k n) (x₀.2 k n)
  let nu := fun k n ↦ discreteOptNuBounded calibratedSIRParams k zero_le_one (x₀.2 k n)
  have hgn (n : Fin 3) : gridTime 1 n.1 ∈ Icc (0 : ℝ) 2 := ⟨gridTime_nonneg zero_le_one n.1,
    (gridTime_le zero_le_one (Nat.lt_succ_iff.mp n.2)).trans (by norm_num)⟩
  have hp_mem (n : Fin 3) (l : PopulationGroup) : pNat l n.1 ∈ ODE.massSimplex SIRState 1 := by
    dsimp only [pNat]; split_ifs with h; exacts [hP.p0_mem l, absurd n.2 h]
  have hz_nn (k : PopulationGroup) (n : Fin 3) :=
    discreteAggregateZ_nonneg hP hlam k (hgn n) fun l ↦ (hp_mem n l).1 .I
  have hcfl (k : PopulationGroup) (n : Fin 3) :
      1 * (calibratedSIRParams.beta k * aS k n * z k n + calibratedSIRParams.kappa k * nu k n) ≤
        1 ∧ 1 * calibratedSIRParams.gamma k ≤ 1 ∧ 1 * calibratedSIRParams.eta k ≤ 1 := by
    have hb : calibratedSIRParams.beta k ≤ 0.4 := by cases k <;> norm_num
    have ha := discreteOptAlphaS_mem_Icc calibratedSIRParams permissivePolicy k (gridTime 1 n.1)
      (z k n) (x₀.2 k n)
    have hnu := discreteOptNuBounded_mem_Icc calibratedSIRParams k zero_le_one (x₀.2 k n)
    have h2 := mul_le_mul (mul_le_mul hb ha.2 ha.1 (by norm_num))
      (discreteAggregateZ_le_one hP hlam k (hgn n) (hp_mem n)) (hz_nn k n) (by norm_num)
    simp only [calibratedSIRParams_kappa, calibratedSIRParams_gamma, calibratedSIRParams_eta]
    exact ⟨by linarith [hnu.2], by norm_num, by norm_num⟩
  refine ⟨fun k n ↦ eulerForwardSIRSweep_mem_massSimplex hP k zero_le_one (hz_nn k)
      (fun _ ↦ (discreteOptAlphaS_mem_Icc _ _ _ _ _ _).1)
      (fun _ ↦ (discreteOptNuBounded_mem_Icc _ _ _ _).1) (hcfl k) n,
    fun k n e ↦ eulerBackwardSIRSweep_nonneg hP permissivePolicy k zero_le_one (hz_nn k)
      (fun _ ↦ (discreteOptAlphaS_mem_Icc _ _ _ _ _ _).1)
      (fun _ ↦ (discreteOptNuBounded_mem_Icc _ _ _ _).1) (hcfl k) n e, fun k ↦ ?_⟩
  dsimp only [x₁, algoVaccStep]
  rw [eulerBackwardSIRSweep_step 2 calibratedSIRParams permissivePolicy k 1 _ _ _ (by decide),
    show (⟨1 + 1, (by decide : 1 + 1 < 3)⟩ : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ from rfl,
    eulerBackwardSIRSweep_last, eulerBackwardSIRStep_I]
  simp only [PiLp.zero_apply, sub_zero, mul_zero, zero_add, one_mul]; cases k <;> norm_num

/-- Concrete `N = 2` fixed-point witness: `(sirBasisVec .S, 0)` is fixed by `algoVaccStep`. -/
theorem exists_discrete_algoVacc_fixedPoint :
    ∃ P lam, IsAdmissibleParams P ∧ IsContinuousPolicy lam 2 ∧
      let x_star : DiscreteSIRState 2 := (fun _ _ ↦ sirBasisVec .S, fun _ _ ↦ 0)
      algoVaccStep 2 P lam 1 zero_le_one x_star = x_star := by
  let P : EpidemicParams :=
    { calibratedSIRParams with cI := fun _ ↦ 0, p0 := fun _ ↦ sirBasisVec .S }
  rcases (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, _⟩
  have hP : IsAdmissibleParams P := (isAdmissibleParams_def _).mpr ⟨h1, h2, h3, h4, h5, h6,
    h7, h8, h9, fun _ ↦ le_rfl, h11, fun _ ↦ sirBasisVec_mem_massSimplex .S⟩
  let lam : PopulationGroup → SIRState → ℝ → ℝ := fun _ _ _ ↦ 1
  refine ⟨P, lam, hP, ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
  intro x_star; dsimp only [algoVaccStep]
  let pNat := fun l m ↦ if h : m < 3 then x_star.1 l ⟨m, h⟩ else 0
  let z := fun k (n : Fin 3) ↦ discreteAggregateZ P lam 1 pNat k n.1
  let aS := fun k n ↦ discreteOptAlphaS P lam k (gridTime 1 n.1) (z k n) (x_star.2 k n)
  let nu := fun k n ↦ discreteOptNuBounded P k zero_le_one (x_star.2 k n)
  have hz : ∀ k n, z k n = 0 := fun k n ↦ Finset.sum_eq_zero fun l _ ↦ by
    dsimp only [pNat]; split_ifs <;> simp [x_star, sirBasisVec_apply]
  have ha : ∀ k n, aS k n = 1 := fun k n ↦ by
    dsimp only [aS]; rw [hz, discreteOptAlphaS_eq_unclipped hP] <;>
      · rcases hk : k.authority with _ | _ <;> simp [unclippedDiscreteAlphaS, x_star, lam,
          desiredSocialization_follower, desiredSocialization_indifferent_S, hk]
  have hnu : ∀ k n, nu k n = 0 := fun k n ↦ by
    dsimp only [nu]; rw [discreteOptNuBounded_eq_unclipped hP] <;>
      simp [unclippedDiscreteNu, x_star]
  have hfwd (k : PopulationGroup) (n : Fin 3) :
      eulerForwardSIRSweep 2 P k 1 (z k) (aS k) (nu k) n = sirBasisVec .S := by
    fin_cases n; · rfl
    · rw [eulerForwardSIRSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide)]
      ext e; cases e <;> simp [P, hz, hnu, sirBasisVec_apply]
    · rw [eulerForwardSIRSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide),
        eulerForwardSIRSweep_succ 2 P k 1 (z k) (aS k) (nu k) (by decide)]
      ext e; cases e <;> simp [P, hz, hnu, sirBasisVec_apply]
  have hbwd (k : PopulationGroup) (n : Fin 3) :
      eulerBackwardSIRSweep 2 P lam k 1 (z k) (aS k) (nu k) n = 0 :=
    eulerBackwardSIRSweep_ind (fun _ u ↦ u = 0) rfl (fun _ _ _ hu ↦ by
      rw [hu]; ext e; cases e <;> simp only [PiLp.zero_apply]
      · simp only [eulerBackwardSIRStep_S, PiLp.zero_apply, sub_zero, mul_zero, zero_add, ha, hnu]
        rcases hk : k.authority with _ | _ <;>
          simp [lam, desiredSocialization_follower, desiredSocialization_indifferent_S, hk]
      · simp [eulerBackwardSIRStep_I, P]
      · simp [eulerBackwardSIRStep_R]) n
  exact Prod.ext (funext fun k ↦ funext fun n ↦ hfwd k n)
    (funext fun k ↦ funext fun n ↦ hbwd k n)

/-! ### 3. Three Epidemic Comparison Metrics (Main Text Lines 337--345) -/

/-- Infection peak difference `|sup_t p1(t, I) - sup_t p2(t, I)|` on `[0, T]`. -/
noncomputable def infectionPeakDiff (p1 p2 : ℝ → EuclideanSpace ℝ SIRState) (T : ℝ) : ℝ :=
  |sSup ((fun t ↦ p1 t .I) '' Icc 0 T) - sSup ((fun t ↦ p2 t .I) '' Icc 0 T)|
/-- Socialization peak difference `|inf_t a1(t) - inf_t a2(t)|` on `[0, T]`. -/
noncomputable def socializationPeakDiff (a1 a2 : ℝ → ℝ) (T : ℝ) : ℝ :=
  |sInf (a1 '' Icc 0 T) - sInf (a2 '' Icc 0 T)|
/-- Vaccination peak difference `|sup_t nu1(t) - sup_t nu2(t)|` on `[0, T]`. -/
noncomputable def vaccinationPeakDiff (nu1 nu2 : ℝ → ℝ) (T : ℝ) : ℝ :=
  |sSup (nu1 '' Icc 0 T) - sSup (nu2 '' Icc 0 T)|
/-- Discrete infection peak difference on `Fin (N + 1)`. -/
def discreteInfectionPeakDiff (N : ℕ) (p1 p2 : Fin (N + 1) → EuclideanSpace ℝ SIRState) : ℝ :=
  |Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p1 n .I) -
    Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p2 n .I)|
/-- Discrete socialization peak (minimum) difference on `Fin (N + 1)`. -/
def discreteSocializationPeakDiff (N : ℕ) (a1 a2 : Fin (N + 1) → ℝ) : ℝ :=
  |Finset.univ.inf' Finset.univ_nonempty a1 - Finset.univ.inf' Finset.univ_nonempty a2|
/-- Discrete vaccination peak difference on `Fin (N + 1)`. -/
def discreteVaccinationPeakDiff (N : ℕ) (nu1 nu2 : Fin (N + 1) → ℝ) : ℝ :=
  |Finset.univ.sup' Finset.univ_nonempty nu1 - Finset.univ.sup' Finset.univ_nonempty nu2|

theorem infectionPeakDiff_symm (p1 p2 : ℝ → EuclideanSpace ℝ SIRState) (T : ℝ) :
    infectionPeakDiff p1 p2 T = infectionPeakDiff p2 p1 T := abs_sub_comm _ _
theorem infectionPeakDiff_triangle (p1 p2 p3 : ℝ → EuclideanSpace ℝ SIRState) (T : ℝ) :
    infectionPeakDiff p1 p3 T ≤
      infectionPeakDiff p1 p2 T + infectionPeakDiff p2 p3 T := abs_sub_le _ _ _
theorem socializationPeakDiff_symm (a1 a2 : ℝ → ℝ) (T : ℝ) :
    socializationPeakDiff a1 a2 T = socializationPeakDiff a2 a1 T := abs_sub_comm _ _
theorem socializationPeakDiff_triangle (a1 a2 a3 : ℝ → ℝ) (T : ℝ) :
    socializationPeakDiff a1 a3 T ≤
      socializationPeakDiff a1 a2 T + socializationPeakDiff a2 a3 T := abs_sub_le _ _ _
theorem vaccinationPeakDiff_symm (nu1 nu2 : ℝ → ℝ) (T : ℝ) :
    vaccinationPeakDiff nu1 nu2 T = vaccinationPeakDiff nu2 nu1 T := abs_sub_comm _ _
theorem vaccinationPeakDiff_triangle (nu1 nu2 nu3 : ℝ → ℝ) (T : ℝ) :
    vaccinationPeakDiff nu1 nu3 T ≤
      vaccinationPeakDiff nu1 nu2 T + vaccinationPeakDiff nu2 nu3 T := abs_sub_le _ _ _
theorem discreteInfectionPeakDiff_symm (N : ℕ) (p1 p2 : Fin (N + 1) → EuclideanSpace ℝ SIRState) :
    discreteInfectionPeakDiff N p1 p2 = discreteInfectionPeakDiff N p2 p1 := abs_sub_comm _ _
theorem discreteInfectionPeakDiff_triangle (N : ℕ)
    (p1 p2 p3 : Fin (N + 1) → EuclideanSpace ℝ SIRState) : discreteInfectionPeakDiff N p1 p3 ≤
      discreteInfectionPeakDiff N p1 p2 + discreteInfectionPeakDiff N p2 p3 := abs_sub_le _ _ _

theorem infectionPeakDiff_le_one {p1 p2 : ℝ → EuclideanSpace ℝ SIRState} {T : ℝ} (hT : 0 ≤ T)
    (hp1 : ∀ t ∈ Icc 0 T, p1 t ∈ ODE.massSimplex SIRState 1)
    (hp2 : ∀ t ∈ Icc 0 T, p2 t ∈ ODE.massSimplex SIRState 1) :
    infectionPeakDiff p1 p2 T ≤ 1 := by
  have hm (p : ℝ → EuclideanSpace ℝ SIRState) (hp : ∀ t ∈ Icc 0 T, p t ∈ ODE.massSimplex _ 1) :
      sSup ((fun t ↦ p t .I) '' Icc 0 T) ∈ Icc (0 : ℝ) 1 :=
    ⟨(hp 0 (left_mem_Icc.mpr hT)).1 .I |>.trans (le_csSup ⟨1, by
        rintro _ ⟨t, ht, rfl⟩; exact ODE.coord_le_of_mem_massSimplex (hp t ht) .I⟩
      ⟨0, left_mem_Icc.mpr hT, rfl⟩), csSup_le ⟨p 0 .I, 0, left_mem_Icc.mpr hT, rfl⟩
        fun _ ⟨t, ht, hy⟩ ↦ hy ▸ ODE.coord_le_of_mem_massSimplex (hp t ht) .I⟩
  exact abs_le.mpr ⟨by linarith [(hm p1 hp1).1, (hm p2 hp2).2],
    by linarith [(hm p1 hp1).2, (hm p2 hp2).1]⟩

/-- Set of infection peak times in `[0, T]` attaining `max_{t ∈ [0, T]} p(t, I)`. -/
def peakTimes (p : ℝ → EuclideanSpace ℝ SIRState) (T : ℝ) : Set ℝ :=
  {t ∈ Icc 0 T | ∀ s ∈ Icc 0 T, p s .I ≤ p t .I}
/-- Predicate asserting `t` is an infection peak time for group `k` on `[0, T]`. -/
def isPeakTime (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState) (k : PopulationGroup)
    (T t : ℝ) : Prop := t ∈ peakTimes (p k) T
theorem peakTimes_nonempty {p : ℝ → EuclideanSpace ℝ SIRState} {T : ℝ} (hT : 0 ≤ T)
    (hp : ContinuousOn (fun t ↦ p t .I) (Icc 0 T)) : (peakTimes p T).Nonempty :=
  let ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hp
  ⟨t, ht, fun _ hs ↦ hmax hs⟩

/-- Peak time span `max_k t_k - min_k t_k` across the six population groups. -/
noncomputable def peakTimeSpan (peakTime : PopulationGroup → ℝ) : ℝ :=
  sSup (Set.range peakTime) - sInf (Set.range peakTime)
theorem peakTimeSpan_nonneg (peakTime : PopulationGroup → ℝ) : 0 ≤ peakTimeSpan peakTime :=
  sub_nonneg.mpr ((csInf_le (Set.finite_range peakTime).bddBelow ⟨.LF, rfl⟩).trans
    (le_csSup (Set.finite_range peakTime).bddAbove ⟨.LF, rfl⟩))
theorem peakTimeSpan_eq_zero_iff (peakTime : PopulationGroup → ℝ) :
    peakTimeSpan peakTime = 0 ↔ ∀ k l, peakTime k = peakTime l := by
  have hfin := Set.finite_range peakTime; rw [peakTimeSpan, sub_eq_zero]
  refine ⟨fun h k l ↦ ?_, fun h ↦ ?_⟩
  · linarith [csInf_le hfin.bddBelow ⟨k, rfl⟩, le_csSup hfin.bddAbove ⟨k, rfl⟩,
      csInf_le hfin.bddBelow ⟨l, rfl⟩, le_csSup hfin.bddAbove ⟨l, rfl⟩]
  · have hr : Set.range peakTime = {peakTime .LF} := by
      ext x; simp only [mem_range, mem_singleton_iff]
      exact ⟨by rintro ⟨k, rfl⟩; exact h k .LF, by rintro rfl; exact ⟨.LF, rfl⟩⟩
    rw [hr, csSup_singleton, csInf_singleton]
theorem peakTimeSpan_le {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState} {T : ℝ}
    {peakTime : PopulationGroup → ℝ} (hpk : ∀ k, isPeakTime p k T (peakTime k)) :
    peakTimeSpan peakTime ≤ T := by
  have hne : (Set.range peakTime).Nonempty := ⟨peakTime .LF, .LF, rfl⟩
  rw [peakTimeSpan]; linarith [csSup_le hne (by rintro _ ⟨k, rfl⟩; exact (hpk k).1.2),
    le_csInf hne (by rintro _ ⟨k, rfl⟩; exact (hpk k).1.1)]

/-- Earliest discrete grid index attaining `max_{n ∈ Fin (N + 1)} f n`. -/
noncomputable def discretePeakIndex (N : ℕ) (f : Fin (N + 1) → ℝ) : Fin (N + 1) :=
  (Finset.univ.filter fun n : Fin (N + 1) ↦ f n = Finset.univ.sup' Finset.univ_nonempty f).min'
    (by obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm⟩⟩)
theorem discretePeakIndex_eq_sup' (N : ℕ) (f : Fin (N + 1) → ℝ) :
    f (discretePeakIndex N f) = Finset.univ.sup' Finset.univ_nonempty f :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (by
    obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm⟩⟩))).2
theorem discretePeakIndex_le (N : ℕ) (f : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    f n ≤ f (discretePeakIndex N f) :=
  (Finset.le_sup' f (Finset.mem_univ n)).trans_eq (discretePeakIndex_eq_sup' N f).symm

/-- Discrete peak time span across groups on `Fin (N + 1)`. -/
noncomputable def discretePeakTimeSpan (N : ℕ) (dt : ℝ)
    (p : PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) : ℝ :=
  peakTimeSpan fun k ↦ gridTime dt (discretePeakIndex N fun n ↦ p k n .I).1
theorem discretePeakTimeSpan_nonneg (N : ℕ) (dt : ℝ)
    (p : PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) :
    0 ≤ discretePeakTimeSpan N dt p := peakTimeSpan_nonneg _
theorem discretePeakTimeSpan_le (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt)
    (p : PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) :
    discretePeakTimeSpan N dt p ≤ (N : ℝ) * dt := by
  have hne : (Set.range fun k ↦ gridTime dt (discretePeakIndex N fun n ↦ p k n .I).1).Nonempty :=
    ⟨gridTime dt (discretePeakIndex N fun n ↦ p .LF n .I).1, .LF, rfl⟩
  rw [discretePeakTimeSpan, peakTimeSpan]; linarith [csSup_le hne (by
      rintro _ ⟨k, rfl⟩; exact gridTime_le hdt (Nat.lt_succ_iff.mp (discretePeakIndex N _).2)),
    le_csInf hne (by rintro _ ⟨k, rfl⟩; exact gridTime_nonneg hdt _)]

/-- Infection group disparity `sup_{t ∈ [0, T]} (p^k(t, I) - p^l(t, I))`. -/
noncomputable def infectionGroupDisparity (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState)
    (k l : PopulationGroup) (T : ℝ) : ℝ := sSup ((fun t ↦ p k t .I - p l t .I) '' Icc 0 T)
/-- Susceptible socialization group disparity `sup_{t ∈ [0, T]} (a^k(t) - a^l(t))`. -/
noncomputable def socializationGroupDisparity (alpha : PopulationGroup → ℝ → ℝ)
    (k l : PopulationGroup) (T : ℝ) : ℝ := sSup ((fun t ↦ alpha k t - alpha l t) '' Icc 0 T)
/-- Vaccination group disparity `sup_{t ∈ [0, T]} (nu^k(t) - nu^l(t))`. -/
noncomputable def vaccinationGroupDisparity (nu : PopulationGroup → ℝ → ℝ)
    (k l : PopulationGroup) (T : ℝ) : ℝ := sSup ((fun t ↦ nu k t - nu l t) '' Icc 0 T)
/-- Discrete infection group disparity on `Fin (N + 1)`. -/
def discreteInfectionGroupDisparity (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) (k l : PopulationGroup) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ p k n .I - p l n .I
/-- Discrete socialization group disparity on `Fin (N + 1)`. -/
def discreteSocializationGroupDisparity (N : ℕ) (alpha : PopulationGroup → Fin (N + 1) → ℝ)
    (k l : PopulationGroup) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ alpha k n - alpha l n
/-- Discrete vaccination group disparity on `Fin (N + 1)`. -/
def discreteVaccinationGroupDisparity (N : ℕ) (nu : PopulationGroup → Fin (N + 1) → ℝ)
    (k l : PopulationGroup) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ nu k n - nu l n

private lemma sSup_diff_triangle {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hh : ContinuousOn h (Icc 0 T)) :
    sSup ((fun t ↦ f t - h t) '' Icc 0 T) ≤
      sSup ((fun t ↦ f t - g t) '' Icc 0 T) + sSup ((fun t ↦ g t - h t) '' Icc 0 T) :=
  csSup_le ⟨f 0 - h 0, 0, left_mem_Icc.mpr hT, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ by
    have h1 := le_csSup (isCompact_Icc.image_of_continuousOn (hf.sub hg)).bddAbove ⟨t, ht, rfl⟩
    have h2 := le_csSup (isCompact_Icc.image_of_continuousOn (hg.sub hh)).bddAbove ⟨t, ht, rfl⟩
    simp only [Pi.sub_apply] at h1 h2; dsimp only; linarith

theorem infectionGroupDisparity_self (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) : infectionGroupDisparity p k k T = 0 := by
  have himg : (fun t ↦ p k t .I - p k t .I) '' Icc 0 T = {0} := by
    ext y; simp only [sub_self, mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨0, left_mem_Icc.mpr hT, rfl⟩⟩
  rw [infectionGroupDisparity, himg, csSup_singleton]
theorem infectionGroupDisparity_le_one {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    (k l : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ∀ t ∈ Icc 0 T, p g t ∈ ODE.massSimplex SIRState 1) :
    infectionGroupDisparity p k l T ≤ 1 :=
  csSup_le ⟨p k 0 .I - p l 0 .I, 0, left_mem_Icc.mpr hT, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦
    hy ▸ by linarith [ODE.coord_le_of_mem_massSimplex (hp k t ht) .I, (hp l t ht).1 .I]
theorem infectionGroupDisparity_triangle {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    (k l m : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ g, ContinuousOn (fun t ↦ p g t .I) (Icc 0 T)) :
    infectionGroupDisparity p k m T ≤
      infectionGroupDisparity p k l T + infectionGroupDisparity p l m T :=
  sSup_diff_triangle hT (hp k) (hp l) (hp m)
theorem socializationGroupDisparity_triangle {alpha : PopulationGroup → ℝ → ℝ}
    (k l m : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (ha : ∀ g, ContinuousOn (alpha g) (Icc 0 T)) :
    socializationGroupDisparity alpha k m T ≤
      socializationGroupDisparity alpha k l T + socializationGroupDisparity alpha l m T :=
  sSup_diff_triangle hT (ha k) (ha l) (ha m)
theorem vaccinationGroupDisparity_triangle {nu : PopulationGroup → ℝ → ℝ}
    (k l m : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (hnu : ∀ g, ContinuousOn (nu g) (Icc 0 T)) :
    vaccinationGroupDisparity nu k m T ≤
      vaccinationGroupDisparity nu k l T + vaccinationGroupDisparity nu l m T :=
  sSup_diff_triangle hT (hnu k) (hnu l) (hnu m)
theorem discreteInfectionGroupDisparity_triangle (N : ℕ)
    (p : PopulationGroup → Fin (N + 1) → EuclideanSpace ℝ SIRState) (k l m : PopulationGroup) :
    discreteInfectionGroupDisparity N p k m ≤
      discreteInfectionGroupDisparity N p k l + discreteInfectionGroupDisparity N p l m :=
  Finset.sup'_le _ _ fun _ hn ↦ by
    simp only [discreteInfectionGroupDisparity] at *
    linarith [(Finset.le_sup' (fun x ↦ p k x .I - p l x .I) hn),
      (Finset.le_sup' (fun x ↦ p l x .I - p m x .I) hn)]

/-- Concrete verified evaluation of discrete and continuous analysis metrics on test profiles. -/
theorem witness_analysis_metrics :
    let p₁ : PopulationGroup → Fin 2 → EuclideanSpace ℝ SIRState := fun k n ↦
      WithLp.toLp 2 fun e ↦ match e with
        | .I => if k = .LI then if n = 0 then 3 / 10 else 1 / 10
                else if n = 1 then 2 / 10 else 1 / 10
        | _ => 0
    discreteInfectionPeakDiff 1 (p₁ .LI) (p₁ .HF) = 1 / 10 ∧ discretePeakTimeSpan 1 1 p₁ = 1 ∧
    discreteInfectionGroupDisparity 1 p₁ .LI .HF = 2 / 10 ∧
    socializationPeakDiff (fun _ ↦ 4 / 5) (fun _ ↦ 3 / 5) 1 = 1 / 5 := by
  intro p₁
  have hsup2 (f : Fin 2 → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  have hLI (n : Fin 2) : p₁ .LI n .I = if n = 0 then 3 / 10 else 1 / 10 := by fin_cases n <;> rfl
  have hoth {k : PopulationGroup} (hk : k ≠ .LI) (n : Fin 2) :
      p₁ k n .I = if n = 1 then 2 / 10 else 1 / 10 := by fin_cases n <;> simp [p₁, hk]
  have hidx (k : PopulationGroup) :
      discretePeakIndex 1 (fun n ↦ p₁ k n .I) = if k = .LI then 0 else 1 := by
    have heq := discretePeakIndex_eq_sup' 1 (fun n ↦ p₁ k n .I)
    generalize discretePeakIndex 1 (fun n ↦ p₁ k n .I) = m at heq ⊢
    by_cases hk : k = .LI <;> fin_cases m
    · simp [hk]
    · simp only [hk, ↓reduceIte, hsup2, hLI, Fin.isValue, one_ne_zero] at heq; norm_num at heq
    · simp only [↓reduceIte, hsup2, hoth hk, Fin.isValue, zero_ne_one] at heq; norm_num at heq
    · simp [hk]
  have hrange : (Set.range fun k ↦ gridTime 1 (discretePeakIndex 1 fun n ↦ p₁ k n .I).1) =
      {0, 1} := by
    ext t; simp only [mem_range, mem_insert_iff, mem_singleton_iff, hidx]
    exact ⟨by rintro ⟨k, rfl⟩; split_ifs <;> simp,
      by rintro (rfl | rfl); exacts [⟨.LI, by simp⟩, ⟨.HF, by simp⟩]⟩
  have himg : ∀ c : ℝ, (fun _ : ℝ ↦ c) '' Icc (0 : ℝ) 1 = {c} := fun c ↦ by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl,
      by rintro rfl; exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [discreteInfectionPeakDiff, hsup2, hLI, hoth (k := .HF) (by decide)]; norm_num
  · rw [discretePeakTimeSpan, peakTimeSpan, hrange, csSup_pair, csInf_pair]
    change max (0 : ℝ) 1 - min (0 : ℝ) 1 = 1; norm_num
  · simp only [discreteInfectionGroupDisparity, hsup2, hLI, hoth (k := .HF) (by decide)]; norm_num
  · rw [socializationPeakDiff, himg, himg, csInf_singleton, csInf_singleton]; norm_num

end Papers.arxiv_2512_23188
