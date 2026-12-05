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

public import Papers.arxiv_2512_23188.HJBVerification
public import Papers.arxiv_2512_23188.SurveyCalibration

import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# SIR Parameter Extrema, Lipschitz Estimates, and Backward HJB Stability

Parameter extrema, optimal-control and HJB-drift Lipschitz estimates (Step 0), backward HJB
subinterval well-posedness and Grönwall perturbation stability (Step 1), forward KFP drift
Lipschitz estimate, contraction threshold constants, and subinterval FBODE predicate for Liu, Yang,
Larsen, Martinez, and Dayanıklı (`arXiv:2512.23188`, SI Section 2, lines 594--669).

## Main declarations

* `maxBeta`, `maxGamma`, `minGamma`, `maxEta`, `maxKappa`, `minCostWeight`, `maxCostWeight`,
  `maxWeightMass`, `sirValueBound`: parameter extrema and a priori value bound.
* `abs_aggregateInfectedSocialization_sub_le`, `abs_optAlphaS_sub_le`, `abs_optNuBounded_sub_le`,
  `sirHJBDriftLip`, `lipschitzWith_sirHJBDriftBounded`: Step 0 Lipschitz estimates.
* `existsUnique_backwardHJBSol_on_Icc`, `norm_backwardHJBSol_sub_le`: Step 1 backward HJB
  subinterval well-posedness and Grönwall perturbation stability.
* `lipschitzOnWith_controlledSIRDrift`, `sirSweepCoeff`, `sirSubintervalShortTimeBound`,
  `sirShortTimeBound`, `IsSubintervalBoundedSIRFBODESolution`,
  `isSubintervalBoundedSIRFBODESolution_zero_iff`: contraction constants and subinterval predicate.

## Source correspondence

* SI Section 2 (`\label{the:mfg_nash_existence_uniqueness_SIR}`, lines 594--669) of
  `arXiv:2512.23188`: Step 0 and Step 1 estimates and contraction threshold constants.
* SI Section 2 (`Remark` Numerical benefit, lines 599--601) of `arXiv:2512.23188`:
  `sirSubintervalShortTimeBound`, `IsSubintervalBoundedSIRFBODESolution`.

## Formalization Notes

In SI Section 2 (lines 627--647, Step 1), the printed differential inequality bounds
`(d/dt) ‖Δu_t‖^2` from above rather than below and writes `exp(A₁ (t - s))` on `t ≤ s`;
`norm_backwardHJBSol_sub_le` establishes the sound time-reversed Grönwall stability estimate.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

/-! ### 1. Parameter extrema, value bound, and Step 0 Lipschitz estimates -/

/-- Maximum transmission rate `max_k beta^k` across the six population groups. -/
def maxBeta (P : EpidemicParams) : ℝ := Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.beta
lemma maxBeta_def (P : EpidemicParams) :
    maxBeta P = Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.beta := by rfl
/-- Maximum recovery rate `max_k gamma^k` across the six population groups. -/
def maxGamma (P : EpidemicParams) : ℝ := Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.gamma
lemma maxGamma_def (P : EpidemicParams) :
    maxGamma P = Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.gamma := by rfl
/-- Minimum recovery rate `min_k gamma^k` across the six population groups. -/
def minGamma (P : EpidemicParams) : ℝ := Finset.univ.inf' ⟨.LF, Finset.mem_univ _⟩ P.gamma
lemma minGamma_def (P : EpidemicParams) :
    minGamma P = Finset.univ.inf' ⟨.LF, Finset.mem_univ _⟩ P.gamma := by rfl
/-- Maximum immunity waning rate `max_k eta^k` across the six population groups. -/
def maxEta (P : EpidemicParams) : ℝ := Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.eta
lemma maxEta_def (P : EpidemicParams) :
    maxEta P = Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.eta := by rfl
/-- Maximum vaccine effectiveness rate `max_k kappa^k` across the six population groups. -/
def maxKappa (P : EpidemicParams) : ℝ := Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.kappa
lemma maxKappa_def (P : EpidemicParams) :
    maxKappa P = Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.kappa := by rfl
/-- Minimum strictly positive control cost weight `min_k min(c_lam^k, c_nu^k)`. -/
def minCostWeight (P : EpidemicParams) : ℝ :=
  Finset.univ.inf' ⟨.LF, Finset.mem_univ _⟩ fun k ↦ min (P.cLam k) (P.cNu k)
lemma minCostWeight_def (P : EpidemicParams) : minCostWeight P =
    Finset.univ.inf' ⟨.LF, Finset.mem_univ _⟩ fun k ↦ min (P.cLam k) (P.cNu k) := by rfl
/-- Maximum running-cost weight `max_k max(c_lam^k, max(c_nu^k, c_I^k))`. -/
def maxCostWeight (P : EpidemicParams) : ℝ :=
  Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ fun k ↦ max (P.cLam k) (max (P.cNu k) (P.cI k))
lemma maxCostWeight_def (P : EpidemicParams) : maxCostWeight P = Finset.univ.sup'
    ⟨.LF, Finset.mem_univ _⟩ fun k ↦ max (P.cLam k) (max (P.cNu k) (P.cI k)) := by rfl
/-- Maximum weighted contact mass `max_{k, l} w(k, l) * m^l`. -/
def maxWeightMass (P : EpidemicParams) : ℝ :=
  Finset.univ.sup' ⟨(.LF, .LF), Finset.mem_univ _⟩ fun p : PopulationGroup × PopulationGroup ↦
    P.w p.1 p.2 * P.m p.2
lemma maxWeightMass_def (P : EpidemicParams) : maxWeightMass P = Finset.univ.sup'
    ⟨(.LF, .LF), Finset.mem_univ _⟩ fun p : PopulationGroup × PopulationGroup ↦
      P.w p.1 p.2 * P.m p.2 := by rfl
/-- Explicit a priori value bound `T * max(maxCostWeight P, 1) * (1 + max 1 V^2)`. -/
def sirValueBound (P : EpidemicParams) (T V : ℝ) : ℝ :=
  T * (max (maxCostWeight P) 1 * (1 + max 1 (V ^ 2)))
lemma sirValueBound_def (P : EpidemicParams) (T V : ℝ) :
    sirValueBound P T V = T * (max (maxCostWeight P) 1 * (1 + max 1 (V ^ 2))) := by rfl

lemma le_maxBeta (P : EpidemicParams) (k : PopulationGroup) : P.beta k ≤ maxBeta P :=
  Finset.le_sup' P.beta (Finset.mem_univ k)
lemma le_maxGamma (P : EpidemicParams) (k : PopulationGroup) : P.gamma k ≤ maxGamma P :=
  Finset.le_sup' P.gamma (Finset.mem_univ k)
lemma le_maxEta (P : EpidemicParams) (k : PopulationGroup) : P.eta k ≤ maxEta P :=
  Finset.le_sup' P.eta (Finset.mem_univ k)
lemma le_maxKappa (P : EpidemicParams) (k : PopulationGroup) : P.kappa k ≤ maxKappa P :=
  Finset.le_sup' P.kappa (Finset.mem_univ k)
lemma minCostWeight_le_cLam (P : EpidemicParams) (k : PopulationGroup) :
    minCostWeight P ≤ P.cLam k :=
  (Finset.inf'_le (fun j ↦ min (P.cLam j) (P.cNu j)) (Finset.mem_univ k)).trans (min_le_left _ _)
lemma minCostWeight_le_cNu (P : EpidemicParams) (k : PopulationGroup) :
    minCostWeight P ≤ P.cNu k :=
  (Finset.inf'_le (fun j ↦ min (P.cLam j) (P.cNu j)) (Finset.mem_univ k)).trans (min_le_right _ _)
lemma cLam_le_maxCostWeight (P : EpidemicParams) (k : PopulationGroup) :
    P.cLam k ≤ maxCostWeight P :=
  (le_max_left _ _).trans (Finset.le_sup'
    (fun j ↦ max (P.cLam j) (max (P.cNu j) (P.cI j))) (Finset.mem_univ k))
lemma cI_le_maxCostWeight (P : EpidemicParams) (k : PopulationGroup) :
    P.cI k ≤ maxCostWeight P :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (Finset.le_sup'
    (fun j ↦ max (P.cLam j) (max (P.cNu j) (P.cI j))) (Finset.mem_univ k))
lemma w_mul_m_le_maxWeightMass (P : EpidemicParams) (k l : PopulationGroup) :
    P.w k l * P.m l ≤ maxWeightMass P :=
  Finset.le_sup' (fun p : PopulationGroup × PopulationGroup ↦ P.w p.1 p.2 * P.m p.2)
    (Finset.mem_univ (k, l))

/-- Under `IsAdmissibleParams P`, `0 < minCostWeight P`. -/
theorem minCostWeight_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 < minCostWeight P :=
  (Finset.lt_inf'_iff ⟨.LF, Finset.mem_univ _⟩).mpr fun k _ ↦ lt_min (hP.cLam_pos k) (hP.cNu_pos k)
/-- Under `IsAdmissibleParams P`, `0 < minGamma P`. -/
theorem minGamma_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 < minGamma P :=
  (Finset.lt_inf'_iff ⟨.LF, Finset.mem_univ _⟩).mpr fun k _ ↦ hP.gamma_pos k
lemma maxBeta_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 < maxBeta P :=
  (hP.beta_pos .LF).trans_le (le_maxBeta P .LF)
lemma maxGamma_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 < maxGamma P :=
  (hP.gamma_pos .LF).trans_le (le_maxGamma P .LF)
lemma maxCostWeight_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 < maxCostWeight P :=
  (hP.cLam_pos .LF).trans_le (cLam_le_maxCostWeight P .LF)
lemma maxEta_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 ≤ maxEta P :=
  (hP.eta_nonneg .LF).trans (le_maxEta P .LF)
lemma maxKappa_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 ≤ maxKappa P :=
  (hP.kappa_nonneg .LF).trans (le_maxKappa P .LF)
lemma maxWeightMass_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) : 0 ≤ maxWeightMass P :=
  (mul_nonneg (hP.w_nonneg .LF .LF) (hP.m_nonneg .LF)).trans (w_mul_m_le_maxWeightMass P .LF .LF)
/-- For `0 ≤ T` and `IsAdmissibleParams P`, `0 ≤ sirValueBound P T V`. -/
theorem sirValueBound_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) {T : ℝ}
    (hT : 0 ≤ T) (V : ℝ) : 0 ≤ sirValueBound P T V :=
  mul_nonneg hT (mul_nonneg ((maxCostWeight_pos hP).le.trans (le_max_left _ _))
    (add_nonneg zero_le_one (zero_le_one.trans (le_max_left _ _))))

lemma stateVec_norm_le_two_mul {v : StateVec} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ e, |v e| ≤ C) :
    ‖v‖ ≤ 2 * C := by
  rw [← sq_le_sq₀ (norm_nonneg v) (mul_nonneg zero_le_two hC),
    EuclideanSpace.real_norm_sq_eq, sum_SIRState]
  have hs (e : SIRState) : v e ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv e) 2
  nlinarith [hs .S, hs .I, hs .R, sq_nonneg C]

lemma stateVec_abs_apply_le (v : StateVec) (e : SIRState) : |v e| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v e
private lemma abs_sub_apply_le_two_norm (v : StateVec) (e₁ e₂ : SIRState) :
    |v e₁ - v e₂| ≤ 2 * ‖v‖ :=
  (abs_sub _ _).trans (by linarith [stateVec_abs_apply_le v e₁, stateVec_abs_apply_le v e₂])
lemma continuousOn_stateVec {f : ℝ → StateVec} {s : Set ℝ}
    (hS : ContinuousOn (fun t ↦ f t .S) s) (hI : ContinuousOn (fun t ↦ f t .I) s)
    (hR : ContinuousOn (fun t ↦ f t .R) s) : ContinuousOn f s :=
  (PiLp.continuous_toLp 2 (fun _ : SIRState ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ by cases e <;> [exact hS; exact hI; exact hR])

lemma abs_aggregateZ_sub_le_aux {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} (p₁ p₂ : PopulationGroup → ℝ → StateVec)
    (k : PopulationGroup) (t : ℝ) (ha : ∀ l, alphaI l t ∈ Icc (0 : ℝ) 1) :
    |aggregateInfectedSocialization P alphaI p₁ k t -
      aggregateInfectedSocialization P alphaI p₂ k t| ≤
      maxWeightMass P * ∑ l : PopulationGroup, |p₁ l t .I - p₂ l t .I| := by
  rw [aggregateInfectedSocialization_def, aggregateInfectedSocialization_def,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [show P.w k l * alphaI l t * p₁ l t .I * P.m l - P.w k l * alphaI l t * p₂ l t .I * P.m l =
    (P.w k l * P.m l) * alphaI l t * (p₁ l t .I - p₂ l t .I) by ring]
  simp only [abs_mul, abs_of_nonneg (hP.w_nonneg k l), abs_of_nonneg (hP.m_nonneg l),
    abs_of_nonneg (ha l).1]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
    (mul_nonneg (hP.w_nonneg k l) (hP.m_nonneg l)) (ha l).2).trans
      (w_mul_m_le_maxWeightMass P k l)) (abs_nonneg _)

/-- Lipschitz stability of `Z_t^k` with respect to `p₁, p₂` at time `t ∈ [0, T]`. -/
theorem abs_aggregateInfectedSocialization_sub_le {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    (p₁ p₂ : PopulationGroup → ℝ → StateVec) (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |aggregateInfectedSocialization P (fun l s ↦ desiredSocialization P lam l .I s) p₁ k t -
      aggregateInfectedSocialization P (fun l s ↦ desiredSocialization P lam l .I s) p₂ k t| ≤
      maxWeightMass P * ∑ l : PopulationGroup, |p₁ l t .I - p₂ l t .I| :=
  abs_aggregateZ_sub_le_aux hP p₁ p₂ k t fun l ↦ desiredSocialization_mem_Icc hP hlam l .I ht

/-- Global joint Lipschitz bound for `optAlphaS` in `(z, u)`. -/
theorem abs_optAlphaS_sub_le {P : EpidemicParams} (hP : IsAdmissibleParams P) (lam : Policy)
    (k : PopulationGroup) (t z₁ z₂ : ℝ) (u₁ u₂ : StateVec) :
    |optAlphaS P lam k t z₁ u₁ - optAlphaS P lam k t z₂ u₂| ≤
      P.beta k / (2 * P.cLam k) * (|z₁| * |u₁ .S - u₂ .S| + |z₁| * |u₁ .I - u₂ .I| +
        (|u₂ .S| + |u₂ .I|) * |z₁ - z₂|) := by
  have hq := Dynamics.abs_quadControlMinimizer_sub_le zero_le_one (hP.cLam_pos k)
    (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z₁ * (u₁ .S - u₁ .I))
    (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z₂ * (u₂ .S - u₂ .I))
  rw [← optAlphaS_def, ← optAlphaS_def, show (2 * P.cLam k * desiredSocialization P lam k .S t +
      P.beta k * z₁ * (u₁ .S - u₁ .I)) - (2 * P.cLam k * desiredSocialization P lam k .S t +
      P.beta k * z₂ * (u₂ .S - u₂ .I)) = P.beta k * (z₁ * (u₁ .S - u₂ .S) -
      z₁ * (u₁ .I - u₂ .I) + (z₁ - z₂) * (u₂ .S - u₂ .I)) by ring,
    abs_mul, abs_of_pos (hP.beta_pos k), mul_div_right_comm] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
    (div_nonneg (hP.beta_pos k).le (mul_nonneg zero_le_two (hP.cLam_pos k).le)))
  have h1 := abs_sub (z₁ * (u₁ .S - u₂ .S)) (z₁ * (u₁ .I - u₂ .I))
  have h2 := mul_le_mul_of_nonneg_left (abs_sub (u₂ .S) (u₂ .I)) (abs_nonneg (z₁ - z₂))
  simp only [abs_mul] at h1 ⊢; linarith

/-- Global Lipschitz bound for `optNuBounded` in `u`. -/
theorem abs_optNuBounded_sub_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (u₁ u₂ : StateVec) :
    |optNuBounded P k hV u₁ - optNuBounded P k hV u₂| ≤
      P.kappa k / (2 * P.cNu k) * (|u₁ .S - u₂ .S| + |u₁ .R - u₂ .R|) := by
  have hq := Dynamics.abs_quadControlMinimizer_sub_le hV (hP.cNu_pos k)
    (P.kappa k * (u₁ .S - u₁ .R)) (P.kappa k * (u₂ .S - u₂ .R))
  rw [← optNuBounded_def, ← optNuBounded_def, show P.kappa k * (u₁ .S - u₁ .R) -
      P.kappa k * (u₂ .S - u₂ .R) = P.kappa k * ((u₁ .S - u₂ .S) - (u₁ .R - u₂ .R)) by ring,
    abs_mul, abs_of_nonneg (hP.kappa_nonneg k), mul_div_right_comm] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (div_nonneg (hP.kappa_nonneg k) (mul_nonneg zero_le_two (hP.cNu_pos k).le)))

/-- Global spatial Lipschitz constant `4 * (maxBeta P + maxKappa P * V + maxGamma P + maxEta P)`
for `u ↦ sirHJBDriftBounded P lam k hV t z u`. -/
def sirHJBDriftLip (P : EpidemicParams) (V : ℝ) : ℝ :=
  4 * (maxBeta P + maxKappa P * V + maxGamma P + maxEta P)
lemma sirHJBDriftLip_def (P : EpidemicParams) (V : ℝ) :
    sirHJBDriftLip P V = 4 * (maxBeta P + maxKappa P * V + maxGamma P + maxEta P) := by rfl
/-- Under `IsAdmissibleParams P` and `0 ≤ V`, `0 < sirHJBDriftLip P V`. -/
theorem sirHJBDriftLip_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < sirHJBDriftLip P V := by
  have := maxBeta_pos hP; have := maxGamma_pos hP; have := maxEta_nonneg hP
  have := mul_nonneg (maxKappa_nonneg hP) hV; rw [sirHJBDriftLip_def]; linarith

private lemma sirHJBDriftBounded_S_sub_le_both {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (t : ℝ) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (u₁ u₂ : StateVec) :
    sirHJBDriftBounded P lam k hV t z₂ u₂ .S - sirHJBDriftBounded P lam k hV t z₁ u₁ .S ≤
      2 * (maxBeta P + maxKappa P * V) * ‖u₁ - u₂‖ + 2 * maxBeta P * ‖u₂‖ * |z₁ - z₂| := by
  set a₂ := optAlphaS P lam k t z₂ u₂
  set nu₂ := optNuBounded P k hV u₂
  have ha₂ := optAlphaS_mem_Icc P lam k t z₂ u₂
  have hnu₂ := optNuBounded_mem_Icc P k hV u₂
  have hmin := sirHamiltonian_optBounded_le lam k hP hV t z₁ u₁ .S ha₂ hnu₂
  rw [optAlpha_S] at hmin
  have h1 : -sirHJBDriftBounded P lam k hV t z₁ u₁ .S = sirHamiltonian P lam k t z₁ .S
      (optAlphaS P lam k t z₁ u₁) (optNuBounded P k hV u₁) u₁ := by
    rw [sirHJBDriftBounded_def]; simp
  have h2 : -sirHJBDriftBounded P lam k hV t z₂ u₂ .S =
      sirHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ := by
    rw [sirHJBDriftBounded_def]; simp [a₂, nu₂]
  have hba : P.beta k * a₂ ≤ maxBeta P :=
    (mul_le_of_le_one_right (hP.beta_nonneg k) ha₂.2).trans (le_maxBeta P k)
  have hbaz : P.beta k * a₂ * z₁ ≤ maxBeta P :=
    (mul_le_of_le_one_right (mul_nonneg (hP.beta_nonneg k) ha₂.1) hz₁.2).trans hba
  have hknu : P.kappa k * nu₂ ≤ maxKappa P * V :=
    mul_le_mul (le_maxKappa P k) hnu₂.2 hnu₂.1 (maxKappa_nonneg hP)
  have hm1 := mul_le_mul hbaz (abs_sub_apply_le_two_norm (u₁ - u₂) .I .S) (abs_nonneg _)
    (maxBeta_pos hP).le
  have hm2 := mul_le_mul hknu (abs_sub_apply_le_two_norm (u₁ - u₂) .R .S) (abs_nonneg _)
    (mul_nonneg (maxKappa_nonneg hP) hV)
  have hm3 := mul_le_mul (mul_le_mul_of_nonneg_right hba (abs_nonneg (z₁ - z₂)))
    (abs_sub_apply_le_two_norm u₂ .I .S) (abs_nonneg _)
    (mul_nonneg (maxBeta_pos hP).le (abs_nonneg _))
  have hs : sirHamiltonian P lam k t z₁ .S a₂ nu₂ u₁ - sirHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ =
      P.beta k * a₂ * z₁ * ((u₁ - u₂) .I - (u₁ - u₂) .S) + P.kappa k * nu₂ *
        ((u₁ - u₂) .R - (u₁ - u₂) .S) + P.beta k * a₂ * (z₁ - z₂) * (u₂ .I - u₂ .S) := by
    simp only [sirHamiltonian_S, PiLp.sub_apply]; ring
  have hbd : sirHamiltonian P lam k t z₁ .S a₂ nu₂ u₁ - sirHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ ≤
      2 * (maxBeta P + maxKappa P * V) * ‖u₁ - u₂‖ + 2 * maxBeta P * ‖u₂‖ * |z₁ - z₂| := by
    rw [hs]; refine (le_abs_self _).trans ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_))
    simp only [abs_mul, abs_of_nonneg (hP.beta_nonneg k),
      abs_of_nonneg hz₁.1, abs_of_nonneg (hP.kappa_nonneg k)]
    rw [abs_of_nonneg ha₂.1, abs_of_nonneg hnu₂.1]
    linarith
  linarith

/-- Global `LipschitzWith` continuity of `u ↦ sirHJBDriftBounded P lam k hV t z u` on `StateVec`
when `z ∈ [0, 1]`. -/
theorem lipschitzWith_sirHJBDriftBounded {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (t : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (sirHJBDriftLip P V).toNNReal (sirHJBDriftBounded P lam k hV t z) := by
  have hLpos := sirHJBDriftLip_pos hP hV
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal _ hLpos.le, dist_eq_norm, dist_eq_norm]
  let L' := maxBeta P + maxKappa P * V + maxGamma P + maxEta P
  have hb := maxBeta_pos hP; have hg := maxGamma_pos hP
  have he := maxEta_nonneg hP; have hk := mul_nonneg (maxKappa_nonneg hP) hV
  have hL'0 : 0 ≤ 2 * L' * ‖u₁ - u₂‖ := mul_nonneg (by dsimp only [L']; positivity) (norm_nonneg _)
  have hS : |sirHJBDriftBounded P lam k hV t z u₁ .S -
      sirHJBDriftBounded P lam k hV t z u₂ .S| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    have h1 := sirHJBDriftBounded_S_sub_le_both hP lam k hV t (z₂ := z) hz u₂ u₁
    have h2 := sirHJBDriftBounded_S_sub_le_both hP lam k hV t (z₂ := z) hz u₁ u₂
    simp only [sub_self, abs_zero, mul_zero, add_zero] at h1 h2; rw [norm_sub_rev] at h1
    exact abs_le.mpr ⟨by dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)],
      by dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]⟩
  have hI : |sirHJBDriftBounded P lam k hV t z u₁ .I -
      sirHJBDriftBounded P lam k hV t z u₂ .I| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    rw [sirHJBDriftBounded_I, sirHJBDriftBounded_I,
      show P.gamma k * (u₁ .I - u₁ .R) - P.cI k - (P.gamma k * (u₂ .I - u₂ .R) - P.cI k) =
        P.gamma k * ((u₁ - u₂) .I - (u₁ - u₂) .R) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.gamma_nonneg k)]
    have := mul_le_mul (le_maxGamma P k) (abs_sub_apply_le_two_norm (u₁ - u₂) .I .R)
      (abs_nonneg _) hg.le
    dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]
  have hR : |sirHJBDriftBounded P lam k hV t z u₁ .R -
      sirHJBDriftBounded P lam k hV t z u₂ .R| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    rw [sirHJBDriftBounded_R, sirHJBDriftBounded_R,
      show P.eta k * (u₁ .R - u₁ .S) - P.eta k * (u₂ .R - u₂ .S) =
        P.eta k * ((u₁ - u₂) .R - (u₁ - u₂) .S) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.eta_nonneg k)]
    have := mul_le_mul (le_maxEta P k) (abs_sub_apply_le_two_norm (u₁ - u₂) .R .S)
      (abs_nonneg _) he
    dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]
  refine (stateVec_norm_le_two_mul hL'0 fun e ↦ ?_).trans_eq ?_
  · cases e <;> [exact hS; exact hI; exact hR]
  · rw [sirHJBDriftLip_def]; dsimp only [L']; ring

/-! ### 2. Step 1: Backward HJB subinterval solver and Grönwall stability -/

lemma continuousOn_desiredSocialization_Icc {P : EpidemicParams} {lam : Policy}
    {a b : ℝ} (hlam : ∀ k e, ContinuousOn (lam k e) (Icc a b)) (k : PopulationGroup)
    (e : SIRState) : ContinuousOn (desiredSocialization P lam k e) (Icc a b) := by
  rcases hk : k.authority with _ | _
  · exact (hlam k e).congr fun t _ ↦ desiredSocialization_follower P lam hk e t
  · cases e
    · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_S P lam hk t
    · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_I P lam hk t
    · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_R P lam hk t

lemma desiredSocialization_mem_Icc_of {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b : ℝ} (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (k : PopulationGroup) (e : SIRState) {t : ℝ} (ht : t ∈ Icc a b) :
    desiredSocialization P lam k e t ∈ Icc (0 : ℝ) 1 := by
  rcases hk : k.authority with _ | _
  · rw [desiredSocialization_follower P lam hk]; exact hlam_m k e t ht
  · cases e <;> simp [hk, hP.xiI_mem]

lemma continuousOn_optAlphaS_Icc {P : EpidemicParams} {lam : Policy}
    (k : PopulationGroup) {a b : ℝ} (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    {z : ℝ → ℝ} {u : ℝ → StateVec} (hc_z : ContinuousOn z (Icc a b))
    (hc_u : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t ↦ optAlphaS P lam k t (z t) (u t)) (Icc a b) := by
  have hcS := continuousOn_desiredSocialization_Icc (P := P) hlam_c k .S
  rw [show (fun t ↦ optAlphaS P lam k t (z t) (u t)) = fun t ↦ max 0 (min 1
      ((2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z t *
        (u t .S - u t .I)) / (2 * P.cLam k))) from funext fun t ↦ by
    simp only [optAlphaS_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
  exact continuousOn_const.sup (continuousOn_const.inf (((continuousOn_const.mul hcS).add
    ((continuousOn_const.mul hc_z).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hc_u).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn hc_u)))).div_const _))

lemma continuousOn_optNuBounded_Icc (P : EpidemicParams) (k : PopulationGroup)
    {a b V : ℝ} (hV : 0 ≤ V) {u : ℝ → StateVec} (hc_u : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t ↦ optNuBounded P k hV (u t)) (Icc a b) := by
  rw [show (fun t ↦ optNuBounded P k hV (u t)) = fun t ↦ max 0 (min V
      (P.kappa k * (u t .S - u t .R) / (2 * P.cNu k))) from funext fun t ↦ by
    simp only [optNuBounded_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
  exact continuousOn_const.sup (continuousOn_const.inf ((continuousOn_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hc_u).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) .R).continuous.comp_continuousOn hc_u))).div_const _))

private lemma continuousOn_sirHJBDriftBounded_const {P : EpidemicParams} {lam : Policy}
    (k : PopulationGroup) {a b V : ℝ} (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b)) {z : ℝ → ℝ}
    (hc_z : ContinuousOn z (Icc a b)) (u₀ : StateVec) :
    ContinuousOn (fun t ↦ sirHJBDriftBounded P lam k hV t (z t) u₀) (Icc a b) := by
  refine continuousOn_stateVec ?_ (by simp only [sirHJBDriftBounded_I]; exact continuousOn_const)
    (by simp only [sirHJBDriftBounded_R]; exact continuousOn_const)
  simp only [sirHJBDriftBounded_S]
  have ha := continuousOn_optAlphaS_Icc (P := P) k hlam_c hc_z (continuousOn_const (c := u₀))
  have hd := continuousOn_desiredSocialization_Icc (P := P) hlam_c k .S
  exact (((((continuousOn_const.mul ha).mul hc_z).mul continuousOn_const).add
    continuousOn_const).sub (continuousOn_const.mul ((hd.sub ha).pow 2))).sub continuousOn_const

private lemma norm_sirHJBDriftBounded_zero_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hV : 0 ≤ V)
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1) (k : PopulationGroup) {t : ℝ}
    (ht : t ∈ Icc a b) (z : ℝ) :
    ‖sirHJBDriftBounded P lam k hV t z 0‖ ≤ 2 * maxCostWeight P := by
  have hdes := desiredSocialization_mem_Icc_of hP hlam_m k .S ht
  have haS := optAlphaS_mem_Icc P lam k t z 0
  have hnu0 : optNuBounded P k hV 0 = 0 := by
    rw [optNuBounded_def]; simp only [PiLp.zero_apply, sub_self, mul_zero]
    exact (Dynamics.quadControlMinimizer_eq_div_of_mem hV (hP.cNu_pos k)
      ⟨by linarith [(hP.cNu_pos k).le], by linarith [mul_nonneg (hP.cNu_pos k).le hV]⟩).trans
      (zero_div _)
  refine stateVec_norm_le_two_mul (maxCostWeight_pos hP).le fun e ↦ ?_
  cases e
  · rw [sirHJBDriftBounded_S, hnu0]
    simp only [PiLp.zero_apply, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (hP.cLam_pos k).le (sq_nonneg _))]
    have hsq : (desiredSocialization P lam k .S t - optAlphaS P lam k t z 0) ^ 2 ≤ 1 := by
      rw [← sq_abs, ← one_pow 2]; exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hdes.1, haS.2], by linarith [hdes.2, haS.1]⟩) 2
    exact (mul_le_of_le_one_right (hP.cLam_pos k).le hsq).trans (cLam_le_maxCostWeight P k)
  · rw [sirHJBDriftBounded_I]; simp only [PiLp.zero_apply, sub_self, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (hP.cI_nonneg k)]
    exact cI_le_maxCostWeight P k
  · rw [sirHJBDriftBounded_R]; simp [(maxCostWeight_pos hP).le]

private lemma hjb_perturbed_bound {P : EpidemicParams} (hP : IsAdmissibleParams P) (lam : Policy)
    (k : PopulationGroup) {a b V δ : ℝ} (hV : 0 ≤ V) (hδ : 0 ≤ δ) {z₁ : ℝ → ℝ}
    (hz₁ : ∀ t ∈ Ioo a b, z₁ t ∈ Icc (0 : ℝ) 1) {v₂ : ℝ → StateVec → StateVec}
    {u₁ u₂ : ℝ → StateVec} (hu₁_c : ContinuousOn u₁ (Icc a b))
    (hu₁_d : ∀ t ∈ Ioo a b, HasDerivAt u₁ (sirHJBDriftBounded P lam k hV t (z₁ t) (u₁ t)) t)
    (hu₂_c : ContinuousOn u₂ (Icc a b)) (hu₂_d : ∀ t ∈ Ioo a b, HasDerivAt u₂ (v₂ t (u₂ t)) t)
    (hpert : ∀ t ∈ Ioo a b, ‖sirHJBDriftBounded P lam k hV t (z₁ t) (u₂ t) - v₂ t (u₂ t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖u₁ t - u₂ t‖ ≤
      (‖u₁ b - u₂ b‖ + δ * (b - a)) * Real.exp (sirHJBDriftLip P V * (b - a)) := by
  intro t ht
  have hL := sirHJBDriftLip_pos hP hV
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := fun s y ↦ sirHJBDriftBounded P lam k hV s (z₁ s) y) (v₂ := v₂) (s := fun _ ↦ univ)
    (L := sirHJBDriftLip P V) (δ := δ) hu₁_c hu₁_d (fun _ _ ↦ mem_univ _) hu₂_c hu₂_d
    (fun _ _ ↦ mem_univ _) (fun s hs y _ w _ ↦ by
      simpa only [Real.coe_toNNReal _ hL.le, dist_eq_norm] using
        (lipschitzWith_sirHJBDriftBounded hP lam k hV s (hz₁ s hs)).dist_le_mul y w) hpert t ht
  have hsplit : gronwallBound ‖u₁ b - u₂ b‖ (sirHJBDriftLip P V) δ (b - t) =
      ‖u₁ b - u₂ b‖ * Real.exp (sirHJBDriftLip P V * (b - t)) +
        gronwallBound 0 (sirHJBDriftLip P V) δ (b - t) := by
    rw [gronwallBound_of_K_ne_0 hL.ne', gronwallBound_of_K_ne_0 hL.ne']; simp
  have h0 := TauCeti.gronwallBound_zero_le_mul_exp hL.le hδ (x := b - t)
  have hle1 : b - t ≤ b - a := sub_le_sub_left ht.1 b
  have hexp : Real.exp (sirHJBDriftLip P V * (b - t)) ≤ Real.exp (sirHJBDriftLip P V * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle1 hL.le)
  have hmul : δ * (b - t) ≤ δ * (b - a) := mul_le_mul_of_nonneg_left hle1 hδ
  calc ‖u₁ t - u₂ t‖ ≤ ‖u₁ b - u₂ b‖ * Real.exp (sirHJBDriftLip P V * (b - t)) +
        δ * (b - t) * Real.exp (sirHJBDriftLip P V * (b - t)) := by linarith
    _ ≤ ‖u₁ b - u₂ b‖ * Real.exp (sirHJBDriftLip P V * (b - a)) +
        δ * (b - a) * Real.exp (sirHJBDriftLip P V * (b - a)) := by
      gcongr; exact mul_nonneg hδ (sub_nonneg.mpr (ht.1.trans ht.2))
    _ = _ := by ring

/-- **Step 1 (Backward HJB well-posedness on `[a, b]`)**: unique continuous solution `u` on
`Icc a b` with `u b = u_term` satisfying the backward HJB ODE on `Ioo a b`, with Grönwall bound.
-/
theorem existsUnique_backwardHJBSol_on_Icc {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} (k : PopulationGroup) {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1) {z : ℝ → ℝ}
    (hc_z : ContinuousOn z (Icc a b)) (hz_mem : ∀ t ∈ Icc a b, z t ∈ Icc (0 : ℝ) 1)
    (u_term : StateVec) :
    ∃ u : ℝ → StateVec, ContinuousOn u (Icc a b) ∧ u b = u_term ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (sirHJBDriftBounded P lam k hV t (z t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤
        (‖u_term‖ + 2 * maxCostWeight P * (b - a)) * Real.exp (sirHJBDriftLip P V * (b - a))) ∧
      ∀ u' : ℝ → StateVec, ContinuousOn u' (Icc a b) → u' b = u_term →
        (∀ t ∈ Ioo a b, HasDerivAt u' (sirHJBDriftBounded P lam k hV t (z t) (u' t)) t) →
        EqOn u' u (Icc a b) := by
  let vRev : ℝ → StateVec → StateVec := fun s u ↦
    -sirHJBDriftBounded P lam k hV (b - s) (z (b - s)) u
  have hmap_rev : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨q, hq_cont, hq_0, -, hq_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := vRev) (sub_nonneg.mpr hab) (fun u₀ ↦ ((continuousOn_sirHJBDriftBounded_const k hV
      hlam_c hc_z u₀).comp (continuous_const.sub continuous_id).continuousOn hmap_rev).neg)
    (fun s hs ↦
      (lipschitzWith_sirHJBDriftBounded hP lam k hV (b - s) (hz_mem (b - s) (hmap_rev hs))).neg)
    u_term
  let u : ℝ → StateVec := fun t ↦ q (b - t)
  have hu_cont : ContinuousOn u (Icc a b) := hq_cont.comp
    (continuous_const.sub continuous_id).continuousOn
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hu_b : u b = u_term := by simp [u, hq_0]
  have hu_dIoo : ∀ t ∈ Ioo a b, HasDerivAt u (sirHJBDriftBounded P lam k hV t (z t) (u t)) t := by
    intro t ht
    have hcomp := (hq_dIoo (b - t) ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 b⟩).scomp t
      ((hasDerivAt_id t).const_sub b)
    convert hcomp using 1
    · rfl
    · simp only [u, vRev, sub_sub_cancel, neg_smul, one_smul, neg_neg]
  refine ⟨u, hu_cont, hu_b, hu_dIoo, fun t ht ↦ ?_, fun u' hu'_c hu'_b hu'_d t ht ↦ ?_⟩
  · have hb := hjb_perturbed_bound hP lam k hV (mul_nonneg zero_le_two (maxCostWeight_pos hP).le)
      (fun s hs ↦ hz_mem s (Ioo_subset_Icc_self hs)) hu_cont hu_dIoo
      (u₂ := fun _ ↦ (0 : StateVec)) (v₂ := fun _ _ ↦ (0 : StateVec)) continuousOn_const
      (fun _ _ ↦ hasDerivAt_const _ (0 : StateVec)) (fun s hs ↦ by
        simpa only [sub_zero] using
          norm_sirHJBDriftBounded_zero_le hP hV hlam_m k (Ioo_subset_Icc_self hs) (z s)) t ht
    simpa only [sub_zero, hu_b] using hb
  · have hu := hjb_perturbed_bound hP lam k hV le_rfl (fun s hs ↦ hz_mem s (Ioo_subset_Icc_self hs))
      hu'_c hu'_d hu_cont hu_dIoo (fun _ _ ↦ by simp) t ht
    rw [hu'_b, hu_b, sub_self, norm_zero, zero_mul, add_zero, zero_mul] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)

/-- **Step 1 (Backward HJB Grönwall stability)**: perturbation bound for backward HJB solutions
on `Icc a b` sharing terminal value at `b`. -/
theorem norm_backwardHJBSol_sub_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {a b V Bu dz : ℝ} (hV : 0 ≤ V) (hBu : 0 ≤ Bu)
    (hdz : 0 ≤ dz) {z₁ z₂ : ℝ → ℝ} (hz₁ : ∀ t ∈ Ioo a b, z₁ t ∈ Icc (0 : ℝ) 1)
    (hz₂ : ∀ t ∈ Ioo a b, z₂ t ∈ Icc (0 : ℝ) 1) {u₁ u₂ : ℝ → StateVec}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₁_b : u₁ b = u₂ b)
    (hu₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt u₁ (sirHJBDriftBounded P lam k hV t (z₁ t) (u₁ t)) t)
    (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hu₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt u₂ (sirHJBDriftBounded P lam k hV t (z₂ t) (u₂ t)) t)
    (hu₂_bnd : ∀ t ∈ Ioo a b, ‖u₂ t‖ ≤ Bu) (hz_diff : ∀ t ∈ Ioo a b, |z₁ t - z₂ t| ≤ dz) :
    ∀ t ∈ Icc a b, ‖u₁ t - u₂ t‖ ≤
      (4 * maxBeta P * Bu * dz) * (b - a) * Real.exp (sirHJBDriftLip P V * (b - a)) := by
  intro t ht
  have hε : 0 ≤ 4 * maxBeta P * Bu * dz :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (maxBeta_pos hP).le) hBu) hdz
  refine (hjb_perturbed_bound hP lam k hV hε hz₁ hu₁_cont hu₁_deriv hu₂_cont hu₂_deriv
    (fun s hs ↦ ?_) t ht).trans_eq (by rw [hu₁_b, sub_self, norm_zero, zero_add])
  have hS : |sirHJBDriftBounded P lam k hV s (z₁ s) (u₂ s) .S -
      sirHJBDriftBounded P lam k hV s (z₂ s) (u₂ s) .S| ≤
      2 * maxBeta P * ‖u₂ s‖ * |z₁ s - z₂ s| := by
    have h1 := sirHJBDriftBounded_S_sub_le_both hP lam k hV s (z₂ := z₁ s) (hz₂ s hs) (u₂ s) (u₂ s)
    have h2 := sirHJBDriftBounded_S_sub_le_both hP lam k hV s (z₂ := z₂ s) (hz₁ s hs) (u₂ s) (u₂ s)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at h1 h2; rw [abs_sub_comm] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : 0 ≤ 2 * maxBeta P * ‖u₂ s‖ * |z₁ s - z₂ s| := by
    have := maxBeta_pos hP; positivity
  refine (stateVec_norm_le_two_mul hC fun e ↦ ?_).trans ?_
  · cases e <;> [exact hS; simp [sirHJBDriftBounded_I, hC]; simp [sirHJBDriftBounded_R, hC]]
  · calc 2 * (2 * maxBeta P * ‖u₂ s‖ * |z₁ s - z₂ s|) =
        4 * maxBeta P * ‖u₂ s‖ * |z₁ s - z₂ s| := by ring
      _ ≤ 4 * maxBeta P * Bu * dz := mul_le_mul (mul_le_mul_of_nonneg_left (hu₂_bnd s hs)
          (by linarith [maxBeta_pos hP])) (hz_diff s hs) (abs_nonneg _)
          (by linarith [mul_nonneg (maxBeta_pos hP).le hBu])

/-! ### 3. Forward KFP Lipschitz estimate, contraction constants, and subinterval FBODE -/

lemma continuousOn_controlledSIRDrift_const {P : EpidemicParams} (k : PopulationGroup)
    {a b : ℝ} {z aS nu : ℝ → ℝ} (hc_z : ContinuousOn z (Icc a b))
    (hc_a : ContinuousOn aS (Icc a b)) (hc_n : ContinuousOn nu (Icc a b)) (x : StateVec) :
    ContinuousOn (fun t ↦ controlledSIRDrift P k (z t) (aS t) (nu t) x) (Icc a b) := by
  refine continuousOn_stateVec ?_ ?_ ?_
  · simp only [controlledSIRDrift_S]
    exact ((((continuousOn_const.mul hc_a).mul hc_z).neg.mul continuousOn_const).sub
      ((continuousOn_const.mul hc_n).mul continuousOn_const)).add continuousOn_const
  · simp only [controlledSIRDrift_I]
    exact (((continuousOn_const.mul hc_a).mul hc_z).mul continuousOn_const).sub continuousOn_const
  · simp only [controlledSIRDrift_R]
    exact (continuousOn_const.add ((continuousOn_const.mul hc_n).mul continuousOn_const)).sub
      continuousOn_const

lemma lipschitzOnWith_controlledSIRDrift {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {V z aS nu : ℝ} (hV : 0 ≤ V) (hz : z ∈ Icc (0 : ℝ) 1)
    (ha : aS ∈ Icc (0 : ℝ) 1) (hnu : nu ∈ Icc (0 : ℝ) V) :
    LipschitzOnWith (2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V)).toNNReal
      (controlledSIRDrift P k z aS nu) (ODE.boxCube SIRState 0 1) := by
  have hb := maxBeta_pos hP; have hg := maxGamma_pos hP
  have he := maxEta_nonneg hP; have hk := maxKappa_nonneg hP
  have hL : 0 < 2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V) := by
    linarith [mul_nonneg hk hV]
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.coe_toNNReal _ hL.le, dist_eq_norm, dist_eq_norm]
  have hbaz : P.beta k * aS * z ≤ maxBeta P :=
    (mul_le_of_le_one_right (mul_nonneg (hP.beta_nonneg k) ha.1) hz.2).trans
      ((mul_le_of_le_one_right (hP.beta_nonneg k) ha.2).trans (le_maxBeta P k))
  have hknu : P.kappa k * nu ≤ maxKappa P * V := mul_le_mul (le_maxKappa P k) hnu.2 hnu.1 hk
  have h0b := mul_nonneg hb.le (norm_nonneg (x - y))
  have h0g := mul_nonneg hg.le (norm_nonneg (x - y))
  have h0e := mul_nonneg he (norm_nonneg (x - y))
  have h0k := mul_nonneg (mul_nonneg hk hV) (norm_nonneg (x - y))
  have hC : 0 ≤ (maxBeta P + maxGamma P + maxEta P + maxKappa P * V) * ‖x - y‖ := by nlinarith
  refine (stateVec_norm_le_two_mul hC fun e ↦ ?_).trans_eq (by ring)
  cases e
  · rw [PiLp.sub_apply, controlledSIRDrift_S, controlledSIRDrift_S,
      show -(P.beta k * aS * z) * x .S - P.kappa k * nu * x .S + P.eta k * x .R -
        (-(P.beta k * aS * z) * y .S - P.kappa k * nu * y .S + P.eta k * y .R) =
        -(P.beta k * aS * z + P.kappa k * nu) * (x - y) .S + P.eta k * (x - y) .R by
          simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    have hnn : 0 ≤ P.beta k * aS * z + P.kappa k * nu :=
      add_nonneg (mul_nonneg (mul_nonneg (hP.beta_nonneg k) ha.1) hz.1)
        (mul_nonneg (hP.kappa_nonneg k) hnu.1)
    rw [abs_mul, abs_neg, abs_of_nonneg hnn, abs_mul, abs_of_nonneg (hP.eta_nonneg k)]
    have := mul_le_mul (add_le_add hbaz hknu) (stateVec_abs_apply_le (x - y) .S)
      (abs_nonneg _) (by positivity)
    have := mul_le_mul (le_maxEta P k) (stateVec_abs_apply_le (x - y) .R) (abs_nonneg _) he
    nlinarith
  · rw [PiLp.sub_apply, controlledSIRDrift_I, controlledSIRDrift_I,
      show P.beta k * aS * z * x .S - P.gamma k * x .I -
        (P.beta k * aS * z * y .S - P.gamma k * y .I) =
        P.beta k * aS * z * (x - y) .S - P.gamma k * (x - y) .I by
          simp only [PiLp.sub_apply]; ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.beta_nonneg k), abs_of_nonneg ha.1,
      abs_of_nonneg hz.1, abs_of_nonneg (hP.gamma_nonneg k)]
    have := mul_le_mul hbaz (stateVec_abs_apply_le (x - y) .S) (abs_nonneg _) hb.le
    have := mul_le_mul (le_maxGamma P k) (stateVec_abs_apply_le (x - y) .I) (abs_nonneg _) hg.le
    nlinarith
  · rw [PiLp.sub_apply, controlledSIRDrift_R, controlledSIRDrift_R,
      show P.gamma k * x .I + P.kappa k * nu * x .S - P.eta k * x .R -
        (P.gamma k * y .I + P.kappa k * nu * y .S - P.eta k * y .R) =
        P.gamma k * (x - y) .I + P.kappa k * nu * (x - y) .S - P.eta k * (x - y) .R by
          simp only [PiLp.sub_apply]; ring]
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.gamma_nonneg k), abs_of_nonneg (hP.kappa_nonneg k),
      abs_of_nonneg hnu.1, abs_of_nonneg (hP.eta_nonneg k)]
    have := mul_le_mul (le_maxGamma P k) (stateVec_abs_apply_le (x - y) .I) (abs_nonneg _) hg.le
    have := mul_le_mul hknu (stateVec_abs_apply_le (x - y) .S) (abs_nonneg _) (mul_nonneg hk hV)
    have := mul_le_mul (le_maxEta P k) (stateVec_abs_apply_le (x - y) .R) (abs_nonneg _) he
    nlinarith

/-- Explicit contraction coefficient rate `sirSweepCoeff P V M ≥ 0` for intervals of length
`b - a ≤ 1` with terminal value norm bound `M`. -/
noncomputable def sirSweepCoeff (P : EpidemicParams) (V M : ℝ) : ℝ :=
  let L_u := sirHJBDriftLip P V
  let B_u := (max M 0 + 2 * maxCostWeight P) * Real.exp L_u
  let C_u := 24 * maxBeta P * B_u * maxWeightMass P * Real.exp L_u
  let L_p := 2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V)
  2 * (maxBeta P * ((1 + maxBeta P * B_u / minCostWeight P) * (6 * maxWeightMass P) +
    (maxBeta P / minCostWeight P) * C_u) + maxKappa P * (maxKappa P / minCostWeight P) * C_u) *
    Real.exp L_p
lemma sirSweepCoeff_def (P : EpidemicParams) (V M : ℝ) : sirSweepCoeff P V M =
    let L_u := sirHJBDriftLip P V
    let B_u := (max M 0 + 2 * maxCostWeight P) * Real.exp L_u
    let C_u := 24 * maxBeta P * B_u * maxWeightMass P * Real.exp L_u
    let L_p := 2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V)
    2 * (maxBeta P * ((1 + maxBeta P * B_u / minCostWeight P) * (6 * maxWeightMass P) +
      (maxBeta P / minCostWeight P) * C_u) + maxKappa P * (maxKappa P / minCostWeight P) * C_u) *
      Real.exp L_p := by rfl

lemma sirSweepCoeff_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {V : ℝ} (_hV : 0 ≤ V) (M : ℝ) : 0 ≤ sirSweepCoeff P V M := by
  rw [sirSweepCoeff_def]; have := maxBeta_pos hP; have := minCostWeight_pos hP
  have := maxCostWeight_pos hP; have := maxWeightMass_nonneg hP; have := maxKappa_nonneg hP
  positivity

/-- Explicit positive subinterval horizon threshold `tau₀(P, V, M) > 0` for contraction on
`[a, b]` with terminal bound `‖u_term k‖ ≤ M`. -/
noncomputable def sirSubintervalShortTimeBound (P : EpidemicParams) (V M : ℝ) : ℝ :=
  min 1 (1 / (sirSweepCoeff P V M + 1))
lemma sirSubintervalShortTimeBound_def (P : EpidemicParams) (V M : ℝ) :
    sirSubintervalShortTimeBound P V M = min 1 (1 / (sirSweepCoeff P V M + 1)) := by rfl
/-- Under `IsAdmissibleParams P` and `0 ≤ V`, `0 < sirSubintervalShortTimeBound P V M`. -/
theorem sirSubintervalShortTimeBound_pos {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {V : ℝ} (hV : 0 ≤ V) (M : ℝ) : 0 < sirSubintervalShortTimeBound P V M :=
  lt_min zero_lt_one (one_div_pos.mpr (by linarith [sirSweepCoeff_nonneg hP hV M]))

/-- Explicit positive short-time horizon threshold `sirShortTimeBound P V > 0` on `[0, T]`. -/
noncomputable def sirShortTimeBound (P : EpidemicParams) (V : ℝ) : ℝ :=
  sirSubintervalShortTimeBound P V 0
lemma sirShortTimeBound_def (P : EpidemicParams) (V : ℝ) :
    sirShortTimeBound P V = sirSubintervalShortTimeBound P V 0 := by rfl
/-- Under `IsAdmissibleParams P` and `0 ≤ V`, `0 < sirShortTimeBound P V`. -/
theorem sirShortTimeBound_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < sirShortTimeBound P V := sirSubintervalShortTimeBound_pos hP hV 0

/-- Coupled subinterval bounded SIR FBODE solution predicate on `[a, b]` with initial
distribution `p_init` at `a` and terminal value `u_term` at `b`. -/
def IsSubintervalBoundedSIRFBODESolution (P : EpidemicParams) (lam : Policy) (a b V : ℝ)
    (hV : 0 ≤ V) (p_init u_term : PopulationGroup → StateVec)
    (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (p k) (Icc a b)) ∧ (∀ k, ContinuousOn (u k) (Icc a b)) ∧
  (∀ k, p k a = p_init k) ∧ (∀ k, u k b = u_term k) ∧
  (∀ k, ∀ t ∈ Icc a b, p k t ∈ ODE.massSimplex SIRState 1) ∧
  (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (p k) (controlledSIRDrift P k (z k t)
    (optAlpha P lam k t (z k t) (u k t) .S) (optNuBounded P k hV (u k t)) (p k t)) t) ∧
  (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (u k) (sirHJBDriftBounded P lam k hV t (z k t) (u k t)) t) ∧
  (∀ k, ∀ t ∈ Icc a b, z k t = aggregateInfectedSocialization P
    (fun l s ↦ desiredSocialization P lam l .I s) p k t)
lemma isSubintervalBoundedSIRFBODESolution_def (P : EpidemicParams) (lam : Policy)
    (a b V : ℝ) (hV : 0 ≤ V) (p_init u_term : PopulationGroup → StateVec)
    (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsSubintervalBoundedSIRFBODESolution P lam a b V hV p_init u_term p u z =
      ((∀ k, ContinuousOn (p k) (Icc a b)) ∧ (∀ k, ContinuousOn (u k) (Icc a b)) ∧
        (∀ k, p k a = p_init k) ∧ (∀ k, u k b = u_term k) ∧
        (∀ k, ∀ t ∈ Icc a b, p k t ∈ ODE.massSimplex SIRState 1) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (p k) (controlledSIRDrift P k (z k t)
          (optAlpha P lam k t (z k t) (u k t) .S) (optNuBounded P k hV (u k t)) (p k t)) t) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (u k) (sirHJBDriftBounded P lam k hV t (z k t) (u k t)) t) ∧
        (∀ k, ∀ t ∈ Icc a b, z k t = aggregateInfectedSocialization P
          (fun l s ↦ desiredSocialization P lam l .I s) p k t)) := by rfl

/-- Equivalence between `IsSubintervalBoundedSIRFBODESolution` on `[0, T]` (`P.p0`, `0`) and
`IsBoundedSIRFBODESolution`. -/
theorem isSubintervalBoundedSIRFBODESolution_zero_iff (P : EpidemicParams) (lam : Policy)
    (T V : ℝ) (hV : 0 ≤ V) (p u : PopulationGroup → ℝ → StateVec)
    (z : PopulationGroup → ℝ → ℝ) :
    IsSubintervalBoundedSIRFBODESolution P lam 0 T V hV P.p0 (fun _ ↦ 0) p u z ↔
      IsBoundedSIRFBODESolution P lam T V hV p u z := by
  rw [isSubintervalBoundedSIRFBODESolution_def, isBoundedSIRFBODESolution_iff]

end Papers.arxiv_2512_23188
