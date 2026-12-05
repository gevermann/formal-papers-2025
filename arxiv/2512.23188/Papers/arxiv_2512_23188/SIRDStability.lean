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

public import Papers.arxiv_2512_23188.SIRDVerification
public import Papers.arxiv_2512_23188.SIRStability

import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# SIRD Parameter Extrema, Lipschitz Estimates, and Backward HJB Stability

Parameter extrema (including terminal mortality cost `D^k`), optimal-control and HJB-drift
Lipschitz estimates, backward SIRD HJB subinterval well-posedness and Grönwall perturbation
stability, forward SIRD KFP drift Lipschitz estimate, contraction threshold constants, and
subinterval SIRD FBODE predicate for Liu, Yang, Larsen, Martinez, and Dayanıklı
(`arXiv:2512.23188`, SI Section 6, lines 955--958: SIRD extension of Theorem
`\label{the:mfg_nash_existence_uniqueness_SIR}` and Remark `Numerical benefit`).

## Main declarations

* `maxDeathCost`, `norm_sirdTerminalValue_le`, `sirdValueBound`: terminal mortality bound and
  a priori SIRD value bound.
* `abs_sirdAggregateZ_sub_le`, `abs_sirdOptAlphaS_sub_le`, `abs_sirdOptNuBounded_sub_le`,
  `sirdHJBDriftLip`, `lipschitzWith_sirdHJBDriftBounded`: Step 0 SIRD Lipschitz estimates.
* `existsUnique_sirdBackwardHJBSol_on_Icc`, `norm_sirdBackwardHJBSol_sub_le`: Step 1 backward
  SIRD HJB subinterval well-posedness and Grönwall perturbation stability.
* `lipschitzOnWith_controlledSIRDDrift`, `sirdSweepCoeff`, `sirdSubintervalShortTimeBound`,
  `sirdShortTimeBound`, `IsSubintervalBoundedSIRDFBODESolution`,
  `isSubintervalBoundedSIRDFBODESolution_zero_iff`: contraction constants and subinterval SIRD
  FBODE predicate.

## Source correspondence

* SI Section 6 (lines 955--958) & SI Section 2 (`\label{the:mfg_nash_existence_uniqueness_SIR}`
  and Remark `Numerical benefit`, lines 594--669) of `arXiv:2512.23188`: SIRD extension of Step 0,
  Step 1, contraction thresholds, and subinterval FBODE formulation.

## Formalization Notes

See `SIRStability.lean` for the SI Section 2 (lines 627--647, Step 1) time-reversed Grönwall
sign correction; `norm_sirdBackwardHJBSol_sub_le` establishes the sound SIRD stability estimate.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

/-! ### 1. Parameter extrema, terminal mortality bound, and Step 0 Lipschitz estimates -/

/-- Maximum terminal mortality cost `max_k D^k` across the six population groups. -/
def maxDeathCost (P : SIRDParams) : ℝ :=
  Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.deathCost
lemma maxDeathCost_def (P : SIRDParams) :
    maxDeathCost P = Finset.univ.sup' ⟨.LF, Finset.mem_univ _⟩ P.deathCost := by rfl

lemma le_maxDeathCost (P : SIRDParams) (k : PopulationGroup) : P.deathCost k ≤ maxDeathCost P :=
  Finset.le_sup' P.deathCost (Finset.mem_univ k)

lemma maxDeathCost_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) :
    0 ≤ maxDeathCost P :=
  (hP.deathCost_nonneg .LF).trans (le_maxDeathCost P .LF)

/-- Euclidean norm of `sirdTerminalValue P k` is bounded by `maxDeathCost P`. -/
theorem norm_sirdTerminalValue_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) : ‖sirdTerminalValue P k‖ ≤ maxDeathCost P := by
  rw [← sq_le_sq₀ (norm_nonneg _) (maxDeathCost_nonneg hP),
    EuclideanSpace.real_norm_sq_eq, sum_SIRDState]
  simp only [sirdTerminalValue_apply]
  norm_num
  exact pow_le_pow_left₀ (hP.deathCost_nonneg k) (le_maxDeathCost P k) 2

/-- Explicit a priori SIRD value bound
`T * max(maxCostWeight P.base, 1) * (1 + max 1 V^2) + maxDeathCost P`. -/
def sirdValueBound (P : SIRDParams) (T V : ℝ) : ℝ :=
  T * (max (maxCostWeight P.base) 1 * (1 + max 1 (V ^ 2))) + maxDeathCost P
lemma sirdValueBound_def (P : SIRDParams) (T V : ℝ) :
    sirdValueBound P T V =
      T * (max (maxCostWeight P.base) 1 * (1 + max 1 (V ^ 2))) + maxDeathCost P := by rfl

/-- For `0 ≤ T` and `IsAdmissibleSIRDParams P`, `0 ≤ sirdValueBound P T V`. -/
theorem sirdValueBound_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) {T : ℝ}
    (hT : 0 ≤ T) (V : ℝ) : 0 ≤ sirdValueBound P T V := by
  rw [sirdValueBound_def, ← sirValueBound_def]
  exact add_nonneg (sirValueBound_nonneg hP.base_admissible hT V) (maxDeathCost_nonneg hP)

lemma sirdStateVec_norm_le_two_mul {v : SIRDStateVec} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ e, |v e| ≤ C) : ‖v‖ ≤ 2 * C := by
  rw [← sq_le_sq₀ (norm_nonneg v) (mul_nonneg zero_le_two hC),
    EuclideanSpace.real_norm_sq_eq, sum_SIRDState]
  have hs (e : SIRDState) : v e ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv e) 2
  nlinarith [hs .S, hs .I, hs .R, hs .D, sq_nonneg C]

lemma sirdStateVec_abs_apply_le (v : SIRDStateVec) (e : SIRDState) : |v e| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v e

private lemma sird_abs_sub_apply_le_two_norm (v : SIRDStateVec) (e₁ e₂ : SIRDState) :
    |v e₁ - v e₂| ≤ 2 * ‖v‖ :=
  (abs_sub _ _).trans
    (by linarith [sirdStateVec_abs_apply_le v e₁, sirdStateVec_abs_apply_le v e₂])

lemma continuousOn_sirdStateVec {f : ℝ → SIRDStateVec} {s : Set ℝ}
    (hS : ContinuousOn (fun t ↦ f t .S) s) (hI : ContinuousOn (fun t ↦ f t .I) s)
    (hR : ContinuousOn (fun t ↦ f t .R) s) (hD : ContinuousOn (fun t ↦ f t .D) s) :
    ContinuousOn f s :=
  (PiLp.continuous_toLp 2 (fun _ : SIRDState ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ by cases e <;> [exact hS; exact hI; exact hR; exact hD])

lemma continuousOn_sirdAggregateZ_Icc (P : SIRDParams) {alphaI : PopulationGroup → ℝ → ℝ}
    {p : PopulationGroup → ℝ → SIRDStateVec} (k : PopulationGroup) {a b : ℝ}
    (hc_a : ∀ l, ContinuousOn (alphaI l) (Icc a b)) (hc_p : ∀ l, ContinuousOn (p l) (Icc a b)) :
    ContinuousOn (sirdAggregateZ P alphaI p k) (Icc a b) := by
  rw [show sirdAggregateZ P alphaI p k = fun t ↦ ∑ l : PopulationGroup,
      P.base.w k l * alphaI l t * p l t .I * P.base.m l from
    funext fun _ ↦ sirdAggregateZ_def _ _ _ _ _]
  exact continuousOn_finsetSum _ fun l _ ↦ ((continuousOn_const.mul (hc_a l)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn (hc_p l))).mul
    continuousOn_const

lemma abs_sirdAggregateZ_sub_le_aux {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} (p₁ p₂ : PopulationGroup → ℝ → SIRDStateVec)
    (k : PopulationGroup) (t : ℝ) (ha : ∀ l, alphaI l t ∈ Icc (0 : ℝ) 1) :
    |sirdAggregateZ P alphaI p₁ k t - sirdAggregateZ P alphaI p₂ k t| ≤
      maxWeightMass P.base * ∑ l : PopulationGroup, |p₁ l t .I - p₂ l t .I| := by
  rw [sirdAggregateZ_def, sirdAggregateZ_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [show P.base.w k l * alphaI l t * p₁ l t .I * P.base.m l -
      P.base.w k l * alphaI l t * p₂ l t .I * P.base.m l =
      (P.base.w k l * P.base.m l) * alphaI l t * (p₁ l t .I - p₂ l t .I) by ring]
  simp only [abs_mul, abs_of_nonneg (hP.base_admissible.w_nonneg k l),
    abs_of_nonneg (hP.base_admissible.m_nonneg l), abs_of_nonneg (ha l).1]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
    (mul_nonneg (hP.base_admissible.w_nonneg k l) (hP.base_admissible.m_nonneg l)) (ha l).2).trans
      (w_mul_m_le_maxWeightMass P.base k l)) (abs_nonneg _)

/-- Lipschitz stability of SIRD `sirdAggregateZ` with respect to `p₁, p₂` at `t ∈ [0, T]`. -/
theorem abs_sirdAggregateZ_sub_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    (p₁ p₂ : PopulationGroup → ℝ → SIRDStateVec) (k : PopulationGroup) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |sirdAggregateZ P (fun l s ↦ desiredSocialization P.base lam l .I s) p₁ k t -
      sirdAggregateZ P (fun l s ↦ desiredSocialization P.base lam l .I s) p₂ k t| ≤
      maxWeightMass P.base * ∑ l : PopulationGroup, |p₁ l t .I - p₂ l t .I| :=
  abs_sirdAggregateZ_sub_le_aux hP p₁ p₂ k t fun l ↦
    desiredSocialization_mem_Icc hP.base_admissible hlam l .I ht

/-- Global joint Lipschitz bound for `sirdOptAlphaS` in `(z, u)`. -/
theorem abs_sirdOptAlphaS_sub_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) (lam : Policy)
    (k : PopulationGroup) (t z₁ z₂ : ℝ) (u₁ u₂ : SIRDStateVec) :
    |sirdOptAlphaS P lam k t z₁ u₁ - sirdOptAlphaS P lam k t z₂ u₂| ≤
      P.base.beta k / (2 * P.base.cLam k) * (|z₁| * |u₁ .S - u₂ .S| + |z₁| * |u₁ .I - u₂ .I| +
        (|u₂ .S| + |u₂ .I|) * |z₁ - z₂|) := by
  have hb := hP.base_admissible.beta_pos k
  have hc := hP.base_admissible.cLam_pos k
  have hq := Dynamics.abs_quadControlMinimizer_sub_le zero_le_one hc
    (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
      P.base.beta k * z₁ * (u₁ .S - u₁ .I))
    (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
      P.base.beta k * z₂ * (u₂ .S - u₂ .I))
  rw [← sirdOptAlphaS_def, ← sirdOptAlphaS_def,
    show (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
        P.base.beta k * z₁ * (u₁ .S - u₁ .I)) -
        (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
        P.base.beta k * z₂ * (u₂ .S - u₂ .I)) =
      P.base.beta k * (z₁ * (u₁ .S - u₂ .S) - z₁ * (u₁ .I - u₂ .I) +
        (z₁ - z₂) * (u₂ .S - u₂ .I)) by ring,
    abs_mul, abs_of_pos hb, mul_div_right_comm] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
    (div_nonneg hb.le (mul_nonneg zero_le_two hc.le)))
  have h1 := abs_sub (z₁ * (u₁ .S - u₂ .S)) (z₁ * (u₁ .I - u₂ .I))
  have h2 := mul_le_mul_of_nonneg_left (abs_sub (u₂ .S) (u₂ .I)) (abs_nonneg (z₁ - z₂))
  simp only [abs_mul] at h1 ⊢; linarith

/-- Global Lipschitz bound for `sirdOptNuBounded` in `u`. -/
theorem abs_sirdOptNuBounded_sub_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (u₁ u₂ : SIRDStateVec) :
    |sirdOptNuBounded P k hV u₁ - sirdOptNuBounded P k hV u₂| ≤
      P.base.kappa k / (2 * P.base.cNu k) * (|u₁ .S - u₂ .S| + |u₁ .R - u₂ .R|) := by
  have hk := hP.base_admissible.kappa_nonneg k
  have hc := hP.base_admissible.cNu_pos k
  have hq := Dynamics.abs_quadControlMinimizer_sub_le hV hc
    (P.base.kappa k * (u₁ .S - u₁ .R)) (P.base.kappa k * (u₂ .S - u₂ .R))
  rw [← sirdOptNuBounded_def, ← sirdOptNuBounded_def,
    show P.base.kappa k * (u₁ .S - u₁ .R) - P.base.kappa k * (u₂ .S - u₂ .R) =
      P.base.kappa k * ((u₁ .S - u₂ .S) - (u₁ .R - u₂ .R)) by ring,
    abs_mul, abs_of_nonneg hk, mul_div_right_comm] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (div_nonneg hk (mul_nonneg zero_le_two hc.le)))

/-- Global spatial Lipschitz constant
`4 * (maxBeta P.base + maxKappa P.base * V + maxGamma P.base + maxEta P.base)` for
`u ↦ sirdHJBDriftBounded P lam k hV t z u`. -/
def sirdHJBDriftLip (P : SIRDParams) (V : ℝ) : ℝ :=
  4 * (maxBeta P.base + maxKappa P.base * V + maxGamma P.base + maxEta P.base)
lemma sirdHJBDriftLip_def (P : SIRDParams) (V : ℝ) :
    sirdHJBDriftLip P V =
      4 * (maxBeta P.base + maxKappa P.base * V + maxGamma P.base + maxEta P.base) := by rfl

lemma sirdHJBDriftLip_eq_sirHJBDriftLip (P : SIRDParams) (V : ℝ) :
    sirdHJBDriftLip P V = sirHJBDriftLip P.base V := by
  rw [sirdHJBDriftLip_def, sirHJBDriftLip_def]

/-- Under `IsAdmissibleSIRDParams P` and `0 ≤ V`, `0 < sirdHJBDriftLip P V`. -/
theorem sirdHJBDriftLip_pos {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < sirdHJBDriftLip P V := by
  rw [sirdHJBDriftLip_eq_sirHJBDriftLip]
  exact sirHJBDriftLip_pos hP.base_admissible hV

private lemma sirdHJBDriftBounded_S_sub_le_both {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (lam : Policy) (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V)
    (t : ℝ) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (u₁ u₂ : SIRDStateVec) :
    sirdHJBDriftBounded P lam k hV t z₂ u₂ .S - sirdHJBDriftBounded P lam k hV t z₁ u₁ .S ≤
      2 * (maxBeta P.base + maxKappa P.base * V) * ‖u₁ - u₂‖ +
        2 * maxBeta P.base * ‖u₂‖ * |z₁ - z₂| := by
  set a₂ := sirdOptAlphaS P lam k t z₂ u₂
  set nu₂ := sirdOptNuBounded P k hV u₂
  have ha₂ := sirdOptAlphaS_mem_Icc P lam k t z₂ u₂
  have hnu₂ := sirdOptNuBounded_mem_Icc P k hV u₂
  have hmin := sirdHamiltonian_optBounded_le lam k hP hV t z₁ u₁ .S ha₂ hnu₂
  rw [sirdSocializationAt_apply, sirdOptAlpha_S] at hmin
  have h1 : -sirdHJBDriftBounded P lam k hV t z₁ u₁ .S = sirdHamiltonian P lam k t z₁ .S
      (sirdOptAlphaS P lam k t z₁ u₁) (sirdOptNuBounded P k hV u₁) u₁ := by
    rw [sirdHJBDriftBounded_def]; simp
  have h2 : -sirdHJBDriftBounded P lam k hV t z₂ u₂ .S =
      sirdHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ := by
    rw [sirdHJBDriftBounded_def]; simp [a₂, nu₂]
  have hb := maxBeta_pos hP.base_admissible
  have hk := maxKappa_nonneg hP.base_admissible
  have hba : P.base.beta k * a₂ ≤ maxBeta P.base :=
    (mul_le_of_le_one_right (hP.base_admissible.beta_nonneg k) ha₂.2).trans (le_maxBeta P.base k)
  have hbaz : P.base.beta k * a₂ * z₁ ≤ maxBeta P.base :=
    (mul_le_of_le_one_right (mul_nonneg (hP.base_admissible.beta_nonneg k) ha₂.1) hz₁.2).trans
      hba
  have hknu : P.base.kappa k * nu₂ ≤ maxKappa P.base * V :=
    mul_le_mul (le_maxKappa P.base k) hnu₂.2 hnu₂.1 hk
  have hm1 := mul_le_mul hbaz (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .I .S)
    (abs_nonneg _) hb.le
  have hm2 := mul_le_mul hknu (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .R .S)
    (abs_nonneg _) (mul_nonneg hk hV)
  have hm3 := mul_le_mul (mul_le_mul_of_nonneg_right hba (abs_nonneg (z₁ - z₂)))
    (sird_abs_sub_apply_le_two_norm u₂ .I .S) (abs_nonneg _)
    (mul_nonneg hb.le (abs_nonneg _))
  have hs : sirdHamiltonian P lam k t z₁ .S a₂ nu₂ u₁ -
      sirdHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ =
      P.base.beta k * a₂ * z₁ * ((u₁ - u₂) .I - (u₁ - u₂) .S) +
        P.base.kappa k * nu₂ * ((u₁ - u₂) .R - (u₁ - u₂) .S) +
        P.base.beta k * a₂ * (z₁ - z₂) * (u₂ .I - u₂ .S) := by
    simp only [sirdHamiltonian_S, PiLp.sub_apply]; ring
  have hbd : sirdHamiltonian P lam k t z₁ .S a₂ nu₂ u₁ -
      sirdHamiltonian P lam k t z₂ .S a₂ nu₂ u₂ ≤
      2 * (maxBeta P.base + maxKappa P.base * V) * ‖u₁ - u₂‖ +
        2 * maxBeta P.base * ‖u₂‖ * |z₁ - z₂| := by
    rw [hs]; refine (le_abs_self _).trans ((abs_add_le _ _).trans
      ((add_le_add (abs_add_le _ _) le_rfl).trans ?_))
    simp only [abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k),
      abs_of_nonneg hz₁.1, abs_of_nonneg (hP.base_admissible.kappa_nonneg k)]
    rw [abs_of_nonneg ha₂.1, abs_of_nonneg hnu₂.1]
    linarith
  linarith

/-- Global `LipschitzWith` continuity of `u ↦ sirdHJBDriftBounded P lam k hV t z u` on
`SIRDStateVec` when `z ∈ [0, 1]`. -/
theorem lipschitzWith_sirdHJBDriftBounded {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (t : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (sirdHJBDriftLip P V).toNNReal (sirdHJBDriftBounded P lam k hV t z) := by
  have hLpos := sirdHJBDriftLip_pos hP hV
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal _ hLpos.le, dist_eq_norm, dist_eq_norm]
  let L' := maxBeta P.base + maxKappa P.base * V + maxGamma P.base + maxEta P.base
  have hb := maxBeta_pos hP.base_admissible; have hg := maxGamma_pos hP.base_admissible
  have he := maxEta_nonneg hP.base_admissible
  have hk := mul_nonneg (maxKappa_nonneg hP.base_admissible) hV
  have hL'0 : 0 ≤ 2 * L' * ‖u₁ - u₂‖ :=
    mul_nonneg (by dsimp only [L']; positivity) (norm_nonneg _)
  have hS : |sirdHJBDriftBounded P lam k hV t z u₁ .S -
      sirdHJBDriftBounded P lam k hV t z u₂ .S| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    have h1 := sirdHJBDriftBounded_S_sub_le_both hP lam k hV t (z₂ := z) hz u₂ u₁
    have h2 := sirdHJBDriftBounded_S_sub_le_both hP lam k hV t (z₂ := z) hz u₁ u₂
    simp only [sub_self, abs_zero, mul_zero, add_zero] at h1 h2; rw [norm_sub_rev] at h1
    exact abs_le.mpr ⟨by dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)],
      by dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]⟩
  have hI : |sirdHJBDriftBounded P lam k hV t z u₁ .I -
      sirdHJBDriftBounded P lam k hV t z u₂ .I| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    rw [sirdHJBDriftBounded_I, sirdHJBDriftBounded_I,
      show (1 - P.rho k) * P.base.gamma k * (u₁ .I - u₁ .R) +
          P.rho k * P.base.gamma k * (u₁ .I - u₁ .D) - P.base.cI k -
        ((1 - P.rho k) * P.base.gamma k * (u₂ .I - u₂ .R) +
          P.rho k * P.base.gamma k * (u₂ .I - u₂ .D) - P.base.cI k) =
        (1 - P.rho k) * P.base.gamma k * ((u₁ - u₂) .I - (u₁ - u₂) .R) +
          P.rho k * P.base.gamma k * ((u₁ - u₂) .I - (u₁ - u₂) .D) by
            simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.one_sub_rho_nonneg k),
      abs_of_nonneg (hP.base_admissible.gamma_nonneg k), abs_of_nonneg (hP.rho_nonneg k)]
    have hIR := sird_abs_sub_apply_le_two_norm (u₁ - u₂) .I .R
    have hID := sird_abs_sub_apply_le_two_norm (u₁ - u₂) .I .D
    have hm1 := mul_le_mul_of_nonneg_left hIR
      (mul_nonneg (hP.one_sub_rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
    have hm2 := mul_le_mul_of_nonneg_left hID
      (mul_nonneg (hP.rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
    have hsum : (1 - P.rho k) * P.base.gamma k * (2 * ‖u₁ - u₂‖) +
        P.rho k * P.base.gamma k * (2 * ‖u₁ - u₂‖) = P.base.gamma k * (2 * ‖u₁ - u₂‖) := by ring
    have hmg := mul_le_mul_of_nonneg_right (le_maxGamma P.base k)
      (mul_nonneg zero_le_two (norm_nonneg (u₁ - u₂)))
    dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]
  have hR : |sirdHJBDriftBounded P lam k hV t z u₁ .R -
      sirdHJBDriftBounded P lam k hV t z u₂ .R| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    rw [sirdHJBDriftBounded_R, sirdHJBDriftBounded_R,
      show P.base.eta k * (u₁ .R - u₁ .S) - P.base.eta k * (u₂ .R - u₂ .S) =
        P.base.eta k * ((u₁ - u₂) .R - (u₁ - u₂) .S) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.base_admissible.eta_nonneg k)]
    have := mul_le_mul (le_maxEta P.base k) (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .R .S)
      (abs_nonneg _) he
    dsimp only [L']; nlinarith [norm_nonneg (u₁ - u₂)]
  have hD : |sirdHJBDriftBounded P lam k hV t z u₁ .D -
      sirdHJBDriftBounded P lam k hV t z u₂ .D| ≤ 2 * L' * ‖u₁ - u₂‖ := by
    simpa [sirdHJBDriftBounded_D] using hL'0
  refine (sirdStateVec_norm_le_two_mul hL'0 fun e ↦ ?_).trans_eq ?_
  · cases e <;> [exact hS; exact hI; exact hR; exact hD]
  · rw [sirdHJBDriftLip_def]; dsimp only [L']; ring

/-! ### 2. Backward SIRD HJB subinterval solver and Grönwall stability -/

lemma continuousOn_sirdOptAlphaS_Icc {P : SIRDParams} {lam : Policy} (k : PopulationGroup)
    {a b : ℝ} (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b)) {z : ℝ → ℝ}
    {u : ℝ → SIRDStateVec} (hc_z : ContinuousOn z (Icc a b)) (hc_u : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t ↦ sirdOptAlphaS P lam k t (z t) (u t)) (Icc a b) := by
  have hcS := continuousOn_desiredSocialization_Icc (P := P.base) hlam_c k .S
  rw [show (fun t ↦ sirdOptAlphaS P lam k t (z t) (u t)) = fun t ↦ max 0 (min 1
      ((2 * P.base.cLam k * desiredSocialization P.base lam k .S t + P.base.beta k * z t *
        (u t .S - u t .I)) / (2 * P.base.cLam k))) from funext fun t ↦ by
    simp only [sirdOptAlphaS_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
  exact continuousOn_const.sup (continuousOn_const.inf (((continuousOn_const.mul hcS).add
    ((continuousOn_const.mul hc_z).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hc_u).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn hc_u)))).div_const _))

lemma continuousOn_sirdOptNuBounded_Icc (P : SIRDParams) (k : PopulationGroup) {a b V : ℝ}
    (hV : 0 ≤ V) {u : ℝ → SIRDStateVec} (hc_u : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t ↦ sirdOptNuBounded P k hV (u t)) (Icc a b) := by
  rw [show (fun t ↦ sirdOptNuBounded P k hV (u t)) = fun t ↦ max 0 (min V
      (P.base.kappa k * (u t .S - u t .R) / (2 * P.base.cNu k))) from funext fun t ↦ by
    simp only [sirdOptNuBounded_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
  exact continuousOn_const.sup (continuousOn_const.inf ((continuousOn_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hc_u).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) .R).continuous.comp_continuousOn hc_u))).div_const _))

private lemma continuousOn_sirdHJBDriftBounded_const {P : SIRDParams} {lam : Policy}
    (k : PopulationGroup) {a b V : ℝ} (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b)) {z : ℝ → ℝ}
    (hc_z : ContinuousOn z (Icc a b)) (u₀ : SIRDStateVec) :
    ContinuousOn (fun t ↦ sirdHJBDriftBounded P lam k hV t (z t) u₀) (Icc a b) := by
  refine continuousOn_sirdStateVec ?_
    (by simp only [sirdHJBDriftBounded_I]; exact continuousOn_const)
    (by simp only [sirdHJBDriftBounded_R]; exact continuousOn_const)
    (by simp only [sirdHJBDriftBounded_D]; exact continuousOn_const)
  simp only [sirdHJBDriftBounded_S]
  have ha := continuousOn_sirdOptAlphaS_Icc (P := P) k hlam_c hc_z (continuousOn_const (c := u₀))
  have hd := continuousOn_desiredSocialization_Icc (P := P.base) hlam_c k .S
  exact (((((continuousOn_const.mul ha).mul hc_z).mul continuousOn_const).add
    continuousOn_const).sub (continuousOn_const.mul ((hd.sub ha).pow 2))).sub continuousOn_const

private lemma norm_sirdHJBDriftBounded_zero_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hV : 0 ≤ V)
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1) (k : PopulationGroup) {t : ℝ}
    (ht : t ∈ Icc a b) (z : ℝ) :
    ‖sirdHJBDriftBounded P lam k hV t z 0‖ ≤ 2 * maxCostWeight P.base := by
  have hdes := desiredSocialization_mem_Icc_of hP.base_admissible hlam_m k .S ht
  have haS := sirdOptAlphaS_mem_Icc P lam k t z 0
  have hnu0 : sirdOptNuBounded P k hV 0 = 0 := by
    rw [sirdOptNuBounded_def]; simp only [PiLp.zero_apply, sub_self, mul_zero]
    exact (Dynamics.quadControlMinimizer_eq_div_of_mem hV (hP.base_admissible.cNu_pos k)
      ⟨by linarith [(hP.base_admissible.cNu_pos k).le],
       by linarith [mul_nonneg (hP.base_admissible.cNu_pos k).le hV]⟩).trans (zero_div _)
  refine sirdStateVec_norm_le_two_mul (maxCostWeight_pos hP.base_admissible).le fun e ↦ ?_
  cases e
  · rw [sirdHJBDriftBounded_S, hnu0]
    simp only [PiLp.zero_apply, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (hP.base_admissible.cLam_pos k).le (sq_nonneg _))]
    have hsq :
        (desiredSocialization P.base lam k .S t - sirdOptAlphaS P lam k t z 0) ^ 2 ≤ 1 := by
      rw [← sq_abs, ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hdes.1, haS.2], by linarith [hdes.2, haS.1]⟩) 2
    exact (mul_le_of_le_one_right (hP.base_admissible.cLam_pos k).le hsq).trans
      (cLam_le_maxCostWeight P.base k)
  · rw [sirdHJBDriftBounded_I]; simp only [PiLp.zero_apply, sub_self, mul_zero, zero_add,
      zero_sub, abs_neg, abs_of_nonneg (hP.base_admissible.cI_nonneg k)]
    exact cI_le_maxCostWeight P.base k
  · rw [sirdHJBDriftBounded_R]; simp [(maxCostWeight_pos hP.base_admissible).le]
  · rw [sirdHJBDriftBounded_D]; simp [(maxCostWeight_pos hP.base_admissible).le]

private lemma sird_hjb_perturbed_bound {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) (k : PopulationGroup) {a b V δ : ℝ} (hV : 0 ≤ V) (hδ : 0 ≤ δ) {z₁ : ℝ → ℝ}
    (hz₁ : ∀ t ∈ Ioo a b, z₁ t ∈ Icc (0 : ℝ) 1) {v₂ : ℝ → SIRDStateVec → SIRDStateVec}
    {u₁ u₂ : ℝ → SIRDStateVec} (hu₁_c : ContinuousOn u₁ (Icc a b))
    (hu₁_d : ∀ t ∈ Ioo a b, HasDerivAt u₁ (sirdHJBDriftBounded P lam k hV t (z₁ t) (u₁ t)) t)
    (hu₂_c : ContinuousOn u₂ (Icc a b)) (hu₂_d : ∀ t ∈ Ioo a b, HasDerivAt u₂ (v₂ t (u₂ t)) t)
    (hpert : ∀ t ∈ Ioo a b, ‖sirdHJBDriftBounded P lam k hV t (z₁ t) (u₂ t) - v₂ t (u₂ t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖u₁ t - u₂ t‖ ≤
      (‖u₁ b - u₂ b‖ + δ * (b - a)) * Real.exp (sirdHJBDriftLip P V * (b - a)) := by
  intro t ht
  have hL := sirdHJBDriftLip_pos hP hV
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := fun s y ↦ sirdHJBDriftBounded P lam k hV s (z₁ s) y) (v₂ := v₂) (s := fun _ ↦ univ)
    (L := sirdHJBDriftLip P V) (δ := δ) hu₁_c hu₁_d (fun _ _ ↦ mem_univ _) hu₂_c hu₂_d
    (fun _ _ ↦ mem_univ _) (fun s hs y _ w _ ↦ by
      simpa only [Real.coe_toNNReal _ hL.le, dist_eq_norm] using
        (lipschitzWith_sirdHJBDriftBounded hP lam k hV s (hz₁ s hs)).dist_le_mul y w) hpert t ht
  have hsplit : gronwallBound ‖u₁ b - u₂ b‖ (sirdHJBDriftLip P V) δ (b - t) =
      ‖u₁ b - u₂ b‖ * Real.exp (sirdHJBDriftLip P V * (b - t)) +
        gronwallBound 0 (sirdHJBDriftLip P V) δ (b - t) := by
    rw [gronwallBound_of_K_ne_0 hL.ne', gronwallBound_of_K_ne_0 hL.ne']; simp
  have h0 := TauCeti.gronwallBound_zero_le_mul_exp hL.le hδ (x := b - t)
  have hle1 : b - t ≤ b - a := sub_le_sub_left ht.1 b
  have hexp :
      Real.exp (sirdHJBDriftLip P V * (b - t)) ≤ Real.exp (sirdHJBDriftLip P V * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle1 hL.le)
  have hmul : δ * (b - t) ≤ δ * (b - a) := mul_le_mul_of_nonneg_left hle1 hδ
  calc ‖u₁ t - u₂ t‖ ≤ ‖u₁ b - u₂ b‖ * Real.exp (sirdHJBDriftLip P V * (b - t)) +
        δ * (b - t) * Real.exp (sirdHJBDriftLip P V * (b - t)) := by linarith
    _ ≤ ‖u₁ b - u₂ b‖ * Real.exp (sirdHJBDriftLip P V * (b - a)) +
        δ * (b - a) * Real.exp (sirdHJBDriftLip P V * (b - a)) := by
      gcongr; exact mul_nonneg hδ (sub_nonneg.mpr (ht.1.trans ht.2))
    _ = _ := by ring

/-- **Backward SIRD HJB well-posedness on `[a, b]`**: unique continuous solution `u` on `Icc a b`
with `u b = u_term` solving the backward SIRD HJB ODE on `Ioo a b`, with Grönwall bound. -/
theorem existsUnique_sirdBackwardHJBSol_on_Icc {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} (k : PopulationGroup) {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1) {z : ℝ → ℝ}
    (hc_z : ContinuousOn z (Icc a b)) (hz_mem : ∀ t ∈ Icc a b, z t ∈ Icc (0 : ℝ) 1)
    (u_term : SIRDStateVec) :
    ∃ u : ℝ → SIRDStateVec, ContinuousOn u (Icc a b) ∧ u b = u_term ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (sirdHJBDriftBounded P lam k hV t (z t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤
        (‖u_term‖ + 2 * maxCostWeight P.base * (b - a)) *
          Real.exp (sirdHJBDriftLip P V * (b - a))) ∧
      ∀ u' : ℝ → SIRDStateVec, ContinuousOn u' (Icc a b) → u' b = u_term →
        (∀ t ∈ Ioo a b, HasDerivAt u' (sirdHJBDriftBounded P lam k hV t (z t) (u' t)) t) →
        EqOn u' u (Icc a b) := by
  let vRev : ℝ → SIRDStateVec → SIRDStateVec := fun s u ↦
    -sirdHJBDriftBounded P lam k hV (b - s) (z (b - s)) u
  have hmap_rev : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨q, hq_cont, hq_0, -, hq_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := vRev) (sub_nonneg.mpr hab) (fun u₀ ↦ ((continuousOn_sirdHJBDriftBounded_const k hV
      hlam_c hc_z u₀).comp (continuous_const.sub continuous_id).continuousOn hmap_rev).neg)
    (fun s hs ↦
      (lipschitzWith_sirdHJBDriftBounded hP lam k hV (b - s) (hz_mem (b - s) (hmap_rev hs))).neg)
    u_term
  let u : ℝ → SIRDStateVec := fun t ↦ q (b - t)
  have hu_cont : ContinuousOn u (Icc a b) := hq_cont.comp
    (continuous_const.sub continuous_id).continuousOn
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hu_b : u b = u_term := by simp [u, hq_0]
  have hu_dIoo :
      ∀ t ∈ Ioo a b, HasDerivAt u (sirdHJBDriftBounded P lam k hV t (z t) (u t)) t := by
    intro t ht
    have hcomp := (hq_dIoo (b - t) ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 b⟩).scomp t
      ((hasDerivAt_id t).const_sub b)
    convert hcomp using 1
    · rfl
    · simp only [u, vRev, sub_sub_cancel, neg_smul, one_smul, neg_neg]
  refine ⟨u, hu_cont, hu_b, hu_dIoo, fun t ht ↦ ?_, fun u' hu'_c hu'_b hu'_d t ht ↦ ?_⟩
  · have hb := sird_hjb_perturbed_bound hP lam k hV
      (mul_nonneg zero_le_two (maxCostWeight_pos hP.base_admissible).le)
      (fun s hs ↦ hz_mem s (Ioo_subset_Icc_self hs)) hu_cont hu_dIoo
      (u₂ := fun _ ↦ (0 : SIRDStateVec)) (v₂ := fun _ _ ↦ (0 : SIRDStateVec)) continuousOn_const
      (fun _ _ ↦ hasDerivAt_const _ (0 : SIRDStateVec)) (fun s hs ↦ by
        simpa only [sub_zero] using
          norm_sirdHJBDriftBounded_zero_le hP hV hlam_m k (Ioo_subset_Icc_self hs) (z s)) t ht
    simpa only [sub_zero, hu_b] using hb
  · have hu := sird_hjb_perturbed_bound hP lam k hV le_rfl
      (fun s hs ↦ hz_mem s (Ioo_subset_Icc_self hs)) hu'_c hu'_d hu_cont hu_dIoo
      (fun _ _ ↦ by simp) t ht
    rw [hu'_b, hu_b, sub_self, norm_zero, zero_mul, add_zero, zero_mul] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)

/-- **Backward SIRD HJB Grönwall stability**: perturbation bound for backward SIRD HJB
solutions on `Icc a b` sharing terminal value at `b`. -/
theorem norm_sirdBackwardHJBSol_sub_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) (k : PopulationGroup) {a b V Bu dz : ℝ} (hV : 0 ≤ V) (hBu : 0 ≤ Bu)
    (hdz : 0 ≤ dz) {z₁ z₂ : ℝ → ℝ} (hz₁ : ∀ t ∈ Ioo a b, z₁ t ∈ Icc (0 : ℝ) 1)
    (hz₂ : ∀ t ∈ Ioo a b, z₂ t ∈ Icc (0 : ℝ) 1) {u₁ u₂ : ℝ → SIRDStateVec}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₁_b : u₁ b = u₂ b)
    (hu₁_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt u₁ (sirdHJBDriftBounded P lam k hV t (z₁ t) (u₁ t)) t)
    (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hu₂_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt u₂ (sirdHJBDriftBounded P lam k hV t (z₂ t) (u₂ t)) t)
    (hu₂_bnd : ∀ t ∈ Ioo a b, ‖u₂ t‖ ≤ Bu) (hz_diff : ∀ t ∈ Ioo a b, |z₁ t - z₂ t| ≤ dz) :
    ∀ t ∈ Icc a b, ‖u₁ t - u₂ t‖ ≤
      (4 * maxBeta P.base * Bu * dz) * (b - a) * Real.exp (sirdHJBDriftLip P V * (b - a)) := by
  intro t ht
  have hb := maxBeta_pos hP.base_admissible
  have hε : 0 ≤ 4 * maxBeta P.base * Bu * dz := by positivity
  refine (sird_hjb_perturbed_bound hP lam k hV hε hz₁ hu₁_cont hu₁_deriv hu₂_cont hu₂_deriv
    (fun s hs ↦ ?_) t ht).trans_eq (by rw [hu₁_b, sub_self, norm_zero, zero_add])
  have hS : |sirdHJBDriftBounded P lam k hV s (z₁ s) (u₂ s) .S -
      sirdHJBDriftBounded P lam k hV s (z₂ s) (u₂ s) .S| ≤
      2 * maxBeta P.base * ‖u₂ s‖ * |z₁ s - z₂ s| := by
    have h1 := sirdHJBDriftBounded_S_sub_le_both hP lam k hV s (z₂ := z₁ s) (hz₂ s hs)
      (u₂ s) (u₂ s)
    have h2 := sirdHJBDriftBounded_S_sub_le_both hP lam k hV s (z₂ := z₂ s) (hz₁ s hs)
      (u₂ s) (u₂ s)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at h1 h2; rw [abs_sub_comm] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : 0 ≤ 2 * maxBeta P.base * ‖u₂ s‖ * |z₁ s - z₂ s| := by positivity
  refine (sirdStateVec_norm_le_two_mul hC fun e ↦ ?_).trans ?_
  · cases e <;> [exact hS; simp [sirdHJBDriftBounded_I, hC]; simp [sirdHJBDriftBounded_R, hC];
      simp [sirdHJBDriftBounded_D, hC]]
  · calc 2 * (2 * maxBeta P.base * ‖u₂ s‖ * |z₁ s - z₂ s|) =
        4 * maxBeta P.base * ‖u₂ s‖ * |z₁ s - z₂ s| := by ring
      _ ≤ 4 * maxBeta P.base * Bu * dz := mul_le_mul (mul_le_mul_of_nonneg_left (hu₂_bnd s hs)
          (by linarith)) (hz_diff s hs) (abs_nonneg _) (by positivity)

/-! ### 3. Forward SIRD KFP Lipschitz, contraction constants, and subinterval FBODE -/

lemma continuousOn_controlledSIRDDrift_const {P : SIRDParams} (k : PopulationGroup)
    {a b : ℝ} {z aS nu : ℝ → ℝ} (hc_z : ContinuousOn z (Icc a b))
    (hc_a : ContinuousOn aS (Icc a b)) (hc_n : ContinuousOn nu (Icc a b)) (x : SIRDStateVec) :
    ContinuousOn (fun t ↦ controlledSIRDDrift P k (z t) (aS t) (nu t) x) (Icc a b) := by
  refine continuousOn_sirdStateVec ?_ ?_ ?_ ?_
  · simp only [controlledSIRDDrift_apply]
    exact ((((continuousOn_const.mul hc_a).mul hc_z).neg.mul continuousOn_const).sub
      ((continuousOn_const.mul hc_n).mul continuousOn_const)).add continuousOn_const
  · simp only [controlledSIRDDrift_apply]
    exact (((continuousOn_const.mul hc_a).mul hc_z).mul continuousOn_const).sub continuousOn_const
  · simp only [controlledSIRDDrift_apply]
    exact (continuousOn_const.add ((continuousOn_const.mul hc_n).mul continuousOn_const)).sub
      continuousOn_const
  · simp only [controlledSIRDDrift_apply]
    exact continuousOn_const

/-- Spatial `LipschitzOnWith` bound for `controlledSIRDDrift` on `ODE.boxCube SIRDState 0 1`. -/
theorem lipschitzOnWith_controlledSIRDDrift {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {V z aS nu : ℝ} (hV : 0 ≤ V) (hz : z ∈ Icc (0 : ℝ) 1)
    (ha : aS ∈ Icc (0 : ℝ) 1) (hnu : nu ∈ Icc (0 : ℝ) V) :
    LipschitzOnWith
      (2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V)).toNNReal
      (controlledSIRDDrift P k z aS nu) (ODE.boxCube SIRDState 0 1) := by
  have hb := maxBeta_pos hP.base_admissible; have hg := maxGamma_pos hP.base_admissible
  have he := maxEta_nonneg hP.base_admissible; have hk := maxKappa_nonneg hP.base_admissible
  have hL : 0 < 2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V) := by
    linarith [mul_nonneg hk hV]
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.coe_toNNReal _ hL.le, dist_eq_norm, dist_eq_norm]
  have hbaz : P.base.beta k * aS * z ≤ maxBeta P.base :=
    (mul_le_of_le_one_right (mul_nonneg (hP.base_admissible.beta_nonneg k) ha.1) hz.2).trans
      ((mul_le_of_le_one_right (hP.base_admissible.beta_nonneg k) ha.2).trans
        (le_maxBeta P.base k))
  have hknu : P.base.kappa k * nu ≤ maxKappa P.base * V :=
    mul_le_mul (le_maxKappa P.base k) hnu.2 hnu.1 hk
  have h0b := mul_nonneg hb.le (norm_nonneg (x - y))
  have h0g := mul_nonneg hg.le (norm_nonneg (x - y))
  have h0e := mul_nonneg he (norm_nonneg (x - y))
  have h0k := mul_nonneg (mul_nonneg hk hV) (norm_nonneg (x - y))
  have hC : 0 ≤ (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V) *
      ‖x - y‖ := by nlinarith
  refine (sirdStateVec_norm_le_two_mul hC fun e ↦ ?_).trans_eq (by ring)
  cases e
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show -(P.base.beta k * aS * z) * x .S - P.base.kappa k * nu * x .S + P.base.eta k * x .R -
        (-(P.base.beta k * aS * z) * y .S - P.base.kappa k * nu * y .S + P.base.eta k * y .R) =
        -(P.base.beta k * aS * z + P.base.kappa k * nu) * (x - y) .S +
          P.base.eta k * (x - y) .R by simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    have hnn : 0 ≤ P.base.beta k * aS * z + P.base.kappa k * nu :=
      add_nonneg (mul_nonneg (mul_nonneg (hP.base_admissible.beta_nonneg k) ha.1) hz.1)
        (mul_nonneg (hP.base_admissible.kappa_nonneg k) hnu.1)
    rw [abs_mul, abs_neg, abs_of_nonneg hnn, abs_mul,
      abs_of_nonneg (hP.base_admissible.eta_nonneg k)]
    have := mul_le_mul (add_le_add hbaz hknu) (sirdStateVec_abs_apply_le (x - y) .S)
      (abs_nonneg _) (by positivity)
    have := mul_le_mul (le_maxEta P.base k) (sirdStateVec_abs_apply_le (x - y) .R)
      (abs_nonneg _) he
    nlinarith
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show P.base.beta k * aS * z * x .S - P.base.gamma k * x .I -
        (P.base.beta k * aS * z * y .S - P.base.gamma k * y .I) =
        P.base.beta k * aS * z * (x - y) .S - P.base.gamma k * (x - y) .I by
          simp only [PiLp.sub_apply]; ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k), abs_of_nonneg ha.1,
      abs_of_nonneg hz.1, abs_of_nonneg (hP.base_admissible.gamma_nonneg k)]
    have := mul_le_mul hbaz (sirdStateVec_abs_apply_le (x - y) .S) (abs_nonneg _) hb.le
    have := mul_le_mul (le_maxGamma P.base k) (sirdStateVec_abs_apply_le (x - y) .I)
      (abs_nonneg _) hg.le
    nlinarith
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show (1 - P.rho k) * P.base.gamma k * x .I + P.base.kappa k * nu * x .S -
          P.base.eta k * x .R -
        ((1 - P.rho k) * P.base.gamma k * y .I + P.base.kappa k * nu * y .S -
          P.base.eta k * y .R) =
        (1 - P.rho k) * P.base.gamma k * (x - y) .I + P.base.kappa k * nu * (x - y) .S -
          P.base.eta k * (x - y) .R by simp only [PiLp.sub_apply]; ring]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.one_sub_rho_nonneg k),
      abs_of_nonneg (hP.base_admissible.gamma_nonneg k),
      abs_of_nonneg (hP.base_admissible.kappa_nonneg k), abs_of_nonneg hnu.1,
      abs_of_nonneg (hP.base_admissible.eta_nonneg k)]
    have h1r : (1 - P.rho k) * P.base.gamma k ≤ maxGamma P.base :=
      (mul_le_of_le_one_left (hP.base_admissible.gamma_nonneg k)
        (sub_le_self _ (hP.rho_nonneg k))).trans (le_maxGamma P.base k)
    have := mul_le_mul h1r (sirdStateVec_abs_apply_le (x - y) .I) (abs_nonneg _) hg.le
    have := mul_le_mul hknu (sirdStateVec_abs_apply_le (x - y) .S) (abs_nonneg _)
      (mul_nonneg hk hV)
    have := mul_le_mul (le_maxEta P.base k) (sirdStateVec_abs_apply_le (x - y) .R)
      (abs_nonneg _) he
    nlinarith
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show P.rho k * P.base.gamma k * x .I - P.rho k * P.base.gamma k * y .I =
        P.rho k * P.base.gamma k * (x - y) .I by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_mul, abs_of_nonneg (hP.rho_nonneg k),
      abs_of_nonneg (hP.base_admissible.gamma_nonneg k)]
    have hrg : P.rho k * P.base.gamma k ≤ maxGamma P.base :=
      (mul_le_of_le_one_left (hP.base_admissible.gamma_nonneg k) (hP.rho_le_one k)).trans
        (le_maxGamma P.base k)
    have := mul_le_mul hrg (sirdStateVec_abs_apply_le (x - y) .I) (abs_nonneg _) hg.le
    nlinarith

/-- Explicit SIRD sweep contraction coefficient rate `sirdSweepCoeff P V M ≥ 0` on intervals of
length `b - a ≤ 1` with terminal value norm bound `M`. -/
noncomputable def sirdSweepCoeff (P : SIRDParams) (V M : ℝ) : ℝ :=
  let L_u := sirdHJBDriftLip P V
  let B_u := (max M 0 + 2 * maxCostWeight P.base) * Real.exp L_u
  let C_u := 24 * maxBeta P.base * B_u * maxWeightMass P.base * Real.exp L_u
  let L_p := 2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V)
  2 * (maxBeta P.base * ((1 + maxBeta P.base * B_u / minCostWeight P.base) *
    (6 * maxWeightMass P.base) + (maxBeta P.base / minCostWeight P.base) * C_u) +
    maxKappa P.base * (maxKappa P.base / minCostWeight P.base) * C_u) * Real.exp L_p
lemma sirdSweepCoeff_def (P : SIRDParams) (V M : ℝ) : sirdSweepCoeff P V M =
    let L_u := sirdHJBDriftLip P V
    let B_u := (max M 0 + 2 * maxCostWeight P.base) * Real.exp L_u
    let C_u := 24 * maxBeta P.base * B_u * maxWeightMass P.base * Real.exp L_u
    let L_p := 2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V)
    2 * (maxBeta P.base * ((1 + maxBeta P.base * B_u / minCostWeight P.base) *
      (6 * maxWeightMass P.base) + (maxBeta P.base / minCostWeight P.base) * C_u) +
      maxKappa P.base * (maxKappa P.base / minCostWeight P.base) * C_u) * Real.exp L_p := by rfl

lemma sirdSweepCoeff_eq_sirSweepCoeff (P : SIRDParams) (V M : ℝ) :
    sirdSweepCoeff P V M = sirSweepCoeff P.base V M := by
  rw [sirdSweepCoeff_def, sirSweepCoeff_def, sirdHJBDriftLip_eq_sirHJBDriftLip]

lemma sirdSweepCoeff_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {V : ℝ} (hV : 0 ≤ V) (M : ℝ) : 0 ≤ sirdSweepCoeff P V M := by
  rw [sirdSweepCoeff_eq_sirSweepCoeff]
  exact sirSweepCoeff_nonneg hP.base_admissible hV M

/-- Explicit positive SIRD subinterval horizon threshold `tau₀(P, V, M) > 0` for contraction on
`[a, b]` with terminal bound `‖u_term k‖ ≤ M`. -/
noncomputable def sirdSubintervalShortTimeBound (P : SIRDParams) (V M : ℝ) : ℝ :=
  min 1 (1 / (sirdSweepCoeff P V M + 1))
lemma sirdSubintervalShortTimeBound_def (P : SIRDParams) (V M : ℝ) :
    sirdSubintervalShortTimeBound P V M = min 1 (1 / (sirdSweepCoeff P V M + 1)) := by rfl

/-- Under `IsAdmissibleSIRDParams P` and `0 ≤ V`, `0 < sirdSubintervalShortTimeBound P V M`. -/
theorem sirdSubintervalShortTimeBound_pos {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {V : ℝ} (hV : 0 ≤ V) (M : ℝ) : 0 < sirdSubintervalShortTimeBound P V M :=
  lt_min zero_lt_one (one_div_pos.mpr (by linarith [sirdSweepCoeff_nonneg hP hV M]))

/-- Explicit positive short-time horizon threshold `sirdShortTimeBound P V > 0` on `[0, T]`,
accounting for the terminal mortality norm bound `maxDeathCost P`. -/
noncomputable def sirdShortTimeBound (P : SIRDParams) (V : ℝ) : ℝ :=
  sirdSubintervalShortTimeBound P V (maxDeathCost P)
lemma sirdShortTimeBound_def (P : SIRDParams) (V : ℝ) :
    sirdShortTimeBound P V = sirdSubintervalShortTimeBound P V (maxDeathCost P) := by rfl

/-- Under `IsAdmissibleSIRDParams P` and `0 ≤ V`, `0 < sirdShortTimeBound P V`. -/
theorem sirdShortTimeBound_pos {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < sirdShortTimeBound P V :=
  sirdSubintervalShortTimeBound_pos hP hV (maxDeathCost P)

/-- Coupled subinterval bounded SIRD FBODE solution predicate on `[a, b]` with initial
distribution `p_init` at `a` and terminal value `u_term` at `b`. -/
def IsSubintervalBoundedSIRDFBODESolution (P : SIRDParams) (lam : Policy) (a b V : ℝ)
    (hV : 0 ≤ V) (p_init u_term : PopulationGroup → SIRDStateVec)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (p k) (Icc a b)) ∧ (∀ k, ContinuousOn (u k) (Icc a b)) ∧
  (∀ k, p k a = p_init k) ∧ (∀ k, u k b = u_term k) ∧
  (∀ k, ∀ t ∈ Icc a b, p k t ∈ ODE.massSimplex SIRDState 1) ∧
  (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (p k) (controlledSIRDDrift P k (z k t)
    (sirdOptAlpha P lam k t (z k t) (u k t) .S) (sirdOptNuBounded P k hV (u k t)) (p k t)) t) ∧
  (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (u k) (sirdHJBDriftBounded P lam k hV t (z k t) (u k t)) t) ∧
  (∀ k, ∀ t ∈ Icc a b, z k t = sirdAggregateZ P
    (fun l s ↦ desiredSocialization P.base lam l .I s) p k t)
lemma isSubintervalBoundedSIRDFBODESolution_def (P : SIRDParams) (lam : Policy)
    (a b V : ℝ) (hV : 0 ≤ V) (p_init u_term : PopulationGroup → SIRDStateVec)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsSubintervalBoundedSIRDFBODESolution P lam a b V hV p_init u_term p u z =
      ((∀ k, ContinuousOn (p k) (Icc a b)) ∧ (∀ k, ContinuousOn (u k) (Icc a b)) ∧
        (∀ k, p k a = p_init k) ∧ (∀ k, u k b = u_term k) ∧
        (∀ k, ∀ t ∈ Icc a b, p k t ∈ ODE.massSimplex SIRDState 1) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (p k) (controlledSIRDDrift P k (z k t)
          (sirdOptAlpha P lam k t (z k t) (u k t) .S) (sirdOptNuBounded P k hV (u k t))
          (p k t)) t) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (u k) (sirdHJBDriftBounded P lam k hV t (z k t) (u k t))
          t) ∧
        (∀ k, ∀ t ∈ Icc a b, z k t = sirdAggregateZ P
          (fun l s ↦ desiredSocialization P.base lam l .I s) p k t)) := by rfl
@[simp, grind =] theorem isSubintervalBoundedSIRDFBODESolution_iff (P : SIRDParams) (lam : Policy)
    (a b V : ℝ) (hV : 0 ≤ V) (p_init u_term : PopulationGroup → SIRDStateVec)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsSubintervalBoundedSIRDFBODESolution P lam a b V hV p_init u_term p u z ↔
      ((∀ k, ContinuousOn (p k) (Icc a b)) ∧ (∀ k, ContinuousOn (u k) (Icc a b)) ∧
        (∀ k, p k a = p_init k) ∧ (∀ k, u k b = u_term k) ∧
        (∀ k, ∀ t ∈ Icc a b, p k t ∈ ODE.massSimplex SIRDState 1) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (p k) (controlledSIRDDrift P k (z k t)
          (sirdOptAlpha P lam k t (z k t) (u k t) .S) (sirdOptNuBounded P k hV (u k t))
          (p k t)) t) ∧
        (∀ k, ∀ t ∈ Ioo a b, HasDerivAt (u k) (sirdHJBDriftBounded P lam k hV t (z k t) (u k t))
          t) ∧
        (∀ k, ∀ t ∈ Icc a b, z k t = sirdAggregateZ P
          (fun l s ↦ desiredSocialization P.base lam l .I s) p k t)) := Iff.rfl

/-- Equivalence between `IsSubintervalBoundedSIRDFBODESolution` on `[0, T]`
(`P.p0SIRD`, `sirdTerminalValue P`) and `IsBoundedSIRDFBODESolution`. -/
theorem isSubintervalBoundedSIRDFBODESolution_zero_iff (P : SIRDParams) (lam : Policy)
    (T V : ℝ) (hV : 0 ≤ V) (p u : PopulationGroup → ℝ → SIRDStateVec)
    (z : PopulationGroup → ℝ → ℝ) :
    IsSubintervalBoundedSIRDFBODESolution P lam 0 T V hV P.p0SIRD (sirdTerminalValue P) p u z ↔
      IsBoundedSIRDFBODESolution P lam T V hV p u z := by
  rw [isSubintervalBoundedSIRDFBODESolution_def, isBoundedSIRDFBODESolution_iff,
    sirdFBODESolProp_iff]

end Papers.arxiv_2512_23188
