module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinith Lakshmanan, Xavier Guichet, Antonio
   Sciarretta, "Backcasting the Optimal Decisions in Transport Systems: An Example with Electric
   Vehicle Purchase Incentives", arXiv:2502.02622, https://arxiv.org/abs/2502.02622. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logit Discrete Choice, Bass Diffusion, and Calibration Formulas

This module formalizes the foundational building blocks of the passenger-car fleet backcasting
model of Lakshmanan, Guichet, and Sciarretta:

1. **Logit discrete choice model**: vehicle-type utilities (`vehicleUtility`, `logitUtility1`,
   `logitUtility2`), exponential choice coefficients (`logitCoeffP`, `logitCoeffQ`,
   `logitCoeffR`), choice probabilities (`logitProb1`, `logitProb2`), monotonicity with respect
   to the purchase incentive `u`, monotonicity of incentive expenditure `u * logitProb2`, and
   exact derivative formula `hasDerivAt_logitProb1`.
2. **Bass diffusion model**: continuous-time Bass cumulative adoption `bassCumAdoption` and
   adoption coefficient `bassCoeff` solving the logistic-type Bass ODE, asymptotic convergence to
   full adoption, quadratic peak bound `(p + q)^2 / (4 * q)`, and the discrete Euler Bass
   recurrence `bassEulerAdoption` / `bassEulerCoeff` with exact France case-study evaluations.
3. **Model calibration formulas**: age-dependent thermal vehicle survival rates
   `calibratedSurvivalRate`, quadratic future emission factor `quadEmissionFactor` and age-shifted
   emission factor `ageEmissionFactor`, and annual mileage calibration `calibratedMileage`.

## Main declarations

* `Papers.arxiv_2502_02622.vehicleUtility`, `logitUtility1`, `logitUtility2`,
  `vehicleTypeUtility`: utility functions for thermal (`v = 0`) and electric (`v = 1`) vehicles.
* `Papers.arxiv_2502_02622.logitCoeffP`, `logitCoeffQ`, `logitCoeffR`, `logitProb1`,
  `logitProb2`: logit choice decomposition in terms of the electric vehicle purchase incentive.
* `Papers.arxiv_2502_02622.logitChoice_eq_logitProb1`, `logitProb1_strictAnti`,
  `logitProb2_strictMono`, `mul_logitProb2_strictMonoOn`, `hasDerivAt_logitProb1`: analytic
  properties of the logit choice probabilities.
* `Papers.arxiv_2502_02622.bassCumAdoption`, `bassCoeff`, `hasDerivAt_bassCumAdoption`,
  `bassCumAdoption_tendsto_one`, `bassCoeff_le_peak`, `bassPeak_france`: continuous-time Bass
  diffusion ODE solution and peak adoption rate.
* `Papers.arxiv_2502_02622.bassEulerAdoption`, `bassEulerCoeff`, `bassEulerAdoption_mem_Icc`,
  `bassEulerCoeff_france_zero`, `bassEulerCoeff_france_one`: discrete Euler Bass recurrence.
* `Papers.arxiv_2502_02622.quadEmissionFactor`, `ageEmissionFactor`,
  `calibratedSurvivalRate`, `calibratedMileage`: empirical calibration formulas.

## Source correspondence

* Logit choice model: `main.tex`, equations `(eqn:P)`–`(eqn:U)`.
* Bass ODE and parameter table: `main.tex`, equation `(eqn:Bass)` and Table `tab:param`;
  discrete Euler evaluation: `figParc/AdoptionCoeff.tex`.
* Calibration formulas: `main.tex`, Section 3.1, lines 524, 546, 551, and 561.

## Formalization Notes

None in this module; all formulas match the compiled source.
-/

@[expose] public section

namespace Papers.arxiv_2502_02622

open Filter Topology

/-! ### Logit discrete choice model -/

/-- General vehicle-type utility in the logit discrete choice model, combining an adoption-based
factor `1 - cA` with cost-based terms for purchase price `CP` net of incentive `u`, operating cost
`CO`, and refueling/charging infrastructure `cI`. -/
noncomputable def vehicleUtility (cA cI pP pO pI CP CO CbarP CbarO u : ℝ) : ℝ :=
  (1 - cA) * (pP * ((CP - u) / CbarP) + pO * (CO / CbarO) + pI * (1 - cI))

/-- Unfolding lemma for `vehicleUtility`. -/
theorem vehicleUtility_def (cA cI pP pO pI CP CO CbarP CbarO u : ℝ) :
    vehicleUtility cA cI pP pO pI CP CO CbarP CbarO u =
      (1 - cA) * (pP * ((CP - u) / CbarP) + pO * (CO / CbarO) + pI * (1 - cI)) := rfl

/-- Thermal vehicle (`v = 1` in the paper, index `0`) utility, where `c1A = 0`, `c1I = 1`, and
`u1 = 0`. -/
noncomputable def logitUtility1 (pP pO CP1 CO1 CbarP CbarO : ℝ) : ℝ :=
  pP * (CP1 / CbarP) + pO * (CO1 / CbarO)

/-- Unfolding lemma for `logitUtility1`. -/
theorem logitUtility1_def (pP pO CP1 CO1 CbarP CbarO : ℝ) :
    logitUtility1 pP pO CP1 CO1 CbarP CbarO = pP * (CP1 / CbarP) + pO * (CO1 / CbarO) := rfl

/-- Electric vehicle (`v = 2` in the paper, index `1`) utility as a function of the purchase
incentive `u`. -/
noncomputable def logitUtility2 (pP pO pI c2A c2I CP2 CO2 CbarP CbarO u : ℝ) : ℝ :=
  (1 - c2A) * (pP * ((CP2 - u) / CbarP) + pO * (CO2 / CbarO) + pI * (1 - c2I))

/-- Unfolding lemma for `logitUtility2`. -/
theorem logitUtility2_def (pP pO pI c2A c2I CP2 CO2 CbarP CbarO u : ℝ) :
    logitUtility2 pP pO pI c2A c2I CP2 CO2 CbarP CbarO u =
      (1 - c2A) * (pP * ((CP2 - u) / CbarP) + pO * (CO2 / CbarO) + pI * (1 - c2I)) := rfl

/-- Specialization of `vehicleUtility` to thermal vehicles (`cA = 0`, `cI = 1`, `u = 0`). -/
@[simp, grind =]
theorem vehicleUtility_icev (pP pO pI CP1 CO1 CbarP CbarO : ℝ) :
    vehicleUtility 0 1 pP pO pI CP1 CO1 CbarP CbarO 0 =
      logitUtility1 pP pO CP1 CO1 CbarP CbarO := by
  simp [vehicleUtility_def, logitUtility1_def]

/-- Equivalence of `vehicleUtility` at `c2A, c2I, u` with `logitUtility2`. -/
theorem vehicleUtility_ev (c2A c2I pP pO pI CP2 CO2 CbarP CbarO u : ℝ) :
    vehicleUtility c2A c2I pP pO pI CP2 CO2 CbarP CbarO u =
      logitUtility2 pP pO pI c2A c2I CP2 CO2 CbarP CbarO u := rfl

/-- Vehicle utility indexed by `v : Fin 2` (`0` = thermal, `1` = electric), with `c1A = 0`,
`c1I = 1`, and `u1 = 0` for thermal vehicles. -/
noncomputable def vehicleTypeUtility (c2A c2I pP pO pI : ℝ) (CP CO : Fin 2 → ℝ)
    (CbarP CbarO u : ℝ) (v : Fin 2) : ℝ :=
  if v = 0 then
    vehicleUtility 0 1 pP pO pI (CP 0) (CO 0) CbarP CbarO 0
  else
    vehicleUtility c2A c2I pP pO pI (CP 1) (CO 1) CbarP CbarO u

/-- Unfolding lemma for `vehicleTypeUtility`. -/
theorem vehicleTypeUtility_def (c2A c2I pP pO pI : ℝ) (CP CO : Fin 2 → ℝ) (CbarP CbarO u : ℝ)
    (v : Fin 2) :
    vehicleTypeUtility c2A c2I pP pO pI CP CO CbarP CbarO u v =
      if v = 0 then
        vehicleUtility 0 1 pP pO pI (CP 0) (CO 0) CbarP CbarO 0
      else
        vehicleUtility c2A c2I pP pO pI (CP 1) (CO 1) CbarP CbarO u := rfl

/-- Thermal (`v = 0`) specialization of `vehicleTypeUtility`. -/
@[simp, grind =]
theorem vehicleTypeUtility_zero (c2A c2I pP pO pI : ℝ) (CP CO : Fin 2 → ℝ) (CbarP CbarO u : ℝ) :
    vehicleTypeUtility c2A c2I pP pO pI CP CO CbarP CbarO u 0 =
      logitUtility1 pP pO (CP 0) (CO 0) CbarP CbarO := by
  simp [vehicleTypeUtility_def]

/-- Electric (`v = 1`) specialization of `vehicleTypeUtility`. -/
@[simp, grind =]
theorem vehicleTypeUtility_one (c2A c2I pP pO pI : ℝ) (CP CO : Fin 2 → ℝ) (CbarP CbarO u : ℝ) :
    vehicleTypeUtility c2A c2I pP pO pI CP CO CbarP CbarO u 1 =
      logitUtility2 pP pO pI c2A c2I (CP 1) (CO 1) CbarP CbarO u := by
  simp [vehicleTypeUtility_def, vehicleUtility_ev]

/-- Thermal logit coefficient `exp (μ * U1)`. -/
noncomputable def logitCoeffP (μ U1 : ℝ) : ℝ :=
  Real.exp (μ * U1)

/-- Unfolding lemma for `logitCoeffP`. -/
theorem logitCoeffP_def (μ U1 : ℝ) :
    logitCoeffP μ U1 = Real.exp (μ * U1) := rfl

/-- Electric logit zero-incentive coefficient. -/
noncomputable def logitCoeffQ (μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO : ℝ) : ℝ :=
  Real.exp (μ * (1 - c2A) * (pP * (CP2 / CbarP) + pO * (CO2 / CbarO) + pI * (1 - c2I)))

/-- Unfolding lemma for `logitCoeffQ`. -/
theorem logitCoeffQ_def (μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO : ℝ) :
    logitCoeffQ μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO =
      Real.exp (μ * (1 - c2A) * (pP * (CP2 / CbarP) + pO * (CO2 / CbarO) + pI * (1 - c2I))) :=
  rfl

/-- Electric logit incentive-sensitivity base `exp (-μ * (1 - c2A) * (pP / CbarP))`. -/
noncomputable def logitCoeffR (μ pP c2A CbarP : ℝ) : ℝ :=
  Real.exp (-μ * (1 - c2A) * (pP / CbarP))

/-- Unfolding lemma for `logitCoeffR`. -/
theorem logitCoeffR_def (μ pP c2A CbarP : ℝ) :
    logitCoeffR μ pP c2A CbarP = Real.exp (-μ * (1 - c2A) * (pP / CbarP)) := rfl

/-- Thermal vehicle market-share probability `P / (P + Q * exp (u * log R))` (matching
`P / (P + Q * R ^ u)` for `0 < R`). -/
noncomputable def logitProb1 (P Q R u : ℝ) : ℝ :=
  P / (P + Q * Real.exp (u * Real.log R))

/-- Unfolding lemma for `logitProb1`. -/
theorem logitProb1_def (P Q R u : ℝ) :
    logitProb1 P Q R u = P / (P + Q * Real.exp (u * Real.log R)) := rfl

/-- Electric vehicle market-share probability `1 - logitProb1 P Q R u`. -/
noncomputable def logitProb2 (P Q R u : ℝ) : ℝ :=
  1 - logitProb1 P Q R u

/-- Unfolding lemma for `logitProb2`. -/
theorem logitProb2_def (P Q R u : ℝ) :
    logitProb2 P Q R u = 1 - logitProb1 P Q R u := rfl

/-- Equivalence of `logitProb1 P Q R u` with `P / (P + Q * R ^ u)` for `0 < R`. -/
theorem logitProb1_eq_rpow {P Q R : ℝ} (hR : 0 < R) (u : ℝ) :
    logitProb1 P Q R u = P / (P + Q * R ^ u) := by
  rw [logitProb1_def, Real.rpow_def_of_pos hR u, mul_comm (Real.log R) u]

/-- Strict positivity of `logitCoeffP`. -/
theorem logitCoeffP_pos (μ U1 : ℝ) : 0 < logitCoeffP μ U1 :=
  Real.exp_pos _

/-- Strict positivity of `logitCoeffQ`. -/
theorem logitCoeffQ_pos (μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO : ℝ) :
    0 < logitCoeffQ μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO :=
  Real.exp_pos _

/-- Strict positivity of `logitCoeffR`. -/
theorem logitCoeffR_pos (μ pP c2A CbarP : ℝ) : 0 < logitCoeffR μ pP c2A CbarP :=
  Real.exp_pos _

/-- Positivity of `Real.log (logitCoeffR ...)` when `0 < μ`, `c2A < 1`, `pP < 0`, and
`0 < CbarP`. -/
theorem log_logitCoeffR_pos {μ pP c2A CbarP : ℝ}
    (hμ : 0 < μ) (hc : c2A < 1) (hp : pP < 0) (hC : 0 < CbarP) :
    0 < Real.log (logitCoeffR μ pP c2A CbarP) := by
  rw [logitCoeffR_def, Real.log_exp]
  have h1 : 0 < 1 - c2A := sub_pos.mpr hc
  have h2 : 0 < -pP / CbarP := div_pos (neg_pos.mpr hp) hC
  have hprod : 0 < μ * (1 - c2A) * (-pP / CbarP) := mul_pos (mul_pos hμ h1) h2
  linarith [show -μ * (1 - c2A) * (pP / CbarP) = μ * (1 - c2A) * (-pP / CbarP) by ring]

/-- Proof that `1 < logitCoeffR` under `0 < μ`, `c2A < 1`, `pP < 0`, and `0 < CbarP`. -/
theorem one_lt_logitCoeffR {μ pP c2A CbarP : ℝ}
    (hμ : 0 < μ) (hc : c2A < 1) (hp : pP < 0) (hC : 0 < CbarP) :
    1 < logitCoeffR μ pP c2A CbarP := by
  have hlog : 0 < Real.log (logitCoeffR μ pP c2A CbarP) :=
    log_logitCoeffR_pos hμ hc hp hC
  rw [logitCoeffR_def, Real.log_exp] at hlog
  exact Real.one_lt_exp_iff.mpr hlog

/-- Reduction of the two-choice logit probability ratio from `logitUtility1` and `logitUtility2`
to `logitProb1 (logitCoeffP ...) (logitCoeffQ ...) (logitCoeffR ...) u`. -/
theorem logitChoice_eq_logitProb1 (μ pP pO pI c2A c2I CP1 CO1 CP2 CO2 CbarP CbarO u : ℝ) :
    Real.exp (μ * logitUtility1 pP pO CP1 CO1 CbarP CbarO) /
      (Real.exp (μ * logitUtility1 pP pO CP1 CO1 CbarP CbarO) +
        Real.exp (μ * logitUtility2 pP pO pI c2A c2I CP2 CO2 CbarP CbarO u)) =
      logitProb1
        (logitCoeffP μ (logitUtility1 pP pO CP1 CO1 CbarP CbarO))
        (logitCoeffQ μ pP pO pI c2A c2I CP2 CO2 CbarP CbarO)
        (logitCoeffR μ pP c2A CbarP) u := by
  rw [logitProb1_def, logitCoeffP_def, logitCoeffQ_def, logitCoeffR_def, Real.log_exp]
  congr 2
  rw [← Real.exp_add]
  congr 1
  rw [logitUtility2_def]
  ring

/-- Strict positivity of `logitProb1 P Q R u` for `0 < P` and `0 < Q`. -/
theorem logitProb1_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    0 < logitProb1 P Q R u := by
  rw [logitProb1_def]
  positivity

/-- Upper bound `logitProb1 P Q R u < 1` for `0 < P` and `0 < Q`. -/
theorem logitProb1_lt_one {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    logitProb1 P Q R u < 1 := by
  rw [logitProb1_def, div_lt_one (by positivity)]
  linarith [mul_pos hQ (Real.exp_pos (u * Real.log R))]

/-- Strict positivity of `logitProb2 P Q R u` for `0 < P` and `0 < Q`. -/
theorem logitProb2_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    0 < logitProb2 P Q R u := by
  rw [logitProb2_def, sub_pos]
  exact logitProb1_lt_one hP hQ R u

/-- Upper bound `logitProb2 P Q R u < 1` for `0 < P` and `0 < Q`. -/
theorem logitProb2_lt_one {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    logitProb2 P Q R u < 1 := by
  rw [logitProb2_def, sub_lt_self_iff]
  exact logitProb1_pos hP hQ R u

/-- Partition of unity `logitProb1 P Q R u + logitProb2 P Q R u = 1`. -/
@[simp, grind =]
theorem logitProb1_add_logitProb2 (P Q R u : ℝ) :
    logitProb1 P Q R u + logitProb2 P Q R u = 1 := by
  rw [logitProb2_def]
  ring

/-- Strict antitonicity of thermal market share `logitProb1 P Q R` in the EV incentive `u` when
`0 < P`, `0 < Q`, and `1 < R`. -/
theorem logitProb1_strictAnti {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R) :
    StrictAnti (logitProb1 P Q R) := by
  intro u₁ u₂ hu
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hexp : Real.exp (u₁ * Real.log R) < Real.exp (u₂ * Real.log R) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hu hlog)
  have hden : P + Q * Real.exp (u₁ * Real.log R) < P + Q * Real.exp (u₂ * Real.log R) := by
    linarith [mul_lt_mul_of_pos_left hexp hQ]
  rw [logitProb1_def, logitProb1_def]
  exact div_lt_div_of_pos_left hP (by positivity) hden

/-- Strict monotonicity of EV market share `logitProb2 P Q R` in the incentive `u` when `0 < P`,
`0 < Q`, and `1 < R`. -/
theorem logitProb2_strictMono {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R) :
    StrictMono (logitProb2 P Q R) := by
  intro u₁ u₂ hu
  rw [logitProb2_def, logitProb2_def]
  linarith [logitProb1_strictAnti hP hQ hR hu]

/-- Strict monotonicity of per-sale incentive expenditure `u ↦ u * logitProb2 P Q R u` on
`[0, ∞)` when `0 < P`, `0 < Q`, and `1 < R`. -/
theorem mul_logitProb2_strictMonoOn {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R) :
    StrictMonoOn (fun u ↦ u * logitProb2 P Q R u) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hu
  change 0 ≤ u₁ at hu₁
  have hp₁ : 0 < logitProb2 P Q R u₁ := logitProb2_pos hP hQ R u₁
  have hp₂ : 0 < logitProb2 P Q R u₂ := logitProb2_pos hP hQ R u₂
  have hmono : logitProb2 P Q R u₁ < logitProb2 P Q R u₂ :=
    logitProb2_strictMono hP hQ hR hu
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₁ hu
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁_pos
  · simp [mul_pos hu₂_pos hp₂]
  · calc
      u₁ * logitProb2 P Q R u₁ < u₂ * logitProb2 P Q R u₁ :=
        mul_lt_mul_of_pos_right hu hp₁
      _ < u₂ * logitProb2 P Q R u₂ :=
        mul_lt_mul_of_pos_left hmono hu₂_pos

/-- Exact derivative of `logitProb1 P Q R` with respect to `u`:
`-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R`. -/
theorem hasDerivAt_logitProb1 {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    HasDerivAt (logitProb1 P Q R)
      (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R) u := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (t * Real.log R))
      (Real.exp (u * Real.log R) * Real.log R) u := by
    have hlin : HasDerivAt (fun t ↦ t * Real.log R) (1 * Real.log R) u :=
      (hasDerivAt_id u).mul_const (Real.log R)
    simpa [one_mul] using hlin.exp
  have hden : HasDerivAt (fun t ↦ P + Q * Real.exp (t * Real.log R))
      (Q * (Real.exp (u * Real.log R) * Real.log R)) u := by
    simpa using (hexp.const_mul Q).const_add P
  have hne : P + Q * Real.exp (u * Real.log R) ≠ 0 := by positivity
  have hdiv := (hasDerivAt_const u P).div hden hne
  have heq : ((fun _ : ℝ ↦ P) / fun t ↦ P + Q * Real.exp (t * Real.log R)) =
      logitProb1 P Q R := by
    ext t
    rfl
  rw [heq] at hdiv
  convert hdiv using 1
  rw [logitProb1_def]
  field_simp
  ring

/-- Exact derivative of `logitProb2 P Q R` with respect to `u`. -/
theorem hasDerivAt_logitProb2 {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u : ℝ) :
    HasDerivAt (logitProb2 P Q R)
      (logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R) u := by
  have h1 := (hasDerivAt_const u 1).sub (hasDerivAt_logitProb1 hP hQ R u)
  have heq : ((fun _ : ℝ ↦ (1 : ℝ)) - logitProb1 P Q R) = logitProb2 P Q R := by
    ext t
    rfl
  rw [heq] at h1
  convert h1 using 1
  ring

/-! ### Bass diffusion model -/

/-- Continuous-time Bass cumulative adoption fraction normalized to market share. -/
noncomputable def bassCumAdoption (p q t0 t : ℝ) : ℝ :=
  (1 - Real.exp (-(p + q) * (t - t0))) /
    (1 + (q / p) * Real.exp (-(p + q) * (t - t0)))

/-- Unfolding lemma for `bassCumAdoption`. -/
theorem bassCumAdoption_def (p q t0 t : ℝ) :
    bassCumAdoption p q t0 t =
      (1 - Real.exp (-(p + q) * (t - t0))) /
        (1 + (q / p) * Real.exp (-(p + q) * (t - t0))) := rfl

/-- Continuous-time Bass adoption coefficient `(p + q * χ(t)) * (1 - χ(t))`. -/
noncomputable def bassCoeff (p q t0 t : ℝ) : ℝ :=
  (p + q * bassCumAdoption p q t0 t) * (1 - bassCumAdoption p q t0 t)

/-- Unfolding lemma for `bassCoeff`. -/
theorem bassCoeff_def (p q t0 t : ℝ) :
    bassCoeff p q t0 t =
      (p + q * bassCumAdoption p q t0 t) * (1 - bassCumAdoption p q t0 t) := rfl

/-- Initial value `bassCumAdoption p q t0 t0 = 0`. -/
@[simp, grind =]
theorem bassCumAdoption_initial (p q t0 : ℝ) :
    bassCumAdoption p q t0 t0 = 0 := by
  simp [bassCumAdoption_def]

/-- Nonnegativity of `bassCumAdoption p q t0 t` for `t0 ≤ t`, `0 < p`, and `0 ≤ q`. -/
theorem bassCumAdoption_nonneg {p q t0 t : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (ht : t0 ≤ t) :
    0 ≤ bassCumAdoption p q t0 t := by
  rw [bassCumAdoption_def]
  have hexp_le : Real.exp (-(p + q) * (t - t0)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hnum : 0 ≤ 1 - Real.exp (-(p + q) * (t - t0)) := sub_nonneg.mpr hexp_le
  have hden : 0 < 1 + (q / p) * Real.exp (-(p + q) * (t - t0)) := by positivity
  exact div_nonneg hnum hden.le

/-- Strict upper bound `bassCumAdoption p q t0 t < 1` for `0 < p` and `0 ≤ q`. -/
theorem bassCumAdoption_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t0 t : ℝ) :
    bassCumAdoption p q t0 t < 1 := by
  rw [bassCumAdoption_def]
  have hden : 0 < 1 + (q / p) * Real.exp (-(p + q) * (t - t0)) := by positivity
  rw [div_lt_one hden]
  have hexp_pos : 0 < Real.exp (-(p + q) * (t - t0)) := Real.exp_pos _
  have hqp : 0 ≤ q / p := div_nonneg hq hp.le
  linarith [mul_nonneg hqp hexp_pos.le]

/-- Verification that `bassCumAdoption p q t0` satisfies the Bass differential equation
`χ'(t) = (p + q * χ(t)) * (1 - χ(t))`. -/
theorem hasDerivAt_bassCumAdoption {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t0 t : ℝ) :
    HasDerivAt (bassCumAdoption p q t0) (bassCoeff p q t0 t) t := by
  have hlin : HasDerivAt (fun s ↦ -(p + q) * (s - t0)) (-(p + q) * 1) t :=
    ((hasDerivAt_id t).sub_const t0).const_mul (-(p + q))
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(p + q) * (s - t0)))
      (Real.exp (-(p + q) * (t - t0)) * (-(p + q))) t := by
    simpa [mul_one] using hlin.exp
  have hnum : HasDerivAt (fun s ↦ 1 - Real.exp (-(p + q) * (s - t0)))
      (0 - Real.exp (-(p + q) * (t - t0)) * (-(p + q))) t :=
    (hasDerivAt_const t 1).sub hexp
  have hden : HasDerivAt (fun s ↦ 1 + (q / p) * Real.exp (-(p + q) * (s - t0)))
      ((q / p) * (Real.exp (-(p + q) * (t - t0)) * (-(p + q)))) t := by
    simpa using (hexp.const_mul (q / p)).const_add 1
  have hne : 1 + (q / p) * Real.exp (-(p + q) * (t - t0)) ≠ 0 := by positivity
  have hdiv := hnum.div hden hne
  have heq : ((fun s ↦ 1 - Real.exp (-(p + q) * (s - t0))) /
      (fun s ↦ 1 + (q / p) * Real.exp (-(p + q) * (s - t0)))) = bassCumAdoption p q t0 := by
    ext s
    rfl
  rw [heq] at hdiv
  convert hdiv using 1
  rw [bassCoeff_def, bassCumAdoption_def]
  have hpne : p ≠ 0 := hp.ne'
  field_simp
  ring

/-- Asymptotic saturation `bassCumAdoption p q t0 t → 1` as `t → +∞` for `0 < p` and `0 ≤ q`. -/
theorem bassCumAdoption_tendsto_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t0 : ℝ) :
    Tendsto (bassCumAdoption p q t0) atTop (𝓝 1) := by
  have hpq : 0 < p + q := add_pos_of_pos_of_nonneg hp hq
  have hsub : Tendsto (fun t ↦ t - t0) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t0) tendsto_id
  have hmul : Tendsto (fun t ↦ (p + q) * (t - t0)) atTop atTop :=
    hsub.const_mul_atTop hpq
  have hexp : Tendsto (fun t ↦ Real.exp (-(p + q) * (t - t0))) atTop (𝓝 0) := by
    have heq : (fun t ↦ Real.exp (-(p + q) * (t - t0))) =
        (fun t ↦ Real.exp (-((p + q) * (t - t0)))) := by
      ext t
      ring_nf
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hnum : Tendsto (fun t ↦ 1 - Real.exp (-(p + q) * (t - t0))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun t ↦ 1 + (q / p) * Real.exp (-(p + q) * (t - t0)))
      atTop (𝓝 (1 + (q / p) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (q / p))
  have hdiv0 := hnum.div hden (by norm_num)
  have heq :
      ((fun t ↦ 1 - Real.exp (-(p + q) * (t - t0))) /
        (fun t ↦ 1 + (q / p) * Real.exp (-(p + q) * (t - t0)))) =
        bassCumAdoption p q t0 := by
    ext t
    rfl
  rw [heq] at hdiv0
  simpa using hdiv0

/-- Quadratic upper bound `(p + q * x) * (1 - x) ≤ (p + q)^2 / (4 * q)` for `0 < q`. -/
theorem bassCoeff_le_peak (p q x : ℝ) (hq : 0 < q) :
    (p + q * x) * (1 - x) ≤ (p + q) ^ 2 / (4 * q) := by
  have hdiff : (p + q) ^ 2 / (4 * q) - (p + q * x) * (1 - x) =
      q * (x - (q - p) / (2 * q)) ^ 2 := by
    have hqne : q ≠ 0 := hq.ne'
    field_simp
    ring
  have hsq : 0 ≤ q * (x - (q - p) / (2 * q)) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  linarith

/-- Attainment of the peak Bass adoption rate `(p + q)^2 / (4 * q)` at `x = (q - p) / (2 * q)`. -/
theorem bassCoeff_eq_peak (p q : ℝ) (hq : 0 < q) :
    (p + q * ((q - p) / (2 * q))) * (1 - (q - p) / (2 * q)) = (p + q) ^ 2 / (4 * q) := by
  have hqne : q ≠ 0 := hq.ne'
  field_simp
  ring

/-- Membership of the Bass peak point `(q - p) / (2 * q)` in `[0, 1]` when `0 ≤ p ≤ q` and
`0 < q`. -/
theorem bassCoeff_peak_mem_Icc {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) :
    (q - p) / (2 * q) ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hpq) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  linarith

/-- Uniform peak upper bound on the continuous-time Bass adoption coefficient `bassCoeff`. -/
theorem bassCoeff_time_le_peak (p q : ℝ) (hq : 0 < q) (t0 t : ℝ) :
    bassCoeff p q t0 t ≤ (p + q) ^ 2 / (4 * q) := by
  rw [bassCoeff_def]
  exact bassCoeff_le_peak p q (bassCumAdoption p q t0 t) hq

/-- Exact peak Bass adoption coefficient `0.11025` for the France parameters `p = 0.02`,
`q = 0.4`. -/
theorem bassPeak_france :
    (0.02 + 0.4 : ℝ) ^ 2 / (4 * 0.4) = 0.11025 := by
  norm_num

/-- Discrete Euler recurrence for Bass cumulative adoption with unit annual time step. -/
def bassEulerAdoption (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let χ := bassEulerAdoption p q k
      χ + (p + q * χ) * (1 - χ)

/-- Initial value `bassEulerAdoption p q 0 = 0`. -/
@[simp, grind =]
theorem bassEulerAdoption_zero (p q : ℝ) :
    bassEulerAdoption p q 0 = 0 := rfl

/-- Step recurrence for `bassEulerAdoption`. -/
@[simp, grind =]
theorem bassEulerAdoption_succ (p q : ℝ) (k : ℕ) :
    bassEulerAdoption p q (k + 1) =
      bassEulerAdoption p q k +
        (p + q * bassEulerAdoption p q k) * (1 - bassEulerAdoption p q k) := rfl

/-- Discrete Euler Bass adoption coefficient at step `k`. -/
def bassEulerCoeff (p q : ℝ) (k : ℕ) : ℝ :=
  (p + q * bassEulerAdoption p q k) * (1 - bassEulerAdoption p q k)

/-- Unfolding lemma for `bassEulerCoeff`. -/
theorem bassEulerCoeff_def (p q : ℝ) (k : ℕ) :
    bassEulerCoeff p q k =
      (p + q * bassEulerAdoption p q k) * (1 - bassEulerAdoption p q k) := rfl

/-- Invariance of `[0, 1]` under the discrete Euler Bass recurrence when `0 ≤ p`, `0 ≤ q`, and
`p + q ≤ 1`. -/
theorem bassEulerAdoption_mem_Icc {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (k : ℕ) : bassEulerAdoption p q k ∈ Set.Icc 0 1 := by
  induction k with
  | zero =>
      simp [Set.mem_Icc]
  | succ k ih =>
      rcases ih with ⟨h0, h1⟩
      rw [bassEulerAdoption_succ]
      constructor
      · have hterm : 0 ≤ (p + q * bassEulerAdoption p q k) * (1 - bassEulerAdoption p q k) :=
          mul_nonneg (by nlinarith) (sub_nonneg.mpr h1)
        linarith
      · have hrem : 1 - (bassEulerAdoption p q k +
            (p + q * bassEulerAdoption p q k) * (1 - bassEulerAdoption p q k)) =
            (1 - bassEulerAdoption p q k) * (1 - (p + q * bassEulerAdoption p q k)) := by
          ring
        have hfac : 0 ≤ 1 - (p + q * bassEulerAdoption p q k) := by nlinarith
        have hprod : 0 ≤ (1 - bassEulerAdoption p q k) *
            (1 - (p + q * bassEulerAdoption p q k)) :=
          mul_nonneg (sub_nonneg.mpr h1) hfac
        linarith

/-- Nonnegativity of `bassEulerCoeff` under `0 ≤ p`, `0 ≤ q`, and `p + q ≤ 1`. -/
theorem bassEulerCoeff_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (k : ℕ) : 0 ≤ bassEulerCoeff p q k := by
  rcases bassEulerAdoption_mem_Icc hp hq hpq k with ⟨h0, h1⟩
  rw [bassEulerCoeff_def]
  exact mul_nonneg (by nlinarith) (sub_nonneg.mpr h1)

/-- Peak upper bound on `bassEulerCoeff` for `0 < q`. -/
theorem bassEulerCoeff_le_peak (p q : ℝ) (hq : 0 < q) (k : ℕ) :
    bassEulerCoeff p q k ≤ (p + q) ^ 2 / (4 * q) := by
  rw [bassEulerCoeff_def]
  exact bassCoeff_le_peak p q (bassEulerAdoption p q k) hq

/-- Exact 2018 discrete Euler Bass coefficient `0.02` for the France parameters. -/
theorem bassEulerCoeff_france_zero :
    bassEulerCoeff 0.02 0.4 0 = 0.02 := by
  norm_num [bassEulerCoeff_def]

/-- Exact 2019 discrete Euler Bass coefficient `0.02744` for the France parameters. -/
theorem bassEulerCoeff_france_one :
    bassEulerCoeff 0.02 0.4 1 = 0.02744 := by
  norm_num [bassEulerCoeff_def]

/-! ### Empirical calibration formulas -/

/-- Quadratic approximation to the emission factor (gCO2/km) of newly sold thermal vehicles for
`2020 ≤ τ ≤ 2050`. -/
def quadEmissionFactor (τ : ℝ) : ℝ :=
  0.01 * (τ - 2020) ^ 2 - 1.27 * (τ - 2020) + 108.2

/-- Unfolding lemma for `quadEmissionFactor`. -/
theorem quadEmissionFactor_def (τ : ℝ) :
    quadEmissionFactor τ = 0.01 * (τ - 2020) ^ 2 - 1.27 * (τ - 2020) + 108.2 := rfl

/-- Global strict positivity of `quadEmissionFactor`. -/
theorem quadEmissionFactor_pos (τ : ℝ) : 0 < quadEmissionFactor τ := by
  rw [quadEmissionFactor_def]
  nlinarith [sq_nonneg (τ - 2020 - 63.5)]

/-- Strict antitonicity of `quadEmissionFactor` on `[2020, 2050]`. -/
theorem quadEmissionFactor_strictAntiOn :
    StrictAntiOn quadEmissionFactor (Set.Icc 2020 2050) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rw [quadEmissionFactor_def, quadEmissionFactor_def]
  have hdiff :
      (0.01 * (τ₁ - 2020) ^ 2 - 1.27 * (τ₁ - 2020) + 108.2) -
        (0.01 * (τ₂ - 2020) ^ 2 - 1.27 * (τ₂ - 2020) + 108.2) =
      (τ₂ - τ₁) * (1.27 - 0.01 * ((τ₁ - 2020) + (τ₂ - 2020))) := by
    ring
  have hpos1 : 0 < τ₂ - τ₁ := sub_pos.mpr hlt
  have hpos2 : 0 < 1.27 - 0.01 * ((τ₁ - 2020) + (τ₂ - 2020)) := by
    linarith [hτ₁.2, hτ₂.2]
  linarith [mul_pos hpos1 hpos2]

/-- Age-shifted emission factor `ε10 (t - a)` for thermal vehicles of age `a` at year `t`. -/
def ageEmissionFactor (ε10 : ℝ → ℝ) (t a : ℝ) : ℝ :=
  ε10 (t - a)

/-- Unfolding lemma for `ageEmissionFactor`. -/
@[simp, grind =]
theorem ageEmissionFactor_def (ε10 : ℝ → ℝ) (t a : ℝ) :
    ageEmissionFactor ε10 t a = ε10 (t - a) := rfl

/-- Empirical age-dependent survival rate calibrated from 2021–2022 vehicle stocks summed over
vehicle technology (`Fin 2`) and ownership type (`Fin 2`). This formula is intended for age
indices `1 ≤ a`, where `a - 1` is the prior-year age class (`a = 0` truncates in `ℕ`). -/
noncomputable def calibratedSurvivalRate (s2022 s2021 : Fin 2 → Fin 2 → ℕ → ℝ) (a : ℕ) : ℝ :=
  (∑ v : Fin 2, ∑ o : Fin 2, s2022 v o a) /
    (∑ v : Fin 2, ∑ o : Fin 2, s2021 v o (a - 1))

/-- Unfolding lemma for `calibratedSurvivalRate`. -/
theorem calibratedSurvivalRate_def (s2022 s2021 : Fin 2 → Fin 2 → ℕ → ℝ) (a : ℕ) :
    calibratedSurvivalRate s2022 s2021 a =
      (∑ v : Fin 2, ∑ o : Fin 2, s2022 v o a) /
        (∑ v : Fin 2, ∑ o : Fin 2, s2021 v o (a - 1)) := rfl

/-- Evaluation of `calibratedSurvivalRate` at positive age index `a + 1`, where `(a + 1) - 1 = a`
without `ℕ` subtraction truncation. -/
theorem calibratedSurvivalRate_succ (s2022 s2021 : Fin 2 → Fin 2 → ℕ → ℝ) (a : ℕ) :
    calibratedSurvivalRate s2022 s2021 (a + 1) =
      (∑ v : Fin 2, ∑ o : Fin 2, s2022 v o (a + 1)) /
        (∑ v : Fin 2, ∑ o : Fin 2, s2021 v o a) := by
  rw [calibratedSurvivalRate_def, Nat.add_sub_cancel]

/-- Nonnegativity of `calibratedSurvivalRate` when historical stocks are nonnegative. -/
theorem calibratedSurvivalRate_nonneg {s2022 s2021 : Fin 2 → Fin 2 → ℕ → ℝ}
    (h22 : ∀ v o a, 0 ≤ s2022 v o a) (h21 : ∀ v o a, 0 ≤ s2021 v o a) (a : ℕ) :
    0 ≤ calibratedSurvivalRate s2022 s2021 a := by
  rw [calibratedSurvivalRate_def]
  exact div_nonneg
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun o _ ↦ h22 v o a)
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun o _ ↦ h21 v o (a - 1))

/-- Empirical annual mileage calibrated from annual thermal CO2 emissions `e1`, thermal vehicle
stocks `s1`, and new-vehicle emission factor `ε10`. -/
noncomputable def calibratedMileage (e1 : ℝ) (s1 : Fin 2 → ℕ → ℝ) (ε10 : ℝ → ℝ)
    (A : ℕ) (τ : ℝ) : ℝ :=
  e1 / (∑ o : Fin 2, ∑ a ∈ Finset.range (A + 1), s1 o a * ε10 (τ - a))

/-- Unfolding lemma for `calibratedMileage`. -/
theorem calibratedMileage_def (e1 : ℝ) (s1 : Fin 2 → ℕ → ℝ) (ε10 : ℝ → ℝ) (A : ℕ) (τ : ℝ) :
    calibratedMileage e1 s1 ε10 A τ =
      e1 / (∑ o : Fin 2, ∑ a ∈ Finset.range (A + 1), s1 o a * ε10 (τ - a)) := rfl

/-- Nonnegativity of `calibratedMileage` when emissions, stocks, and emission factors are
nonnegative. -/
theorem calibratedMileage_nonneg {e1 : ℝ} (he : 0 ≤ e1) {s1 : Fin 2 → ℕ → ℝ}
    (hs : ∀ o a, 0 ≤ s1 o a) {ε10 : ℝ → ℝ} (hε : ∀ x, 0 ≤ ε10 x) (A : ℕ) (τ : ℝ) :
    0 ≤ calibratedMileage e1 s1 ε10 A τ := by
  rw [calibratedMileage_def]
  exact div_nonneg he
    (Finset.sum_nonneg fun o _ ↦
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hs o a) (hε _))

end Papers.arxiv_2502_02622
