module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, "Central-Upwind Scheme for
the Phase-Transition Traffic Flow Model", arXiv:2504.12153, https://arxiv.org/abs/2504.12153.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_12153/README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phase-Transition Traffic Flow Model

Formalization of the Colombo-type phase-transition traffic flow model from Section 2 (Table 1
parameters and Section 3 Jacobians) of Chu, Kurganov, Mohammadian, and Zheng (`arXiv:2504.12153`).

## Main declarations

- `TrafficFlowParams`, `TrafficFlowParams.IsAdmissible`, `table1Params`,
  `instIsAdmissibleTable1Params`.
- `freeFlowSpeed`, `congestedSpeed`, `freeFlowQ`, `freeFlowQ_zero`, `freeFlowQ_eq_div`,
  `congestedSpeed_freeFlowQ_eq`, `strictMonoOn_freeFlowQ`.
- `upperBoundary`, `lowerBoundary`, `congestedSpeedBound`, `rhoCrC`, `rhoCrC_pos`,
  `rhoCrC_lt_rhoMax`, `upperBoundary_rhoCrC_eq_congestedSpeedBound`,
  `eq_rhoCrC_of_upperBoundary_eq_congestedSpeedBound`, `rhoCrF_lt_rhoCrC`,
  `lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF`, `congestedSpeedBound_le_upperBoundary_iff`,
  `upperBoundary_le_congestedSpeedBound_iff`, `lowerBoundary_pos`,
  `lowerBoundary_le_upperBoundary`.
- `freeFlowCurve`, `congestedDomain`, `disjoint_freeFlowCurve_congestedDomain`,
  `congestedSpeed_nonneg`, `congestedSpeed_le_vcPlus`, `congestedSpeed_le_vMax`, `freeFlowFlux`,
  `congestedFlux`, `ptmFlux`.
- `isWeakConservationSolution_freeFlow_travelingWave`, `freeFlowJacobianMatrix`,
  `freeFlowJacobian`, `hasFDerivAt_freeFlowFlux`, `congestedJacobianMatrix`,
  `congestedJacobian`, `hasFDerivAt_congestedFlux`.

## Source correspondence

- `CKMZ_PTM_Revised.tex`:
  `\label{sec2}` (Section 2), `\label{2.1}` (`isWeakConservationSolution_freeFlow_travelingWave`),
  `\label{2.2}` (`congestedFlux`), `\label{2.3}` (`freeFlowSpeed`, `congestedSpeed`), `\label{2.4}`
  (`freeFlowQ`), `\label{2.5f}` and `\rho^c_{\mathrm{cr}}` (`upperBoundary`, `lowerBoundary`,
  `congestedSpeedBound`, `rhoCrC`, `freeFlowCurve`, `congestedDomain`), `\label{2.5}`–`\label{2.6}`
  (`ptmFlux`), `\label{tab0}` (`table1Params`, `instIsAdmissibleTable1Params`), and Section 3
  Jacobians (`freeFlowJacobian`, `hasFDerivAt_freeFlowFlux`, `congestedJacobian`,
  `hasFDerivAt_congestedFlux`).

## Formalization Notes

None.
-/

@[expose] public section

namespace PhaseTransitionTraffic

open MeasureTheory Set PaperLib

/-! ### 1. Model Parameters, Admissibility, and Table 1 Instance -/

/-- Physical parameters of the phase-transition traffic flow model. -/
@[ext]
structure TrafficFlowParams where
  /-- Maximum (free-flow) traffic speed $V_{\max}$. -/
  vMax : ℝ
  /-- Maximum traffic speed in the congested domain $V_{c+}$. -/
  vcPlus : ℝ
  /-- Maximum (jam) traffic density $\rho_{\max}$. -/
  rhoMax : ℝ
  /-- Equilibrium inverse average time gap $q^*$. -/
  qStar : ℝ
  /-- Free-flow critical density threshold $\rho^f_{\mathrm{cr}}$. -/
  rhoCrF : ℝ
  /-- Upper bound parameter $q^+$ on $L_1$ at $\rho = \rho_{\max}$. -/
  qPlus : ℝ
  /-- Lower bound parameter $q^-$ on $L_2$ at $\rho = \rho_{\max}$. -/
  qMinus : ℝ

/-- Physical admissibility conditions ensuring well-posed, nonempty free-flow and congested
phase regions with ordered boundary curves at $\rho = \rho^f_{\mathrm{cr}}$. -/
class TrafficFlowParams.IsAdmissible (p : TrafficFlowParams) : Prop where
  /-- Positive free-flow speed $0 < V_{\max}$. -/ vMax_pos : 0 < p.vMax
  /-- Positive congested speed bound $0 < V_{c+}$. -/ vcPlus_pos : 0 < p.vcPlus
  /-- Congested speed bound $V_{c+} \le V_{\max}$. -/ vcPlus_le_vMax : p.vcPlus ≤ p.vMax
  /-- Positive jam density $0 < \rho_{\max}$. -/ rhoMax_pos : 0 < p.rhoMax
  /-- Positive equilibrium inverse time gap $0 < q^*$. -/ qStar_pos : 0 < p.qStar
  /-- Positive free-flow critical density $0 < \rho^f_{\mathrm{cr}}$. -/ rhoCrF_pos : 0 < p.rhoCrF
  /-- Free-flow critical density $\rho^f_{\mathrm{cr}} < \rho_{\max}$. -/
  rhoCrF_lt_rhoMax : p.rhoCrF < p.rhoMax
  /-- Positive lower time-gap inverse bound $0 < q^-$. -/ qMinus_pos : 0 < p.qMinus
  /-- Lower bound below equilibrium $q^- < q^*$. -/ qMinus_lt_qStar : p.qMinus < p.qStar
  /-- Upper bound at least equilibrium $q^* \le q^+$. -/ qStar_le_qPlus : p.qStar ≤ p.qPlus
  /-- At $\rho^f_{\mathrm{cr}}$, $L_2(\rho^f_{\mathrm{cr}}) \le L_3(\rho^f_{\mathrm{cr}})$. -/
  lowerBoundary_le_congestedSpeedBound_at_rhoCrF :
    p.qStar + ((p.qMinus - p.qStar) / p.rhoMax) * p.rhoCrF ≤
      (p.rhoCrF * p.rhoMax * p.vcPlus) / (p.rhoMax - p.rhoCrF)
  /-- At $\rho^f_{\mathrm{cr}}$, $L_3(\rho^f_{\mathrm{cr}}) < L_1(\rho^f_{\mathrm{cr}})$. -/
  congestedSpeedBound_lt_upperBoundary_at_rhoCrF :
    (p.rhoCrF * p.rhoMax * p.vcPlus) / (p.rhoMax - p.rhoCrF) <
      p.qStar + ((p.qPlus - p.qStar) / p.rhoMax) * p.rhoCrF

/-- Empirical parameter configuration from Table 1 of Chu–Kurganov–Mohammadian–Zheng. -/
def table1Params : TrafficFlowParams := ⟨30, 24, 0.16, 0.6, 0.02, 0.93186, 0.18856⟩

theorem table1Params_def :
    table1Params = ⟨30, 24, 0.16, 0.6, 0.02, 0.93186, 0.18856⟩ := rfl

/-- The Table 1 parameter set satisfies all physical admissibility constraints. -/
instance instIsAdmissibleTable1Params : table1Params.IsAdmissible := by
  dsimp only [table1Params]
  constructor <;> norm_num

/-! ### 2. Traffic Speeds and Free-Flow Equilibrium Curve $q(\rho)$ -/

/-- Free-flow traffic speed $V_f(\rho) = V_{\max}$. -/
def freeFlowSpeed (p : TrafficFlowParams) : ℝ → ℝ := fun _ ↦ p.vMax

theorem freeFlowSpeed_def (p : TrafficFlowParams) : freeFlowSpeed p = fun _ ↦ p.vMax := rfl

@[simp, grind =]
theorem freeFlowSpeed_apply (p : TrafficFlowParams) (ρ : ℝ) : freeFlowSpeed p ρ = p.vMax := rfl

/-- Congested traffic speed $V_c(\rho, q) = (1 - \rho / \rho_{\max}) (q / \rho)$. -/
noncomputable def congestedSpeed (p : TrafficFlowParams) (ρ q : ℝ) : ℝ :=
  (1 - ρ / p.rhoMax) * (q / ρ)

theorem congestedSpeed_def (p : TrafficFlowParams) (ρ q : ℝ) :
    congestedSpeed p ρ q = (1 - ρ / p.rhoMax) * (q / ρ) := rfl

/-- At maximum density $\rho = \rho_{\max}$ ($\rho_{\max} \ne 0$), $V_c(\rho_{\max}, q) = 0$. -/
theorem congestedSpeed_rhoMax (p : TrafficFlowParams) (hrm : p.rhoMax ≠ 0) (q : ℝ) :
    congestedSpeed p p.rhoMax q = 0 := by simp [congestedSpeed, div_self hrm]

/-- Free-flow curve ordinate $q(\rho) = \frac{\rho \rho_{\max} V_{\max}}{\rho_{\max} - \rho}$. -/
noncomputable def freeFlowQ (p : TrafficFlowParams) (ρ : ℝ) : ℝ :=
  (ρ * p.rhoMax * p.vMax) / (p.rhoMax - ρ)

theorem freeFlowQ_def (p : TrafficFlowParams) (ρ : ℝ) :
    freeFlowQ p ρ = (ρ * p.rhoMax * p.vMax) / (p.rhoMax - ρ) := rfl

@[simp, grind =]
theorem freeFlowQ_zero (p : TrafficFlowParams) : freeFlowQ p 0 = 0 := by simp [freeFlowQ]

/-- For $0 < \rho < \rho_{\max}$, `freeFlowQ p ρ = p.vMax / (1 / ρ - 1 / p.rhoMax)`. -/
theorem freeFlowQ_eq_div (p : TrafficFlowParams) {ρ : ℝ} (hρ0 : 0 < ρ) (hρm : ρ < p.rhoMax) :
    freeFlowQ p ρ = p.vMax / (1 / ρ - 1 / p.rhoMax) := by
  have hrm : p.rhoMax ≠ 0 := (lt_trans hρ0 hρm).ne'
  have hsub : p.rhoMax - ρ ≠ 0 := sub_ne_zero.mpr hρm.ne'
  rw [freeFlowQ_def]; field_simp [hρ0.ne', hrm, hsub]

/-- For $0 < \rho < \rho_{\max}$, substituting $q = q(\rho)$ into $V_c$ recovers $V_{\max}$. -/
theorem congestedSpeed_freeFlowQ_eq (p : TrafficFlowParams) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρm : ρ < p.rhoMax) : congestedSpeed p ρ (freeFlowQ p ρ) = p.vMax := by
  have hrm : p.rhoMax ≠ 0 := (lt_trans hρ0 hρm).ne'
  have hsub : p.rhoMax - ρ ≠ 0 := sub_ne_zero.mpr hρm.ne'
  rw [congestedSpeed_def, freeFlowQ_def]; field_simp [hρ0.ne', hrm, hsub]

/-- On $[0, \rho_{\max})$, `freeFlowQ p` is strictly increasing when $0 < V_{\max}$ and
$0 < \rho_{\max}$. -/
theorem strictMonoOn_freeFlowQ (p : TrafficFlowParams) (hv : 0 < p.vMax) (hrm : 0 < p.rhoMax) :
    StrictMonoOn (freeFlowQ p) (Set.Ico 0 p.rhoMax) := by
  intro a ha b hb hab
  have ha_sub : 0 < p.rhoMax - a := sub_pos.mpr ha.2
  have hb_sub : 0 < p.rhoMax - b := sub_pos.mpr hb.2
  have hdiff : freeFlowQ p b - freeFlowQ p a =
      (p.rhoMax ^ 2 * p.vMax * (b - a)) / ((p.rhoMax - a) * (p.rhoMax - b)) := by
    rw [freeFlowQ_def, freeFlowQ_def]; field_simp [ha_sub.ne', hb_sub.ne']; ring
  linarith [show 0 < freeFlowQ p b - freeFlowQ p a from hdiff ▸
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hrm) hv) (sub_pos.mpr hab)) (mul_pos ha_sub hb_sub)]

/-! ### 3. Congested-Domain Boundaries and Critical Density $\rho^c_{\mathrm{cr}}$ -/

/-- Upper affine boundary curve $L_1(\rho) = q^* + \frac{q^+ - q^*}{\rho_{\max}} \rho$. -/
noncomputable def upperBoundary (p : TrafficFlowParams) (ρ : ℝ) : ℝ :=
  p.qStar + ((p.qPlus - p.qStar) / p.rhoMax) * ρ

theorem upperBoundary_def (p : TrafficFlowParams) (ρ : ℝ) :
    upperBoundary p ρ = p.qStar + ((p.qPlus - p.qStar) / p.rhoMax) * ρ := rfl

@[simp, grind =] theorem upperBoundary_zero (p : TrafficFlowParams) :
    upperBoundary p 0 = p.qStar := by simp [upperBoundary]

/-- Lower affine boundary curve $L_2(\rho) = q^* + \frac{q^- - q^*}{\rho_{\max}} \rho$. -/
noncomputable def lowerBoundary (p : TrafficFlowParams) (ρ : ℝ) : ℝ :=
  p.qStar + ((p.qMinus - p.qStar) / p.rhoMax) * ρ

theorem lowerBoundary_def (p : TrafficFlowParams) (ρ : ℝ) :
    lowerBoundary p ρ = p.qStar + ((p.qMinus - p.qStar) / p.rhoMax) * ρ := rfl

@[simp, grind =] theorem lowerBoundary_zero (p : TrafficFlowParams) :
    lowerBoundary p 0 = p.qStar := by simp [lowerBoundary]

/-- Speed-cap boundary curve $L_3(\rho) = \frac{\rho \rho_{\max} V_{c+}}{\rho_{\max} - \rho}$. -/
noncomputable def congestedSpeedBound (p : TrafficFlowParams) (ρ : ℝ) : ℝ :=
  (ρ * p.rhoMax * p.vcPlus) / (p.rhoMax - ρ)

theorem congestedSpeedBound_def (p : TrafficFlowParams) (ρ : ℝ) :
    congestedSpeedBound p ρ = (ρ * p.rhoMax * p.vcPlus) / (p.rhoMax - ρ) := rfl

@[simp, grind =] theorem congestedSpeedBound_zero (p : TrafficFlowParams) :
    congestedSpeedBound p 0 = 0 := by simp [congestedSpeedBound]

/-- Critical congested density $\rho^c_{\mathrm{cr}}$ at which $L_1$ and $L_3$ intersect. -/
noncomputable def rhoCrC (p : TrafficFlowParams) : ℝ :=
  (2 * p.rhoMax * p.qStar) / (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus +
    Real.sqrt ((p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) ^ 2 +
      4 * (p.qPlus - p.qStar) * p.qStar))

theorem rhoCrC_def (p : TrafficFlowParams) :
    rhoCrC p = (2 * p.rhoMax * p.qStar) / (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus +
      Real.sqrt ((p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) ^ 2 +
        4 * (p.qPlus - p.qStar) * p.qStar)) := rfl

private lemma rhoCrC_disc_eq (p : TrafficFlowParams) :
    (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) ^ 2 + 4 * (p.qPlus - p.qStar) * p.qStar =
      (p.qPlus - p.rhoMax * p.vcPlus) ^ 2 + 4 * p.qStar * p.rhoMax * p.vcPlus := by ring

private lemma two_qStar_lt_rhoCrC_den (p : TrafficFlowParams) [p.IsAdmissible] :
    2 * p.qStar < p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus +
      Real.sqrt ((p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) ^ 2 +
        4 * (p.qPlus - p.qStar) * p.qStar) := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hvc := TrafficFlowParams.IsAdmissible.vcPlus_pos (p := p)
  have hqs := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  set B := p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus
  set D := B ^ 2 + 4 * (p.qPlus - p.qStar) * p.qStar
  have hsq_lt : (2 * p.qStar - B) ^ 2 < D := by
    have hdiff : D - (2 * p.qStar - B) ^ 2 = 4 * p.qStar * p.rhoMax * p.vcPlus := by
      dsimp [D, B]; ring
    linarith [show 0 < 4 * p.qStar * p.rhoMax * p.vcPlus by positivity]
  have hlt_sqrt : 2 * p.qStar - B < Real.sqrt D := by
    by_cases hsign : 2 * p.qStar - B < 0
    · exact lt_of_lt_of_le hsign (Real.sqrt_nonneg D)
    · rw [← Real.sqrt_sq (not_lt.mp hsign)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  linarith

private lemma rhoCrC_den_pos (p : TrafficFlowParams) [p.IsAdmissible] :
    0 < p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus +
      Real.sqrt ((p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) ^ 2 +
        4 * (p.qPlus - p.qStar) * p.qStar) := by
  have hqs := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  linarith [two_qStar_lt_rhoCrC_den p]

/-- Positivity of the critical congested density: $0 < \rho^c_{\mathrm{cr}}$. -/
theorem rhoCrC_pos (p : TrafficFlowParams) [p.IsAdmissible] : 0 < rhoCrC p := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hqs := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  rw [rhoCrC_def]; exact div_pos (by positivity) (rhoCrC_den_pos p)

/-- The critical congested density lies strictly below $\rho_{\max}$:
$\rho^c_{\mathrm{cr}} < \rho_{\max}$. -/
theorem rhoCrC_lt_rhoMax (p : TrafficFlowParams) [p.IsAdmissible] : rhoCrC p < p.rhoMax := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hden := rhoCrC_den_pos p
  have hlt := two_qStar_lt_rhoCrC_den p
  rw [rhoCrC_def, div_lt_iff₀ hden]; nlinarith

private lemma rhoCrC_quad_eq_zero (p : TrafficFlowParams) [p.IsAdmissible] :
    (p.qPlus - p.qStar) * rhoCrC p ^ 2 +
      (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax * rhoCrC p -
      p.qStar * p.rhoMax ^ 2 = 0 := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hvc := TrafficFlowParams.IsAdmissible.vcPlus_pos (p := p)
  have hqs := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  set B := p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus
  set D := B ^ 2 + 4 * (p.qPlus - p.qStar) * p.qStar
  set S := Real.sqrt D
  have hD_nn : 0 ≤ D := by
    rw [show D = (p.qPlus - p.rhoMax * p.vcPlus) ^ 2 + 4 * p.qStar * p.rhoMax * p.vcPlus from
      rhoCrC_disc_eq p]
    positivity
  have hden_ne : B + S ≠ 0 := (rhoCrC_den_pos p).ne'
  rw [rhoCrC_def]
  change (p.qPlus - p.qStar) * ((2 * p.rhoMax * p.qStar) / (B + S)) ^ 2 +
    B * p.rhoMax * ((2 * p.rhoMax * p.qStar) / (B + S)) - p.qStar * p.rhoMax ^ 2 = 0
  suffices h : ((p.qPlus - p.qStar) * ((2 * p.rhoMax * p.qStar) / (B + S)) ^ 2 +
      B * p.rhoMax * ((2 * p.rhoMax * p.qStar) / (B + S)) - p.qStar * p.rhoMax ^ 2) *
      (B + S) ^ 2 = 0 from (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hden_ne)
  have hquad : 4 * (p.qPlus - p.qStar) * p.qStar = S ^ 2 - B ^ 2 := by
    rw [Real.sq_sqrt hD_nn]; dsimp [D]; ring
  field_simp [hden_ne]
  have hlin : p.qStar * p.rhoMax ^ 2 * (2 * (p.qStar * (p.qPlus - p.qStar) * 2 + B * (B + S)) -
      (B + S) ^ 2) = p.rhoMax ^ 2 * p.qStar *
        (4 * (p.qPlus - p.qStar) * p.qStar + 2 * B * (B + S) - (B + S) ^ 2) := by ring
  rw [hlin, hquad]; ring

private lemma upperBoundary_sub_congestedSpeedBound_eq (p : TrafficFlowParams) [p.IsAdmissible]
    {ρ : ℝ} (hρm : ρ < p.rhoMax) :
    upperBoundary p ρ - congestedSpeedBound p ρ =
      ((rhoCrC p - ρ) * ((p.qPlus - p.qStar) * (ρ + rhoCrC p) +
        (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax)) /
        (p.rhoMax * (p.rhoMax - ρ)) := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have h1 : upperBoundary p ρ - congestedSpeedBound p ρ =
      (-((p.qPlus - p.qStar) * ρ ^ 2 +
        (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax * ρ -
        p.qStar * p.rhoMax ^ 2)) / (p.rhoMax * (p.rhoMax - ρ)) := by
    rw [upperBoundary_def, congestedSpeedBound_def]
    field_simp [hrm.ne', (sub_ne_zero.mpr hρm.ne')]; ring
  rw [h1]; congr 1; linear_combination -rhoCrC_quad_eq_zero p

private lemma rhoCrC_slope_factor_pos (p : TrafficFlowParams) [p.IsAdmissible]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    0 < (p.qPlus - p.qStar) * (ρ + rhoCrC p) +
      (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hqs := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  have hqp := TrafficFlowParams.IsAdmissible.qStar_le_qPlus (p := p)
  have hprod : rhoCrC p * ((p.qPlus - p.qStar) * rhoCrC p +
      (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax) = p.qStar * p.rhoMax ^ 2 := by
    linear_combination rhoCrC_quad_eq_zero p
  have h1 : 0 < (p.qPlus - p.qStar) * rhoCrC p +
      (p.rhoMax * p.vcPlus + 2 * p.qStar - p.qPlus) * p.rhoMax := by
    have hrhs : 0 < p.qStar * p.rhoMax ^ 2 := mul_pos hqs (sq_pos_of_pos hrm)
    rw [← hprod] at hrhs
    exact pos_of_mul_pos_right hrhs (rhoCrC_pos p).le
  linarith [mul_nonneg (sub_nonneg.mpr hqp) hρ0]

/-- The boundary curves $L_1$ and $L_3$ intersect at $\rho^c_{\mathrm{cr}}$:
$L_1(\rho^c_{\mathrm{cr}}) = L_3(\rho^c_{\mathrm{cr}})$. -/
theorem upperBoundary_rhoCrC_eq_congestedSpeedBound (p : TrafficFlowParams) [p.IsAdmissible] :
    upperBoundary p (rhoCrC p) = congestedSpeedBound p (rhoCrC p) := by
  have hsub := upperBoundary_sub_congestedSpeedBound_eq p (rhoCrC_lt_rhoMax p)
  simp only [sub_self, zero_mul, zero_div] at hsub
  exact sub_eq_zero.mp hsub

/-- On $[0, \rho_{\max})$, $L_3(\rho) \le L_1(\rho)$ if and only if
$\rho \le \rho^c_{\mathrm{cr}}$. -/
theorem congestedSpeedBound_le_upperBoundary_iff (p : TrafficFlowParams) [p.IsAdmissible]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρm : ρ < p.rhoMax) :
    congestedSpeedBound p ρ ≤ upperBoundary p ρ ↔ ρ ≤ rhoCrC p := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have heq := upperBoundary_sub_congestedSpeedBound_eq p hρm
  have hfac := rhoCrC_slope_factor_pos p hρ0
  have hden : 0 < p.rhoMax * (p.rhoMax - ρ) := mul_pos hrm (sub_pos.mpr hρm)
  rw [← sub_nonneg, heq, div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hneg⟩) <;> [linarith [nonneg_of_mul_nonneg_left hnum hfac]; linarith]
  · exact fun hle ↦ Or.inl ⟨mul_nonneg (sub_nonneg.mpr hle) hfac.le, hden.le⟩

/-- On $[0, \rho_{\max})$, $L_1(\rho) \le L_3(\rho)$ if and only if
$\rho^c_{\mathrm{cr}} \le \rho$. -/
theorem upperBoundary_le_congestedSpeedBound_iff (p : TrafficFlowParams) [p.IsAdmissible]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρm : ρ < p.rhoMax) :
    upperBoundary p ρ ≤ congestedSpeedBound p ρ ↔ rhoCrC p ≤ ρ := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have heq := upperBoundary_sub_congestedSpeedBound_eq p hρm
  have hfac := rhoCrC_slope_factor_pos p hρ0
  have hden : 0 < p.rhoMax * (p.rhoMax - ρ) := mul_pos hrm (sub_pos.mpr hρm)
  rw [← sub_nonpos, heq, div_nonpos_iff]
  constructor
  · rintro (⟨hpos, _⟩ | ⟨hnum, _⟩) <;> [linarith; linarith [nonpos_of_mul_nonpos_left hnum hfac]]
  · exact fun hle ↦ Or.inr ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hfac.le, hden.le⟩

/-- Uniqueness of the intersection point between $L_1$ and $L_3$ on $(0, \rho_{\max})$. -/
theorem eq_rhoCrC_of_upperBoundary_eq_congestedSpeedBound (p : TrafficFlowParams)
    [p.IsAdmissible] {ρ : ℝ} (hρ0 : 0 < ρ) (hρm : ρ < p.rhoMax)
    (heq : upperBoundary p ρ = congestedSpeedBound p ρ) : ρ = rhoCrC p :=
  le_antisymm ((congestedSpeedBound_le_upperBoundary_iff p hρ0.le hρm).mp heq.ge)
    ((upperBoundary_le_congestedSpeedBound_iff p hρ0.le hρm).mp heq.le)

/-- Under admissibility, $\rho^f_{\mathrm{cr}} < \rho^c_{\mathrm{cr}}$. -/
theorem rhoCrF_lt_rhoCrC (p : TrafficFlowParams) [p.IsAdmissible] : p.rhoCrF < rhoCrC p := by
  have hf0 := TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)
  have hfm := TrafficFlowParams.IsAdmissible.rhoCrF_lt_rhoMax (p := p)
  have hlt := TrafficFlowParams.IsAdmissible.congestedSpeedBound_lt_upperBoundary_at_rhoCrF (p := p)
  change congestedSpeedBound p p.rhoCrF < upperBoundary p p.rhoCrF at hlt
  by_contra hnot
  have hle : upperBoundary p p.rhoCrF ≤ congestedSpeedBound p p.rhoCrF :=
    (upperBoundary_le_congestedSpeedBound_iff p hf0.le hfm).mpr (not_lt.mp hnot)
  linarith

/-- On $[\rho^f_{\mathrm{cr}}, \rho_{\max})$, $L_2(\rho) \le L_3(\rho)$. -/
theorem lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF (p : TrafficFlowParams)
    [p.IsAdmissible] {ρ : ℝ} (hρf : p.rhoCrF ≤ ρ) (hρm : ρ < p.rhoMax) :
    lowerBoundary p ρ ≤ congestedSpeedBound p ρ := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hvc := TrafficFlowParams.IsAdmissible.vcPlus_pos (p := p)
  have hqm := TrafficFlowParams.IsAdmissible.qMinus_lt_qStar (p := p)
  have hfm := TrafficFlowParams.IsAdmissible.rhoCrF_lt_rhoMax (p := p)
  have hat :=
    TrafficFlowParams.IsAdmissible.lowerBoundary_le_congestedSpeedBound_at_rhoCrF (p := p)
  change lowerBoundary p p.rhoCrF ≤ congestedSpeedBound p p.rhoCrF at hat
  have hL2 : lowerBoundary p ρ ≤ lowerBoundary p p.rhoCrF := by
    have hslope : (p.qMinus - p.qStar) / p.rhoMax ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqm.le) hrm.le
    rw [lowerBoundary_def, lowerBoundary_def]
    linarith [mul_le_mul_of_nonpos_left hρf hslope]
  have hL3 : congestedSpeedBound p p.rhoCrF ≤ congestedSpeedBound p ρ := by
    have h1 : 0 < p.rhoMax - p.rhoCrF := sub_pos.mpr hfm
    have h2 : 0 < p.rhoMax - ρ := sub_pos.mpr hρm
    have hdiff : congestedSpeedBound p ρ - congestedSpeedBound p p.rhoCrF =
        (p.rhoMax ^ 2 * p.vcPlus * (ρ - p.rhoCrF)) /
          ((p.rhoMax - p.rhoCrF) * (p.rhoMax - ρ)) := by
      rw [congestedSpeedBound_def, congestedSpeedBound_def]; field_simp [h1.ne', h2.ne']; ring
    linarith [show 0 ≤ congestedSpeedBound p ρ - congestedSpeedBound p p.rhoCrF from hdiff ▸
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hvc.le) (sub_nonneg.mpr hρf))
        (mul_nonneg h1.le h2.le)]
  exact le_trans hL2 (le_trans hat hL3)

/-- Positivity of the lower boundary $L_2(\rho)$ on $[0, \rho_{\max}]$. -/
theorem lowerBoundary_pos (p : TrafficFlowParams) [p.IsAdmissible] {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 p.rhoMax) : 0 < lowerBoundary p ρ := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hqm := TrafficFlowParams.IsAdmissible.qMinus_pos (p := p)
  have hqs := TrafficFlowParams.IsAdmissible.qMinus_lt_qStar (p := p)
  have hmul := mul_le_mul_of_nonpos_left hρ.2
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqs.le) hrm.le)
  have hbot : p.qStar + ((p.qMinus - p.qStar) / p.rhoMax) * p.rhoMax = p.qMinus := by
    field_simp [hrm.ne']; ring
  rw [lowerBoundary_def]; linarith

/-- On $[0, \rho_{\max}]$, $L_2(\rho) \le L_1(\rho)$. -/
theorem lowerBoundary_le_upperBoundary (p : TrafficFlowParams) [p.IsAdmissible] {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 p.rhoMax) : lowerBoundary p ρ ≤ upperBoundary p ρ := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hqm := TrafficFlowParams.IsAdmissible.qMinus_lt_qStar (p := p)
  have hqp := TrafficFlowParams.IsAdmissible.qStar_le_qPlus (p := p)
  have hdiff : upperBoundary p ρ - lowerBoundary p ρ = ((p.qPlus - p.qMinus) / p.rhoMax) * ρ := by
    rw [upperBoundary_def, lowerBoundary_def]; ring
  linarith [show 0 ≤ upperBoundary p ρ - lowerBoundary p ρ from hdiff ▸
    mul_nonneg (div_nonneg (sub_nonneg.mpr (le_trans hqm.le hqp)) hrm.le) hρ.1]

/-! ### 4. Free-Flow Curve $L_f$, Congested Domain $\Omega_c$, and Piecewise Flux -/

/-- Free-flow curve $L_f = \{(\rho, q) \mid 0 \le \rho \le \rho^f_{\mathrm{cr}} \wedge
q = q(\rho)\}$. -/
def freeFlowCurve (p : TrafficFlowParams) : Set (Fin 2 → ℝ) :=
  {u | 0 ≤ u 0 ∧ u 0 ≤ p.rhoCrF ∧ u 1 = freeFlowQ p (u 0)}

theorem freeFlowCurve_def (p : TrafficFlowParams) :
    freeFlowCurve p = {u | 0 ≤ u 0 ∧ u 0 ≤ p.rhoCrF ∧ u 1 = freeFlowQ p (u 0)} := rfl

@[simp, grind =]
theorem mem_freeFlowCurve_iff (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    u ∈ freeFlowCurve p ↔ 0 ≤ u 0 ∧ u 0 ≤ p.rhoCrF ∧ u 1 = freeFlowQ p (u 0) := Iff.rfl

/-- Congested-flow domain $\Omega_c = \{(\rho, q) \mid \rho^f_{\mathrm{cr}} < \rho \le
\rho_{\max},\; L_2(\rho) \le q \le L_1(\rho),\; (\rho < \rho_{\max} \to q \le L_3(\rho))\}$. -/
def congestedDomain (p : TrafficFlowParams) : Set (Fin 2 → ℝ) :=
  {u | p.rhoCrF < u 0 ∧ u 0 ≤ p.rhoMax ∧ lowerBoundary p (u 0) ≤ u 1 ∧
    u 1 ≤ upperBoundary p (u 0) ∧ (u 0 < p.rhoMax → u 1 ≤ congestedSpeedBound p (u 0))}

theorem congestedDomain_def (p : TrafficFlowParams) :
    congestedDomain p =
      {u | p.rhoCrF < u 0 ∧ u 0 ≤ p.rhoMax ∧ lowerBoundary p (u 0) ≤ u 1 ∧
        u 1 ≤ upperBoundary p (u 0) ∧
        (u 0 < p.rhoMax → u 1 ≤ congestedSpeedBound p (u 0))} := rfl

@[simp, grind =]
theorem mem_congestedDomain_iff (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    u ∈ congestedDomain p ↔
      p.rhoCrF < u 0 ∧ u 0 ≤ p.rhoMax ∧ lowerBoundary p (u 0) ≤ u 1 ∧
        u 1 ≤ upperBoundary p (u 0) ∧
        (u 0 < p.rhoMax → u 1 ≤ congestedSpeedBound p (u 0)) := Iff.rfl

/-- The free-flow curve $L_f$ and the congested domain $\Omega_c$ are disjoint. -/
theorem disjoint_freeFlowCurve_congestedDomain (p : TrafficFlowParams) :
    Disjoint (freeFlowCurve p) (congestedDomain p) := by
  rw [Set.disjoint_left]
  intro u huf huc
  rw [mem_freeFlowCurve_iff] at huf
  rw [mem_congestedDomain_iff] at huc
  linarith [huf.2.1, huc.1]

/-- On the congested domain $\Omega_c$, traffic speed is nonnegative: $0 \le V_c(\rho, q)$. -/
theorem congestedSpeed_nonneg (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : 0 ≤ congestedSpeed p (u 0) (u 1) := by
  rw [mem_congestedDomain_iff] at hu
  rcases hu with ⟨hρf, hρm, hlow, _, _⟩
  have hρ0 : 0 < u 0 := lt_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)) hρf
  have hq0 : 0 < u 1 := lt_of_lt_of_le (lowerBoundary_pos p ⟨hρ0.le, hρm⟩) hlow
  rw [congestedSpeed_def]
  exact mul_nonneg
    (sub_nonneg.mpr ((div_le_one (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p))).mpr hρm))
    (div_nonneg hq0.le hρ0.le)

/-- On the congested domain $\Omega_c$, traffic speed never exceeds $V_{c+}$:
$V_c(\rho, q) \le V_{c+}$. -/
theorem congestedSpeed_le_vcPlus (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : congestedSpeed p (u 0) (u 1) ≤ p.vcPlus := by
  rw [mem_congestedDomain_iff] at hu
  rcases hu with ⟨hρf, hρm, _, _, hcap⟩
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hvc := TrafficFlowParams.IsAdmissible.vcPlus_pos (p := p)
  have hρ0 : 0 < u 0 := lt_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)) hρf
  rcases eq_or_lt_of_le hρm with heq | hlt
  · rw [heq, congestedSpeed_rhoMax p hrm.ne']; exact hvc.le
  · have hsub : 0 < p.rhoMax - u 0 := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left (hcap hlt) (div_nonneg hsub.le (mul_pos hρ0 hrm).le)
    have hLHS : congestedSpeed p (u 0) (u 1) = ((p.rhoMax - u 0) / (u 0 * p.rhoMax)) * u 1 := by
      rw [congestedSpeed_def]; field_simp [hρ0.ne', hrm.ne']
    have hRHS : ((p.rhoMax - u 0) / (u 0 * p.rhoMax)) * congestedSpeedBound p (u 0) = p.vcPlus := by
      rw [congestedSpeedBound_def]; field_simp [hρ0.ne', hrm.ne', hsub.ne']
    linarith

/-- On the congested domain $\Omega_c$, traffic speed never exceeds $V_{\max}$:
$V_c(\rho, q) \le V_{\max}$. -/
theorem congestedSpeed_le_vMax (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : congestedSpeed p (u 0) (u 1) ≤ p.vMax :=
  le_trans (congestedSpeed_le_vcPlus p hu) (TrafficFlowParams.IsAdmissible.vcPlus_le_vMax (p := p))

/-- Nonemptiness of `freeFlowCurve p` for any admissible parameters. -/
theorem freeFlowCurve_nonempty (p : TrafficFlowParams) [p.IsAdmissible] :
    (freeFlowCurve p).Nonempty := by
  have hf0 := TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)
  refine ⟨![p.rhoCrF / 2, freeFlowQ p (p.rhoCrF / 2)], (mem_freeFlowCurve_iff p _).mpr ?_⟩
  dsimp; exact ⟨by positivity, by linarith, rfl⟩

/-- Nonemptiness of `congestedDomain p` for any admissible parameters. -/
theorem congestedDomain_nonempty (p : TrafficFlowParams) [p.IsAdmissible] :
    (congestedDomain p).Nonempty := by
  have hfm := TrafficFlowParams.IsAdmissible.rhoCrF_lt_rhoMax (p := p)
  have hf0 := TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)
  set ρ := (p.rhoCrF + p.rhoMax) / 2
  refine ⟨![ρ, lowerBoundary p ρ], (mem_congestedDomain_iff p _).mpr ?_⟩
  have h1 : p.rhoCrF < ρ := by dsimp [ρ]; linarith
  have h2 : ρ < p.rhoMax := by dsimp [ρ]; linarith
  exact ⟨h1, h2.le, le_rfl, lowerBoundary_le_upperBoundary p ⟨le_trans hf0.le h1.le, h2.le⟩,
    fun hlt ↦ lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF p h1.le hlt⟩

/-- Explicit free-flow state from Table 1 Test 1 lies on `freeFlowCurve table1Params`. -/
theorem table1_mem_freeFlowCurve :
    ![0.011, freeFlowQ table1Params 0.011] ∈ freeFlowCurve table1Params := by
  rw [mem_freeFlowCurve_iff]; dsimp [table1Params]; norm_num

/-- Nonemptiness of `freeFlowCurve table1Params` via the Table 1 witness. -/
theorem table1_freeFlowCurve_nonempty : (freeFlowCurve table1Params).Nonempty :=
  ⟨![0.011, freeFlowQ table1Params 0.011], table1_mem_freeFlowCurve⟩

/-- Explicit congested state $(0.0825, 0.7684)$ from Table 1 Test 1 lies in
`congestedDomain table1Params`. -/
theorem table1_mem_congestedDomain :
    ![0.0825, 0.7684] ∈ congestedDomain table1Params := by
  rw [mem_congestedDomain_iff]
  dsimp [table1Params, lowerBoundary, upperBoundary, congestedSpeedBound]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩

/-- Nonemptiness of `congestedDomain table1Params` via the Table 1 witness. -/
theorem table1_congestedDomain_nonempty : (congestedDomain table1Params).Nonempty :=
  ⟨![0.0825, 0.7684], table1_mem_congestedDomain⟩

/-- Free-flow physical flux $\mathbf{F}_f(\rho, q) = (\rho V_{\max}, q V_{\max})^\top$. -/
def freeFlowFlux (p : TrafficFlowParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * p.vMax, u 1 * p.vMax]

theorem freeFlowFlux_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    freeFlowFlux p u = ![u 0 * p.vMax, u 1 * p.vMax] := rfl

@[simp, grind =] theorem freeFlowFlux_zero (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    freeFlowFlux p u 0 = u 0 * p.vMax := rfl

@[simp, grind =] theorem freeFlowFlux_one (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    freeFlowFlux p u 1 = u 1 * p.vMax := rfl

/-- Congested-flow physical flux $\mathbf{F}_c(\rho, q) = (\rho V_c(\rho, q),
(q - q^*) V_c(\rho, q))^\top$. -/
noncomputable def congestedFlux (p : TrafficFlowParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * congestedSpeed p (u 0) (u 1), (u 1 - p.qStar) * congestedSpeed p (u 0) (u 1)]

theorem congestedFlux_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    congestedFlux p u =
      ![u 0 * congestedSpeed p (u 0) (u 1),
        (u 1 - p.qStar) * congestedSpeed p (u 0) (u 1)] := rfl

@[simp, grind =] theorem congestedFlux_zero (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    congestedFlux p u 0 = u 0 * congestedSpeed p (u 0) (u 1) := rfl

@[simp, grind =] theorem congestedFlux_one (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    congestedFlux p u 1 = (u 1 - p.qStar) * congestedSpeed p (u 0) (u 1) := rfl

/-- When $\rho \ne 0$ and $\rho_{\max} \ne 0$,
`congestedFlux p u 0 = (1 - \rho / \rho_{\max}) q$. -/
theorem congestedFlux_zero_eq (p : TrafficFlowParams) {u : Fin 2 → ℝ} (hu0 : u 0 ≠ 0)
    (hrm : p.rhoMax ≠ 0) : congestedFlux p u 0 = (1 - u 0 / p.rhoMax) * u 1 := by
  rw [congestedFlux_zero, congestedSpeed_def]; field_simp [hu0, hrm]

/-- Piecewise vector physical flux $\mathbf{F}(\mathbf{U})$ for the phase-transition model. -/
noncomputable def ptmFlux (p : TrafficFlowParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if u 0 ≤ p.rhoCrF then freeFlowFlux p u else congestedFlux p u

theorem ptmFlux_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    ptmFlux p u = if u 0 ≤ p.rhoCrF then freeFlowFlux p u else congestedFlux p u := rfl

@[simp, grind =] theorem ptmFlux_of_le (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u 0 ≤ p.rhoCrF) : ptmFlux p u = freeFlowFlux p u := by simp [ptmFlux_def, hu]

@[simp, grind =] theorem ptmFlux_of_gt (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : p.rhoCrF < u 0) : ptmFlux p u = congestedFlux p u := by
  simp [ptmFlux_def, not_le.mpr hu]

/-- On the free-flow curve $L_f$, `ptmFlux` agrees with `freeFlowFlux`. -/
theorem ptmFlux_eq_freeFlowFlux_of_mem (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmFlux p u = freeFlowFlux p u :=
  ptmFlux_of_le p ((mem_freeFlowCurve_iff p u).mp hu).2.1

/-- On the congested domain $\Omega_c$, `ptmFlux` agrees with `congestedFlux`. -/
theorem ptmFlux_eq_congestedFlux_of_mem (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : ptmFlux p u = congestedFlux p u :=
  ptmFlux_of_gt p ((mem_congestedDomain_iff p u).mp hu).1

/-- Closed-form evaluation of `ptmFlux` on $L_f$: $(\rho V_{\max}, q V_{\max})^\top$. -/
theorem ptmFlux_mem_freeFlowCurve_eq (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmFlux p u = ![u 0 * p.vMax, u 1 * p.vMax] := by
  rw [ptmFlux_eq_freeFlowFlux_of_mem p hu, freeFlowFlux_def]

/-- Closed-form evaluation of `ptmFlux` on $\Omega_c$:
$(\rho V_c(\rho, q), (q - q^*) V_c(\rho, q))^\top$. -/
theorem ptmFlux_mem_congestedDomain_eq (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) :
    ptmFlux p u = ![u 0 * congestedSpeed p (u 0) (u 1),
      (u 1 - p.qStar) * congestedSpeed p (u 0) (u 1)] := by
  rw [ptmFlux_eq_congestedFlux_of_mem p hu, congestedFlux_def]

/-! ### 5. Free-Flow Traveling-Wave Weak Solution and Flux Jacobians -/

/-- For any $C^1$ initial density $\rho_0 : (\mathrm{Fin}\; 1 \to \mathbb{R}) \to \mathbb{R}$,
$\rho(t, x) = \rho_0(x_0 - V_{\max} t)$ is a weak conservation solution of
$\partial_t \rho + \partial_x(\rho V_{\max}) = 0$ on $(0, \infty) \times \mathbb{R}$. -/
theorem isWeakConservationSolution_freeFlow_travelingWave (p : TrafficFlowParams)
    {ρ₀ : (Fin 1 → ℝ) → ℝ} (hρ₀ : ContDiff ℝ 1 ρ₀) :
    NumericalAnalysis.FiniteVolume.IsWeakConservationSolution (fun ρ _ ↦ ρ * p.vMax) ρ₀
      (fun t x ↦ ρ₀ (fun _ ↦ x 0 - p.vMax * t)) := by
  let u : ℝ → (Fin 1 → ℝ) → ℝ := fun t x ↦ ρ₀ (fun _ ↦ x 0 - p.vMax * t)
  have hu0 : u 0 = ρ₀ := by
    ext x; simp only [u, mul_zero, sub_zero]; congr 1; ext i; fin_cases i; rfl
  have hf : ContDiff ℝ 1 (fun ρ (_ : Fin 1) ↦ ρ * p.vMax) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id.mul contDiff_const
  have hu : ContDiff ℝ 1 (Function.uncurry u) := by
    refine hρ₀.comp (contDiff_pi.mpr fun _ ↦ ?_)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
      contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  have hpde : ∀ t ≥ 0, ∀ x : Fin 1 → ℝ,
      deriv (fun s ↦ u s x) t +
        ∑ i : Fin 1, deriv (fun r ↦ u t (Function.update x i r) * p.vMax) (x i) = 0 := by
    intro t _ x
    let g : ℝ → Fin 1 → ℝ := fun s _ ↦ x 0 - p.vMax * s
    have hg : HasDerivAt g (fun _ ↦ -p.vMax) t := by
      rw [hasDerivAt_pi]; intro _
      simpa only [zero_sub, mul_one] using
        HasDerivAt.fun_sub (hasDerivAt_const t (x 0)) ((hasDerivAt_id' t).const_mul p.vMax)
    have hdt : HasDerivAt (fun s ↦ u s x) (fderiv ℝ ρ₀ (g t) (fun _ ↦ -p.vMax)) t :=
      ((hρ₀.differentiable one_ne_zero (g t)).hasFDerivAt).comp_hasDerivAt t hg
    have hh : HasDerivAt (fun r : ℝ ↦ (fun _ : Fin 1 ↦ r - p.vMax * t)) (fun _ ↦ 1) (x 0) := by
      rw [hasDerivAt_pi]; intro _
      simpa only [sub_zero] using
        HasDerivAt.fun_sub (hasDerivAt_id' (x 0)) (hasDerivAt_const (x 0) (p.vMax * t))
    have hdx : HasDerivAt (fun r ↦ u t (Function.update x 0 r) * p.vMax)
        (fderiv ℝ ρ₀ (g t) (fun _ ↦ 1) * p.vMax) (x 0) := by
      simpa [u, Function.update_self] using
        (((hρ₀.differentiable one_ne_zero (g t)).hasFDerivAt).comp_hasDerivAt (x 0) hh).mul_const
          p.vMax
    rw [Fin.sum_univ_one, hdt.deriv, hdx.deriv,
      show (fun _ : Fin 1 ↦ -p.vMax) = (-p.vMax) • (fun _ : Fin 1 ↦ (1 : ℝ)) from
        funext fun _ ↦ by simp,
      map_smul, smul_eq_mul]
    ring
  have hmain := NumericalAnalysis.FiniteVolume.isWeakConservationSolution_of_classical hf hu hpde
  rwa [hu0] at hmain

/-- $2 \times 2$ Jacobian matrix $A_f = \mathrm{diag}(V_{\max}, V_{\max})$ of the free-flow flux. -/
def freeFlowJacobianMatrix (p : TrafficFlowParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then p.vMax else 0

theorem freeFlowJacobianMatrix_def (p : TrafficFlowParams) :
    freeFlowJacobianMatrix p = Matrix.of fun i j ↦ if i = j then p.vMax else 0 := rfl

@[simp, grind =] theorem freeFlowJacobianMatrix_apply (p : TrafficFlowParams) (i j : Fin 2) :
    freeFlowJacobianMatrix p i j = if i = j then p.vMax else 0 := rfl

/-- Free-flow flux Jacobian as a continuous linear map `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`. -/
def freeFlowJacobian (p : TrafficFlowParams) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  p.vMax • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)

theorem freeFlowJacobian_def (p : TrafficFlowParams) :
    freeFlowJacobian p = p.vMax • ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := rfl

@[simp, grind =] theorem freeFlowJacobian_apply (p : TrafficFlowParams) (v : Fin 2 → ℝ)
    (i : Fin 2) : freeFlowJacobian p v i = p.vMax * v i := rfl

/-- Action of `freeFlowJacobian p` agrees with `(freeFlowJacobianMatrix p).mulVec`. -/
theorem freeFlowJacobian_eq_mulVec (p : TrafficFlowParams) (v : Fin 2 → ℝ) :
    freeFlowJacobian p v = (freeFlowJacobianMatrix p).mulVec v := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Global Fréchet differentiability of `freeFlowFlux p` on `Fin 2 → ℝ`. -/
theorem hasFDerivAt_freeFlowFlux (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    HasFDerivAt (freeFlowFlux p) (freeFlowJacobian p) u := by
  have hflux : freeFlowFlux p = freeFlowJacobian p := by
    ext v i; fin_cases i <;> simp [mul_comm]
  rw [hflux]; exact (freeFlowJacobian p).hasFDerivAt

/-- $2 \times 2$ Jacobian matrix $A(\rho, q) = \partial \mathbf{F}_c / \partial \mathbf{U}$ of
the congested-flow flux. -/
noncomputable def congestedJacobianMatrix (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -(u 1 / p.rhoMax) else (p.rhoMax - u 0) / p.rhoMax
    else if j = 0 then u 1 * (p.qStar - u 1) / u 0 ^ 2
      else (p.qStar - 2 * u 1) * (u 0 - p.rhoMax) / (u 0 * p.rhoMax)

theorem congestedJacobianMatrix_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    congestedJacobianMatrix p u = Matrix.of fun i j ↦
      if i = 0 then if j = 0 then -(u 1 / p.rhoMax) else (p.rhoMax - u 0) / p.rhoMax
      else if j = 0 then u 1 * (p.qStar - u 1) / u 0 ^ 2
        else (p.qStar - 2 * u 1) * (u 0 - p.rhoMax) / (u 0 * p.rhoMax) := rfl

@[simp, grind =] theorem congestedJacobianMatrix_zero_zero (p : TrafficFlowParams)
    (u : Fin 2 → ℝ) : congestedJacobianMatrix p u 0 0 = -(u 1 / p.rhoMax) := rfl

@[simp, grind =] theorem congestedJacobianMatrix_zero_one (p : TrafficFlowParams)
    (u : Fin 2 → ℝ) : congestedJacobianMatrix p u 0 1 = (p.rhoMax - u 0) / p.rhoMax := rfl

@[simp, grind =] theorem congestedJacobianMatrix_one_zero (p : TrafficFlowParams)
    (u : Fin 2 → ℝ) : congestedJacobianMatrix p u 1 0 = u 1 * (p.qStar - u 1) / u 0 ^ 2 := rfl

@[simp, grind =] theorem congestedJacobianMatrix_one_one (p : TrafficFlowParams)
    (u : Fin 2 → ℝ) : congestedJacobianMatrix p u 1 1 =
      (p.qStar - 2 * u 1) * (u 0 - p.rhoMax) / (u 0 * p.rhoMax) := rfl

/-- Congested-flow flux Jacobian as a continuous linear map `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`. -/
noncomputable def congestedJacobian (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    congestedJacobianMatrix p u i 0 • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
      congestedJacobianMatrix p u i 1 • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)

theorem congestedJacobian_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    congestedJacobian p u = ContinuousLinearMap.pi fun i ↦
      congestedJacobianMatrix p u i 0 • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        congestedJacobianMatrix p u i 1 • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) :=
  rfl

@[simp, grind =] theorem congestedJacobian_apply (p : TrafficFlowParams) (u v : Fin 2 → ℝ)
    (i : Fin 2) : congestedJacobian p u v i =
      congestedJacobianMatrix p u i 0 * v 0 + congestedJacobianMatrix p u i 1 * v 1 := rfl

/-- Action of `congestedJacobian p u` agrees with `(congestedJacobianMatrix p u).mulVec`. -/
theorem congestedJacobian_eq_mulVec (p : TrafficFlowParams) (u v : Fin 2 → ℝ) :
    congestedJacobian p u v = (congestedJacobianMatrix p u).mulVec v := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Fréchet differentiability of `congestedFlux p` at any state $u = (\rho, q)$ with $\rho \ne 0$
and $\rho_{\max} \ne 0$, with exact derivative `congestedJacobian p u`. -/
theorem hasFDerivAt_congestedFlux (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hrm : p.rhoMax ≠ 0) :
    HasFDerivAt (congestedFlux p) (congestedJacobian p u) u := by
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hπ₀ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) π₀ u := π₀.hasFDerivAt
  have hπ₁ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) π₁ u := π₁.hasFDerivAt
  have hev : ∀ᶠ w in nhds u, w 0 ≠ 0 := (continuous_apply 0).continuousAt.eventually_ne hu0
  have hfactor : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 1 - w 0 / p.rhoMax)
      (-(p.rhoMax⁻¹) • π₀) u := by
    rw [show (fun w : Fin 2 → ℝ ↦ 1 - w 0 / p.rhoMax) = fun w ↦ 1 - p.rhoMax⁻¹ * w 0 by
      ext w; ring]
    simpa only [zero_sub, neg_smul] using
      (hasFDerivAt_const (1 : ℝ) u).fun_sub (hπ₀.const_mul p.rhoMax⁻¹)
  have hzero : HasFDerivAt (fun w : Fin 2 → ℝ ↦ congestedFlux p w 0)
      (congestedJacobianMatrix p u 0 0 • π₀ + congestedJacobianMatrix p u 0 1 • π₁) u := by
    refine ((hfactor.fun_mul hπ₁).congr_of_eventuallyEq
      (hev.mono fun w hw ↦ congestedFlux_zero_eq p hw hrm)).congr_fderiv ?_
    ext v; simp [π₀, π₁]; field_simp [hrm]; ring
  have hone : HasFDerivAt (fun w : Fin 2 → ℝ ↦ congestedFlux p w 1)
      (congestedJacobianMatrix p u 1 0 • π₀ + congestedJacobianMatrix p u 1 1 • π₁) u := by
    have hqsub : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 - p.qStar) π₁ u := by
      simpa only [sub_zero] using hπ₁.fun_sub (hasFDerivAt_const p.qStar u)
    have hinv : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 0)⁻¹) (-(u 0 ^ 2)⁻¹ • π₀) u :=
      ((hasFDerivAt_inv hu0).comp u hπ₀).congr_fderiv (by ext v; simp [π₀]; ring)
    have hcongr : (fun w : Fin 2 → ℝ ↦ congestedFlux p w 1) =ᶠ[nhds u]
        (fun w : Fin 2 → ℝ ↦ (w 1 - p.qStar) * (1 - w 0 / p.rhoMax) * (w 1 * (w 0)⁻¹)) :=
      hev.mono fun w hw ↦ by
        dsimp only; rw [congestedFlux_one, congestedSpeed_def]; field_simp [hw, hrm]
    refine (((hqsub.fun_mul hfactor).fun_mul (hπ₁.fun_mul hinv)).congr_of_eventuallyEq
      hcongr).congr_fderiv ?_
    ext v; simp [π₀, π₁]; field_simp [hu0, hrm]; ring
  change HasFDerivAt (fun w i ↦ congestedFlux p w i) _ u
  rw [congestedJacobian_def, hasFDerivAt_pi]
  intro i; fin_cases i <;> assumption

end PhaseTransitionTraffic
