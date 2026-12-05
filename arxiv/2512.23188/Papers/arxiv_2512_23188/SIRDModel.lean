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

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2512_23188.EpidemicTypes
public import Papers.arxiv_2512_23188.SurveyCalibration
public import Papers.arxiv_2512_23188.ControlledCTMC

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# SIRD Compartmental Extension, Controlled CTMC Dynamics, Mortality Cost, and Nash Equilibria

Four-compartment SIRD state space `{\sS, \sI, \sR, \sD}`, mortality fractions `\rho^k ∈ [0, 1]`,
terminal death costs `\mathcal{D}^k ≥ 0`, calibrated regimes, controlled CTMC generator
`\label{eq:q_matrix}`, probability flows with monotone deceased mass, expected costs with terminal
mortality cost, and mean-field Nash equilibria from SI Section 6 (`arXiv:2512.23188`,
lines 894--919 and 957--999).

## Main declarations

* `SIRDState`, `sirdStateEquivFin`, `sum_SIRDState`, `sirToSIRD`, `sirdBasisVec`: four-state SIRD
  space, `SIRState` inclusion, and standard basis vectors.
* `SIRDParams`, `IsAdmissibleSIRDParams`, `calibratedSIRDParams`, `lowMortalitySIRDParams`,
  `zeroDeathCostSIRDParams`: SIRD parameters, admissibility, and calibrated sensitivity regimes.
* `sirdAggregateZ`, `controlledSIRDGenerator`, `controlledSIRDGeneratorPath`, `controlledSIRDDrift`,
  `sirdStateFlow`, `sirdStateFlowFrom`, `sirdStateFlow_D_mono`: generator `\label{eq:q_matrix}`,
  Kolmogorov forward ODE, and `D`-monotonicity.
* `sirdRunningCost`, `sirdExpectedCostFrom`, `sirdExpectedCost`, `IsSIRDBestResponseControl`,
  `IsBoundedSIRDBestResponseControl`, `IsSIRDMFGNashEquilibrium`,
  `IsBoundedSIRDMFGNashEquilibrium`: terminal-cost objectives and `GameTheory` Nash bridge.

## Source correspondence

* SI Section 6 (`\label{eq:q_matrix}`, lines 894--919 & 957--999) of `arXiv:2512.23188`.

## Formalization Notes

In SI Section 6 (lines 911--915), the displayed objective under the authority-follower label prints
`1` and `\xi_I` rather than `\lambda_t^{k, e}`, whereas the prose (line 911) and Theorem
`\label{the:fbode_sird}` (lines 924--942) retain `\lambda_t^{k, e}`; `sirdRunningCost` uses
`runningCost P.base lam k t e`, matching the theorem and prose.
-/

public section
namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

/-! ### 1. SIRD Compartmental States and Standard Basis Vectors -/

/-- Four compartmental health states of the SIRD model: `S`, `I`, `R`, and deceased `D`. -/
inductive SIRDState : Type | S | I | R | D deriving DecidableEq, Repr

/-- Canonical equivalence between `SIRDState` and `Fin 4`. -/
def sirdStateEquivFin : SIRDState ≃ Fin 4 where
  toFun | .S => 0 | .I => 1 | .R => 2 | .D => 3
  invFun | 0 => .S | 1 => .I | 2 => .R | 3 => .D
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SIRDState := Fintype.ofEquiv (Fin 4) sirdStateEquivFin.symm
/-- Cardinality of `SIRDState` equals `4`. -/
@[simp, grind =] theorem card_sirdState : Fintype.card SIRDState = 4 := by
  rw [Fintype.card_congr sirdStateEquivFin, Fintype.card_fin]
/-- Sum of any real-valued function over `SIRDState`. -/
@[simp, grind =] theorem sum_SIRDState (f : SIRDState → ℝ) :
    ∑ e : SIRDState, f e = f .S + f .I + f .R + f .D := by
  have h : (Finset.univ : Finset SIRDState) = {.S, .I, .R, .D} := by ext e; cases e <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]; ring

/-- Canonical inclusion of `SIRState` (`S, I, R`) into `SIRDState` (`S, I, R, D`). -/
def sirToSIRD : SIRState → SIRDState | .S => .S | .I => .I | .R => .R
@[simp, grind =] theorem sirToSIRD_apply (e : SIRState) :
    sirToSIRD e = match e with | .S => .S | .I => .I | .R => .R := by rfl
/-- `sirToSIRD` never attains `SIRDState.D`. -/
theorem sirToSIRD_ne_D (e : SIRState) : sirToSIRD e ≠ .D := by cases e <;> decide
/-- `sirToSIRD` is injective. -/
theorem sirToSIRD_injective : Function.Injective sirToSIRD := fun e₁ e₂ h ↦ by
  cases e₁ <;> cases e₂ <;> simp_all

/-- Standard basis vector `sirdBasisVec e` on `SIRDState` concentrated at state `e`. -/
def sirdBasisVec (e : SIRDState) : EuclideanSpace ℝ SIRDState :=
  WithLp.toLp 2 fun e' ↦ if e' = e then 1 else 0
@[simp, grind =] theorem sirdBasisVec_apply (e e' : SIRDState) :
    sirdBasisVec e e' = if e' = e then 1 else 0 := by rfl
/-- Every `sirdBasisVec e` lies in `ODE.massSimplex SIRDState 1`. -/
theorem sirdBasisVec_mem_massSimplex (e : SIRDState) :
    sirdBasisVec e ∈ ODE.massSimplex SIRDState 1 :=
  ⟨fun _ ↦ by rw [sirdBasisVec_apply]; split_ifs <;> norm_num,
    by rw [sum_SIRDState]; cases e <;> simp⟩

/-! ### 2. SIRD Model Parameters, Admissibility, and Calibrated Regimes -/

/-- Parameter collection for the six-group SIRD mean field game extending `EpidemicParams`. -/
@[ext] structure SIRDParams where
  /-- Underlying SIR epidemiological and economic parameter tuple. -/
  base : EpidemicParams
  /-- Group-specific infection mortality fraction `rho^k ∈ [0, 1]`. -/
  rho : PopulationGroup → ℝ
  /-- Group-specific terminal mortality cost `D^k ≥ 0` in state `D`. -/
  deathCost : PopulationGroup → ℝ
  /-- Initial compartmental distribution `p_0^k` on `SIRDState` for each group `k`. -/
  p0SIRD : PopulationGroup → EuclideanSpace ℝ SIRDState

/-- Standing admissibility conditions on `SIRDParams`. -/
def IsAdmissibleSIRDParams (P : SIRDParams) : Prop :=
  IsAdmissibleParams P.base ∧ (∀ k, P.rho k ∈ Icc (0 : ℝ) 1) ∧
    (∀ k, 0 ≤ P.deathCost k) ∧ (∀ k, P.p0SIRD k ∈ ODE.massSimplex SIRDState 1)
@[simp, grind =] theorem isAdmissibleSIRDParams_iff (P : SIRDParams) :
    IsAdmissibleSIRDParams P ↔ IsAdmissibleParams P.base ∧ (∀ k, P.rho k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, 0 ≤ P.deathCost k) ∧ (∀ k, P.p0SIRD k ∈ ODE.massSimplex SIRDState 1) := by rfl

namespace IsAdmissibleSIRDParams
variable {P : SIRDParams} (h : IsAdmissibleSIRDParams P) (k : PopulationGroup)
include h
lemma base_admissible : IsAdmissibleParams P.base := h.1
lemma rho_mem : P.rho k ∈ Icc (0 : ℝ) 1 := h.2.1 k
lemma rho_nonneg : 0 ≤ P.rho k := (h.2.1 k).1
lemma rho_le_one : P.rho k ≤ 1 := (h.2.1 k).2
lemma one_sub_rho_nonneg : 0 ≤ 1 - P.rho k := sub_nonneg.mpr (h.2.1 k).2
lemma deathCost_nonneg : 0 ≤ P.deathCost k := h.2.2.1 k
lemma p0SIRD_mem : P.p0SIRD k ∈ ODE.massSimplex SIRDState 1 := h.2.2.2 k
end IsAdmissibleSIRDParams

/-- Calibrated baseline SIRD parameters (`rho = 0.005`, `deathCost = 80`, `(0.99, 0.01, 0, 0)`). -/
noncomputable def calibratedSIRDParams : SIRDParams where
  base := calibratedSIRParams; rho _ := 0.005; deathCost _ := 80
  p0SIRD _ := WithLp.toLp 2 fun | .S => 0.99 | .I => 0.01 | .R => 0 | .D => 0
/-- Low-mortality SIRD sensitivity parameter regime with `rho^k = 0.002`. -/
noncomputable def lowMortalitySIRDParams : SIRDParams :=
  { calibratedSIRDParams with rho := fun _ ↦ 0.002 }
/-- Zero-mortality-cost SIRD sensitivity parameter regime with `D^k = 0`. -/
noncomputable def zeroDeathCostSIRDParams : SIRDParams :=
  { calibratedSIRDParams with deathCost := fun _ ↦ 0 }

@[simp, grind =] theorem calibratedSIRDParams_base :
    calibratedSIRDParams.base = calibratedSIRParams := by rfl
@[simp, grind =] theorem calibratedSIRDParams_rho (k : PopulationGroup) :
    calibratedSIRDParams.rho k = 0.005 := by rfl
@[simp, grind =] theorem calibratedSIRDParams_deathCost (k : PopulationGroup) :
    calibratedSIRDParams.deathCost k = 80 := by rfl
@[simp, grind =] theorem calibratedSIRDParams_p0SIRD_apply (k : PopulationGroup) (e : SIRDState) :
    calibratedSIRDParams.p0SIRD k e =
      match e with | .S => 0.99 | .I => 0.01 | .R => 0 | .D => 0 := by cases e <;> rfl
/-- Compatibility of `calibratedSIRDParams.p0SIRD` with `calibratedSIRParams.p0` under `sirToSIRD`.
-/
theorem calibratedSIRDParams_p0SIRD_sirToSIRD (k : PopulationGroup) (e : SIRState) :
    calibratedSIRDParams.p0SIRD k (sirToSIRD e) = calibratedSIRParams.p0 k e := by cases e <;> simp
@[simp, grind =] theorem lowMortalitySIRDParams_base :
    lowMortalitySIRDParams.base = calibratedSIRParams := by rfl
@[simp, grind =] theorem lowMortalitySIRDParams_rho (k : PopulationGroup) :
    lowMortalitySIRDParams.rho k = 0.002 := by rfl
@[simp, grind =] theorem lowMortalitySIRDParams_deathCost (k : PopulationGroup) :
    lowMortalitySIRDParams.deathCost k = 80 := by rfl
@[simp, grind =] theorem lowMortalitySIRDParams_p0SIRD :
    lowMortalitySIRDParams.p0SIRD = calibratedSIRDParams.p0SIRD := by rfl
@[simp, grind =] theorem zeroDeathCostSIRDParams_base :
    zeroDeathCostSIRDParams.base = calibratedSIRParams := by rfl
@[simp, grind =] theorem zeroDeathCostSIRDParams_rho (k : PopulationGroup) :
    zeroDeathCostSIRDParams.rho k = 0.005 := by rfl
@[simp, grind =] theorem zeroDeathCostSIRDParams_deathCost (k : PopulationGroup) :
    zeroDeathCostSIRDParams.deathCost k = 0 := by rfl
@[simp, grind =] theorem zeroDeathCostSIRDParams_p0SIRD :
    zeroDeathCostSIRDParams.p0SIRD = calibratedSIRDParams.p0SIRD := by rfl

/-- `calibratedSIRDParams` satisfies `IsAdmissibleSIRDParams`. -/
theorem isAdmissibleSIRDParams_calibratedSIRDParams : IsAdmissibleSIRDParams calibratedSIRDParams :=
  ⟨isAdmissibleParams_calibratedSIRParams, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, fun _ ↦ ⟨fun e ↦ by cases e <;> simp <;> norm_num,
      by rw [sum_SIRDState]; simp; norm_num⟩⟩
/-- `lowMortalitySIRDParams` satisfies `IsAdmissibleSIRDParams`. -/
theorem isAdmissibleSIRDParams_lowMortalitySIRDParams :
    IsAdmissibleSIRDParams lowMortalitySIRDParams :=
  ⟨isAdmissibleParams_calibratedSIRParams, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, isAdmissibleSIRDParams_calibratedSIRDParams.2.2.2⟩
/-- `zeroDeathCostSIRDParams` satisfies `IsAdmissibleSIRDParams`. -/
theorem isAdmissibleSIRDParams_zeroDeathCostSIRDParams :
    IsAdmissibleSIRDParams zeroDeathCostSIRDParams :=
  ⟨isAdmissibleParams_calibratedSIRParams, isAdmissibleSIRDParams_calibratedSIRDParams.2.1,
    fun _ ↦ le_rfl, isAdmissibleSIRDParams_calibratedSIRDParams.2.2.2⟩
/-- Sensitivity comparisons between calibrated SIRD parameters and lower-mortality/cost regimes. -/
theorem sird_sensitivity_param_comparisons (k : PopulationGroup) :
    lowMortalitySIRDParams.rho k < calibratedSIRDParams.rho k ∧
      zeroDeathCostSIRDParams.deathCost k < calibratedSIRDParams.deathCost k := by simp; norm_num

/-! ### 3. Controlled SIRD Generator, Aggregate `Z_t^k`, and Flows -/

section SIRDAggZ
variable (P : SIRDParams) (alphaI : PopulationGroup → ℝ → ℝ)
  (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRDState) (k : PopulationGroup)
/-- Weighted aggregate infected socialization `Z_t^k` for the SIRD model. -/
def sirdAggregateZ (t : ℝ) : ℝ := ∑ l, P.base.w k l * alphaI l t * p l t .I * P.base.m l
lemma sirdAggregateZ_def (t : ℝ) :
    sirdAggregateZ P alphaI p k t = ∑ l, P.base.w k l * alphaI l t * p l t .I * P.base.m l := by rfl
/-- Measurability of `t ↦ sirdAggregateZ P alphaI p k t`. -/
theorem measurable_sirdAggregateZ (hm_a : ∀ l, Measurable (alphaI l))
    (hm_p : ∀ l, Measurable (fun t ↦ p l t .I)) : Measurable (sirdAggregateZ P alphaI p k) :=
  Finset.measurable_sum _ fun l _ ↦
    (((measurable_const.mul (hm_a l)).mul (hm_p l)).mul measurable_const)
/-- Continuity of `t ↦ sirdAggregateZ P alphaI p k t` on `Icc 0 T`. -/
theorem continuousOn_sirdAggregateZ {T : ℝ} (hc_a : ∀ l, ContinuousOn (alphaI l) (Icc 0 T))
    (hc_p : ∀ l, ContinuousOn (p l) (Icc 0 T)) :
    ContinuousOn (sirdAggregateZ P alphaI p k) (Icc 0 T) :=
  continuousOn_finsetSum _ fun l _ ↦ ((continuousOn_const.mul (hc_a l)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) SIRDState.I).continuous.comp_continuousOn (hc_p l))).mul
    continuousOn_const
end SIRDAggZ

/-- Nonnegativity of `sirdAggregateZ`. -/
theorem sirdAggregateZ_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRDState}
    {k : PopulationGroup} {t : ℝ} (ha : ∀ l, 0 ≤ alphaI l t) (hp : ∀ l, 0 ≤ p l t .I) :
    0 ≤ sirdAggregateZ P alphaI p k t :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (hP.base_admissible.w_nonneg k l) (ha l)) (hp l)) (hP.base_admissible.m_nonneg l)
/-- Upper bound `sirdAggregateZ ≤ 1`. -/
theorem sirdAggregateZ_le_one {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRDState}
    {k : PopulationGroup} {t : ℝ} (ha : ∀ l, alphaI l t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ l, p l t ∈ ODE.massSimplex SIRDState 1) : sirdAggregateZ P alphaI p k t ≤ 1 := by
  rw [sirdAggregateZ_def, ← hP.base_admissible.sum_m_eq_one]; refine Finset.sum_le_sum fun l _ ↦ ?_
  have hw := (mul_le_mul (hP.base_admissible.w_le_one k l)
    (ha l).2 (ha l).1 zero_le_one).trans_eq (mul_one _)
  have hwp := (mul_le_mul hw (ODE.coord_le_of_mem_massSimplex (hp l) .I)
    ((hp l).1 .I) zero_le_one).trans_eq (mul_one _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hwp (hP.base_admissible.m_nonneg l)

section SIRDGeneratorDef
variable (P : SIRDParams) (k : PopulationGroup) (z alphaS nu : ℝ)
/-- Controlled four-compartment SIRD transition rate matrix for population group `k`. -/
def controlledSIRDGenerator : Matrix SIRDState SIRDState ℝ := fun e e' ↦ match e, e' with
  | .S, .S => -(P.base.beta k * alphaS * z + P.base.kappa k * nu)
  | .S, .I => P.base.beta k * alphaS * z | .S, .R => P.base.kappa k * nu | .S, .D => 0
  | .I, .S => 0 | .I, .I => -P.base.gamma k
  | .I, .R => (1 - P.rho k) * P.base.gamma k | .I, .D => P.rho k * P.base.gamma k
  | .R, .S => P.base.eta k | .R, .I => 0 | .R, .R => -P.base.eta k | .R, .D => 0 | .D, _ => 0
@[simp, grind =] theorem controlledSIRDGenerator_apply (e e' : SIRDState) :
    controlledSIRDGenerator P k z alphaS nu e e' = match e, e' with
      | .S, .S => -(P.base.beta k * alphaS * z + P.base.kappa k * nu)
      | .S, .I => P.base.beta k * alphaS * z | .S, .R => P.base.kappa k * nu | .S, .D => 0
      | .I, .S => 0 | .I, .I => -P.base.gamma k
      | .I, .R => (1 - P.rho k) * P.base.gamma k | .I, .D => P.rho k * P.base.gamma k
      | .R, .S => P.base.eta k | .R, .I => 0 | .R, .R => -P.base.eta k | .R, .D => 0
      | .D, _ => 0 := by rfl
/-- Total off-diagonal departure rate sum of `controlledSIRDGenerator`. -/
@[simp, grind =] theorem totalOffDiagRate_controlledSIRDGenerator :
    Matrix.totalOffDiagRate (controlledSIRDGenerator P k z alphaS nu) =
      P.base.beta k * alphaS * z + P.base.kappa k * nu + P.base.gamma k + P.base.eta k := by
  rw [Matrix.totalOffDiagRate_def, sum_SIRDState]
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_SIRDState,
    controlledSIRDGenerator_apply]; ring
end SIRDGeneratorDef

/-- `controlledSIRDGenerator` is a Markov generator for nonnegative inputs. -/
theorem isMarkovGenerator_controlledSIRDGenerator {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {z alphaS nu : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu) :
    (controlledSIRDGenerator P k z alphaS nu).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hb := hP.base_admissible.beta_nonneg k; have hk := hP.base_admissible.kappa_nonneg k
    have hg := hP.base_admissible.gamma_nonneg k; have he := hP.base_admissible.eta_nonneg k
    have hr := hP.rho_nonneg k; have h1r := hP.one_sub_rho_nonneg k
    cases i <;> cases j <;> simp only [controlledSIRDGenerator_apply] <;>
      first | exact absurd rfl hij | positivity
  · rw [sum_SIRDState]; cases i <;> simp; ring

section SIRDGeneratorPath
variable (P : SIRDParams) (k : PopulationGroup) (T : ℝ) (z alphaS nu : ℝ → ℝ)
/-- Time-dependent controlled SIRD generator path supported on `[0, T]`. -/
noncomputable def controlledSIRDGeneratorPath (t : ℝ) : Matrix SIRDState SIRDState ℝ :=
  if t ∈ Icc 0 T then controlledSIRDGenerator P k (z t) (alphaS t) (nu t) else 0
lemma controlledSIRDGeneratorPath_def (t : ℝ) : controlledSIRDGeneratorPath P k T z alphaS nu t =
    if t ∈ Icc 0 T then controlledSIRDGenerator P k (z t) (alphaS t) (nu t) else 0 := by rfl
@[simp, grind =] theorem controlledSIRDGeneratorPath_of_mem {t : ℝ} (ht : t ∈ Icc 0 T) :
    controlledSIRDGeneratorPath P k T z alphaS nu t =
      controlledSIRDGenerator P k (z t) (alphaS t) (nu t) :=
  controlledSIRDGeneratorPath_def P k T z alphaS nu t ▸ ite_eq_left ht
@[simp, grind =] theorem controlledSIRDGeneratorPath_of_notMem {t : ℝ} (ht : t ∉ Icc 0 T) :
    controlledSIRDGeneratorPath P k T z alphaS nu t = 0 :=
  controlledSIRDGeneratorPath_def P k T z alphaS nu t ▸ ite_eq_right ht
end SIRDGeneratorPath

private lemma isLocIntGenSIRD_of_offDiag {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {T : ℝ} {z alphaS nu : ℝ → ℝ} (hm_z : Measurable z)
    (hm_a : Measurable alphaS) (hm_nu : Measurable nu) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ alphaS t) (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t)
    (hint : IntegrableOn (fun t ↦ P.base.beta k * alphaS t * z t + P.base.kappa k * nu t +
      P.base.gamma k + P.base.eta k) (Icc 0 T)) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z alphaS nu) := by
  refine ⟨Measurable.ite measurableSet_Icc (measurable_pi_iff.mpr fun e ↦
    measurable_pi_iff.mpr fun e' ↦ by
      cases e <;> cases e' <;> simp only [controlledSIRDGenerator_apply] <;> measurability)
    measurable_const, fun t _ ↦ ?_, fun _ _ ↦ ?_⟩
  · by_cases ht : t ∈ Icc 0 T
    · rw [controlledSIRDGeneratorPath_of_mem P k T z alphaS nu ht]
      exact isMarkovGenerator_controlledSIRDGenerator hP k (hz_nn t ht) (ha_nn t ht) (hnu_nn t ht)
    · rw [controlledSIRDGeneratorPath_of_notMem P k T z alphaS nu ht]
      exact Matrix.isMarkovGenerator_zero
  · have hind : (fun t ↦
        Matrix.totalOffDiagRate (controlledSIRDGeneratorPath P k T z alphaS nu t)) =
        (Icc 0 T).indicator (fun t ↦ P.base.beta k * alphaS t * z t + P.base.kappa k * nu t +
          P.base.gamma k + P.base.eta k) := by ext t; by_cases ht : t ∈ Icc 0 T <;> simp [ht]
    rw [hind]; exact ((integrable_indicator_iff measurableSet_Icc).mpr hint).integrableOn

/-- `controlledSIRDGeneratorPath P k T z (alpha .S) nu` is a locally integrable Markov generator. -/
theorem isLocallyIntegrableGenerator_controlledSIRDGeneratorPath {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (k : PopulationGroup) {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hm_z : Measurable z)
    (hint_z : IntegrableOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hctrl : IsAdmissibleSIRControl T alpha nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu) := by
  have hint_az : IntegrableOn (fun t ↦ P.base.beta k * alpha .S t * z t) (Icc 0 T) := by
    refine (hint_z.const_mul (P.base.beta k)).mono'
      (((measurable_const.mul (hctrl.1 .S)).mul hm_z).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k),
      abs_of_nonneg (hctrl.2.1 .S t ht).1, abs_of_nonneg (hz_nn t ht)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hP.base_admissible.beta_nonneg k) (hctrl.2.1 .S t ht).2)
      (hz_nn t ht)
  exact isLocIntGenSIRD_of_offDiag hP k hm_z (hctrl.1 .S) hctrl.2.2.1
    hz_nn (fun _ ht ↦ (hctrl.2.1 .S _ ht).1) hctrl.2.2.2.1
    (((hint_az.add (hctrl.integrableOn_nu.const_mul (P.base.kappa k))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))

section SIRDDriftDef
variable (P : SIRDParams) (k : PopulationGroup) (z alphaS nu : ℝ)
  (p : EuclideanSpace ℝ SIRDState)
/-- Controlled Kolmogorov forward drift `(dp/dt)(S, I, R, D)` for group `k`. -/
def controlledSIRDDrift : EuclideanSpace ℝ SIRDState := WithLp.toLp 2 fun e ↦ match e with
  | .S => -(P.base.beta k * alphaS * z) * p .S - P.base.kappa k * nu * p .S + P.base.eta k * p .R
  | .I => P.base.beta k * alphaS * z * p .S - P.base.gamma k * p .I
  | .R => (1 - P.rho k) * P.base.gamma k * p .I + P.base.kappa k * nu * p .S - P.base.eta k * p .R
  | .D => P.rho k * P.base.gamma k * p .I
@[simp, grind =] theorem controlledSIRDDrift_apply (e : SIRDState) :
    controlledSIRDDrift P k z alphaS nu p e = match e with
      | .S => -(P.base.beta k * alphaS * z) * p .S - P.base.kappa k * nu * p .S +
          P.base.eta k * p .R
      | .I => P.base.beta k * alphaS * z * p .S - P.base.gamma k * p .I
      | .R => (1 - P.rho k) * P.base.gamma k * p .I + P.base.kappa k * nu * p .S -
          P.base.eta k * p .R
      | .D => P.rho k * P.base.gamma k * p .I := by rfl
end SIRDDriftDef

private lemma controlledSIRDDrift_eq_offDiag (P : SIRDParams) (k : PopulationGroup)
    {z alphaS nu : ℝ} (hQ : (controlledSIRDGenerator P k z alphaS nu).IsMarkovGenerator)
    (p : EuclideanSpace ℝ SIRDState) : controlledSIRDDrift P k z alphaS nu p =
      WithLp.toLp 2 (fun e ↦ (∑ j ∈ Finset.univ.erase e,
        p j * controlledSIRDGenerator P k z alphaS nu j e) -
          p e * ∑ j ∈ Finset.univ.erase e, controlledSIRDGenerator P k z alphaS nu e j) := by
  ext e; have hbal := Matrix.kolmogorovDrift_apply_eq_offDiag (G := fun _ ↦
    controlledSIRDGenerator P k z alphaS nu) (η := p) hQ e
  rw [Matrix.kolmogorovDrift_apply] at hbal
  change controlledSIRDDrift P k z alphaS nu p e = _; dsimp only [PiLp.toLp_apply]; rw [← hbal]
  rw [sum_SIRDState]; cases e <;> simp <;> ring

section SIRDFlows
variable (P : SIRDParams) (k : PopulationGroup) (T : ℝ) (z alphaS nu : ℝ → ℝ)
/-- Representative-agent SIRD state distribution flow `t ↦ p_t^k`. -/
noncomputable def sirdStateFlow (p0 : EuclideanSpace ℝ SIRDState) (t : ℝ) :
    EuclideanSpace ℝ SIRDState :=
  Matrix.markovFlow (controlledSIRDGeneratorPath P k T z alphaS nu) p0 t
lemma sirdStateFlow_def (p0 : EuclideanSpace ℝ SIRDState) (t : ℝ) :
    sirdStateFlow P k T z alphaS nu p0 t =
      Matrix.markovFlow (controlledSIRDGeneratorPath P k T z alphaS nu) p0 t := by rfl
/-- Initial condition `sirdStateFlow ... p0 0 = p0`. -/
@[simp, grind =] theorem sirdStateFlow_zero (p0 : EuclideanSpace ℝ SIRDState) :
    sirdStateFlow P k T z alphaS nu p0 0 = p0 := by rw [sirdStateFlow_def, Matrix.markovFlow_zero]
/-- Conditional SIRD state distribution flow at time `s` given state `e` at time `t`. -/
noncomputable def sirdStateFlowFrom (t : ℝ) (e : SIRDState) (s : ℝ) : EuclideanSpace ℝ SIRDState :=
  WithLp.toLp 2 fun e' ↦ ∑ i, sirdBasisVec e i *
    Matrix.markovEvolution (controlledSIRDGeneratorPath P k T z alphaS nu) t s i e'
lemma sirdStateFlowFrom_def (t : ℝ) (e : SIRDState) (s : ℝ) :
    sirdStateFlowFrom P k T z alphaS nu t e s = WithLp.toLp 2 fun e' ↦ ∑ i, sirdBasisVec e i *
      Matrix.markovEvolution (controlledSIRDGeneratorPath P k T z alphaS nu) t s i e' := by rfl
@[simp, grind =] theorem sirdStateFlowFrom_apply (t : ℝ) (e : SIRDState) (s : ℝ) (e' : SIRDState) :
    sirdStateFlowFrom P k T z alphaS nu t e s e' =
      Matrix.markovEvolution (controlledSIRDGeneratorPath P k T z alphaS nu) t s e e' := by
  rw [sirdStateFlowFrom_def]; change ∑ i, sirdBasisVec e i *
    Matrix.markovEvolution (controlledSIRDGeneratorPath P k T z alphaS nu) t s i e' = _
  rw [Finset.sum_eq_single e (fun i _ hie ↦ by simp [hie]) (by simp)]; simp
@[simp, grind =] theorem sirdStateFlowFrom_self (t : ℝ) (e : SIRDState) :
    sirdStateFlowFrom P k T z alphaS nu t e t = sirdBasisVec e := by
  ext e'; simp [Matrix.one_apply, eq_comm]
/-- Decomposing `sirdStateFlow` into conditional flows `sirdStateFlowFrom` from time `0`. -/
theorem sirdStateFlow_eq_sum_sirdStateFlowFrom (p0 : EuclideanSpace ℝ SIRDState) (s : ℝ) :
    sirdStateFlow P k T z alphaS nu p0 s =
      ∑ e : SIRDState, p0 e • sirdStateFlowFrom P k T z alphaS nu 0 e s := by
  ext e'; simp [sirdStateFlow_def, Matrix.markovFlow_apply]
end SIRDFlows

private def evalSIRDRowCLM (e : SIRDState) :
    Matrix SIRDState SIRDState ℝ →L[ℝ] EuclideanSpace ℝ SIRDState where
  toFun M := WithLp.toLp 2 fun e' ↦ ∑ i, sirdBasisVec e i * M i e'
  map_add' _ _ := by ext e'; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext e'; simp [mul_left_comm]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e' ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply_apply i e'))

section SIRDFlowProps
variable {P : SIRDParams} {k : PopulationGroup} {T : ℝ} {z alphaS nu : ℝ → ℝ}
  (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z alphaS nu))
include hgen
/-- Simplex invariance of `sirdStateFlow` for `0 ≤ t`. -/
theorem sirdStateFlow_mem_simplex {p0 : EuclideanSpace ℝ SIRDState}
    (hp0 : p0 ∈ ODE.massSimplex SIRDState 1) {t : ℝ} (ht : 0 ≤ t) :
    sirdStateFlow P k T z alphaS nu p0 t ∈ ODE.massSimplex SIRDState 1 :=
  Matrix.markovFlow_mem_simplex hgen hp0 ht
/-- Simplex invariance of `sirdStateFlowFrom` for `0 ≤ t ≤ s`. -/
theorem sirdStateFlowFrom_mem_massSimplex {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (e : SIRDState) :
    sirdStateFlowFrom P k T z alphaS nu t e s ∈ ODE.massSimplex SIRDState 1 :=
  have hstoc := Matrix.isStochasticMatrix_markovEvolution hgen ht hts
  ⟨fun e' ↦ sirdStateFlowFrom_apply P k T z alphaS nu t e s e' ▸ hstoc.nonneg e e',
    by simp only [sirdStateFlowFrom_apply]; exact hstoc.row_sum e⟩
/-- Continuity of `sirdStateFlow` on `Icc 0 T` when `0 ≤ T`. -/
theorem continuousOn_sirdStateFlow (p0 : EuclideanSpace ℝ SIRDState) (hT : 0 ≤ T) :
    ContinuousOn (sirdStateFlow P k T z alphaS nu p0) (Icc 0 T) :=
  Matrix.continuousOn_markovFlow hgen p0 hT
/-- Continuity of `s ↦ sirdStateFlowFrom ... t e s` on `Icc t T` when `0 ≤ t ≤ T`. -/
theorem continuousOn_sirdStateFlowFrom {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRDState) :
    ContinuousOn (sirdStateFlowFrom P k T z alphaS nu t e) (Icc t T) :=
  (evalSIRDRowCLM e).continuous.comp_continuousOn (Matrix.continuousOn_markovEvolution hgen ht htT)
/-- Absolute continuity of `sirdStateFlow` on `Icc 0 T` when `0 ≤ T`. -/
theorem absolutelyContinuousOnInterval_sirdStateFlow (p0 : EuclideanSpace ℝ SIRDState)
    (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (sirdStateFlow P k T z alphaS nu p0) 0 T :=
  Matrix.absolutelyContinuousOnInterval_markovFlow hgen p0 hT
/-- Almost-everywhere vector Kolmogorov forward ODE for `sirdStateFlow` on `[0, T]`. -/
theorem ae_hasDerivAt_sirdStateFlow (p0 : EuclideanSpace ℝ SIRDState) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (sirdStateFlow P k T z alphaS nu p0)
      (controlledSIRDDrift P k (z t) (alphaS t) (nu t)
        (sirdStateFlow P k T z alphaS nu p0 t)) t := by
  filter_upwards [Matrix.ae_hasDerivAt_markovFlow hgen p0 hT,
    ae_restrict_mem measurableSet_Icc] with t hdt ht
  have hQ := hgen.isMarkovGenerator ht.1
  rw [controlledSIRDGeneratorPath_of_mem P k T z alphaS nu ht] at hQ
  refine hdt.congr_deriv ?_; rw [controlledSIRDDrift_eq_offDiag P k hQ]
  simp only [sirdStateFlow_def, controlledSIRDGeneratorPath_of_mem P k T z alphaS nu ht]
/-- Carathéodory uniqueness for `sirdStateFlow` among AC solutions on `[0, T]`. -/
theorem eqOn_sirdStateFlow_of_ac {p0 : EuclideanSpace ℝ SIRDState}
    {q : ℝ → EuclideanSpace ℝ SIRDState} (hT : 0 ≤ T) (hq_ac : AbsolutelyContinuousOnInterval q 0 T)
    (hq0 : q 0 = p0) (hq_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt q
      (controlledSIRDDrift P k (z t) (alphaS t) (nu t) (q t)) t) :
    EqOn q (sirdStateFlow P k T z alphaS nu p0) (Icc 0 T) := by
  refine Matrix.eqOn_markovFlow_of_ac hgen hT hq_ac hq0 ?_
  filter_upwards [hq_deriv, ae_restrict_mem measurableSet_Icc] with t hdt ht
  refine hdt.congr_deriv ?_; rw [controlledSIRDGeneratorPath_of_mem P k T z alphaS nu ht]
  ext e; change _ = ∑ j, q t j * controlledSIRDGenerator P k (z t) (alphaS t) (nu t) j e
  rw [sum_SIRDState]; cases e <;> simp <;> ring
/-- Monotonicity of deceased compartment mass along `sirdStateFlow` for `0 ≤ s ≤ t ≤ T`. -/
theorem sirdStateFlow_D_mono (hP : IsAdmissibleSIRDParams P) {p0 : EuclideanSpace ℝ SIRDState}
    (hp0 : ∀ e, 0 ≤ p0 e) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    sirdStateFlow P k T z alphaS nu p0 s .D ≤ sirdStateFlow P k T z alphaS nu p0 t .D := by
  have hT := hs.trans (hst.trans htT)
  have hpD_ac := ((EuclideanSpace.proj (𝕜 := ℝ)
    SIRDState.D).lipschitzWith.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_sirdStateFlow hgen p0 hT)).mono
    (by rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc hs htT)
  have hae : ∀ᵐ r ∂volume.restrict (Icc s t),
      0 ≤ deriv (fun r ↦ sirdStateFlow P k T z alphaS nu p0 r .D) r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs htT)
        (ae_hasDerivAt_sirdStateFlow hgen p0 hT), ae_restrict_mem measurableSet_Icc] with r hdr hr
    have hdrD : HasDerivAt (fun u ↦ sirdStateFlow P k T z alphaS nu p0 u .D)
        (controlledSIRDDrift P k (z r) (alphaS r) (nu r)
          (sirdStateFlow P k T z alphaS nu p0 r) .D) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) SIRDState.D).hasFDerivAt.comp_hasDerivAt r hdr
    rw [hdrD.deriv, controlledSIRDDrift_apply]; dsimp only
    rw [sirdStateFlow_def, Matrix.markovFlow_apply]
    exact mul_nonneg (mul_nonneg (hP.rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp0 i)
        ((Matrix.isStochasticMatrix_markovEvolution hgen le_rfl (hs.trans hr.1)).nonneg i .I))
  have hdiff := intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
    hpD_ac.intervalIntegrable_deriv hae
  rw [intervalIntegral.integral_zero, hpD_ac.integral_deriv_eq_sub] at hdiff
  change 0 ≤ sirdStateFlow P k T z alphaS nu p0 t .D -
    sirdStateFlow P k T z alphaS nu p0 s .D at hdiff; linarith
end SIRDFlowProps

/-- Classical everywhere-differentiable forward Kolmogorov ODE on `Ioo 0 T` for `sirdStateFlow`. -/
theorem hasDerivAt_sirdStateFlow_of_continuousOn {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {T : ℝ} {z alphaS nu : ℝ → ℝ} (hm_z : Measurable z)
    (hc_z : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) (hm_a : Measurable alphaS)
    (hc_a : ContinuousOn alphaS (Icc 0 T)) (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ alphaS t)
    (hm_nu : Measurable nu) (hc_nu : ContinuousOn nu (Icc 0 T)) (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t)
    (p0 : EuclideanSpace ℝ SIRDState) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (sirdStateFlow P k T z alphaS nu p0) (controlledSIRDDrift P k (z t) (alphaS t) (nu t)
      (sirdStateFlow P k T z alphaS nu p0 t)) t := by
  have hT := ht.1.le.trans ht.2.le
  have hgen := isLocIntGenSIRD_of_offDiag hP k hm_z hm_a hm_nu hz_nn ha_nn hnu_nn
    (((((continuousOn_const.mul hc_a).mul hc_z).add (continuousOn_const.mul hc_nu)).add
      continuousOn_const).add continuousOn_const).integrableOn_Icc
  let p := sirdStateFlow P k T z alphaS nu p0
  have hp_e (e : SIRDState) : ContinuousOn (fun u ↦ p u e) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
      (continuousOn_sirdStateFlow hgen p0 hT)
  let F : ℝ → EuclideanSpace ℝ SIRDState :=
    fun u ↦ controlledSIRDDrift P k (z u) (alphaS u) (nu u) (p u)
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (PiLp.continuous_toLp 2 (fun _ : SIRDState ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun e ↦ by
        cases e
        · exact ((((continuousOn_const.mul hc_a).mul hc_z).neg.mul (hp_e .S)).sub
            ((continuousOn_const.mul hc_nu).mul (hp_e .S))).add (continuousOn_const.mul (hp_e .R))
        · exact (((continuousOn_const.mul hc_a).mul hc_z).mul (hp_e .S)).sub
            (continuousOn_const.mul (hp_e .I))
        · exact ((continuousOn_const.mul (hp_e .I)).add
            ((continuousOn_const.mul hc_nu).mul (hp_e .S))).sub (continuousOn_const.mul (hp_e .R))
        · exact continuousOn_const.mul (hp_e .I))
  have hp_eq : ∀ s ∈ Icc 0 T, p s = p0 + ∫ u in (0 : ℝ)..s, F u := fun s hs ↦ by
    rw [show p s = Matrix.markovFlow (controlledSIRDGeneratorPath P k T z alphaS nu) p0 s from rfl,
      Matrix.markovFlow_eq_add_integral hgen p0 hs.1]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have huT := Icc_subset_Icc_right hs.2 (uIcc_of_le hs.1 ▸ hu)
    have hQ := hgen.isMarkovGenerator huT.1
    rw [controlledSIRDGeneratorPath_of_mem P k T z alphaS nu huT] at hQ ⊢
    exact (controlledSIRDDrift_eq_offDiag P k hQ (p u)).symm
  exact (intervalIntegral.integral_hasDerivAt_right
    ((hF_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hF_cont.aestronglyMeasurable measurableSet_Icc⟩
    (hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add p0 |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hp_eq)

/-! ### 4. Objectives with Terminal Mortality Cost and Mean-Field Nash Equilibria -/

/-- Instantaneous SIRD running cost matching `runningCost` on `S, I, R` and vanishing on `D`. -/
def sirdRunningCost (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t : ℝ) (e : SIRDState) (a nu : ℝ) : ℝ := match e with
  | .S => runningCost P.base lam k t .S a nu | .I => runningCost P.base lam k t .I a nu
  | .R => runningCost P.base lam k t .R a nu | .D => 0
@[simp, grind =] theorem sirdRunningCost_apply (P : SIRDParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (t : ℝ) (e : SIRDState)
    (a nu : ℝ) : sirdRunningCost P lam k t e a nu = match e with
      | .S => runningCost P.base lam k t .S a nu | .I => runningCost P.base lam k t .I a nu
      | .R => runningCost P.base lam k t .R a nu | .D => 0 := by rfl

/-- Nonnegativity of `sirdRunningCost` under `IsAdmissibleSIRDParams P`. -/
theorem sirdRunningCost_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup) (t : ℝ) (e : SIRDState)
    (a nu : ℝ) : 0 ≤ sirdRunningCost P lam k t e a nu := by
  cases e <;> [exact runningCost_nonneg hP.base_admissible lam k t .S a nu;
    exact runningCost_nonneg hP.base_admissible lam k t .I a nu;
    exact runningCost_nonneg hP.base_admissible lam k t .R a nu; exact le_rfl]

/-- Evaluate a Markovian socialization policy `alpha : SIRState → ℝ → ℝ` on `SIRDState`. -/
def sirdSocializationAt (alpha : SIRState → ℝ → ℝ) (e : SIRDState) (s : ℝ) : ℝ :=
  match e with | .S => alpha .S s | .I => alpha .I s | .R => alpha .R s | .D => 0
@[simp, grind =] theorem sirdSocializationAt_apply (alpha : SIRState → ℝ → ℝ) (e : SIRDState)
    (s : ℝ) : sirdSocializationAt alpha e s =
      match e with | .S => alpha .S s | .I => alpha .I s | .R => alpha .R s | .D => 0 := by rfl

section SIRDCostDefs
variable (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
  (T : ℝ) (z : ℝ → ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ)
/-- Expected SIRD cost on `[t, T]` from `(t, e)` including terminal cost `P.deathCost k * p_T(D)`.
-/
noncomputable def sirdExpectedCostFrom (t : ℝ) (e : SIRDState) : ℝ :=
  (∫ s in t..T, ∑ e', sirdStateFlowFrom P k T z (alpha .S) nu t e s e' *
    sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s)) +
    sirdStateFlowFrom P k T z (alpha .S) nu t e T .D * P.deathCost k
lemma sirdExpectedCostFrom_def (t : ℝ) (e : SIRDState) :
    sirdExpectedCostFrom P lam k T z alpha nu t e =
      (∫ s in t..T, ∑ e', sirdStateFlowFrom P k T z (alpha .S) nu t e s e' *
        sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s)) +
        sirdStateFlowFrom P k T z (alpha .S) nu t e T .D * P.deathCost k := by rfl
/-- Total expected SIRD cost `J^k(alpha, nu; z)` on `[0, T]` starting from `P.p0SIRD k`. -/
noncomputable def sirdExpectedCost : ℝ :=
  (∫ s in (0 : ℝ)..T, ∑ e, sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) s e *
    sirdRunningCost P lam k s e (sirdSocializationAt alpha e s) (nu s)) +
    sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) T .D * P.deathCost k
lemma sirdExpectedCost_def : sirdExpectedCost P lam k T z alpha nu =
    (∫ s in (0 : ℝ)..T, ∑ e, sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) s e *
      sirdRunningCost P lam k s e (sirdSocializationAt alpha e s) (nu s)) +
      sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) T .D * P.deathCost k := by rfl
/-- Terminal SIRD cost value at `t = T` equals `P.deathCost k` at `e = .D` and `0` otherwise. -/
@[simp, grind =] theorem sirdExpectedCostFrom_T (e : SIRDState) :
    sirdExpectedCostFrom P lam k T z alpha nu T e = if e = .D then P.deathCost k else 0 := by
  rw [sirdExpectedCostFrom_def, intervalIntegral.integral_same, zero_add, sirdStateFlowFrom_self,
    sirdBasisVec_apply]; cases e <;> simp
end SIRDCostDefs

private lemma integrableOn_sird_cost_sir {P : SIRDParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {k : PopulationGroup} {a b T : ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ SIRDState}
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (hlam : ∀ e', ContinuousOn (lam k e') (Icc 0 T))
    (hctrl : IsAdmissibleSIRControl T alpha nu) (hq : ContinuousOn q (Icc a b)) (e : SIRState) :
    IntegrableOn (fun s ↦ q s (sirToSIRD e) *
      runningCost P.base lam k s e (alpha e s) (nu s)) (Icc a b) := by
  have hsub := Icc_subset_Icc ha0 hbT
  have hdes : ContinuousOn (desiredSocialization P.base lam k e) (Icc a b) := by
    rcases hk : k.authority with _ | _
    · exact ((hlam e).mono hsub).congr fun t _ ↦ desiredSocialization_follower P.base lam hk e t
    · cases e
      · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_S P.base lam hk t
      · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_I P.base lam hk t
      · exact continuousOn_const.congr fun t _ ↦ desiredSocialization_indifferent_R P.base lam hk t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdes
  have hsq : IntegrableOn (fun s ↦ (desiredSocialization P.base lam k e s - alpha e s) ^ 2)
      (Icc a b) := by
    refine (integrableOn_const (C := (max M 0 + 1) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (((hdes.aestronglyMeasurable measurableSet_Icc).sub
        (hctrl.1 e).aestronglyMeasurable).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : |desiredSocialization P.base lam k e s| ≤ max M 0 := by
      have hb := hM s hs; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M 0)
    have h2 : |alpha e s| ≤ 1 := by
      simpa only [abs_of_nonneg (hctrl.2.1 e s (hsub hs)).1] using (hctrl.2.1 e s (hsub hs)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2
  have hrc : IntegrableOn (fun s ↦ runningCost P.base lam k s e (alpha e s) (nu s)) (Icc a b) := by
    cases e
    · simp only [runningCost_S]
      exact (hsq.const_mul (P.base.cLam k)).add
        ((hctrl.2.2.2.2.mono_set hsub).const_mul (P.base.cNu k))
    · simp only [runningCost_I]; exact hsq.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    · simp only [runningCost_R]; exact hsq
  have hqe := (EuclideanSpace.proj (𝕜 := ℝ) (sirToSIRD e)).continuous.comp_continuousOn hq
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hqe
  refine (hrc.norm.const_mul (max Q 0)).mono'
    ((hqe.aestronglyMeasurable measurableSet_Icc).mul hrc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hQ s hs).trans (le_max_left Q 0)) (norm_nonneg _)

private lemma integrableOn_sird_cost_term {P : SIRDParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {k : PopulationGroup} {a b T : ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ SIRDState}
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (hlam : ∀ e', ContinuousOn (lam k e') (Icc 0 T))
    (hctrl : IsAdmissibleSIRControl T alpha nu) (hq : ContinuousOn q (Icc a b)) :
    IntegrableOn (fun s ↦ ∑ e', q s e' *
      sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s)) (Icc a b) :=
  integrable_finsetSum _ fun e' _ ↦ by
    cases e' <;> [exact integrableOn_sird_cost_sir ha0 hbT hlam hctrl hq .S;
      exact integrableOn_sird_cost_sir ha0 hbT hlam hctrl hq .I;
      exact integrableOn_sird_cost_sir ha0 hbT hlam hctrl hq .R; simp]

section SIRDCostProps
variable (P : SIRDParams) {lam : PopulationGroup → SIRState → ℝ → ℝ} (k : PopulationGroup)
  {T : ℝ} {z : ℝ → ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
/-- Integrability of the `sirdExpectedCostFrom` running integrand on `Icc t T`. -/
theorem integrableOn_sirdExpectedCostFrom_integrand
    (hlam : ∀ e', ContinuousOn (lam k e') (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (e : SIRDState) : IntegrableOn (fun s ↦ ∑ e', sirdStateFlowFrom P k T z (alpha .S) nu t e s e' *
      sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s)) (Icc t T) :=
  integrableOn_sird_cost_term ht le_rfl hlam hctrl (continuousOn_sirdStateFlowFrom hgen ht htT e)

/-- Integrability of the `sirdExpectedCost` running integrand on `Icc 0 T`. -/
theorem integrableOn_sirdExpectedCost_integrand (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu) : IntegrableOn (fun s ↦ ∑ e,
      sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) s e *
        sirdRunningCost P lam k s e (sirdSocializationAt alpha e s) (nu s)) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · exact integrableOn_sird_cost_term le_rfl le_rfl hlam hctrl
      (continuousOn_sirdStateFlow hgen (P.p0SIRD k) hT)
  · rw [Icc_eq_empty (not_le.mp hT).not_ge]; exact integrableOn_empty

/-- Linearity decomposition of `sirdExpectedCost` in terms of `sirdExpectedCostFrom` at `t = 0`. -/
theorem sirdExpectedCost_eq_sum_sirdExpectedCostFrom (hT : 0 ≤ T)
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu) : sirdExpectedCost P lam k T z alpha nu =
      ∑ e, P.p0SIRD k e * sirdExpectedCostFrom P lam k T z alpha nu 0 e := by
  have hint_e (e : SIRDState) := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (integrableOn_sirdExpectedCostFrom_integrand P k hlam hgen hctrl le_rfl hT e)
  have hinner : (fun s ↦ ∑ e', sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) s e' *
      sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s)) =
      fun s ↦ ∑ e, P.p0SIRD k e * ∑ e', sirdStateFlowFrom P k T z (alpha .S) nu 0 e s e' *
        sirdRunningCost P lam k s e' (sirdSocializationAt alpha e' s) (nu s) := by
    ext s; simp_rw [show ∀ e', sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) s e' =
      ∑ e, P.p0SIRD k e * sirdStateFlowFrom P k T z (alpha .S) nu 0 e s e' from fun _ ↦ by
        simp [sirdStateFlow_eq_sum_sirdStateFlowFrom], Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [sirdExpectedCost_def, hinner,
    intervalIntegral.integral_finsetSum fun e _ ↦ (hint_e e).const_mul (P.p0SIRD k e),
    show sirdStateFlow P k T z (alpha .S) nu (P.p0SIRD k) T .D * P.deathCost k =
      ∑ e, P.p0SIRD k e * (sirdStateFlowFrom P k T z (alpha .S) nu 0 e T .D * P.deathCost k) by
        rw [sirdStateFlow_def, Matrix.markovFlow_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [sirdStateFlowFrom_apply, mul_assoc],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_const_mul, sirdExpectedCostFrom_def, mul_add]
end SIRDCostProps

/-- Nonnegativity of `sirdExpectedCostFrom` for `0 ≤ t ≤ T`. -/
theorem sirdExpectedCostFrom_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup} {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRDState) :
    0 ≤ sirdExpectedCostFrom P lam k T z alpha nu t e :=
  add_nonneg (intervalIntegral.integral_nonneg htT fun s hs ↦ Finset.sum_nonneg fun e' _ ↦
    mul_nonneg ((sirdStateFlowFrom_mem_massSimplex hgen ht hs.1 e).1 e')
      (sirdRunningCost_nonneg hP lam k s e' (sirdSocializationAt alpha e' s) (nu s)))
    (mul_nonneg ((sirdStateFlowFrom_mem_massSimplex hgen ht htT e).1 .D) (hP.deathCost_nonneg k))

/-- Nonnegativity of `sirdExpectedCost` for `0 ≤ T`. -/
theorem sirdExpectedCost_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup} {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (alpha .S) nu))
    (hT : 0 ≤ T) : 0 ≤ sirdExpectedCost P lam k T z alpha nu :=
  add_nonneg (intervalIntegral.integral_nonneg hT fun s hs ↦ Finset.sum_nonneg fun e _ ↦
    mul_nonneg ((sirdStateFlow_mem_simplex hgen (hP.p0SIRD_mem k) hs.1).1 e)
      (sirdRunningCost_nonneg hP lam k s e (sirdSocializationAt alpha e s) (nu s)))
    (mul_nonneg ((sirdStateFlow_mem_simplex hgen (hP.p0SIRD_mem k) hT).1 .D)
      (hP.deathCost_nonneg k))

section SIRDEquilibrium
variable (P : SIRDParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
/-- Best-response optimality for group `k` against `z` over admissible SIRD controls. -/
def IsSIRDBestResponseControl (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  IsAdmissibleSIRControl T alpha nu ∧ ∀ alpha' nu', IsAdmissibleSIRControl T alpha' nu' →
    sirdExpectedCost P lam k T z alpha nu ≤ sirdExpectedCost P lam k T z alpha' nu'
@[simp, grind =] theorem isSIRDBestResponseControl_iff (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : IsSIRDBestResponseControl P lam k T z alpha nu ↔
      IsAdmissibleSIRControl T alpha nu ∧ ∀ alpha' nu', IsAdmissibleSIRControl T alpha' nu' →
        sirdExpectedCost P lam k T z alpha nu ≤ sirdExpectedCost P lam k T z alpha' nu' := by rfl
/-- Bounded best-response optimality for group `k` against `z` over `V`-bounded controls. -/
def IsBoundedSIRDBestResponseControl (k : PopulationGroup) (T V : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  IsBoundedSIRControl T V alpha nu ∧ ∀ alpha' nu', IsBoundedSIRControl T V alpha' nu' →
    sirdExpectedCost P lam k T z alpha nu ≤ sirdExpectedCost P lam k T z alpha' nu'
@[simp, grind =] theorem isBoundedSIRDBestResponseControl_iff (k : PopulationGroup) (T V : ℝ)
    (z : ℝ → ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) :
    IsBoundedSIRDBestResponseControl P lam k T V z alpha nu ↔
      IsBoundedSIRControl T V alpha nu ∧ ∀ alpha' nu', IsBoundedSIRControl T V alpha' nu' →
        sirdExpectedCost P lam k T z alpha nu ≤ sirdExpectedCost P lam k T z alpha' nu' := by rfl
/-- Multi-population SIRD mean-field Nash equilibrium `(alpha, nu)` with consistent `z`. -/
def IsSIRDMFGNashEquilibrium (T : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, IsSIRDBestResponseControl P lam k T (z k) (alpha k) (nu k)) ∧
  ∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ alpha l .I s)
    (fun l ↦ sirdStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0SIRD l)) k t
@[simp, grind =] theorem isSIRDMFGNashEquilibrium_iff (T : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) :
    IsSIRDMFGNashEquilibrium P lam T z alpha nu ↔
      (∀ k, IsSIRDBestResponseControl P lam k T (z k) (alpha k) (nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ alpha l .I s)
        (fun l ↦ sirdStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0SIRD l)) k t := by rfl
/-- Bounded multi-population SIRD mean-field Nash equilibrium `(alpha, nu)` with bound `V`. -/
def IsBoundedSIRDMFGNashEquilibrium (T V : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, IsBoundedSIRDBestResponseControl P lam k T V (z k) (alpha k) (nu k)) ∧
  ∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ alpha l .I s)
    (fun l ↦ sirdStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0SIRD l)) k t
@[simp, grind =] theorem isBoundedSIRDMFGNashEquilibrium_iff (T V : ℝ)
    (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
    (nu : PopulationGroup → ℝ → ℝ) : IsBoundedSIRDMFGNashEquilibrium P lam T V z alpha nu ↔
      (∀ k, IsBoundedSIRDBestResponseControl P lam k T V (z k) (alpha k) (nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ alpha l .I s)
        (fun l ↦ sirdStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0SIRD l)) k t := by rfl
/-- Bridge between `IsBoundedSIRDBestResponseControl` and `GameTheory.IsBestResponseOn`. -/
theorem isBoundedSIRDBestResponseControl_iff_isBestResponseOn (k : PopulationGroup) (T V : ℝ)
    (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
    (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedSIRDBestResponseControl P lam k T V (z k) (alpha k) (nu k) ↔
      GameTheory.IsBestResponseOn (fun _ : PopulationGroup ↦
          {c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) | IsBoundedSIRControl T V c.1 c.2})
        (fun j x ↦ -sirdExpectedCost P lam j T (z j) (x j).1 (x j).2)
        k (fun l ↦ (alpha l, nu l)) (alpha k, nu k) := by
  rw [isBoundedSIRDBestResponseControl_iff, GameTheory.isBestResponseOn_iff]
  simp only [Set.mem_ofPred_eq, Function.update_self, neg_le_neg_iff]
  exact ⟨fun ⟨hmem, hopt⟩ ↦ ⟨hmem, fun c hc ↦ hopt c.1 c.2 hc⟩,
    fun ⟨hmem, hopt⟩ ↦ ⟨hmem, fun a' n' h' ↦ hopt (a', n') h'⟩⟩
/-- Direct bridge between `IsBoundedSIRDMFGNashEquilibrium` and `GameTheory.IsNashEquilibriumOn`
together with the `z` fixed-point law. -/
theorem isBoundedSIRDMFGNashEquilibrium_iff_isNashEquilibriumOn (T V : ℝ)
    (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
    (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedSIRDMFGNashEquilibrium P lam T V z alpha nu ↔
      GameTheory.IsNashEquilibriumOn (fun _ : PopulationGroup ↦
          {c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) | IsBoundedSIRControl T V c.1 c.2})
        (fun k x ↦ -sirdExpectedCost P lam k T (z k) (x k).1 (x k).2)
        (fun k ↦ (alpha k, nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ alpha l .I s)
        (fun l ↦ sirdStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0SIRD l)) k t := by
  rw [isBoundedSIRDMFGNashEquilibrium_iff,
    GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact and_congr_left fun _ ↦ forall_congr' fun k ↦
    isBoundedSIRDBestResponseControl_iff_isBestResponseOn P lam k T V z alpha nu
end SIRDEquilibrium

/-- Unbounded SIRD mean-field Nash equilibria whose controls are `V`-bounded are bounded
equilibria. -/
theorem IsSIRDMFGNashEquilibrium.toBounded {P : SIRDParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T V : ℝ} {z : PopulationGroup → ℝ → ℝ}
    {alpha : PopulationGroup → SIRState → ℝ → ℝ} {nu : PopulationGroup → ℝ → ℝ}
    (h : IsSIRDMFGNashEquilibrium P lam T z alpha nu)
    (hbdd : ∀ k, IsBoundedSIRControl T V (alpha k) (nu k)) :
    IsBoundedSIRDMFGNashEquilibrium P lam T V z alpha nu :=
  ⟨fun k ↦ ⟨hbdd k, fun alpha' nu' h' ↦ (h.1 k).2 alpha' nu' h'.toAdmissible⟩, h.2⟩

end Papers.arxiv_2512_23188
