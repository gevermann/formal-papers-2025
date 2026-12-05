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

public import Papers.arxiv_2512_23188.EpidemicTypes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled CTMC Dynamics, Aggregate Infection Pressure, and Expected Cost

Admissible and vaccination-bounded Markovian controls, weighted aggregate infected socialization
`Z_t^k` and its finite-population derivation, controlled SIR generator `\label{eq:q_matrix_sir}`,
representative-agent flows and Kolmogorov forward ODE (`\eqref{eq:FBODE}`), conditional flows, and
expected cost functionals (`\eqref{eq:obj_follow}`, `\eqref{eq:obj_indiff}`, `u_t^k(e)`) from
Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı,
*Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease
Control* (`arXiv:2512.23188`).

## Main declarations

* `IsAdmissibleSIRControl`, `IsBoundedSIRControl`, `IsBoundedSIRControl.toAdmissible`,
  `isBoundedSIRControl_of_continuousOn`: admissible `L²` and bounded Markovian SIR controls.
* `aggregateInfectedSocialization`, `finitePopInfectionPressure`,
  `finitePopInfectionPressure_eq_aggregateInfectedSocialization`: infection pressure `Z_t^k` and
  finite-population consistency.
* `controlledSIRGenerator`, `isMarkovGenerator_controlledSIRGenerator`,
  `controlledSIRGeneratorPath`, `isLocallyIntegrableGenerator_controlledSIRGeneratorPath`,
  `isLocallyIntegrableGenerator_controlledSIRGeneratorPath_of_continuousOn`: time-dependent CTMC
  transition-rate matrices and local integrability.
* `controlledSIRDrift`, `agentStateFlow`, `agentStateFlow_mem_simplex`,
  `ae_hasDerivAt_agentStateFlow`, `eqOn_agentStateFlow_of_ac`,
  `hasDerivAt_agentStateFlow_of_continuousOn`: representative-agent state flows and Kolmogorov
  forward ODEs.
* `sirBasisVec`, `agentStateFlowFrom`, `expectedCostFrom`, `expectedCost`,
  `expectedCostFrom_nonneg`, `expectedCost_nonneg`, `expectedCostFrom_T`: conditional flows and
  expected running cost functionals.

## Source correspondence

* Main text Model section (lines 125--252) & SI Section 1 (lines 484--494):
  `IsAdmissibleSIRControl`, `IsBoundedSIRControl`, `aggregateInfectedSocialization`,
  `finitePopInfectionPressure`, `finitePopInfectionPressure_eq_aggregateInfectedSocialization`,
  `expectedCost`, `controlledSIRDrift`, `ae_hasDerivAt_agentStateFlow`,
  `hasDerivAt_agentStateFlow_of_continuousOn`.
* SI Section 2 (`\label{sec:sir_theoretical_result}`, lines 507--592): `sirBasisVec`,
  `agentStateFlowFrom`, `expectedCostFrom`, `expectedCostFrom_T`, `controlledSIRGenerator`,
  `isMarkovGenerator_controlledSIRGenerator`, `controlledSIRGeneratorPath`,
  `isLocallyIntegrableGenerator_controlledSIRGeneratorPath`, `agentStateFlow`,
  `eqOn_agentStateFlow_of_ac`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

/-! ### 1. Admissible and vaccination-bounded Markovian SIR controls -/

/-- Admissible Markovian SIR control `(alpha, nu)` on `[0, T]`: measurable `alpha e` in `[0, 1]`
on `[0, T]`, and measurable nonnegative `L²`-integrable `nu` on `[0, T]`. -/
def IsAdmissibleSIRControl (T : ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  (∀ e, Measurable (alpha e)) ∧ (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧
  Measurable nu ∧ (∀ t ∈ Icc 0 T, 0 ≤ nu t) ∧ IntegrableOn (fun t ↦ (nu t) ^ 2) (Icc 0 T)
lemma isAdmissibleSIRControl_def (T : ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) :
    IsAdmissibleSIRControl T alpha nu = ((∀ e, Measurable (alpha e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧ Measurable nu ∧
      (∀ t ∈ Icc 0 T, 0 ≤ nu t) ∧ IntegrableOn (fun t ↦ (nu t) ^ 2) (Icc 0 T)) := rfl
@[simp, grind =] theorem isAdmissibleSIRControl_iff (T : ℝ) (alpha : SIRState → ℝ → ℝ)
    (nu : ℝ → ℝ) : IsAdmissibleSIRControl T alpha nu ↔ (∀ e, Measurable (alpha e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧ Measurable nu ∧
      (∀ t ∈ Icc 0 T, 0 ≤ nu t) ∧ IntegrableOn (fun t ↦ (nu t) ^ 2) (Icc 0 T) := Iff.rfl

/-- Every `L²`-integrable admissible SIR control has `L¹`-integrable `nu` on `[0, T]`. -/
theorem IsAdmissibleSIRControl.integrableOn_nu {T : ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (h : IsAdmissibleSIRControl T alpha nu) : IntegrableOn nu (Icc 0 T) := by
  refine ((integrableOn_const (C := (1 : ℝ))
    (hs := measure_Icc_lt_top.ne)).add h.2.2.2.2).mono' h.2.2.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
  rw [Real.norm_eq_abs]
  change |nu t| ≤ 1 + (nu t) ^ 2
  nlinarith [sq_nonneg (|nu t| - 1), sq_abs (nu t)]

/-- Vaccination-bounded admissible Markovian SIR control `(alpha, nu)` on `[0, T]`: measurable
`alpha e` in `[0, 1]` and measurable `nu` in `[0, V]` on `[0, T]`. -/
def IsBoundedSIRControl (T V : ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  (∀ e, Measurable (alpha e)) ∧ (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧
  Measurable nu ∧ ∀ t ∈ Icc 0 T, nu t ∈ Icc (0 : ℝ) V
lemma isBoundedSIRControl_def (T V : ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) :
    IsBoundedSIRControl T V alpha nu = ((∀ e, Measurable (alpha e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧ Measurable nu ∧
      ∀ t ∈ Icc 0 T, nu t ∈ Icc (0 : ℝ) V) := rfl
@[simp, grind =] theorem isBoundedSIRControl_iff (T V : ℝ) (alpha : SIRState → ℝ → ℝ)
    (nu : ℝ → ℝ) : IsBoundedSIRControl T V alpha nu ↔ (∀ e, Measurable (alpha e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1) ∧ Measurable nu ∧
      ∀ t ∈ Icc 0 T, nu t ∈ Icc (0 : ℝ) V := Iff.rfl

/-- Every vaccination-bounded SIR control on `[0, T]` is admissible. -/
theorem IsBoundedSIRControl.toAdmissible {T V : ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (h : IsBoundedSIRControl T V alpha nu) : IsAdmissibleSIRControl T alpha nu := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun t ht ↦ (h.2.2.2 t ht).1,
    (integrableOn_const (C := (max V 0) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (h.2.2.1.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (h.2.2.2 t ht).1 ((h.2.2.2 t ht).2.trans (le_max_left V 0)) 2

/-- Measurable controls with `alpha e t ∈ [0, 1]` and `nu` continuous and nonnegative on `[0, T]`
satisfy `IsBoundedSIRControl T V alpha nu` for some `V ≥ 0`. -/
theorem isBoundedSIRControl_of_continuousOn {T : ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hm_a : ∀ e, Measurable (alpha e)) (ha : ∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1)
    (hm_nu : Measurable nu) (hcont_nu : ContinuousOn nu (Icc 0 T))
    (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t) :
    ∃ V : ℝ, 0 ≤ V ∧ IsBoundedSIRControl T V alpha nu := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_nu
  refine ⟨max C 0, le_max_right C 0, hm_a, ha, hm_nu, fun t ht ↦ ⟨hnu_nn t ht, ?_⟩⟩
  have hb := hC t ht; rw [Real.norm_eq_abs] at hb
  exact ((le_abs_self _).trans hb).trans (le_max_left C 0)

/-! ### 2. Weighted aggregate infected socialization (`Z_t^k`) -/

/-- Weighted aggregate infected socialization `Z_t^k = ∑ l, w(k, l) α_t^l(I) p_t^l(I) m^l`. -/
def aggregateInfectedSocialization (P : EpidemicParams) (alphaI : PopulationGroup → ℝ → ℝ)
    (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState) (k : PopulationGroup) (t : ℝ) : ℝ :=
  ∑ l : PopulationGroup, P.w k l * alphaI l t * p l t .I * P.m l
lemma aggregateInfectedSocialization_def (P : EpidemicParams) (alphaI : PopulationGroup → ℝ → ℝ)
    (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState) (k : PopulationGroup) (t : ℝ) :
    aggregateInfectedSocialization P alphaI p k t =
      ∑ l : PopulationGroup, P.w k l * alphaI l t * p l t .I * P.m l := rfl

/-- Finite-population infection pressure `(1/N) ∑_{j=1}^N w(k, grp j) α_j 1_I(X_j)`. -/
noncomputable def finitePopInfectionPressure (N : ℕ) (w : PopulationGroup → PopulationGroup → ℝ)
    (k : PopulationGroup) (grp : Fin N → PopulationGroup) (alphaInd : Fin N → ℝ)
    (X : Fin N → SIRState) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, w k (grp j) * alphaInd j * if X j = .I then 1 else 0
lemma finitePopInfectionPressure_def (N : ℕ) (w : PopulationGroup → PopulationGroup → ℝ)
    (k : PopulationGroup) (grp : Fin N → PopulationGroup) (alphaInd : Fin N → ℝ)
    (X : Fin N → SIRState) : finitePopInfectionPressure N w k grp alphaInd X =
      (N : ℝ)⁻¹ * ∑ j : Fin N, w k (grp j) * alphaInd j * if X j = .I then 1 else 0 := rfl

/-- Exact consistency between finite-population infection pressure and
`aggregateInfectedSocialization` for `0 < N` partitioned with `P.m l = N^l / N`. -/
theorem finitePopInfectionPressure_eq_aggregateInfectedSocialization {N : ℕ} (hN : 0 < N)
    (P : EpidemicParams) (k : PopulationGroup) (grp : Fin N → PopulationGroup)
    (alphaInd : Fin N → ℝ) (X : Fin N → SIRState) (alphaI : PopulationGroup → ℝ → ℝ)
    (p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState) (t : ℝ)
    (hm : ∀ l, P.m l = (((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l).card : ℝ) / N)
    (halpha : ∀ j : Fin N, alphaInd j = alphaI (grp j) t)
    (hp : ∀ l : PopulationGroup,
      0 < ((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l).card → p l t .I =
        (((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l ∧ X j = .I).card : ℝ) /
        (((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l).card : ℝ)) :
    finitePopInfectionPressure N P.w k grp alphaInd X =
      aggregateInfectedSocialization P alphaI p k t := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [finitePopInfectionPressure_def, aggregateInfectedSocialization_def,
    ← Finset.sum_fiberwise Finset.univ grp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (∑ j ∈ Finset.univ with grp j = l, P.w k (grp j) * alphaInd j *
      if X j = .I then (1 : ℝ) else 0) = ∑ j ∈ Finset.univ with grp j = l,
        P.w k l * alphaI l t * if X j = .I then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [halpha j, (Finset.mem_filter.mp hj).2]
  rw [h1, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter, hm l]
  by_cases hcard : ((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l).card = 0
  · have hsub : (Finset.univ : Finset (Fin N)).filter (fun j ↦ grp j = l ∧ X j = .I) ⊆
        (Finset.univ : Finset (Fin N)).filter (fun j ↦ grp j = l) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    simp [hcard, Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans hcard.le)]
  · have hcne : (((Finset.univ : Finset (Fin N)).filter fun j ↦ grp j = l).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hcard
    rw [hp l (Nat.pos_of_ne_zero hcard)]; field_simp [hNne, hcne]

/-- Nonnegativity of `aggregateInfectedSocialization`. -/
theorem aggregateInfectedSocialization_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    {k : PopulationGroup} {t : ℝ} (halpha : ∀ l, 0 ≤ alphaI l t) (hp : ∀ l, 0 ≤ p l t .I) :
    0 ≤ aggregateInfectedSocialization P alphaI p k t := by
  rw [aggregateInfectedSocialization_def]
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hP.w_nonneg k l) (halpha l)) (hp l)) (hP.m_nonneg l)

/-- Upper bound `aggregateInfectedSocialization ≤ 1`. -/
theorem aggregateInfectedSocialization_le_one {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    {k : PopulationGroup} {t : ℝ} (halpha : ∀ l, alphaI l t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ l, p l t ∈ ODE.massSimplex SIRState 1) :
    aggregateInfectedSocialization P alphaI p k t ≤ 1 := by
  rw [aggregateInfectedSocialization_def, ← hP.sum_m_eq_one]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hw : P.w k l * alphaI l t ≤ 1 :=
    (mul_le_mul (hP.w_le_one k l) (halpha l).2 (halpha l).1 zero_le_one).trans_eq (mul_one _)
  have hwp : P.w k l * alphaI l t * p l t .I ≤ 1 := (mul_le_mul hw
    (ODE.coord_le_of_mem_massSimplex (hp l) .I) ((hp l).1 .I) zero_le_one).trans_eq (mul_one _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hwp (hP.m_nonneg l)

/-- Measurability of `t ↦ aggregateInfectedSocialization P alphaI p k t`. -/
theorem measurable_aggregateInfectedSocialization (P : EpidemicParams)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    (k : PopulationGroup) (hm_a : ∀ l, Measurable (alphaI l))
    (hm_p : ∀ l, Measurable (fun t ↦ p l t .I)) :
    Measurable (aggregateInfectedSocialization P alphaI p k) := by
  rw [show aggregateInfectedSocialization P alphaI p k = fun t ↦
      ∑ l : PopulationGroup, P.w k l * alphaI l t * p l t .I * P.m l from rfl]
  exact Finset.measurable_sum _ fun l _ ↦
    (((measurable_const.mul (hm_a l)).mul (hm_p l)).mul measurable_const)

/-- Continuity of `t ↦ aggregateInfectedSocialization P alphaI p k t` on `Icc 0 T`. -/
theorem continuousOn_aggregateInfectedSocialization (P : EpidemicParams)
    {alphaI : PopulationGroup → ℝ → ℝ} {p : PopulationGroup → ℝ → EuclideanSpace ℝ SIRState}
    (k : PopulationGroup) {T : ℝ} (hc_a : ∀ l, ContinuousOn (alphaI l) (Icc 0 T))
    (hc_p : ∀ l, ContinuousOn (p l) (Icc 0 T)) :
    ContinuousOn (aggregateInfectedSocialization P alphaI p k) (Icc 0 T) := by
  rw [show aggregateInfectedSocialization P alphaI p k = fun t ↦
      ∑ l : PopulationGroup, P.w k l * alphaI l t * p l t .I * P.m l from rfl]
  exact continuousOn_finsetSum _ fun l _ ↦ ((continuousOn_const.mul (hc_a l)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) SIRState.I).continuous.comp_continuousOn (hc_p l))).mul
    continuousOn_const

/-! ### 3. Controlled CTMC transition rate matrix -/

section GeneratorDef
variable (P : EpidemicParams) (k : PopulationGroup) (z alphaS nu : ℝ)

/-- Controlled SIR CTMC transition rate matrix for group `k` under `z`, `alphaS`, and `nu`. -/
def controlledSIRGenerator : Matrix SIRState SIRState ℝ := fun e e' ↦ match e, e' with
  | .S, .S => -(P.beta k * alphaS * z + P.kappa k * nu)
  | .S, .I => P.beta k * alphaS * z | .S, .R => P.kappa k * nu
  | .I, .S => 0 | .I, .I => -P.gamma k | .I, .R => P.gamma k
  | .R, .S => P.eta k | .R, .I => 0 | .R, .R => -P.eta k
lemma controlledSIRGenerator_def : controlledSIRGenerator P k z alphaS nu = fun e e' ↦
    match e, e' with
    | .S, .S => -(P.beta k * alphaS * z + P.kappa k * nu)
    | .S, .I => P.beta k * alphaS * z | .S, .R => P.kappa k * nu
    | .I, .S => 0 | .I, .I => -P.gamma k | .I, .R => P.gamma k
    | .R, .S => P.eta k | .R, .I => 0 | .R, .R => -P.eta k := rfl
@[simp, grind =] theorem controlledSIRGenerator_S_S :
    controlledSIRGenerator P k z alphaS nu .S .S = -(P.beta k * alphaS * z + P.kappa k * nu) := rfl
@[simp, grind =] theorem controlledSIRGenerator_S_I :
    controlledSIRGenerator P k z alphaS nu .S .I = P.beta k * alphaS * z := rfl
@[simp, grind =] theorem controlledSIRGenerator_S_R :
    controlledSIRGenerator P k z alphaS nu .S .R = P.kappa k * nu := rfl
@[simp, grind =] theorem controlledSIRGenerator_I_S :
    controlledSIRGenerator P k z alphaS nu .I .S = 0 := rfl
@[simp, grind =] theorem controlledSIRGenerator_I_I :
    controlledSIRGenerator P k z alphaS nu .I .I = -P.gamma k := rfl
@[simp, grind =] theorem controlledSIRGenerator_I_R :
    controlledSIRGenerator P k z alphaS nu .I .R = P.gamma k := rfl
@[simp, grind =] theorem controlledSIRGenerator_R_S :
    controlledSIRGenerator P k z alphaS nu .R .S = P.eta k := rfl
@[simp, grind =] theorem controlledSIRGenerator_R_I :
    controlledSIRGenerator P k z alphaS nu .R .I = 0 := rfl
@[simp, grind =] theorem controlledSIRGenerator_R_R :
    controlledSIRGenerator P k z alphaS nu .R .R = -P.eta k := rfl

/-- Total off-diagonal departure rate sum of `controlledSIRGenerator`. -/
@[simp, grind =] theorem totalOffDiagRate_controlledSIRGenerator :
    Matrix.totalOffDiagRate (controlledSIRGenerator P k z alphaS nu) =
      P.beta k * alphaS * z + P.kappa k * nu + P.gamma k + P.eta k := by
  rw [Matrix.totalOffDiagRate_def, sum_SIRState]
  have hS : (Finset.univ.erase SIRState.S : Finset SIRState) = {.I, .R} := by
    ext e; cases e <;> simp
  have hI : (Finset.univ.erase SIRState.I : Finset SIRState) = {.S, .R} := by
    ext e; cases e <;> simp
  have hR : (Finset.univ.erase SIRState.R : Finset SIRState) = {.S, .I} := by
    ext e; cases e <;> simp
  rw [hS, hI, hR]; simp

end GeneratorDef

/-- `controlledSIRGenerator` is a Markov generator when `IsAdmissibleParams P` and
`0 ≤ z`, `0 ≤ alphaS`, `0 ≤ nu`. -/
theorem isMarkovGenerator_controlledSIRGenerator {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {z alphaS nu : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ alphaS) (hnu : 0 ≤ nu) :
    (controlledSIRGenerator P k z alphaS nu).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j
    · exact absurd rfl hij
    · exact mul_nonneg (mul_nonneg (hP.beta_nonneg k) ha) hz
    · exact mul_nonneg (hP.kappa_nonneg k) hnu
    · exact le_rfl
    · exact absurd rfl hij
    · exact hP.gamma_nonneg k
    · exact hP.eta_nonneg k
    · exact le_rfl
    · exact absurd rfl hij
  · rw [sum_SIRState]; cases i <;> simp

section GeneratorPath
variable (P : EpidemicParams) (k : PopulationGroup) (T : ℝ) (z alphaS nu : ℝ → ℝ)

/-- Time-dependent controlled SIR generator path supported on `[0, T]`. -/
noncomputable def controlledSIRGeneratorPath (t : ℝ) : Matrix SIRState SIRState ℝ :=
  if t ∈ Icc 0 T then controlledSIRGenerator P k (z t) (alphaS t) (nu t) else 0
lemma controlledSIRGeneratorPath_def (t : ℝ) : controlledSIRGeneratorPath P k T z alphaS nu t =
    if t ∈ Icc 0 T then controlledSIRGenerator P k (z t) (alphaS t) (nu t) else 0 := rfl
@[simp, grind =] theorem controlledSIRGeneratorPath_of_mem {t : ℝ} (ht : t ∈ Icc 0 T) :
    controlledSIRGeneratorPath P k T z alphaS nu t =
      controlledSIRGenerator P k (z t) (alphaS t) (nu t) := ite_eq_left ht
@[simp, grind =] theorem controlledSIRGeneratorPath_of_notMem {t : ℝ} (ht : t ∉ Icc 0 T) :
    controlledSIRGeneratorPath P k T z alphaS nu t = 0 := ite_eq_right ht

end GeneratorPath

private lemma isLocallyIntegrableGenerator_of_offDiag_integrable {P : EpidemicParams}
    (hP : IsAdmissibleParams P) (k : PopulationGroup) {T : ℝ} {z alphaS nu : ℝ → ℝ}
    (hm_z : Measurable z) (hm_a : Measurable alphaS) (hm_nu : Measurable nu)
    (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ alphaS t)
    (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t) (hint : IntegrableOn (fun t ↦
      P.beta k * alphaS t * z t + P.kappa k * nu t + P.gamma k + P.eta k) (Icc 0 T)) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu) := by
  have hmeas : Measurable (controlledSIRGeneratorPath P k T z alphaS nu) := by
    rw [show controlledSIRGeneratorPath P k T z alphaS nu = fun t ↦
        if t ∈ Icc 0 T then controlledSIRGenerator P k (z t) (alphaS t) (nu t) else 0 from rfl]
    refine Measurable.ite measurableSet_Icc (measurable_pi_iff.mpr fun e ↦
      measurable_pi_iff.mpr fun e' ↦ ?_) measurable_const
    cases e <;> cases e' <;> simp only [controlledSIRGenerator_S_S, controlledSIRGenerator_S_I,
      controlledSIRGenerator_S_R, controlledSIRGenerator_I_S, controlledSIRGenerator_I_I,
      controlledSIRGenerator_I_R, controlledSIRGenerator_R_S, controlledSIRGenerator_R_I,
      controlledSIRGenerator_R_R] <;> measurability
  refine ⟨hmeas, fun t _ ↦ ?_, fun T' _ ↦ ?_⟩
  · by_cases ht : t ∈ Icc 0 T
    · rw [controlledSIRGeneratorPath_of_mem P k T z alphaS nu ht]
      exact isMarkovGenerator_controlledSIRGenerator hP k (hz_nn t ht) (ha_nn t ht) (hnu_nn t ht)
    · rw [controlledSIRGeneratorPath_of_notMem P k T z alphaS nu ht]
      exact Matrix.isMarkovGenerator_zero
  · have hind : (fun t ↦ Matrix.totalOffDiagRate (controlledSIRGeneratorPath P k T z alphaS nu t)) =
        (Icc 0 T).indicator (fun t ↦
          P.beta k * alphaS t * z t + P.kappa k * nu t + P.gamma k + P.eta k) := by
      ext t; by_cases ht : t ∈ Icc 0 T
      · rw [controlledSIRGeneratorPath_of_mem P k T z alphaS nu ht,
          totalOffDiagRate_controlledSIRGenerator, Set.indicator_of_mem ht]
      · rw [controlledSIRGeneratorPath_of_notMem P k T z alphaS nu ht,
          Matrix.totalOffDiagRate_zero, Set.indicator_of_notMem ht]
    rw [hind]; exact ((integrable_indicator_iff measurableSet_Icc).mpr hint).integrableOn

/-- `controlledSIRGeneratorPath P k T z (alpha .S) nu` is a locally integrable Markov generator
when `z` is measurable, integrable, and nonnegative on `[0, T]` and `(alpha, nu)` is admissible. -/
theorem isLocallyIntegrableGenerator_controlledSIRGeneratorPath {P : EpidemicParams}
    (hP : IsAdmissibleParams P) (k : PopulationGroup) {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hm_z : Measurable z)
    (hint_z : IntegrableOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hctrl : IsAdmissibleSIRControl T alpha nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (alpha .S) nu) := by
  have hint_az : IntegrableOn (fun t ↦ P.beta k * alpha .S t * z t) (Icc 0 T) := by
    refine (hint_z.const_mul (P.beta k)).mono'
      (((measurable_const.mul (hctrl.1 .S)).mul hm_z).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.beta_nonneg k),
      abs_of_nonneg (hctrl.2.1 .S t ht).1, abs_of_nonneg (hz_nn t ht)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hP.beta_nonneg k) (hctrl.2.1 .S t ht).2) (hz_nn t ht)
  exact isLocallyIntegrableGenerator_of_offDiag_integrable hP k hm_z (hctrl.1 .S) hctrl.2.2.1
    hz_nn (fun _ ht ↦ (hctrl.2.1 .S _ ht).1) hctrl.2.2.2.1
    (((hint_az.add (hctrl.integrableOn_nu.const_mul (P.kappa k))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))

/-! ### 4. Representative agent state distribution flow and Kolmogorov forward ODE -/

section DriftDef
variable (P : EpidemicParams) (k : PopulationGroup) (z alphaS nu : ℝ)
  (p : EuclideanSpace ℝ SIRState)

/-- Controlled Kolmogorov forward drift `(dp/dt)(S, I, R)` for group `k`. -/
def controlledSIRDrift : EuclideanSpace ℝ SIRState := WithLp.toLp 2 fun e ↦ match e with
  | .S => -(P.beta k * alphaS * z) * p .S - P.kappa k * nu * p .S + P.eta k * p .R
  | .I => P.beta k * alphaS * z * p .S - P.gamma k * p .I
  | .R => P.gamma k * p .I + P.kappa k * nu * p .S - P.eta k * p .R
lemma controlledSIRDrift_def : controlledSIRDrift P k z alphaS nu p = WithLp.toLp 2 fun e ↦
    match e with
    | .S => -(P.beta k * alphaS * z) * p .S - P.kappa k * nu * p .S + P.eta k * p .R
    | .I => P.beta k * alphaS * z * p .S - P.gamma k * p .I
    | .R => P.gamma k * p .I + P.kappa k * nu * p .S - P.eta k * p .R := rfl
@[simp, grind =] theorem controlledSIRDrift_S : controlledSIRDrift P k z alphaS nu p .S =
    -(P.beta k * alphaS * z) * p .S - P.kappa k * nu * p .S + P.eta k * p .R := rfl
@[simp, grind =] theorem controlledSIRDrift_I : controlledSIRDrift P k z alphaS nu p .I =
    P.beta k * alphaS * z * p .S - P.gamma k * p .I := rfl
@[simp, grind =] theorem controlledSIRDrift_R : controlledSIRDrift P k z alphaS nu p .R =
    P.gamma k * p .I + P.kappa k * nu * p .S - P.eta k * p .R := rfl

end DriftDef

private lemma controlledSIRDrift_eq_offDiag (P : EpidemicParams) (k : PopulationGroup)
    {z alphaS nu : ℝ} (hQ : (controlledSIRGenerator P k z alphaS nu).IsMarkovGenerator)
    (p : EuclideanSpace ℝ SIRState) : controlledSIRDrift P k z alphaS nu p =
      WithLp.toLp 2 (fun e ↦ (∑ j ∈ Finset.univ.erase e,
        p j * controlledSIRGenerator P k z alphaS nu j e) -
          p e * ∑ j ∈ Finset.univ.erase e, controlledSIRGenerator P k z alphaS nu e j) := by
  ext e
  have hbal := Matrix.kolmogorovDrift_apply_eq_offDiag (G := fun _ ↦
    controlledSIRGenerator P k z alphaS nu) (η := p) hQ e
  rw [Matrix.kolmogorovDrift_apply] at hbal
  change controlledSIRDrift P k z alphaS nu p e = _; dsimp only [PiLp.toLp_apply]; rw [← hbal]
  rw [sum_SIRState]; cases e <;> simp <;> ring

/-- Representative-agent state distribution flow `t ↦ p_t^k` on `EuclideanSpace ℝ SIRState`. -/
noncomputable def agentStateFlow (P : EpidemicParams) (k : PopulationGroup) (T : ℝ)
    (z alphaS nu : ℝ → ℝ) (p0 : EuclideanSpace ℝ SIRState) (t : ℝ) :
    EuclideanSpace ℝ SIRState :=
  Matrix.markovFlow (controlledSIRGeneratorPath P k T z alphaS nu) p0 t
lemma agentStateFlow_def (P : EpidemicParams) (k : PopulationGroup) (T : ℝ) (z alphaS nu : ℝ → ℝ)
    (p0 : EuclideanSpace ℝ SIRState) (t : ℝ) : agentStateFlow P k T z alphaS nu p0 t =
    Matrix.markovFlow (controlledSIRGeneratorPath P k T z alphaS nu) p0 t := rfl
/-- Initial condition `agentStateFlow ... p0 0 = p0`. -/
@[simp, grind =] theorem agentStateFlow_zero (P : EpidemicParams) (k : PopulationGroup) (T : ℝ)
    (z alphaS nu : ℝ → ℝ) (p0 : EuclideanSpace ℝ SIRState) :
    agentStateFlow P k T z alphaS nu p0 0 = p0 := Matrix.markovFlow_zero _ p0

/-- Standard basis vector `sirBasisVec e` on `SIRState` concentrated at state `e`. -/
def sirBasisVec (e : SIRState) : EuclideanSpace ℝ SIRState :=
  WithLp.toLp 2 (fun e' ↦ if e' = e then 1 else 0)
lemma sirBasisVec_def (e : SIRState) :
    sirBasisVec e = WithLp.toLp 2 (fun e' ↦ if e' = e then 1 else 0) := rfl
@[simp, grind =] theorem sirBasisVec_apply (e e' : SIRState) :
    sirBasisVec e e' = if e' = e then 1 else 0 := rfl

/-- Every `sirBasisVec e` lies in `ODE.massSimplex SIRState 1`. -/
theorem sirBasisVec_mem_massSimplex (e : SIRState) :
    sirBasisVec e ∈ ODE.massSimplex SIRState 1 := by
  refine ⟨fun e' ↦ by rw [sirBasisVec_apply]; split_ifs <;> norm_num, ?_⟩
  rw [sum_SIRState]; cases e <;> simp

private lemma hasDerivAt_coords_of_drift {P : EpidemicParams} {k : PopulationGroup}
    {z alphaS nu : ℝ} {p : ℝ → EuclideanSpace ℝ SIRState} {t : ℝ}
    (h : HasDerivAt p (controlledSIRDrift P k z alphaS nu (p t)) t) :
    HasDerivAt (fun s ↦ p s .S) (-(P.beta k * alphaS * z) * p t .S - P.kappa k * nu * p t .S +
      P.eta k * p t .R) t ∧
    HasDerivAt (fun s ↦ p s .I) (P.beta k * alphaS * z * p t .S - P.gamma k * p t .I) t ∧
    HasDerivAt (fun s ↦ p s .R) (P.gamma k * p t .I + P.kappa k * nu * p t .S -
      P.eta k * p t .R) t := by
  refine ⟨?_, ?_, ?_⟩
  · have hS := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.S).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s ↦ p s .S) (controlledSIRDrift P k z alphaS nu (p t) .S) t at hS
    rwa [controlledSIRDrift_S] at hS
  · have hI := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.I).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s ↦ p s .I) (controlledSIRDrift P k z alphaS nu (p t) .I) t at hI
    rwa [controlledSIRDrift_I] at hI
  · have hR := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.R).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s ↦ p s .R) (controlledSIRDrift P k z alphaS nu (p t) .R) t at hR
    rwa [controlledSIRDrift_R] at hR

section FlowProps
variable {P : EpidemicParams} {k : PopulationGroup} {T : ℝ} {z alphaS nu : ℝ → ℝ}

/-- Simplex invariance of `agentStateFlow` for `0 ≤ t`. -/
theorem agentStateFlow_mem_simplex
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    {p0 : EuclideanSpace ℝ SIRState} (hp0 : p0 ∈ ODE.massSimplex SIRState 1) {t : ℝ}
    (ht : 0 ≤ t) : agentStateFlow P k T z alphaS nu p0 t ∈ ODE.massSimplex SIRState 1 :=
  Matrix.markovFlow_mem_simplex hgen hp0 ht

/-- Continuity of `agentStateFlow` on `Icc 0 T` when `0 ≤ T`. -/
theorem continuousOn_agentStateFlow
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    (p0 : EuclideanSpace ℝ SIRState) (hT : 0 ≤ T) :
    ContinuousOn (agentStateFlow P k T z alphaS nu p0) (Icc 0 T) :=
  Matrix.continuousOn_markovFlow hgen p0 hT

/-- Absolute continuity of `agentStateFlow` on `Icc 0 T` when `0 ≤ T`. -/
theorem absolutelyContinuousOnInterval_agentStateFlow
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    (p0 : EuclideanSpace ℝ SIRState) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (agentStateFlow P k T z alphaS nu p0) 0 T :=
  Matrix.absolutelyContinuousOnInterval_markovFlow hgen p0 hT

/-- Almost-everywhere coordinate Kolmogorov forward ODE `d/dt p(S)`, `d/dt p(I)`, `d/dt p(R)`
for `agentStateFlow` on `[0, T]`. -/
theorem ae_hasDerivAt_agentStateFlow
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    (p0 : EuclideanSpace ℝ SIRState) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      let p := agentStateFlow P k T z alphaS nu p0
      HasDerivAt (fun s ↦ p s .S) (-(P.beta k * alphaS t * z t) * p t .S -
        P.kappa k * nu t * p t .S + P.eta k * p t .R) t ∧
      HasDerivAt (fun s ↦ p s .I) (P.beta k * alphaS t * z t * p t .S - P.gamma k * p t .I) t ∧
      HasDerivAt (fun s ↦ p s .R) (P.gamma k * p t .I + P.kappa k * nu t * p t .S -
        P.eta k * p t .R) t := by
  filter_upwards [Matrix.ae_hasDerivAt_markovFlow hgen p0 hT,
    ae_restrict_mem measurableSet_Icc] with t hdt ht
  have hQ := hgen.isMarkovGenerator ht.1
  rw [controlledSIRGeneratorPath_of_mem P k T z alphaS nu ht] at hQ
  refine hasDerivAt_coords_of_drift (hdt.congr_deriv ?_)
  rw [controlledSIRDrift_eq_offDiag P k hQ]
  simp only [agentStateFlow_def, controlledSIRGeneratorPath_of_mem P k T z alphaS nu ht]

/-- Carathéodory uniqueness for `agentStateFlow` among absolutely continuous solutions to the
controlled Kolmogorov forward ODE on `[0, T]`. -/
theorem eqOn_agentStateFlow_of_ac
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    {p0 : EuclideanSpace ℝ SIRState} {q : ℝ → EuclideanSpace ℝ SIRState} (hT : 0 ≤ T)
    (hq_ac : AbsolutelyContinuousOnInterval q 0 T) (hq0 : q 0 = p0)
    (hq_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ q s .S) (-(P.beta k * alphaS t * z t) * q t .S -
        P.kappa k * nu t * q t .S + P.eta k * q t .R) t ∧
      HasDerivAt (fun s ↦ q s .I) (P.beta k * alphaS t * z t * q t .S - P.gamma k * q t .I) t ∧
      HasDerivAt (fun s ↦ q s .R) (P.gamma k * q t .I + P.kappa k * nu t * q t .S -
        P.eta k * q t .R) t) :
    EqOn q (agentStateFlow P k T z alphaS nu p0) (Icc 0 T) := by
  refine Matrix.eqOn_markovFlow_of_ac hgen hT hq_ac hq0 ?_
  filter_upwards [hq_deriv, ae_restrict_mem measurableSet_Icc] with t hdt ht
  have hd_vec := ((hdt.1.smul_const (sirBasisVec .S)).add
    (hdt.2.1.smul_const (sirBasisVec .I))).add (hdt.2.2.smul_const (sirBasisVec .R))
  refine (hd_vec.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · ext e; cases e <;> simp [sirBasisVec_apply]
  · rw [controlledSIRGeneratorPath_of_mem P k T z alphaS nu ht]
    ext e; change _ = ∑ j, q t j * controlledSIRGenerator P k (z t) (alphaS t) (nu t) j e
    rw [sum_SIRState]; cases e <;> simp [sirBasisVec_apply] <;> ring

end FlowProps

/-- Classical everywhere-differentiable forward Kolmogorov ODE on `Ioo 0 T` for `agentStateFlow`
when `z`, `alphaS`, and `nu` are measurable, continuous on `[0, T]`, and nonnegative on `[0, T]`.
-/
theorem hasDerivAt_agentStateFlow_of_continuousOn {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {T : ℝ} {z alphaS nu : ℝ → ℝ} (hm_z : Measurable z)
    (hc_z : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) (hm_a : Measurable alphaS)
    (hc_a : ContinuousOn alphaS (Icc 0 T)) (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ alphaS t)
    (hm_nu : Measurable nu) (hc_nu : ContinuousOn nu (Icc 0 T)) (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t)
    (p0 : EuclideanSpace ℝ SIRState) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let p := agentStateFlow P k T z alphaS nu p0
    HasDerivAt (fun s ↦ p s .S) (-(P.beta k * alphaS t * z t) * p t .S -
      P.kappa k * nu t * p t .S + P.eta k * p t .R) t ∧
    HasDerivAt (fun s ↦ p s .I) (P.beta k * alphaS t * z t * p t .S - P.gamma k * p t .I) t ∧
    HasDerivAt (fun s ↦ p s .R) (P.gamma k * p t .I + P.kappa k * nu t * p t .S -
      P.eta k * p t .R) t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  have hgen := isLocallyIntegrableGenerator_of_offDiag_integrable hP k hm_z hm_a hm_nu hz_nn ha_nn
    hnu_nn (((((continuousOn_const.mul hc_a).mul hc_z).add (continuousOn_const.mul hc_nu)).add
      continuousOn_const).add continuousOn_const).integrableOn_Icc
  let p := agentStateFlow P k T z alphaS nu p0
  have hp_cont : ContinuousOn p (Icc 0 T) := continuousOn_agentStateFlow hgen p0 hT
  let F : ℝ → EuclideanSpace ℝ SIRState :=
    fun u ↦ controlledSIRDrift P k (z u) (alphaS u) (nu u) (p u)
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hpS := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.S).continuous.comp_continuousOn hp_cont
    have hpI := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.I).continuous.comp_continuousOn hp_cont
    have hpR := (EuclideanSpace.proj (𝕜 := ℝ) SIRState.R).continuous.comp_continuousOn hp_cont
    rw [show F = fun u ↦ (-(P.beta k * alphaS u * z u) * p u .S - P.kappa k * nu u * p u .S +
        P.eta k * p u .R) • sirBasisVec .S +
      (P.beta k * alphaS u * z u * p u .S - P.gamma k * p u .I) • sirBasisVec .I +
      (P.gamma k * p u .I + P.kappa k * nu u * p u .S - P.eta k * p u .R) • sirBasisVec .R by
      ext u e; cases e <;> simp [F, sirBasisVec_apply]]
    exact (((((((continuousOn_const.mul hc_a).mul hc_z).neg.mul hpS).sub
      ((continuousOn_const.mul hc_nu).mul hpS)).add (continuousOn_const.mul hpR)).smul
        continuousOn_const).add ((((((continuousOn_const.mul hc_a).mul hc_z).mul hpS).sub
        (continuousOn_const.mul hpI))).smul continuousOn_const)).add
      (((((continuousOn_const.mul hpI).add ((continuousOn_const.mul hc_nu).mul hpS)).sub
        (continuousOn_const.mul hpR))).smul continuousOn_const)
  have hp_eq : ∀ s ∈ Icc 0 T, p s = p0 + ∫ u in (0 : ℝ)..s, F u := fun s hs ↦ by
    rw [show p s = Matrix.markovFlow (controlledSIRGeneratorPath P k T z alphaS nu) p0 s from rfl,
      Matrix.markovFlow_eq_add_integral hgen p0 hs.1]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have huT : u ∈ Icc 0 T := Icc_subset_Icc_right hs.2 (uIcc_of_le hs.1 ▸ hu)
    have hQ := hgen.isMarkovGenerator huT.1
    rw [controlledSIRGeneratorPath_of_mem P k T z alphaS nu huT] at hQ
    simp_rw [← agentStateFlow_def, controlledSIRGeneratorPath_of_mem P k T z alphaS nu huT]
    exact (controlledSIRDrift_eq_offDiag P k hQ (p u)).symm
  exact hasDerivAt_coords_of_drift ((intervalIntegral.integral_hasDerivAt_right
    ((hF_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hF_cont.aestronglyMeasurable measurableSet_Icc⟩
    (hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add p0 |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hp_eq))

/-! ### 5. Conditional flows and expected cost functionals -/

section FlowFrom
variable (P : EpidemicParams) (k : PopulationGroup) (T : ℝ) (z alphaS nu : ℝ → ℝ) (t : ℝ)
  (e : SIRState)

/-- Conditional representative-agent state distribution flow at time `s` given state `e` at time
`t`, applying `Matrix.markovEvolution ... t s` to `sirBasisVec e`. -/
noncomputable def agentStateFlowFrom (s : ℝ) : EuclideanSpace ℝ SIRState :=
  WithLp.toLp 2 (fun e' ↦ ∑ i, sirBasisVec e i *
    Matrix.markovEvolution (controlledSIRGeneratorPath P k T z alphaS nu) t s i e')
lemma agentStateFlowFrom_def (s : ℝ) : agentStateFlowFrom P k T z alphaS nu t e s =
    WithLp.toLp 2 (fun e' ↦ ∑ i, sirBasisVec e i *
      Matrix.markovEvolution (controlledSIRGeneratorPath P k T z alphaS nu) t s i e') := rfl
@[simp, grind =] theorem agentStateFlowFrom_apply (s : ℝ) (e' : SIRState) :
    agentStateFlowFrom P k T z alphaS nu t e s e' =
      Matrix.markovEvolution (controlledSIRGeneratorPath P k T z alphaS nu) t s e e' := by
  change ∑ i, sirBasisVec e i *
    Matrix.markovEvolution (controlledSIRGeneratorPath P k T z alphaS nu) t s i e' = _
  rw [Finset.sum_eq_single e (fun i _ hie ↦ by simp [hie]) (by simp)]; simp
@[simp, grind =] theorem agentStateFlowFrom_self :
    agentStateFlowFrom P k T z alphaS nu t e t = sirBasisVec e := by
  ext e'; simp [Matrix.one_apply, eq_comm]

end FlowFrom

/-- Decomposing `agentStateFlow` into conditional flows `agentStateFlowFrom` from time `0`. -/
theorem agentStateFlow_eq_sum_agentStateFlowFrom (P : EpidemicParams) (k : PopulationGroup)
    (T : ℝ) (z alphaS nu : ℝ → ℝ) (p0 : EuclideanSpace ℝ SIRState) (s : ℝ) :
    agentStateFlow P k T z alphaS nu p0 s =
      ∑ e : SIRState, p0 e • agentStateFlowFrom P k T z alphaS nu 0 e s := by
  ext e'; simp [agentStateFlow_def, Matrix.markovFlow_apply]

/-- Simplex invariance of `agentStateFlowFrom` for `0 ≤ t ≤ s`. -/
theorem agentStateFlowFrom_mem_massSimplex {P : EpidemicParams} {k : PopulationGroup} {T : ℝ}
    {z alphaS nu : ℝ → ℝ}
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (e : SIRState) :
    agentStateFlowFrom P k T z alphaS nu t e s ∈ ODE.massSimplex SIRState 1 := by
  have hstoc := Matrix.isStochasticMatrix_markovEvolution hgen ht hts
  exact ⟨fun e' ↦ by rw [agentStateFlowFrom_apply]; exact hstoc.nonneg e e',
    by simp only [agentStateFlowFrom_apply]; exact hstoc.row_sum e⟩

private def evalRowCLM (e : SIRState) : Matrix SIRState SIRState ℝ →L[ℝ] EuclideanSpace ℝ SIRState
    where
  toFun M := WithLp.toLp 2 (fun e' ↦ ∑ i, sirBasisVec e i * M i e')
  map_add' _ _ := by ext e'; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext e'; simp [mul_left_comm]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e' ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply_apply i e'))

/-- Continuity of `s ↦ agentStateFlowFrom ... t e s` on `Icc t T` when `0 ≤ t ≤ T`. -/
theorem continuousOn_agentStateFlowFrom {P : EpidemicParams} {k : PopulationGroup} {T : ℝ}
    {z alphaS nu : ℝ → ℝ}
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRState) :
    ContinuousOn (agentStateFlowFrom P k T z alphaS nu t e) (Icc t T) :=
  (evalRowCLM e).continuous.comp_continuousOn (Matrix.continuousOn_markovEvolution hgen ht htT)

section CostDefs
variable (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
  (T : ℝ) (z : ℝ → ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ)

/-- Expected cumulative running cost on `[t, T]` starting from state `e` at time `t`. -/
noncomputable def expectedCostFrom (t : ℝ) (e : SIRState) : ℝ :=
  ∫ s in t..T, ∑ e' : SIRState, agentStateFlowFrom P k T z (alpha .S) nu t e s e' *
    runningCost P lam k s e' (alpha e' s) (nu s)
lemma expectedCostFrom_def (t : ℝ) (e : SIRState) : expectedCostFrom P lam k T z alpha nu t e =
    ∫ s in t..T, ∑ e' : SIRState, agentStateFlowFrom P k T z (alpha .S) nu t e s e' *
      runningCost P lam k s e' (alpha e' s) (nu s) := rfl

/-- Total expected running cost `J^k(alpha, nu; z)` on `[0, T]` starting from `P.p0 k`. -/
noncomputable def expectedCost : ℝ :=
  ∫ s in (0 : ℝ)..T, ∑ e : SIRState, agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e *
    runningCost P lam k s e (alpha e s) (nu s)
lemma expectedCost_def : expectedCost P lam k T z alpha nu = ∫ s in (0 : ℝ)..T, ∑ e : SIRState,
    agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e *
      runningCost P lam k s e (alpha e s) (nu s) := rfl

/-- Terminal cost value vanishes at `t = T`. -/
@[simp, grind =] theorem expectedCostFrom_T (e : SIRState) :
    expectedCostFrom P lam k T z alpha nu T e = 0 := intervalIntegral.integral_same

end CostDefs

/-- Nonnegativity of `expectedCostFrom` for `0 ≤ t ≤ T`. -/
theorem expectedCostFrom_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup} {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hgen : Matrix.IsLocallyIntegrableGenerator
      (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRState) :
    0 ≤ expectedCostFrom P lam k T z alpha nu t e := by
  rw [expectedCostFrom_def]
  refine intervalIntegral.integral_nonneg htT fun s hs ↦ Finset.sum_nonneg fun e' _ ↦
    mul_nonneg ((agentStateFlowFrom_mem_massSimplex hgen ht hs.1 e).1 e')
      (runningCost_nonneg hP lam k s e' (alpha e' s) (nu s))

/-- Nonnegativity of `expectedCost` for `0 ≤ T`. -/
theorem expectedCost_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup} {T : ℝ} {z : ℝ → ℝ}
    {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hgen : Matrix.IsLocallyIntegrableGenerator
      (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    (hT : 0 ≤ T) : 0 ≤ expectedCost P lam k T z alpha nu := by
  rw [expectedCost_def]
  refine intervalIntegral.integral_nonneg hT fun s hs ↦ Finset.sum_nonneg fun e _ ↦
    mul_nonneg ((agentStateFlow_mem_simplex hgen (hP.p0_mem k) hs.1).1 e)
      (runningCost_nonneg hP lam k s e (alpha e s) (nu s))

/-- `controlledSIRGeneratorPath P k T z alphaS nu` is a locally integrable Markov generator when
`z`, `alphaS`, and `nu` are measurable, continuous on `[0, T]`, and nonnegative on `[0, T]`. -/
theorem isLocallyIntegrableGenerator_controlledSIRGeneratorPath_of_continuousOn
    {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) {T : ℝ}
    {z alphaS nu : ℝ → ℝ} (hm_z : Measurable z) (hc_z : ContinuousOn z (Icc 0 T))
    (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) (hm_a : Measurable alphaS)
    (hc_a : ContinuousOn alphaS (Icc 0 T)) (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ alphaS t)
    (hm_nu : Measurable nu) (hc_nu : ContinuousOn nu (Icc 0 T)) (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z alphaS nu) :=
  isLocallyIntegrableGenerator_of_offDiag_integrable hP k hm_z hm_a hm_nu hz_nn ha_nn hnu_nn
    (((((continuousOn_const.mul hc_a).mul hc_z).add (continuousOn_const.mul hc_nu)).add
      continuousOn_const).add continuousOn_const).integrableOn_Icc

end Papers.arxiv_2512_23188
