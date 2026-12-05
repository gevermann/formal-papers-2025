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

public import Papers.arxiv_2512_23188.SIRDModel
public import Papers.arxiv_2512_23188.SIRHamiltonian

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Matrix.Normed

/-!
# SIRD CTMC Hamiltonian, HJB Verification with Terminal Mortality Cost, and FBODE Equilibrium

SIRD CTMC Hamiltonian minimization, box-projected/unclipped controls
(`\eqref{eq:alphaS_d}`--`\eqref{eq:Nu_d}`), backward HJB drifts with terminal mortality cost
`u_T^k(D) = D^k`, coupled FBODE verification, zero-mortality SIR
reduction, and explicit positive-mortality witness (`arXiv:2512.23188`, SI Section 6, lines
894--958), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SIRDStateVec`, `sirdTerminalValue`, `sirdHamiltonian`, `sirdUnclippedAlphaS`, `sirdOptAlphaS`,
  `sirdOptAlpha`, `sirdUnclippedNu`, `sirdOptNuBounded`, `sirdOptNuUnbounded`,
  `sirdHamiltonian_optBounded_le`, `sirdHamiltonian_optUnbounded_le`.
* `sirdOptAlphaControl`, `sirdOptNuBoundedControl`, `sirdOptNuUnboundedControl`,
  `sirdHJBDriftOf`, `sirdHJBDriftBounded`, `sirdHJBDriftUnbounded`, `sirdFBODESolProp`,
  `IsBoundedSIRDFBODESolution`, `IsSIRDFBODESolution`.
* `sirdValueFun`, `sirdBoundedValueFun`, `sirdFBODE_bounded_verification`,
  `sirdFBODE_unbounded_verification`, `sirdFBODE_bounded_verification_of_boundedPolicy`,
  `sirdFBODE_unbounded_verification_of_boundedPolicy`, `sirdFBODE_interior_unclipped`.
* `isBoundedSIRDFBODESolution_of_sir`, `exists_positive_mortality_isSIRDFBODESolution`.

## Source correspondence

* SI Section 6 (`\label{the:fbode_sird}`, `\eqref{eq:alphaS_d}`--`\eqref{eq:FBODE_sird}`, lines
  894--958) & `\label{assu:fbode}` (with `\bar{\lambda} ≤ 1`) of `arXiv:2512.23188`:
  `sirdFBODE_bounded_verification`, `sirdFBODE_unbounded_verification`,
  `sirdFBODE_bounded_verification_of_boundedPolicy`,
  `sirdFBODE_unbounded_verification_of_boundedPolicy`, `sirdFBODE_interior_unclipped`.

## Formalization Notes

SI Section 6 (`\label{the:fbode_sird}`, lines 924--928) displays unclipped controls; verification
uses box-projected controls and `sirdFBODE_interior_unclipped` recovers the unclipped interior
forms.
-/

public section

namespace Papers.arxiv_2512_23188

open Dynamics Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

/-- SIRD compartment vector `EuclideanSpace ℝ SIRDState`. -/
abbrev SIRDStateVec := EuclideanSpace ℝ SIRDState

private lemma contOn_sirdProj {T : ℝ} {u : ℝ → SIRDStateVec} (hc : ContinuousOn u (Icc 0 T))
    (e : SIRDState) : ContinuousOn (fun t ↦ u t e) (Icc 0 T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn hc

private lemma cont_sirdProjIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Continuous fun t ↦ f (projIcc 0 T hT t) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 T hT t).2

/-! ### 1. SIRD Terminal Value, CTMC Hamiltonian, and Pointwise Optimal Controls -/

section SIRDHamiltonian
variable (P : SIRDParams) (lam : Policy) (k : PopulationGroup)

/-- Terminal value vector `u_T^k(e) = D^k` at `e = .D` and `0` on `{S, I, R}`. -/
def sirdTerminalValue : SIRDStateVec := WithLp.toLp 2 fun e ↦ if e = .D then P.deathCost k else 0
lemma sirdTerminalValue_def : sirdTerminalValue P k =
    WithLp.toLp 2 fun e ↦ if e = .D then P.deathCost k else 0 := by rfl
@[simp, grind =] theorem sirdTerminalValue_apply (e : SIRDState) :
    sirdTerminalValue P k e = if e = .D then P.deathCost k else 0 := by rfl

section StateControls
variable (t z : ℝ)

/-- Controlled SIRD CTMC Hamiltonian `∑ e', Q(e, e') u(e') + f(t, e, a, nu)` for group `k`. -/
def sirdHamiltonian (e : SIRDState) (a nu : ℝ) (u : SIRDStateVec) : ℝ :=
  ∑ e', controlledSIRDGenerator P k z a nu e e' * u e' + sirdRunningCost P lam k t e a nu
lemma sirdHamiltonian_def (e : SIRDState) (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z e a nu u = ∑ e', controlledSIRDGenerator P k z a nu e e' * u e' +
      sirdRunningCost P lam k t e a nu := by rfl
@[simp, grind =] theorem sirdHamiltonian_S (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z .S a nu u = P.base.cLam k * (desiredSocialization P.base lam k .S
      t - a) ^ 2 + P.base.cNu k * nu ^ 2 + P.base.beta k * a * z * (u .I - u .S) +
      P.base.kappa k * nu * (u .R - u .S) := by simp [sirdHamiltonian_def, sum_SIRDState]; ring
@[simp, grind =] theorem sirdHamiltonian_I (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z .I a nu u = (desiredSocialization P.base lam k .I t - a) ^ 2 +
      P.base.cI k + (1 - P.rho k) * P.base.gamma k * (u .R - u .I) +
      P.rho k * P.base.gamma k * (u .D - u .I) := by simp [sirdHamiltonian_def, sum_SIRDState]; ring
@[simp, grind =] theorem sirdHamiltonian_R (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z .R a nu u = (desiredSocialization P.base lam k .R t - a) ^ 2 +
      P.base.eta k * (u .S - u .R) := by simp [sirdHamiltonian_def, sum_SIRDState]; ring
@[simp, grind =] theorem sirdHamiltonian_D (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z .D a nu u = 0 := by simp [sirdHamiltonian_def]

private lemma sirdHamiltonian_S_eq_quad (a nu : ℝ) (u : SIRDStateVec) :
    sirdHamiltonian P lam k t z .S a nu u = quadControlObjective (P.base.cLam k)
      (2 * P.base.cLam k * desiredSocialization P.base lam k .S t + P.base.beta k * z *
        (u .S - u .I)) (P.base.cLam k * (desiredSocialization P.base lam k .S t) ^ 2) a +
      quadControlObjective (P.base.cNu k) (P.base.kappa k * (u .S - u .R)) 0 nu := by
  simp only [sirdHamiltonian_S, quadControlObjective_apply]; ring

/-- Unclipped interior best-response socialization formula in state `S`. -/
noncomputable def sirdUnclippedAlphaS (u : SIRDStateVec) : ℝ :=
  desiredSocialization P.base lam k .S t + P.base.beta k * z * (u .S - u .I) / (2 * P.base.cLam k)
lemma sirdUnclippedAlphaS_def (u : SIRDStateVec) : sirdUnclippedAlphaS P lam k t z u =
    desiredSocialization P.base lam k .S t +
      P.base.beta k * z * (u .S - u .I) / (2 * P.base.cLam k) := by rfl
/-- Box-projected `[0, 1]` optimal SIRD socialization control in state `S`. -/
noncomputable def sirdOptAlphaS (u : SIRDStateVec) : ℝ := quadControlMinimizer zero_le_one
  (P.base.cLam k) (2 * P.base.cLam k * desiredSocialization P.base lam k .S t +
    P.base.beta k * z * (u .S - u .I))
lemma sirdOptAlphaS_def (u : SIRDStateVec) : sirdOptAlphaS P lam k t z u =
    quadControlMinimizer zero_le_one (P.base.cLam k) (2 * P.base.cLam k *
      desiredSocialization P.base lam k .S t + P.base.beta k * z * (u .S - u .I)) := by rfl
/-- State-dependent optimal SIRD socialization control on `SIRState`. -/
noncomputable def sirdOptAlpha (u : SIRDStateVec) (e : SIRState) : ℝ := match e with
  | .S => sirdOptAlphaS P lam k t z u | .I => desiredSocialization P.base lam k .I t
  | .R => desiredSocialization P.base lam k .R t
lemma sirdOptAlpha_def (u : SIRDStateVec) (e : SIRState) : sirdOptAlpha P lam k t z u e =
    match e with
      | .S => sirdOptAlphaS P lam k t z u | .I => desiredSocialization P.base lam k .I t
      | .R => desiredSocialization P.base lam k .R t := by rfl
@[simp, grind =] theorem sirdOptAlpha_S (u : SIRDStateVec) :
    sirdOptAlpha P lam k t z u .S = sirdOptAlphaS P lam k t z u := by rfl
@[simp, grind =] theorem sirdOptAlpha_I (u : SIRDStateVec) :
    sirdOptAlpha P lam k t z u .I = desiredSocialization P.base lam k .I t := by rfl
@[simp, grind =] theorem sirdOptAlpha_R (u : SIRDStateVec) :
    sirdOptAlpha P lam k t z u .R = desiredSocialization P.base lam k .R t := by rfl
/-- `sirdOptAlphaS` always lies in `[0, 1]`. -/
theorem sirdOptAlphaS_mem_Icc (u : SIRDStateVec) :
    sirdOptAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1 := quadControlMinimizer_mem_Icc _ _ _
end StateControls

/-- Unclipped interior best-response SIRD vaccination formula in state `S`. -/
noncomputable def sirdUnclippedNu (u : SIRDStateVec) : ℝ :=
  P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k)
lemma sirdUnclippedNu_def (u : SIRDStateVec) :
    sirdUnclippedNu P k u = P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k) := by rfl
/-- Box-projected `[0, V]` optimal SIRD vaccination control. -/
noncomputable def sirdOptNuBounded {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) : ℝ :=
  quadControlMinimizer hV (P.base.cNu k) (P.base.kappa k * (u .S - u .R))
lemma sirdOptNuBounded_def {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) : sirdOptNuBounded P k hV u =
    quadControlMinimizer hV (P.base.cNu k) (P.base.kappa k * (u .S - u .R)) := by rfl
/-- Unbounded `[0, ∞)` optimal SIRD vaccination control `max 0 (sirdUnclippedNu P k u)`. -/
noncomputable def sirdOptNuUnbounded (u : SIRDStateVec) : ℝ :=
  max 0 (P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k))
lemma sirdOptNuUnbounded_def (u : SIRDStateVec) : sirdOptNuUnbounded P k u =
    max 0 (P.base.kappa k * (u .S - u .R) / (2 * P.base.cNu k)) := by rfl
/-- `sirdOptNuBounded` always lies in `[0, V]`. -/
theorem sirdOptNuBounded_mem_Icc {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) :
    sirdOptNuBounded P k hV u ∈ Icc (0 : ℝ) V := quadControlMinimizer_mem_Icc hV _ _
/-- `sirdOptNuUnbounded` is always nonnegative. -/
theorem sirdOptNuUnbounded_nonneg (u : SIRDStateVec) : 0 ≤ sirdOptNuUnbounded P k u :=
  le_max_left _ _
/-- When `0 ≤ sirdUnclippedNu P k u`, `sirdOptNuUnbounded` equals `sirdUnclippedNu`. -/
theorem sirdOptNuUnbounded_eq_sirdUnclippedNu (u : SIRDStateVec)
    (hnn : 0 ≤ sirdUnclippedNu P k u) : sirdOptNuUnbounded P k u = sirdUnclippedNu P k u :=
  max_eq_right hnn
end SIRDHamiltonian

section SIRDPointwiseOpt
variable {P : SIRDParams}

/-- Every state component of `sirdOptAlpha` lies in `[0, 1]` on `[0, T]`. -/
theorem sirdOptAlpha_mem_Icc (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ)
    (u : SIRDStateVec) (e : SIRState) : sirdOptAlpha P lam k t z u e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> [exact sirdOptAlphaS_mem_Icc P lam k t z u;
    exact desiredSocialization_mem_Icc hP.base_admissible hlam k .I ht;
    exact desiredSocialization_mem_Icc hP.base_admissible hlam k .R ht]

private lemma quadMin_eq_div {u0 B : ℝ} (hu : 0 ≤ u0) (hB : 0 < B) (a : ℝ)
    (hm : a / (2 * B) ∈ Icc (0 : ℝ) u0) : quadControlMinimizer hu B a = a / (2 * B) :=
  quadControlMinimizer_eq_div_of_mem hu hB ⟨by nlinarith [(le_div_iff₀ (by linarith)).mp hm.1],
    by nlinarith [(div_le_iff₀ (by linarith)).mp hm.2]⟩

/-- When `sirdUnclippedAlphaS` lies in `[0, 1]`, `sirdOptAlphaS` agrees with it. -/
theorem sirdOptAlphaS_eq_sirdUnclippedAlphaS (hP : IsAdmissibleSIRDParams P) (lam : Policy)
    (k : PopulationGroup) (t z : ℝ) (u : SIRDStateVec)
    (hm : sirdUnclippedAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1) :
    sirdOptAlphaS P lam k t z u = sirdUnclippedAlphaS P lam k t z u := by
  have hc := hP.base_admissible.cLam_pos k
  have hd : (2 * P.base.cLam k * desiredSocialization P.base lam k .S t + P.base.beta k * z *
      (u .S - u .I)) / (2 * P.base.cLam k) = sirdUnclippedAlphaS P lam k t z u := by
    rw [sirdUnclippedAlphaS_def]; field_simp [hc.ne']
  exact hd ▸ quadMin_eq_div zero_le_one hc _ (hd.symm ▸ hm)

/-- When `sirdUnclippedNu` lies in `[0, V]`, `sirdOptNuBounded` agrees with it. -/
theorem sirdOptNuBounded_eq_sirdUnclippedNu (hP : IsAdmissibleSIRDParams P) (k : PopulationGroup)
    {V : ℝ} (hV : 0 ≤ V) (u : SIRDStateVec) (hm : sirdUnclippedNu P k u ∈ Icc (0 : ℝ) V) :
    sirdOptNuBounded P k hV u = sirdUnclippedNu P k u :=
  quadMin_eq_div hV (hP.base_admissible.cNu_pos k) _ hm

private lemma isMinOn_Ici_sirdQuad {B : ℝ} (hB : 0 < B) (a c v : ℝ) (hv : 0 ≤ v) :
    quadControlObjective B a c (max 0 (a / (2 * B))) ≤ quadControlObjective B a c v := by
  set w := max 0 (a / (2 * B)); have hlin : 0 ≤ (2 * B * w - a) * (v - w) := by
    rcases le_total a 0 with ha | ha
    · rw [show w = 0 from max_eq_left (div_nonpos_of_nonpos_of_nonneg ha (by linarith))]; nlinarith
    · rw [show w = a / (2 * B) from max_eq_right (div_nonneg ha (by linarith)),
        show 2 * B * (a / (2 * B)) - a = 0 by field_simp [hB.ne']; ring, zero_mul]
  nlinarith [quadControlObjective_sub_eq B a c v w, mul_nonneg hB.le (sq_nonneg (v - w))]

/-- Bounded SIRD Hamiltonian minimization on `[0, 1] × [0, V]` (and `0 ≤ 0` at `D`). -/
theorem sirdHamiltonian_optBounded_le (lam : Policy) (k : PopulationGroup)
    (hP : IsAdmissibleSIRDParams P) {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : SIRDStateVec)
    (e : SIRDState) {a' nu' : ℝ} (ha' : a' ∈ Icc (0 : ℝ) 1) (hnu' : nu' ∈ Icc (0 : ℝ) V) :
    sirdHamiltonian P lam k t z e (sirdSocializationAt
      (fun e' _ ↦ sirdOptAlpha P lam k t z u e') e t) (sirdOptNuBounded P k hV u) u ≤
      sirdHamiltonian P lam k t z e a' nu' u := by
  cases e
  · rw [sirdHamiltonian_S_eq_quad, sirdHamiltonian_S_eq_quad]
    simp only [sirdSocializationAt_apply, sirdOptAlpha_S, sirdOptAlphaS_def, sirdOptNuBounded_def]
    exact add_le_add (isMinOn_quadControlObjective zero_le_one (hP.base_admissible.cLam_pos k) _ _
      ha') (isMinOn_quadControlObjective hV (hP.base_admissible.cNu_pos k) _ _ hnu')
  all_goals simp [sq_nonneg]

/-- Unbounded SIRD Hamiltonian minimization on `[0, 1] × [0, ∞)` (and `0 ≤ 0` at `D`). -/
theorem sirdHamiltonian_optUnbounded_le (lam : Policy) (k : PopulationGroup)
    (hP : IsAdmissibleSIRDParams P) (t z : ℝ) (u : SIRDStateVec) (e : SIRDState) {a' nu' : ℝ}
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hnu' : 0 ≤ nu') : sirdHamiltonian P lam k t z e
      (sirdSocializationAt (fun e' _ ↦ sirdOptAlpha P lam k t z u e') e t)
      (sirdOptNuUnbounded P k u) u ≤ sirdHamiltonian P lam k t z e a' nu' u := by
  cases e
  · rw [sirdHamiltonian_S_eq_quad, sirdHamiltonian_S_eq_quad]
    simp only [sirdSocializationAt_apply, sirdOptAlpha_S, sirdOptAlphaS_def,
      sirdOptNuUnbounded_def]
    exact add_le_add (isMinOn_quadControlObjective zero_le_one (hP.base_admissible.cLam_pos k) _ _
      ha') (isMinOn_Ici_sirdQuad (hP.base_admissible.cNu_pos k) _ _ _ hnu')
  all_goals simp [sq_nonneg]
end SIRDPointwiseOpt

/-! ### 2. Feedback Controls, Continuity, HJB Drifts, and Coupled FBODE Predicates -/

section SIRDFeedbackAndDrifts
variable (P : SIRDParams)

/-- Globally measurable closed-loop SIRD socialization control extended via `Set.projIcc`. -/
noncomputable def sirdOptAlphaControl (lam : Policy) (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (z : ℝ → ℝ) (u : ℝ → SIRDStateVec) (e : SIRState) (t : ℝ) : ℝ :=
  sirdOptAlpha P lam k (projIcc 0 T hT t) (z (projIcc 0 T hT t)) (u (projIcc 0 T hT t)) e
lemma sirdOptAlphaControl_def (lam : Policy) (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (z : ℝ → ℝ) (u : ℝ → SIRDStateVec) (e : SIRState) (t : ℝ) :
    sirdOptAlphaControl P lam k hT z u e t = sirdOptAlpha P lam k (projIcc 0 T hT t)
      (z (projIcc 0 T hT t)) (u (projIcc 0 T hT t)) e := by rfl
@[simp, grind =] theorem sirdOptAlphaControl_of_mem (lam : Policy) (k : PopulationGroup) {T : ℝ}
    (hT : 0 ≤ T) (z : ℝ → ℝ) (u : ℝ → SIRDStateVec) (e : SIRState) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sirdOptAlphaControl P lam k hT z u e t = sirdOptAlpha P lam k t (z t) (u t) e := by
  rw [sirdOptAlphaControl_def, projIcc_of_mem hT ht]

/-- Globally measurable closed-loop bounded SIRD vaccination control via `Set.projIcc`. -/
noncomputable def sirdOptNuBoundedControl (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T)
    (hV : 0 ≤ V) (u : ℝ → SIRDStateVec) (t : ℝ) : ℝ :=
  sirdOptNuBounded P k hV (u (projIcc 0 T hT t))
lemma sirdOptNuBoundedControl_def (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (u : ℝ → SIRDStateVec) (t : ℝ) : sirdOptNuBoundedControl P k hT hV u t =
      sirdOptNuBounded P k hV (u (projIcc 0 T hT t)) := by rfl
@[simp, grind =] theorem sirdOptNuBoundedControl_of_mem (k : PopulationGroup) {T V : ℝ}
    (hT : 0 ≤ T) (hV : 0 ≤ V) (u : ℝ → SIRDStateVec) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sirdOptNuBoundedControl P k hT hV u t = sirdOptNuBounded P k hV (u t) := by
  rw [sirdOptNuBoundedControl_def, projIcc_of_mem hT ht]

/-- Globally measurable closed-loop unbounded SIRD vaccination control via `Set.projIcc`. -/
noncomputable def sirdOptNuUnboundedControl (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → SIRDStateVec) (t : ℝ) : ℝ := sirdOptNuUnbounded P k (u (projIcc 0 T hT t))
lemma sirdOptNuUnboundedControl_def (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → SIRDStateVec) (t : ℝ) : sirdOptNuUnboundedControl P k hT u t =
      sirdOptNuUnbounded P k (u (projIcc 0 T hT t)) := by rfl
@[simp, grind =] theorem sirdOptNuUnboundedControl_of_mem (k : PopulationGroup) {T : ℝ}
    (hT : 0 ≤ T) (u : ℝ → SIRDStateVec) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sirdOptNuUnboundedControl P k hT u t = sirdOptNuUnbounded P k (u t) := by
  rw [sirdOptNuUnboundedControl_def, projIcc_of_mem hT ht]

private lemma contOn_sirdQuadMin {T u0 : ℝ} (hu : 0 ≤ u0) (B : ℝ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t ↦ quadControlMinimizer hu B (a t)) (Icc 0 T) := by
  simp only [quadControlMinimizer_apply, coe_projIcc]
  exact continuousOn_const.sup (continuousOn_const.inf (ha.div_const _))

/-- Continuity of `t ↦ sirdOptNuBounded P k hV (u t)` on `Icc 0 T`. -/
theorem continuousOn_sirdOptNuBounded (k : PopulationGroup) {T V : ℝ} (hV : 0 ≤ V)
    {u : ℝ → SIRDStateVec} (hc_u : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ sirdOptNuBounded P k hV (u t)) (Icc 0 T) := by
  simp only [sirdOptNuBounded_def]
  exact contOn_sirdQuadMin hV _ (continuousOn_const.mul
    ((contOn_sirdProj hc_u .S).sub (contOn_sirdProj hc_u .R)))

/-- Continuity of `t ↦ sirdOptNuUnbounded P k (u t)` on `Icc 0 T`. -/
theorem continuousOn_sirdOptNuUnbounded (k : PopulationGroup) {T : ℝ} {u : ℝ → SIRDStateVec}
    (hc_u : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ sirdOptNuUnbounded P k (u t)) (Icc 0 T) := by
  simp only [sirdOptNuUnbounded_def]
  exact continuousOn_const.sup ((continuousOn_const.mul
    ((contOn_sirdProj hc_u .S).sub (contOn_sirdProj hc_u .R))).div_const _)

/-- Continuity of `t ↦ sirdOptAlpha P lam k t (z t) (u t) e` on `Icc 0 T`. -/
theorem continuousOn_sirdOptAlpha {lam : Policy} (k : PopulationGroup) {T : ℝ}
    (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → SIRDStateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) (e : SIRState) :
    ContinuousOn (fun t ↦ sirdOptAlpha P lam k t (z t) (u t) e) (Icc 0 T) := by
  cases e
  · simp only [sirdOptAlpha_S, sirdOptAlphaS_def]
    exact contOn_sirdQuadMin zero_le_one _ ((continuousOn_const.mul
      (continuousOn_desiredSocialization (P := P.base) hlam k .S)).add
      ((continuousOn_const.mul hc_z).mul
        ((contOn_sirdProj hc_u .S).sub (contOn_sirdProj hc_u .I))))
  all_goals simpa using continuousOn_desiredSocialization (P := P.base) hlam k _

private lemma meas_mem_sirdOptAlpha {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T)
    {z : ℝ → ℝ} {u : ℝ → SIRDStateVec} (hc_z : ContinuousOn z (Icc 0 T))
    (hc_u : ContinuousOn u (Icc 0 T)) :
    (∀ e, Measurable (sirdOptAlphaControl P lam k hT z u e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, sirdOptAlphaControl P lam k hT z u e t ∈ Icc (0 : ℝ) 1) :=
  ⟨fun e ↦ (cont_sirdProjIcc hT (continuousOn_sirdOptAlpha P k hlam hc_z hc_u e)).measurable,
   fun e t ht ↦ sirdOptAlphaControl_of_mem P lam k hT z u e ht ▸
     sirdOptAlpha_mem_Icc hP hlam k ht (z t) (u t) e⟩

/-- Closed-loop bounded SIRD feedback controls satisfy `IsBoundedSIRControl` on `[0, T]`. -/
theorem isBoundedSIRControl_sirdOptControlsBounded {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → SIRDStateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) :
    IsBoundedSIRControl T V (sirdOptAlphaControl P lam k hT z u)
      (sirdOptNuBoundedControl P k hT hV u) :=
  let ⟨hm, hb⟩ := meas_mem_sirdOptAlpha hP k hT hlam hc_z hc_u
  ⟨hm, hb, (cont_sirdProjIcc hT (continuousOn_sirdOptNuBounded P k hV hc_u)).measurable,
    fun t ht ↦ sirdOptNuBoundedControl_of_mem P k hT hV u ht ▸
      sirdOptNuBounded_mem_Icc P k hV (u t)⟩

/-- Closed-loop unbounded SIRD feedback controls satisfy `IsAdmissibleSIRControl` on `[0, T]`. -/
theorem isAdmissibleSIRControl_sirdOptControlsUnbounded {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → SIRDStateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) :
    IsAdmissibleSIRControl T (sirdOptAlphaControl P lam k hT z u)
      (sirdOptNuUnboundedControl P k hT u) :=
  let ⟨hm, hb⟩ := meas_mem_sirdOptAlpha hP k hT hlam hc_z hc_u
  let hc_nu := cont_sirdProjIcc hT (continuousOn_sirdOptNuUnbounded P k hc_u)
  ⟨hm, hb, hc_nu.measurable, fun t ht ↦ sirdOptNuUnboundedControl_of_mem P k hT u ht ▸
    sirdOptNuUnbounded_nonneg P k (u t), (hc_nu.pow 2).continuousOn.integrableOn_Icc⟩

variable (lam : Policy) (k : PopulationGroup)

/-- Backward SIRD HJB vector field `-H^k(..., sirdOptAlpha, nu)` for vaccination rule `nu`. -/
noncomputable def sirdHJBDriftOf (nu : SIRDStateVec → ℝ) (t z : ℝ) (u : SIRDStateVec) :
    SIRDStateVec := WithLp.toLp 2 fun e ↦ -sirdHamiltonian P lam k t z e
  (sirdSocializationAt (fun e' _ ↦ sirdOptAlpha P lam k t z u e') e t) (nu u) u
lemma sirdHJBDriftOf_def (nu : SIRDStateVec → ℝ) (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftOf P lam k nu t z u = WithLp.toLp 2 fun e ↦ -sirdHamiltonian P lam k t z e
      (sirdSocializationAt (fun e' _ ↦ sirdOptAlpha P lam k t z u e') e t) (nu u) u := by rfl
@[simp, grind =] theorem sirdHJBDriftOf_apply (nu : SIRDStateVec → ℝ) (t z : ℝ)
    (u : SIRDStateVec) (e : SIRDState) : sirdHJBDriftOf P lam k nu t z u e =
      -sirdHamiltonian P lam k t z e
        (sirdSocializationAt (fun e' _ ↦ sirdOptAlpha P lam k t z u e') e t) (nu u) u := by rfl

/-- Bounded backward SIRD HJB vector field `-H^k(..., sirdOptAlpha, sirdOptNuBounded)`. -/
noncomputable def sirdHJBDriftBounded {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : SIRDStateVec) :
    SIRDStateVec := sirdHJBDriftOf P lam k (sirdOptNuBounded P k hV) t z u
lemma sirdHJBDriftBounded_def {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftBounded P lam k hV t z u =
      sirdHJBDriftOf P lam k (sirdOptNuBounded P k hV) t z u := by rfl
@[simp, grind =] theorem sirdHJBDriftBounded_S {V : ℝ} (hV : 0 ≤ V) (t z : ℝ)
    (u : SIRDStateVec) : sirdHJBDriftBounded P lam k hV t z u .S = P.base.beta k *
      sirdOptAlphaS P lam k t z u * z * (u .S - u .I) + P.base.kappa k *
      sirdOptNuBounded P k hV u * (u .S - u .R) - P.base.cLam k * (desiredSocialization P.base lam
      k .S t - sirdOptAlphaS P lam k t z u) ^ 2 -
      P.base.cNu k * (sirdOptNuBounded P k hV u) ^ 2 := by simp [sirdHJBDriftBounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftBounded_I {V : ℝ} (hV : 0 ≤ V) (t z : ℝ)
    (u : SIRDStateVec) : sirdHJBDriftBounded P lam k hV t z u .I =
      (1 - P.rho k) * P.base.gamma k * (u .I - u .R) + P.rho k * P.base.gamma k * (u .I - u .D) -
      P.base.cI k := by simp [sirdHJBDriftBounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftBounded_R {V : ℝ} (hV : 0 ≤ V) (t z : ℝ)
    (u : SIRDStateVec) : sirdHJBDriftBounded P lam k hV t z u .R = P.base.eta k * (u .R - u .S) :=
  by simp [sirdHJBDriftBounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftBounded_D {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftBounded P lam k hV t z u .D = 0 := by simp [sirdHJBDriftBounded_def]

/-- Unbounded backward SIRD HJB vector field `-H^k(..., sirdOptAlpha, sirdOptNuUnbounded)`. -/
noncomputable def sirdHJBDriftUnbounded (t z : ℝ) (u : SIRDStateVec) : SIRDStateVec :=
  sirdHJBDriftOf P lam k (sirdOptNuUnbounded P k) t z u
lemma sirdHJBDriftUnbounded_def (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftUnbounded P lam k t z u =
      sirdHJBDriftOf P lam k (sirdOptNuUnbounded P k) t z u := by rfl
@[simp, grind =] theorem sirdHJBDriftUnbounded_S (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftUnbounded P lam k t z u .S = P.base.beta k * sirdOptAlphaS P lam k t z u * z *
      (u .S - u .I) + P.base.kappa k * sirdOptNuUnbounded P k u * (u .S - u .R) - P.base.cLam k *
      (desiredSocialization P.base lam k .S t - sirdOptAlphaS P lam k t z u) ^ 2 -
      P.base.cNu k * (sirdOptNuUnbounded P k u) ^ 2 := by simp [sirdHJBDriftUnbounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftUnbounded_I (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftUnbounded P lam k t z u .I = (1 - P.rho k) * P.base.gamma k * (u .I - u .R) +
      P.rho k * P.base.gamma k * (u .I - u .D) - P.base.cI k := by
  simp [sirdHJBDriftUnbounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftUnbounded_R (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftUnbounded P lam k t z u .R = P.base.eta k * (u .R - u .S) := by
  simp [sirdHJBDriftUnbounded_def]; ring
@[simp, grind =] theorem sirdHJBDriftUnbounded_D (t z : ℝ) (u : SIRDStateVec) :
    sirdHJBDriftUnbounded P lam k t z u .D = 0 := by simp [sirdHJBDriftUnbounded_def]

/-- Continuity of `t ↦ sirdHJBDriftOf P lam k nu t (z t) (u t)` along continuous paths. -/
theorem continuousOn_sirdHJBDriftOf {T : ℝ} (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ}
    {u : ℝ → SIRDStateVec} {nu : SIRDStateVec → ℝ} (hc_z : ContinuousOn z (Icc 0 T))
    (hc_u : ContinuousOn u (Icc 0 T)) (hc_nu : ContinuousOn (fun t ↦ nu (u t)) (Icc 0 T)) :
    ContinuousOn (fun t ↦ sirdHJBDriftOf P lam k nu t (z t) (u t)) (Icc 0 T) := by
  refine (PiLp.continuous_toLp 2 (fun _ : SIRDState ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ ?_)
  have haS := continuousOn_sirdOptAlpha P k hlam hc_z hc_u .S
  have hdS := continuousOn_desiredSocialization (P := P.base) hlam k .S
  have hu := contOn_sirdProj hc_u
  cases e <;> simp only [sirdHamiltonian_S, sirdHamiltonian_I, sirdHamiltonian_R,
    sirdHamiltonian_D, sirdSocializationAt_apply, sirdOptAlpha_S, sirdOptAlpha_I, sirdOptAlpha_R,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  · exact (((((continuousOn_const.mul ((hdS.sub haS).pow 2)).add (continuousOn_const.mul
      (hc_nu.pow 2))).add (((continuousOn_const.mul haS).mul hc_z).mul
        ((hu .I).sub (hu .S)))).add ((continuousOn_const.mul hc_nu).mul
          ((hu .R).sub (hu .S))))).neg
  · exact ((continuousOn_const.add (continuousOn_const.mul ((hu .R).sub (hu .I)))).add
      (continuousOn_const.mul ((hu .D).sub (hu .I)))).neg
  · exact (continuousOn_const.mul ((hu .S).sub (hu .R))).neg
  · exact continuousOn_const.neg

/-- Coupled forward-backward SIRD differential equation system. -/
def sirdFBODESolProp (nu : PopulationGroup → SIRDStateVec → ℝ)
    (drift : PopulationGroup → ℝ → ℝ → SIRDStateVec → SIRDStateVec) (T : ℝ)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (p k) (Icc 0 T)) ∧ (∀ k, ContinuousOn (u k) (Icc 0 T)) ∧
  (∀ k, p k 0 = P.p0SIRD k) ∧ (∀ k, u k T = sirdTerminalValue P k) ∧
  (∀ k, ∀ t ∈ Icc 0 T, p k t ∈ ODE.massSimplex SIRDState 1) ∧
  (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (p k) (controlledSIRDDrift P k (z k t)
    (sirdOptAlpha P lam k t (z k t) (u k t) .S) (nu k (u k t)) (p k t)) t) ∧
  (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (u k) (drift k t (z k t) (u k t)) t) ∧
  (∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P
    (fun l s ↦ desiredSocialization P.base lam l .I s) p k t)
@[simp, grind =] theorem sirdFBODESolProp_iff (nu : PopulationGroup → SIRDStateVec → ℝ)
    (drift : PopulationGroup → ℝ → ℝ → SIRDStateVec → SIRDStateVec) (T : ℝ)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) :
    sirdFBODESolProp P lam nu drift T p u z ↔ (∀ k, ContinuousOn (p k) (Icc 0 T)) ∧
      (∀ k, ContinuousOn (u k) (Icc 0 T)) ∧ (∀ k, p k 0 = P.p0SIRD k) ∧
      (∀ k, u k T = sirdTerminalValue P k) ∧
      (∀ k, ∀ t ∈ Icc 0 T, p k t ∈ ODE.massSimplex SIRDState 1) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (p k) (controlledSIRDDrift P k (z k t)
        (sirdOptAlpha P lam k t (z k t) (u k t) .S) (nu k (u k t)) (p k t)) t) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (u k) (drift k t (z k t) (u k t)) t) ∧
      (∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P
        (fun l s ↦ desiredSocialization P.base lam l .I s) p k t) := by rfl

/-- Coupled bounded SIRD FBODE solution predicate on `[0, T]`. -/
def IsBoundedSIRDFBODESolution (T V : ℝ) (hV : 0 ≤ V)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) : Prop :=
  sirdFBODESolProp P lam (fun k ↦ sirdOptNuBounded P k hV)
    (fun k ↦ sirdHJBDriftBounded P lam k hV) T p u z
@[simp, grind =] theorem isBoundedSIRDFBODESolution_iff (T V : ℝ) (hV : 0 ≤ V)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsBoundedSIRDFBODESolution P lam T V hV p u z ↔ sirdFBODESolProp P lam
      (fun k ↦ sirdOptNuBounded P k hV) (fun k ↦ sirdHJBDriftBounded P lam k hV) T p u z := by
  rfl

/-- Coupled unbounded SIRD FBODE solution predicate on `[0, T]`. -/
def IsSIRDFBODESolution (T : ℝ) (p u : PopulationGroup → ℝ → SIRDStateVec)
    (z : PopulationGroup → ℝ → ℝ) : Prop :=
  sirdFBODESolProp P lam (fun k ↦ sirdOptNuUnbounded P k)
    (fun k ↦ sirdHJBDriftUnbounded P lam k) T p u z
@[simp, grind =] theorem isSIRDFBODESolution_iff (T : ℝ)
    (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsSIRDFBODESolution P lam T p u z ↔ sirdFBODESolProp P lam (fun k ↦ sirdOptNuUnbounded P k)
      (fun k ↦ sirdHJBDriftUnbounded P lam k) T p u z := by rfl
end SIRDFeedbackAndDrifts

/-! ### 3. Value Functions, HJB Verification, and Coupled SIRD FBODE Theorem -/

section SIRDValueFuns
variable (P : SIRDParams) (lam : Policy) (k : PopulationGroup) (T : ℝ)

/-- Image of a control set `S` under `sirdExpectedCostFrom P lam k T z · · t e`. -/
noncomputable def sirdCostImage (z : ℝ → ℝ) (t : ℝ) (e : SIRDState)
    (S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ))) : Set ℝ :=
  (fun c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦ sirdExpectedCostFrom P lam k T z c.1 c.2 t e) '' S
lemma sirdCostImage_def (z : ℝ → ℝ) (t : ℝ) (e : SIRDState)
    (S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ))) : sirdCostImage P lam k T z t e S = (fun c :
      (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦ sirdExpectedCostFrom P lam k T z c.1 c.2 t e) '' S := by rfl
/-- Optimal SIRD value function over admissible controls starting from `(t, e)`. -/
noncomputable def sirdValueFun (z : ℝ → ℝ) (t : ℝ) (e : SIRDState) : ℝ :=
  sInf (sirdCostImage P lam k T z t e {c | IsAdmissibleSIRControl T c.1 c.2})
lemma sirdValueFun_def (z : ℝ → ℝ) (t : ℝ) (e : SIRDState) : sirdValueFun P lam k T z t e =
    sInf (sirdCostImage P lam k T z t e {c | IsAdmissibleSIRControl T c.1 c.2}) := by rfl
/-- Optimal SIRD value function over `V`-bounded controls starting from `(t, e)`. -/
noncomputable def sirdBoundedValueFun (V : ℝ) (z : ℝ → ℝ) (t : ℝ) (e : SIRDState) : ℝ :=
  sInf (sirdCostImage P lam k T z t e {c | IsBoundedSIRControl T V c.1 c.2})
lemma sirdBoundedValueFun_def (V : ℝ) (z : ℝ → ℝ) (t : ℝ) (e : SIRDState) :
    sirdBoundedValueFun P lam k T V z t e =
      sInf (sirdCostImage P lam k T z t e {c | IsBoundedSIRControl T V c.1 c.2}) := by rfl
end SIRDValueFuns

private lemma locIntGenSIRD_of_contOn_z {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ} (hc_z : ContinuousOn z (Icc 0 T))
    (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hctrl : IsAdmissibleSIRControl T a nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (a .S) nu) := by
  let zP : ℝ → ℝ := fun t ↦ z (projIcc 0 T hT t); have hzc := cont_sirdProjIcc hT hc_z
  rw [show controlledSIRDGeneratorPath P k T z (a .S) nu =
      controlledSIRDGeneratorPath P k T zP (a .S) nu from by
    ext t e e'; by_cases ht : t ∈ Icc 0 T <;> simp [ht, zP, projIcc_of_mem hT]]
  exact isLocallyIntegrableGenerator_controlledSIRDGeneratorPath hP k hzc.measurable
    hzc.continuousOn.integrableOn_Icc
    (fun t ht ↦ by simpa only [zP, projIcc_of_mem hT ht] using hz_nn t ht) hctrl

section SIRDMatrixEntryBridge
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
private def sirdMatCLM (e e' : SIRDState) : Matrix SIRDState SIRDState ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M e e', map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply e e' }
private lemma ac_ae_deriv_sird {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f F : ℝ → E} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (F s) s) : AbsolutelyContinuousOnInterval f t T ∧
      ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt f (F s) s := by
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htT
    ((hF.mono (Icc_subset_Icc ht le_rfl)).integrableOn_Icc)).mpr fun r hr ↦ ?_
  have hs := Icc_subset_Icc ht hr.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hf.mono hs)
    (fun s hs' ↦ hd s ⟨ht.trans_lt hs'.1, hs'.2.trans_le hr.2⟩)
    ((hF.mono hs).intervalIntegrable_of_Icc hr.1), add_sub_cancel]

private lemma sird_fbode_verif_core {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T)
    {p u : PopulationGroup → ℝ → SIRDStateVec} {z : PopulationGroup → ℝ → ℝ}
    (nuOpt : PopulationGroup → SIRDStateVec → ℝ) (nuCtrl : PopulationGroup → ℝ → ℝ)
    (S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ)))
    (hsol : sirdFBODESolProp P lam nuOpt (fun k ↦ sirdHJBDriftOf P lam k (nuOpt k)) T p u z)
    (hnu_mem : ∀ k, ∀ s ∈ Icc 0 T, nuCtrl k s = nuOpt k (u k s))
    (hc_nu_of : ∀ k, ContinuousOn (u k) (Icc 0 T) →
      ContinuousOn (fun t ↦ nuOpt k (u k t)) (Icc 0 T))
    (hopt_mem : ∀ k, ContinuousOn (z k) (Icc 0 T) → ContinuousOn (u k) (Icc 0 T) →
      (sirdOptAlphaControl P lam k hT (z k) (u k), nuCtrl k) ∈ S)
    (hS_adm : ∀ c ∈ S, IsAdmissibleSIRControl T c.1 c.2)
    (hmin : ∀ k, ∀ c ∈ S, ∀ s ∈ Icc 0 T, ∀ j, sirdHamiltonian P lam k s (z k s) j
      (sirdSocializationAt (fun e' _ ↦ sirdOptAlpha P lam k s (z k s) (u k s) e') j s)
      (nuOpt k (u k s)) (u k s) ≤
      sirdHamiltonian P lam k s (z k s) j (sirdSocializationAt c.1 j s) (c.2 s) (u k s)) :
    let aOpt := fun k ↦ sirdOptAlphaControl P lam k hT (z k) (u k)
    (∀ k, ∀ t ∈ Icc 0 T, ∀ e, sInf (sirdCostImage P lam k T (z k) t e S) = u k t e) ∧
    (∀ k, ∀ c ∈ S, sirdExpectedCost P lam k T (z k) (aOpt k) (nuCtrl k) ≤
      sirdExpectedCost P lam k T (z k) c.1 c.2) ∧
    (∀ k, ∀ t ∈ Icc 0 T, z k t = sirdAggregateZ P (fun l s ↦ aOpt l .I s)
      (fun l ↦ sirdStateFlow P l T (z l) (aOpt l .S) (nuCtrl l) (P.p0SIRD l)) k t) ∧
    (∀ k, EqOn (p k) (sirdStateFlow P k T (z k) (aOpt k .S) (nuCtrl k) (P.p0SIRD k)) (Icc 0 T)) ∧
    (∀ k, (aOpt k, nuCtrl k) ∈ S) := by
  intro aOpt; rcases hsol with ⟨hp_c, hu_c, hp0, huT, hp_mem, hp_d, hu_d, hz_eq⟩
  have hz_reg (k) : ContinuousOn (z k) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ z k t :=
    ⟨(continuousOn_sirdAggregateZ P _ _ k (fun l ↦ continuousOn_desiredSocialization
        (P := P.base) hlam l .I) hp_c).congr (hz_eq k), fun t ht ↦ hz_eq k t ht ▸
      sirdAggregateZ_nonneg hP (fun l ↦ (desiredSocialization_mem_Icc hP.base_admissible hlam l .I
        ht).1) fun l ↦ (hp_mem l t ht).1 .I⟩
  have hloc (k) {a nu} (hc : IsAdmissibleSIRControl T a nu) :=
    locIntGenSIRD_of_contOn_z hP k hT (hz_reg k).1 (hz_reg k).2 hc
  have hgroup (k) : (∀ t ∈ Icc 0 T, ∀ e, sInf (sirdCostImage P lam k T (z k) t e S) = u k t e) ∧
      (∀ c ∈ S, sirdExpectedCost P lam k T (z k) (aOpt k) (nuCtrl k) ≤
        sirdExpectedCost P lam k T (z k) c.1 c.2) := by
    have hF := continuousOn_sirdHJBDriftOf P lam k hlam (hz_reg k).1 (hu_c k) (hc_nu_of k (hu_c k))
    have hopt_k := hopt_mem k (hz_reg k).1 (hu_c k); have hopt := hS_adm _ hopt_k
    have hdp {a nu} (hc : IsAdmissibleSIRControl T a nu) {t} (ht : t ∈ Icc 0 T) (e) :
        let q := sirdStateFlowFrom P k T (z k) (a .S) nu t e
        let Φ := fun s ↦ ∑ e', q s e' * u k s e'
        AbsolutelyContinuousOnInterval Φ t T ∧ (∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt Φ
          (∑ j, q s j * (sirdHamiltonian P lam k s (z k s) j (sirdSocializationAt a j s) (nu s)
            (u k s) + sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) j -
            sirdRunningCost P lam k s j (sirdSocializationAt a j s) (nu s))) s) ∧
        u k t e = (∫ s in t..T, -deriv Φ s) + q T .D * P.deathCost k := by
      intro q Φ; have hgen := hloc k hc
      obtain ⟨hu_ac, hu_ae⟩ := ac_ae_deriv_sird ht.1 ht.2 (hu_c k) hF (hu_d k)
      let G := controlledSIRDGeneratorPath P k T (z k) (a .S) nu
      let qM : ℝ → SIRDState → ℝ := fun r e' ↦ Matrix.markovEvolution G t r e e'
      have hΦ_eq : Φ = fun s ↦ ∑ e', qM s e' * u k s e' := funext fun s ↦ Finset.sum_congr rfl
        fun e' _ ↦ congrArg (· * u k s e') (sirdStateFlowFrom_apply P k T (z k) (a .S) nu t e s e')
      have htm (e') : AbsolutelyContinuousOnInterval (fun s ↦ qM s e' * u k s e') t T :=
        ((sirdMatCLM e e').lipschitzWith.comp_absolutelyContinuousOnInterval
          (Matrix.absolutelyContinuousOnInterval_markovEvolution hgen ht.1 ht.2)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) e').lipschitzWith.comp_absolutelyContinuousOnInterval
            hu_ac)
      have hΦ_ac : AbsolutelyContinuousOnInterval Φ t T := by
        rw [hΦ_eq]; simp_rw [sum_SIRDState]
        exact (((htm .S).add (htm .I)).add (htm .R)).add (htm .D)
      refine ⟨hΦ_ac, ?_, ?_⟩
      · rw [hΦ_eq]; filter_upwards [Matrix.ae_hasDerivAt_markovEvolution hgen ht.1 ht.2, hu_ae,
          ae_restrict_mem measurableSet_Icc] with s hdq hdu hs
        refine (HasDerivAt.fun_sum fun e' _ ↦
          ((sirdMatCLM e e').hasFDerivAt.comp_hasDerivAt s hdq).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) e').hasFDerivAt.comp_hasDerivAt s hdu)).congr_deriv ?_
        have hGs := controlledSIRDGeneratorPath_of_mem P k T (z k) (a .S) nu
          (Icc_subset_Icc ht.1 le_rfl hs)
        change (∑ e', ((Matrix.markovEvolution G t s * G s) e e' * u k s e' +
          qM s e' * sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) e')) = _
        have hq_eq : (∑ e', qM s e' * sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) e') =
            ∑ j, q s j * sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) j :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [qM]; rw [← sirdStateFlowFrom_apply]
        rw [Finset.sum_add_distrib, show (∑ e', (Matrix.markovEvolution G t s * G s) e e' *
            u k s e') = ∑ j, q s j * (sirdHamiltonian P lam k s (z k s) j
              (sirdSocializationAt a j s) (nu s) (u k s) -
              sirdRunningCost P lam k s j (sirdSocializationAt a j s) (nu s)) from by
            simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]; dsimp only [G]
            rw [hGs, ← sirdStateFlowFrom_apply, sirdHamiltonian_def]
            congr 1; cases j <;> simp [sum_SIRDState],
          hq_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [intervalIntegral.integral_neg, hΦ_ac.integral_deriv_eq_sub,
          show Φ T = q T .D * P.deathCost k from by
            change ∑ e', q T e' * u k T e' = _; rw [huT k, sum_SIRDState]; simp,
          show Φ t = u k t e from by
            change ∑ e', q t e' * u k t e' = _
            simp [q, sirdStateFlowFrom_self, sirdBasisVec_apply]]
        ring
    have heq {t} (ht : t ∈ Icc 0 T) (e) :
        u k t e = sirdExpectedCostFrom P lam k T (z k) (aOpt k) (nuCtrl k) t e := by
      obtain ⟨_, hΦ_ae, hut⟩ := hdp hopt ht e; rw [hut, sirdExpectedCostFrom_def]
      refine congrArg (· + _ * P.deathCost k) (intervalIntegral.integral_congr_ae ?_)
      rw [ae_restrict_iff' measurableSet_Icc] at hΦ_ae
      filter_upwards [hΦ_ae] with s hds hs_ioc
      have hs := Ioc_subset_Icc_self (uIoc_of_le ht.2 ▸ hs_ioc)
      have hs0 := Icc_subset_Icc ht.1 le_rfl hs
      rw [(hds hs).deriv, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show sirdHamiltonian P lam k s (z k s) j (sirdSocializationAt (aOpt k) j s)
            (nuCtrl k s) (u k s) + sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) j = 0 from by
          cases j <;> simp [aOpt, hs0, hnu_mem k s hs0], zero_sub, mul_neg, neg_neg]
    have hle {c} (hc : c ∈ S) {t} (ht : t ∈ Icc 0 T) (e) :
        u k t e ≤ sirdExpectedCostFrom P lam k T (z k) c.1 c.2 t e := by
      have hadm := hS_adm c hc; obtain ⟨hΦ_ac, hΦ_ae, hut⟩ := hdp hadm ht e
      rw [hut, sirdExpectedCostFrom_def]
      refine add_le_add (intervalIntegral.integral_mono_ae_restrict ht.2
        hΦ_ac.intervalIntegrable_deriv.neg ((intervalIntegrable_iff_integrableOn_Icc_of_le
          ht.2).mpr (integrableOn_sirdExpectedCostFrom_integrand P k (hlam.continuousOn k)
            (hloc k hadm) hadm ht.1 ht.2 e)) ?_) le_rfl
      filter_upwards [hΦ_ae, ae_restrict_mem measurableSet_Icc] with s hds hs
      rw [hds.deriv, neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [show _ * _ + _ * (_ + _ - _) = sirdStateFlowFrom P k T (z k) (c.1 .S) c.2 t e s j *
        (sirdHamiltonian P lam k s (z k s) j (sirdSocializationAt c.1 j s) (c.2 s) (u k s) +
          sirdHJBDriftOf P lam k (nuOpt k) s (z k s) (u k s) j) by ring]
      exact mul_nonneg ((sirdStateFlowFrom_mem_massSimplex (hloc k hadm) ht.1 hs.1 e).1 j) (by
        rw [sirdHJBDriftOf_apply]; linarith [hmin k c hc s (Icc_subset_Icc ht.1 le_rfl hs) j])
    have hbdd {t} (ht : t ∈ Icc 0 T) (e) : BddBelow (sirdCostImage P lam k T (z k) t e S) :=
      ⟨0, fun _ ⟨_, hc, hce⟩ ↦ hce ▸ sirdExpectedCostFrom_nonneg hP lam (hloc k (hS_adm _ hc))
        ht.1 ht.2 e⟩
    refine ⟨fun t ht e ↦ le_antisymm ((csInf_le (hbdd ht e) ⟨_, hopt_k, rfl⟩).trans_eq
        (heq ht e).symm) (le_csInf ⟨_, _, hopt_k, rfl⟩ fun _ ⟨c, hc, hce⟩ ↦ hce ▸ hle hc ht
        e), fun c hc ↦ ?_⟩
    rw [sirdExpectedCost_eq_sum_sirdExpectedCostFrom P k hT (hlam.continuousOn k) (hloc k hopt)
        hopt, sirdExpectedCost_eq_sum_sirdExpectedCostFrom P k hT (hlam.continuousOn k)
        (hloc k (hS_adm c hc)) (hS_adm c hc)]
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      ((heq (left_mem_Icc.mpr hT) e).symm.le.trans (hle hc (left_mem_Icc.mpr hT) e))
      ((hP.p0SIRD_mem k).1 e)
  have hflow (k) :
      EqOn (p k) (sirdStateFlow P k T (z k) (aOpt k .S) (nuCtrl k) (P.p0SIRD k)) (Icc 0 T) := by
    have hz_c := (hz_reg k).1; have hp := contOn_sirdProj (hp_c k)
    have haS := (continuousOn_sirdOptAlpha P k hlam hz_c (hu_c k) .S).congr
      fun s hs ↦ sirdOptAlphaControl_of_mem P lam k hT (z k) (u k) .S hs
    have hnu := (hc_nu_of k (hu_c k)).congr (hnu_mem k)
    have hG : ContinuousOn
        (fun t ↦ controlledSIRDDrift P k (z k t) (aOpt k .S t) (nuCtrl k t) (p k t)) (Icc 0 T) :=
      (PiLp.continuous_toLp 2 (fun _ : SIRDState ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun
        e ↦ by cases e <;> simp only [controlledSIRDDrift_apply] <;> fun_prop)
    obtain ⟨hp_ac, hp_ae⟩ := ac_ae_deriv_sird le_rfl hT (hp_c k) hG fun t ht ↦ by
      have ht0 := Ioo_subset_Icc_self ht
      rw [show aOpt k .S t = _ from sirdOptAlphaControl_of_mem P lam k hT (z k) (u k) .S ht0,
        hnu_mem k t ht0]; exact hp_d k t ht
    exact eqOn_sirdStateFlow_of_ac (hloc k (hS_adm _ (hopt_mem k hz_c (hu_c k)))) hT hp_ac (hp0 k)
      hp_ae
  refine ⟨fun k ↦ (hgroup k).1, fun k ↦ (hgroup k).2, fun k t ht ↦ ?_, hflow,
    fun k ↦ hopt_mem k (hz_reg k).1 (hu_c k)⟩
  rw [hz_eq k t ht, sirdAggregateZ_def, sirdAggregateZ_def]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [show aOpt l .I t = _ from sirdOptAlphaControl_of_mem P lam l hT (z l) (u l) .I ht,
      sirdOptAlpha_I, ← hflow l ht]
end SIRDMatrixEntryBridge

private lemma sirdSocializationAt_mem_Icc {T : ℝ} {a : SIRState → ℝ → ℝ}
    (ha : ∀ e, ∀ t ∈ Icc 0 T, a e t ∈ Icc (0 : ℝ) 1) (j : SIRDState) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sirdSocializationAt a j s ∈ Icc (0 : ℝ) 1 := by cases j <;> simp [ha _ s hs]

/-- Coupled SIRD FBODE verification theorem for bounded vaccination controls `[0, V]`. -/
theorem sirdFBODE_bounded_verification {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) (hlam : IsContinuousPolicy lam T)
    {p u : PopulationGroup → ℝ → SIRDStateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsBoundedSIRDFBODESolution P lam T V hV p u z) :
    let hatAlpha := fun k ↦ sirdOptAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ sirdOptNuBoundedControl P k hT hV (u k)
    IsBoundedSIRDMFGNashEquilibrium P lam T V z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, sirdBoundedValueFun P lam k T V (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k) (sirdStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0SIRD k))
        (Icc 0 T)) := by
  intro hatAlpha hatNu
  obtain ⟨hval, hbr, hz_fp, hflow, hopt⟩ := sird_fbode_verif_core hP hT hlam
    (fun k ↦ sirdOptNuBounded P k hV) hatNu {c | IsBoundedSIRControl T V c.1 c.2} hsol
    (fun k _ hs ↦ sirdOptNuBoundedControl_of_mem _ _ _ _ _ hs)
    (fun k ↦ continuousOn_sirdOptNuBounded P k hV)
    (fun k hz_c hu_c ↦ isBoundedSIRControl_sirdOptControlsBounded hP k hT hV hlam hz_c hu_c)
    (fun _ hc ↦ hc.toAdmissible) fun k c hc s hs j ↦ sirdHamiltonian_optBounded_le lam k hP
      hV s (z k s) (u k s) j (sirdSocializationAt_mem_Icc hc.2.1 j hs) (hc.2.2.2 s hs)
  rw [isBoundedSIRDMFGNashEquilibrium_iff]
  exact ⟨⟨fun k ↦ (isBoundedSIRDBestResponseControl_iff _ _ _ _ _ _ _ _).mpr ⟨hopt k,
    fun a' n' h' ↦ hbr k (a', n') h'⟩, hz_fp⟩, fun k t ht e ↦ by
      rw [sirdBoundedValueFun_def]; exact hval k t ht e, hflow⟩

/-- Coupled SIRD FBODE verification theorem for unbounded vaccination controls `[0, ∞)`. -/
theorem sirdFBODE_unbounded_verification {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T)
    {p u : PopulationGroup → ℝ → SIRDStateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsSIRDFBODESolution P lam T p u z) :
    let hatAlpha := fun k ↦ sirdOptAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ sirdOptNuUnboundedControl P k hT (u k)
    IsSIRDMFGNashEquilibrium P lam T z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, sirdValueFun P lam k T (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k) (sirdStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0SIRD k))
        (Icc 0 T)) := by
  intro hatAlpha hatNu
  obtain ⟨hval, hbr, hz_fp, hflow, hopt⟩ := sird_fbode_verif_core hP hT hlam
    (fun k ↦ sirdOptNuUnbounded P k) hatNu {c | IsAdmissibleSIRControl T c.1 c.2} hsol
    (fun k _ hs ↦ sirdOptNuUnboundedControl_of_mem _ _ _ _ hs)
    (fun k ↦ continuousOn_sirdOptNuUnbounded P k)
    (fun k hz_c hu_c ↦ isAdmissibleSIRControl_sirdOptControlsUnbounded hP k hT hlam hz_c hu_c)
    (fun _ hc ↦ hc) fun k c hc s hs j ↦ sirdHamiltonian_optUnbounded_le lam k hP s (z k s)
      (u k s) j (sirdSocializationAt_mem_Icc hc.2.1 j hs) (hc.2.2.2.1 s hs)
  rw [isSIRDMFGNashEquilibrium_iff]
  exact ⟨⟨fun k ↦ (isSIRDBestResponseControl_iff _ _ _ _ _ _ _).mpr ⟨hopt k, fun a' n' h' ↦
    hbr k (a', n') h'⟩, hz_fp⟩, fun k t ht e ↦ by
      rw [sirdValueFun_def]; exact hval k t ht e, hflow⟩

/-- Coupled bounded SIRD FBODE verification theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem sirdFBODE_bounded_verification_of_boundedPolicy {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T V barLam : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1)
    {p u : PopulationGroup → ℝ → SIRDStateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsBoundedSIRDFBODESolution P lam T V hV p u z) :
    let hatAlpha := fun k ↦ sirdOptAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ sirdOptNuBoundedControl P k hT hV (u k)
    IsBoundedSIRDMFGNashEquilibrium P lam T V z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, sirdBoundedValueFun P lam k T V (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k) (sirdStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0SIRD k))
        (Icc 0 T)) :=
  sirdFBODE_bounded_verification hP hT hV (hlam.toContinuous hbar) hsol

/-- Coupled unbounded SIRD FBODE verification theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem sirdFBODE_unbounded_verification_of_boundedPolicy {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T barLam : ℝ} (hT : 0 ≤ T)
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1)
    {p u : PopulationGroup → ℝ → SIRDStateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsSIRDFBODESolution P lam T p u z) :
    let hatAlpha := fun k ↦ sirdOptAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ sirdOptNuUnboundedControl P k hT (u k)
    IsSIRDMFGNashEquilibrium P lam T z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, sirdValueFun P lam k T (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k) (sirdStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0SIRD k))
        (Icc 0 T)) :=
  sirdFBODE_unbounded_verification hP hT (hlam.toContinuous hbar) hsol

/-- SIRD interior unclipped equivalence: when unclipped controls lie in their feasible boxes,
equilibrium feedback controls agree verbatim with the unclipped closed-form expressions. -/
theorem sirdFBODE_interior_unclipped {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (z : PopulationGroup → ℝ → ℝ) (u : PopulationGroup → ℝ → SIRDStateVec) {t : ℝ}
    (ht : t ∈ Icc 0 T) (ha : sirdUnclippedAlphaS P lam k t (z k t) (u k t) ∈ Icc (0 : ℝ) 1) :
    sirdOptAlphaControl P lam k hT (z k) (u k) .S t =
      sirdUnclippedAlphaS P lam k t (z k t) (u k t) ∧
    sirdOptAlphaControl P lam k hT (z k) (u k) .I t = desiredSocialization P.base lam k .I t ∧
    sirdOptAlphaControl P lam k hT (z k) (u k) .R t = desiredSocialization P.base lam k .R t ∧
    (sirdUnclippedNu P k (u k t) ∈ Icc (0 : ℝ) V →
      sirdOptNuBoundedControl P k hT hV (u k) t = sirdUnclippedNu P k (u k t)) ∧
    (0 ≤ sirdUnclippedNu P k (u k t) →
      sirdOptNuUnboundedControl P k hT (u k) t = sirdUnclippedNu P k (u k t)) :=
  ⟨by rw [sirdOptAlphaControl_of_mem P lam k hT (z k) (u k) .S ht, sirdOptAlpha_S]
      exact sirdOptAlphaS_eq_sirdUnclippedAlphaS hP lam k t (z k t) (u k t) ha,
   by simp [ht], by simp [ht],
   fun hnuV ↦ sirdOptNuBoundedControl_of_mem P k hT hV (u k) ht ▸
     sirdOptNuBounded_eq_sirdUnclippedNu hP k hV (u k t) hnuV,
   fun hnu0 ↦ sirdOptNuUnboundedControl_of_mem P k hT (u k) ht ▸
     sirdOptNuUnbounded_eq_sirdUnclippedNu P k (u k t) hnu0⟩

/-! ### 4. SIR Reduction and Explicit Positive-Mortality Witness -/

private def sirToSIRDCLM : StateVec →L[ℝ] SIRDStateVec where
  toFun v := WithLp.toLp 2 fun | .D => 0 | .S => v .S | .I => v .I | .R => v .R
  map_add' _ _ := by ext e; cases e <;> simp
  map_smul' _ _ := by ext e; cases e <;> simp
  cont := (PiLp.continuous_toLp 2 (fun _ : SIRDState ↦ ℝ)).comp (continuous_pi fun
    | .D => continuous_const | .S => (EuclideanSpace.proj (𝕜 := ℝ) SIRState.S).continuous
    | .I => (EuclideanSpace.proj (𝕜 := ℝ) SIRState.I).continuous
    | .R => (EuclideanSpace.proj (𝕜 := ℝ) SIRState.R).continuous)

/-- When `rho = 0` and `deathCost = 0`, lifting any bounded SIR FBODE solution by setting
`D ↦ 0` yields a bounded SIRD FBODE solution. -/
theorem isBoundedSIRDFBODESolution_of_sir {P : SIRDParams} {lam : Policy} {T V : ℝ} (hV : 0 ≤ V)
    {p u : PopulationGroup → ℝ → StateVec} {z : PopulationGroup → ℝ → ℝ}
    (h0 : ∀ k, P.rho k = 0 ∧ P.deathCost k = 0 ∧ P.p0SIRD k = WithLp.toLp 2 fun
      | .D => 0 | .S => P.base.p0 k .S | .I => P.base.p0 k .I | .R => P.base.p0 k .R)
    (hsir : IsBoundedSIRFBODESolution P.base lam T V hV p u z) :
    IsBoundedSIRDFBODESolution P lam T V hV
      (fun k t ↦ WithLp.toLp 2 fun | .D => 0 | .S => p k t .S | .I => p k t .I | .R => p k t .R)
      (fun k t ↦ WithLp.toLp 2 fun | .D => 0 | .S => u k t .S | .I => u k t .I | .R => u k t .R)
      z := by
  rw [isBoundedSIRFBODESolution_iff] at hsir
  rcases hsir with ⟨hp_c, hu_c, hp0, huT, hp_mem, hp_d, hu_d, hz_eq⟩
  have haS (k t) : sirdOptAlphaS P lam k t (z k t) (sirToSIRDCLM (u k t)) =
      optAlphaS P.base lam k t (z k t) (u k t) := by
    simp [sirdOptAlphaS_def, optAlphaS_def, sirToSIRDCLM]
  have hnu (k t) : sirdOptNuBounded P k hV (sirToSIRDCLM (u k t)) =
      optNuBounded P.base k hV (u k t) := by
    simp [sirdOptNuBounded_def, optNuBounded_def, sirToSIRDCLM]
  refine ⟨fun k ↦ sirToSIRDCLM.continuous.comp_continuousOn (hp_c k),
    fun k ↦ sirToSIRDCLM.continuous.comp_continuousOn (hu_c k),
    fun k ↦ by ext e; rw [(h0 k).2.2, ← hp0 k],
    fun k ↦ by ext e; rw [sirdTerminalValue_apply, (h0 k).2.1]; cases e <;> simp [huT k],
    fun k t ht ↦ ⟨fun e ↦ by cases e <;> simp [(hp_mem k t ht).1 _], by
      rw [sum_SIRDState]; simp [(hp_mem k t ht).2.symm, sum_SIRState]⟩,
    fun k t ht ↦ (sirToSIRDCLM.hasFDerivAt.comp_hasDerivAt t (hp_d k t ht)).congr_deriv ?_,
    fun k t ht ↦ (sirToSIRDCLM.hasFDerivAt.comp_hasDerivAt t (hu_d k t ht)).congr_deriv ?_,
    fun k t ht ↦ by rw [hz_eq k t ht, aggregateInfectedSocialization_def, sirdAggregateZ_def]⟩
  · ext e; change sirToSIRDCLM (controlledSIRDrift _ _ _ _ _ _) e =
      controlledSIRDDrift P k (z k t) (sirdOptAlpha P lam k t (z k t) (sirToSIRDCLM (u k t)) .S)
        (sirdOptNuBounded P k hV (sirToSIRDCLM (u k t))) (sirToSIRDCLM (p k t)) e
    rw [sirdOptAlpha_S, haS, hnu]; cases e <;> simp [sirToSIRDCLM, controlledSIRDDrift_apply,
      (h0 k).1]
  · ext e; change sirToSIRDCLM (sirHJBDriftBounded _ _ _ _ _ _ _) e =
      sirdHJBDriftBounded P lam k hV t (z k t) (sirToSIRDCLM (u k t)) e
    cases e
    · simp only [sirToSIRDCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.toLp_apply, sirHJBDriftBounded_S, sirdHJBDriftBounded_S]
      change _ = P.base.beta k * sirdOptAlphaS P lam k t (z k t) (sirToSIRDCLM (u k t)) *
        z k t * ((u k t) .S - (u k t) .I) + P.base.kappa k *
        sirdOptNuBounded P k hV (sirToSIRDCLM (u k t)) * ((u k t) .S - (u k t) .R) -
        P.base.cLam k * (desiredSocialization P.base lam k .S t -
          sirdOptAlphaS P lam k t (z k t) (sirToSIRDCLM (u k t))) ^ 2 -
        P.base.cNu k * (sirdOptNuBounded P k hV (sirToSIRDCLM (u k t))) ^ 2
      rw [haS, hnu]
    all_goals simp [sirToSIRDCLM, (h0 k).1]

/-- Non-vacuity witness: explicit closed-form positive-mortality (`rho = 0.005`,
`deathCost = 80`, `cI = 1.05`, `gamma = 0.143`) solution satisfying BOTH `IsSIRDFBODESolution`
and `IsBoundedSIRDFBODESolution` on `[0, 1]` with `p = sirdBasisVec .S`, `z = 0`, `u .D = 80`,
`u .S = u .R = 0`, and strictly positive infection value `u k 0 .I ≠ 0`. -/
theorem exists_positive_mortality_isSIRDFBODESolution :
    ∃ (P : SIRDParams) (lam : Policy) (T V : ℝ) (hV : 0 ≤ V)
      (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ),
      0 < T ∧ 0 < V ∧ IsAdmissibleSIRDParams P ∧ IsContinuousPolicy lam T ∧
      (∀ k, 0 < P.rho k ∧ 0 < P.deathCost k ∧ 0 < u k 0 .I ∧ u k 0 .I ≠ 0) ∧
      IsSIRDFBODESolution P lam T p u z ∧ IsBoundedSIRDFBODESolution P lam T V hV p u z := by
  rcases isAdmissibleParams_calibratedSIRParams with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12⟩
  let P : SIRDParams := { calibratedSIRDParams with
    base := { calibratedSIRParams with cI := fun _ ↦ 1.05 }, p0SIRD := fun _ ↦ sirdBasisVec .S }
  have h0 := isAdmissibleSIRDParams_calibratedSIRDParams
  have hP : IsAdmissibleSIRDParams P := (isAdmissibleSIRDParams_iff P).mpr ⟨⟨h1, h2, h3, h4, h5,
    h6, h7, h8, h9, fun _ ↦ by norm_num, h11, h12⟩, h0.rho_mem, h0.deathCost_nonneg,
    fun _ ↦ sirdBasisVec_mem_massSimplex .S⟩
  have hlam := isContinuousPolicy_strictPolicy 1
  let rho : ℝ := 0.005; let gamma : ℝ := 0.143; let cI : ℝ := 1.05; let D : ℝ := 80
  let C : ℝ := (rho * gamma * D + cI) / gamma
  let phi : ℝ → ℝ := fun t ↦ C * (1 - Real.exp (gamma * (t - 1)))
  let p : PopulationGroup → ℝ → SIRDStateVec := fun _ _ ↦ sirdBasisVec .S
  let u : PopulationGroup → ℝ → SIRDStateVec :=
    fun _ t ↦ phi t • sirdBasisVec .I + D • sirdBasisVec .D
  let z : PopulationGroup → ℝ → ℝ := fun _ _ ↦ 0
  have ha_S (k : PopulationGroup) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      sirdOptAlphaS P strictPolicy k t 0 (u k t) =
        desiredSocialization P.base strictPolicy k .S t := by
    have hdes := desiredSocialization_mem_Icc hP.base_admissible hlam k .S ht
    rw [sirdOptAlphaS_def, show P.base.cLam k = 1 from calibratedSIRParams_cLam k]
    simp only [mul_zero, zero_mul, add_zero]
    exact (quadControlMinimizer_eq_div_of_mem zero_le_one one_pos
      ⟨by linarith [hdes.1], by linarith [hdes.2]⟩).trans (by ring)
  have hu_d' (t : ℝ) : HasDerivAt (fun s ↦ phi s • sirdBasisVec .I + D • sirdBasisVec .D)
      ((-(rho * gamma * D + cI) * Real.exp (gamma * (t - 1))) • sirdBasisVec .I) t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).sub_const 1).const_mul gamma).exp
      ).const_mul C).congr_deriv (by dsimp only [C]; field_simp; ring)).smul_const
      (sirdBasisVec .I) |>.add_const (D • sirdBasisVec .D)
  have hsol_of (nu : PopulationGroup → SIRDStateVec → ℝ) (hnu0 : ∀ k t, nu k (u k t) = 0) :
      sirdFBODESolProp P strictPolicy nu (fun k ↦ sirdHJBDriftOf P strictPolicy k (nu k))
        1 p u z := by
    refine ⟨fun _ ↦ continuousOn_const,
      fun _ ↦ (continuous_iff_continuousAt.mpr fun t ↦ (hu_d' t).continuousAt).continuousOn,
      fun _ ↦ rfl, fun k ↦ by ext e; cases e <;> simp [u, phi, P, D, sirdBasisVec_apply],
      fun _ _ _ ↦ sirdBasisVec_mem_massSimplex .S, fun k t _ ↦ ?_, fun k t ht ↦ ?_,
      fun k _ _ ↦ by
        rw [sirdAggregateZ_def]; symm
        exact Finset.sum_eq_zero fun l _ ↦ by simp [p, sirdBasisVec_apply]⟩
    · rw [hnu0, show controlledSIRDDrift P k 0 _ 0 (sirdBasisVec .S) = 0 from by
        ext e; cases e <;> simp [controlledSIRDDrift_apply, sirdBasisVec_apply]]
      exact hasDerivAt_const t (sirdBasisVec .S)
    · refine (hu_d' t).congr_deriv ?_; ext e; cases e
      · rw [sirdHJBDriftOf_apply, sirdSocializationAt_apply, sirdOptAlpha_S,
          ha_S k t (Ioo_subset_Icc_self ht), hnu0]; simp [sirdBasisVec_apply, u, z]
      · simp only [sirdHJBDriftOf_apply, sirdHamiltonian_I, sirdSocializationAt_apply,
          sirdOptAlpha_I, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add]
        rw [show P.rho k = rho from calibratedSIRDParams_rho k,
          show P.base.gamma k = gamma from calibratedSIRParams_gamma k]
        simp [sirdBasisVec_apply, u, P, phi, C]; field_simp; ring
      all_goals simp [sirdBasisVec_apply, u]
  have hu0_pos : 0 < phi 0 := mul_pos (by norm_num [C, rho, gamma, cI, D])
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num [gamma])))
  exact ⟨P, strictPolicy, 1, 1, zero_le_one, p, u, z, zero_lt_one, zero_lt_one, hP, hlam,
    fun k ↦ ⟨by rw [calibratedSIRDParams_rho]; norm_num,
      by rw [calibratedSIRDParams_deathCost]; norm_num,
      by simpa [u, sirdBasisVec_apply] using hu0_pos,
      by simpa [u, sirdBasisVec_apply] using hu0_pos.ne'⟩,
    hsol_of _ fun k t ↦ by simp [sirdOptNuUnbounded_def, u, sirdBasisVec_apply],
    hsol_of _ fun k t ↦ by simp [sirdOptNuBounded_def, u, sirdBasisVec_apply]⟩

end Papers.arxiv_2512_23188
