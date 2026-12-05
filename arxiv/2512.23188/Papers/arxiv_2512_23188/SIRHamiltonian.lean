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

import Mathlib.Topology.Order.ProjIcc

/-!
# CTMC Hamiltonian, Optimal Feedback Controls, and Coupled SIR FBODE System

Representative-agent CTMC Hamiltonian minimization, box-projected and unclipped optimal
socialization and vaccination feedback controls (`\eqref{eq:alphaS}`--`\eqref{eq:Nu}`), backward
Hamilton--Jacobi--Bellman vector fields, and coupled forward-backward ODE solution predicates
(`\eqref{eq:FBODE}`) from Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and
Gökçe Dayanıklı, *Incorporating Authority Perception, Economic Status, and Behavioral Response in
Infectious Disease Control* (`arXiv:2512.23188`, main text lines 282--332 and SI Section 2 lines
507--592).

## Main declarations

* `sirHamiltonian`, `unclippedAlphaS`, `optAlphaS`, `optAlpha`, `unclippedNu`, `optNuBounded`,
  `optNuUnbounded`: representative-agent CTMC Hamiltonian and box-projected / unclipped feedback
  controls.
* `sirHamiltonian_optBounded_le`, `sirHamiltonian_optUnbounded_le`, `optAlphaS_eq_unclippedAlphaS`,
  `optNuBounded_eq_unclippedNu`, `optNuUnbounded_eq_unclippedNu`: pointwise Hamiltonian
  minimization and interior unclipped agreement.
* `optAlphaControl`, `optNuBoundedControl`, `optNuUnboundedControl`,
  `isBoundedSIRControl_optControlsBounded`, `isAdmissibleSIRControl_optControlsUnbounded`:
  globally measurable closed-loop feedback controls on `[0, T]`.
* `sirHJBDriftOf`, `sirHJBDriftBounded`, `sirHJBDriftUnbounded`, `continuousOn_sirHJBDriftOf`,
  `sirFBODESolProp`, `IsBoundedSIRFBODESolution`, `IsSIRFBODESolution`: backward HJB vector fields
  and coupled forward-backward ODE solution predicates.

## Source correspondence

* Main text Equilibrium Characterization (lines 282--332) & SI Section 2 (`\label{the:fbode_sir}`,
  `\eqref{eq:alphaS}`--`\eqref{eq:FBODE}`, lines 507--592) of `arXiv:2512.23188`:
  `sirHamiltonian`, `unclippedAlphaS`, `optAlphaS`, `optAlpha`, `unclippedNu`, `optNuBounded`,
  `optNuUnbounded`, `sirHJBDriftBounded`, `sirHJBDriftUnbounded`, `IsBoundedSIRFBODESolution`,
  `IsSIRFBODESolution`.

## Formalization Notes

In SI Section 2 (`\label{the:fbode_sir}`, lines 511--514), the equilibrium socialization and
vaccination controls are displayed using unconstrained first-order formulas without projection onto
`[0, 1]` and `[0, V]` / `[0, ∞)`; `optAlpha`, `optNuBounded`, and `optNuUnbounded` project onto
their feasible sets while `optAlphaS_eq_unclippedAlphaS`, `optNuBounded_eq_unclippedNu`, and
`optNuUnbounded_eq_unclippedNu` recover the unclipped formulas in the interior.
-/

@[expose] public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

/-- State-indexed policy path `PopulationGroup → SIRState → ℝ → ℝ`. -/
abbrev Policy := PopulationGroup → SIRState → ℝ → ℝ
/-- SIR compartment vector `EuclideanSpace ℝ SIRState`. -/
abbrev StateVec := EuclideanSpace ℝ SIRState

private lemma contOn_proj {T : ℝ} {u : ℝ → StateVec} (hc : ContinuousOn u (Icc 0 T))
    (e : SIRState) : ContinuousOn (fun t ↦ u t e) (Icc 0 T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn hc

private lemma cont_projIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Continuous fun t ↦ f (projIcc 0 T hT t) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 T hT t).2

/-! ### 1. CTMC Hamiltonian (`H^k`) and pointwise optimal controls -/

section Hamiltonian
variable (P : EpidemicParams) (lam : Policy) (k : PopulationGroup)
section StateControls
variable (t z : ℝ)

/-- Controlled CTMC Hamiltonian `∑ e', Q(e, e') u(e') + f(t, e, alpha, nu)` for group `k`. -/
def sirHamiltonian (e : SIRState) (a nu : ℝ) (u : StateVec) : ℝ :=
  ∑ e', controlledSIRGenerator P k z a nu e e' * u e' + runningCost P lam k t e a nu
lemma sirHamiltonian_def (e : SIRState) (a nu : ℝ) (u : StateVec) :
    sirHamiltonian P lam k t z e a nu u =
      ∑ e', controlledSIRGenerator P k z a nu e e' * u e' + runningCost P lam k t e a nu := rfl
@[simp, grind =] theorem sirHamiltonian_S (a nu : ℝ) (u : StateVec) :
    sirHamiltonian P lam k t z .S a nu u =
      P.cLam k * (desiredSocialization P lam k .S t - a) ^ 2 +
      P.cNu k * nu ^ 2 + P.beta k * a * z * (u .I - u .S) + P.kappa k * nu * (u .R - u .S) := by
  simp [sirHamiltonian_def, sum_SIRState]; ring
@[simp, grind =] theorem sirHamiltonian_I (a nu : ℝ) (u : StateVec) :
    sirHamiltonian P lam k t z .I a nu u =
      (desiredSocialization P lam k .I t - a) ^ 2 + P.cI k + P.gamma k * (u .R - u .I) := by
  simp [sirHamiltonian_def, sum_SIRState]; ring
@[simp, grind =] theorem sirHamiltonian_R (a nu : ℝ) (u : StateVec) :
    sirHamiltonian P lam k t z .R a nu u =
      (desiredSocialization P lam k .R t - a) ^ 2 + P.eta k * (u .S - u .R) := by
  simp [sirHamiltonian_def, sum_SIRState]; ring

private lemma sirHamiltonian_S_eq_quad (a nu : ℝ) (u : StateVec) :
    sirHamiltonian P lam k t z .S a nu u = Dynamics.quadControlObjective (P.cLam k)
      (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I))
      (P.cLam k * (desiredSocialization P lam k .S t) ^ 2) a +
      Dynamics.quadControlObjective (P.cNu k) (P.kappa k * (u .S - u .R)) 0 nu := by
  simp only [sirHamiltonian_S, Dynamics.quadControlObjective_apply]; ring

/-- Unclipped interior best-response socialization formula in the susceptible state. -/
noncomputable def unclippedAlphaS (u : StateVec) : ℝ :=
  desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I) / (2 * P.cLam k)
lemma unclippedAlphaS_def (u : StateVec) : unclippedAlphaS P lam k t z u =
    desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I) / (2 * P.cLam k) := rfl

/-- Box-projected `[0, 1]` optimal socialization control in the susceptible state. -/
noncomputable def optAlphaS (u : StateVec) : ℝ := Dynamics.quadControlMinimizer zero_le_one
  (P.cLam k) (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z * (u .S - u .I))
lemma optAlphaS_def (u : StateVec) : optAlphaS P lam k t z u = Dynamics.quadControlMinimizer
  zero_le_one (P.cLam k) (2 * P.cLam k * desiredSocialization P lam k .S t +
    P.beta k * z * (u .S - u .I)) := rfl

/-- State-dependent optimal socialization control `optAlpha`. -/
noncomputable def optAlpha (u : StateVec) (e : SIRState) : ℝ := match e with
  | .S => optAlphaS P lam k t z u
  | .I => desiredSocialization P lam k .I t
  | .R => desiredSocialization P lam k .R t
lemma optAlpha_def (u : StateVec) (e : SIRState) : optAlpha P lam k t z u e = match e with
    | .S => optAlphaS P lam k t z u
    | .I => desiredSocialization P lam k .I t
    | .R => desiredSocialization P lam k .R t := rfl
@[simp, grind =] theorem optAlpha_S (u : StateVec) :
    optAlpha P lam k t z u .S = optAlphaS P lam k t z u := rfl
@[simp, grind =] theorem optAlpha_I (u : StateVec) :
    optAlpha P lam k t z u .I = desiredSocialization P lam k .I t := rfl
@[simp, grind =] theorem optAlpha_R (u : StateVec) :
    optAlpha P lam k t z u .R = desiredSocialization P lam k .R t := rfl

/-- `optAlphaS` always lies in `[0, 1]`. -/
theorem optAlphaS_mem_Icc (u : StateVec) : optAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1 :=
  Dynamics.quadControlMinimizer_mem_Icc _ _ _
end StateControls

/-- Unclipped interior best-response vaccination formula. -/
noncomputable def unclippedNu (u : StateVec) : ℝ := P.kappa k * (u .S - u .R) / (2 * P.cNu k)
lemma unclippedNu_def (u : StateVec) :
    unclippedNu P k u = P.kappa k * (u .S - u .R) / (2 * P.cNu k) := rfl

/-- Box-projected `[0, V]` optimal vaccination control. -/
noncomputable def optNuBounded {V : ℝ} (hV : 0 ≤ V) (u : StateVec) : ℝ :=
  Dynamics.quadControlMinimizer hV (P.cNu k) (P.kappa k * (u .S - u .R))
lemma optNuBounded_def {V : ℝ} (hV : 0 ≤ V) (u : StateVec) : optNuBounded P k hV u =
    Dynamics.quadControlMinimizer hV (P.cNu k) (P.kappa k * (u .S - u .R)) := rfl

/-- Unbounded `[0, ∞)` optimal vaccination control `max 0 (unclippedNu P k u)`. -/
noncomputable def optNuUnbounded (u : StateVec) : ℝ :=
  max 0 (P.kappa k * (u .S - u .R) / (2 * P.cNu k))
lemma optNuUnbounded_def (u : StateVec) :
    optNuUnbounded P k u = max 0 (P.kappa k * (u .S - u .R) / (2 * P.cNu k)) := rfl

/-- `optNuBounded` always lies in `[0, V]`. -/
theorem optNuBounded_mem_Icc {V : ℝ} (hV : 0 ≤ V) (u : StateVec) :
    optNuBounded P k hV u ∈ Icc (0 : ℝ) V := Dynamics.quadControlMinimizer_mem_Icc hV _ _

/-- `optNuUnbounded` is always nonnegative. -/
theorem optNuUnbounded_nonneg (u : StateVec) : 0 ≤ optNuUnbounded P k u := le_max_left _ _

/-- When `0 ≤ unclippedNu P k u`, `optNuUnbounded` equals `unclippedNu`. -/
theorem optNuUnbounded_eq_unclippedNu (u : StateVec) (hnn : 0 ≤ unclippedNu P k u) :
    optNuUnbounded P k u = unclippedNu P k u := max_eq_right hnn
end Hamiltonian

section PointwiseOpt
variable {P : EpidemicParams}

/-- Every state component of `optAlpha` lies in `[0, 1]` on `[0, T]`. -/
theorem optAlpha_mem_Icc (hP : IsAdmissibleParams P) {lam : Policy} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ)
    (u : StateVec) (e : SIRState) : optAlpha P lam k t z u e ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact optAlphaS_mem_Icc P lam k t z u
  · exact desiredSocialization_mem_Icc hP hlam k .I ht
  · exact desiredSocialization_mem_Icc hP hlam k .R ht

/-- When `unclippedAlphaS` lies in `[0, 1]`, `optAlphaS` agrees with `unclippedAlphaS`. -/
theorem optAlphaS_eq_unclippedAlphaS (hP : IsAdmissibleParams P) (lam : Policy)
    (k : PopulationGroup) (t z : ℝ) (u : StateVec)
    (hmem : unclippedAlphaS P lam k t z u ∈ Icc (0 : ℝ) 1) :
    optAlphaS P lam k t z u = unclippedAlphaS P lam k t z u := by
  have hc := hP.cLam_pos k; have h2c : 0 < 2 * P.cLam k := by linarith
  have hdiv : (2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z *
      (u .S - u .I)) / (2 * P.cLam k) = unclippedAlphaS P lam k t z u := by
    rw [unclippedAlphaS_def]; field_simp [hc.ne']
  rw [← hdiv] at hmem; exact (Dynamics.quadControlMinimizer_eq_div_of_mem zero_le_one hc
    ⟨by nlinarith [(le_div_iff₀ h2c).mp hmem.1],
     by nlinarith [(div_le_iff₀ h2c).mp hmem.2]⟩).trans hdiv

/-- When `unclippedNu` lies in `[0, V]`, `optNuBounded` agrees with `unclippedNu`. -/
theorem optNuBounded_eq_unclippedNu (hP : IsAdmissibleParams P) (k : PopulationGroup) {V : ℝ}
    (hV : 0 ≤ V) (u : StateVec) (hmem : unclippedNu P k u ∈ Icc (0 : ℝ) V) :
    optNuBounded P k hV u = unclippedNu P k u := by
  have hc := hP.cNu_pos k; have h2c : 0 < 2 * P.cNu k := by linarith
  rw [unclippedNu_def] at hmem; exact Dynamics.quadControlMinimizer_eq_div_of_mem hV hc
    ⟨by nlinarith [(le_div_iff₀ h2c).mp hmem.1], by nlinarith [(div_le_iff₀ h2c).mp hmem.2]⟩

private lemma isMinOn_Ici_quad {B : ℝ} (hB : 0 < B) (a c v : ℝ) (hv : 0 ≤ v) :
    Dynamics.quadControlObjective B a c (max 0 (a / (2 * B))) ≤
      Dynamics.quadControlObjective B a c v := by
  set w := max 0 (a / (2 * B)); have hsub := Dynamics.quadControlObjective_sub_eq B a c v w
  have hlin : 0 ≤ (2 * B * w - a) * (v - w) := by
    rcases le_total a 0 with ha | ha
    · rw [show w = 0 from max_eq_left (div_nonpos_of_nonpos_of_nonneg ha (by linarith))]
      simp only [mul_zero, zero_sub, sub_zero]; exact mul_nonneg (neg_nonneg.mpr ha) hv
    · have hw : w = a / (2 * B) := max_eq_right (div_nonneg ha (by linarith))
      rw [show 2 * B * w - a = 0 by rw [hw]; field_simp [hB.ne']; ring, zero_mul]
  nlinarith [mul_nonneg hB.le (sq_nonneg (v - w))]

section OptBounds
variable (lam : Policy) (k : PopulationGroup)

private lemma sirHamiltonian_opt_ne_S (P : EpidemicParams) (t z : ℝ) (u : StateVec) {e : SIRState}
    (he : e ≠ .S) (optNu a' nu' : ℝ) : sirHamiltonian P lam k t z e (optAlpha P lam k t z u e)
      optNu u ≤ sirHamiltonian P lam k t z e a' nu' u := by
  cases e
  · exact absurd rfl he
  · simp; linarith [sq_nonneg (desiredSocialization P lam k .I t - a')]
  · simp; linarith [sq_nonneg (desiredSocialization P lam k .R t - a')]

/-- Bounded Hamiltonian minimization on `[0, 1] × [0, V]`. -/
theorem sirHamiltonian_optBounded_le (hP : IsAdmissibleParams P) {V : ℝ} (hV : 0 ≤ V)
    (t z : ℝ) (u : StateVec) (e : SIRState) {a' nu' : ℝ}
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hnu' : nu' ∈ Icc (0 : ℝ) V) : sirHamiltonian P lam k t z e
      (optAlpha P lam k t z u e) (optNuBounded P k hV u) u ≤
      sirHamiltonian P lam k t z e a' nu' u := by
  cases e
  · rw [sirHamiltonian_S_eq_quad, sirHamiltonian_S_eq_quad]
    exact add_le_add (Dynamics.isMinOn_quadControlObjective zero_le_one (hP.cLam_pos k) _ _ ha')
      (Dynamics.isMinOn_quadControlObjective hV (hP.cNu_pos k) _ _ hnu')
  · exact sirHamiltonian_opt_ne_S lam k P t z u (by decide) _ a' nu'
  · exact sirHamiltonian_opt_ne_S lam k P t z u (by decide) _ a' nu'

/-- In states `I` and `R`, bounded optimal controls minimize `sirHamiltonian` over `ℝ × ℝ`. -/
theorem sirHamiltonian_optBounded_le_of_ne_S (P : EpidemicParams) {V : ℝ} (hV : 0 ≤ V) (t z : ℝ)
    (u : StateVec) {e : SIRState} (he : e ≠ .S) (a' nu' : ℝ) :
    sirHamiltonian P lam k t z e (optAlpha P lam k t z u e) (optNuBounded P k hV u) u ≤
      sirHamiltonian P lam k t z e a' nu' u := sirHamiltonian_opt_ne_S lam k P t z u he _ _ _

/-- Unbounded Hamiltonian minimization on `[0, 1] × [0, ∞)`. -/
theorem sirHamiltonian_optUnbounded_le (hP : IsAdmissibleParams P) (t z : ℝ) (u : StateVec)
    (e : SIRState) {a' nu' : ℝ} (ha' : a' ∈ Icc (0 : ℝ) 1) (hnu' : 0 ≤ nu') :
    sirHamiltonian P lam k t z e (optAlpha P lam k t z u e) (optNuUnbounded P k u) u ≤
      sirHamiltonian P lam k t z e a' nu' u := by
  cases e
  · rw [sirHamiltonian_S_eq_quad, sirHamiltonian_S_eq_quad]
    exact add_le_add (Dynamics.isMinOn_quadControlObjective zero_le_one (hP.cLam_pos k) _ _ ha')
      (isMinOn_Ici_quad (hP.cNu_pos k) _ _ nu' hnu')
  · exact sirHamiltonian_opt_ne_S lam k P t z u (by decide) _ a' nu'
  · exact sirHamiltonian_opt_ne_S lam k P t z u (by decide) _ a' nu'

/-- In states `I` and `R`, unbounded optimal controls minimize `sirHamiltonian` over `ℝ × ℝ`. -/
theorem sirHamiltonian_optUnbounded_le_of_ne_S (P : EpidemicParams) (t z : ℝ) (u : StateVec)
    {e : SIRState} (he : e ≠ .S) (a' nu' : ℝ) :
    sirHamiltonian P lam k t z e (optAlpha P lam k t z u e) (optNuUnbounded P k u) u ≤
      sirHamiltonian P lam k t z e a' nu' u := sirHamiltonian_opt_ne_S lam k P t z u he _ _ _
end OptBounds
end PointwiseOpt

/-! ### 2. Feedback controls, continuity, and admissibility -/

section FeedbackControls
variable (P : EpidemicParams)

/-- Globally measurable closed-loop socialization control extended via `Set.projIcc`. -/
noncomputable def optAlphaControl (lam : Policy) (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (z : ℝ → ℝ) (u : ℝ → StateVec) (e : SIRState) (t : ℝ) : ℝ :=
  optAlpha P lam k (projIcc 0 T hT t) (z (projIcc 0 T hT t)) (u (projIcc 0 T hT t)) e
lemma optAlphaControl_def (lam : Policy) (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (z : ℝ → ℝ)
    (u : ℝ → StateVec) (e : SIRState) (t : ℝ) : optAlphaControl P lam k hT z u e t =
      optAlpha P lam k (projIcc 0 T hT t) (z (projIcc 0 T hT t)) (u (projIcc 0 T hT t)) e := rfl
@[simp, grind =] theorem optAlphaControl_of_mem (lam : Policy) (k : PopulationGroup) {T : ℝ}
    (hT : 0 ≤ T) (z : ℝ → ℝ) (u : ℝ → StateVec) (e : SIRState) {t : ℝ} (ht : t ∈ Icc 0 T) :
    optAlphaControl P lam k hT z u e t = optAlpha P lam k t (z t) (u t) e := by
  rw [optAlphaControl_def, projIcc_of_mem hT ht]

section NuControls
variable (k : PopulationGroup)

/-- Globally measurable closed-loop bounded vaccination control extended via `Set.projIcc`. -/
noncomputable def optNuBoundedControl {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) (u : ℝ → StateVec)
    (t : ℝ) : ℝ := optNuBounded P k hV (u (projIcc 0 T hT t))
lemma optNuBoundedControl_def {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) (u : ℝ → StateVec) (t : ℝ) :
    optNuBoundedControl P k hT hV u t = optNuBounded P k hV (u (projIcc 0 T hT t)) := rfl
@[simp, grind =] theorem optNuBoundedControl_of_mem {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (u : ℝ → StateVec) {t : ℝ} (ht : t ∈ Icc 0 T) :
    optNuBoundedControl P k hT hV u t = optNuBounded P k hV (u t) := by
  rw [optNuBoundedControl_def, projIcc_of_mem hT ht]

/-- Globally measurable closed-loop unbounded vaccination control extended via `Set.projIcc`. -/
noncomputable def optNuUnboundedControl {T : ℝ} (hT : 0 ≤ T) (u : ℝ → StateVec) (t : ℝ) : ℝ :=
  optNuUnbounded P k (u (projIcc 0 T hT t))
lemma optNuUnboundedControl_def {T : ℝ} (hT : 0 ≤ T) (u : ℝ → StateVec) (t : ℝ) :
    optNuUnboundedControl P k hT u t = optNuUnbounded P k (u (projIcc 0 T hT t)) := rfl
@[simp, grind =] theorem optNuUnboundedControl_of_mem {T : ℝ} (hT : 0 ≤ T) (u : ℝ → StateVec)
    {t : ℝ} (ht : t ∈ Icc 0 T) : optNuUnboundedControl P k hT u t = optNuUnbounded P k (u t) := by
  rw [optNuUnboundedControl_def, projIcc_of_mem hT ht]

/-- Continuity of `t ↦ optNuBounded P k hV (u t)` on `Icc 0 T`. -/
theorem continuousOn_optNuBounded {T V : ℝ} (hV : 0 ≤ V) {u : ℝ → StateVec}
    (hc_u : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ optNuBounded P k hV (u t)) (Icc 0 T) := by
  rw [show (fun t ↦ optNuBounded P k hV (u t)) = fun t ↦ max 0 (min V
      (P.kappa k * (u t .S - u t .R) / (2 * P.cNu k))) from funext fun t ↦ by
    simp only [optNuBounded_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
  exact continuousOn_const.sup (continuousOn_const.inf ((continuousOn_const.mul
    ((contOn_proj hc_u .S).sub (contOn_proj hc_u .R))).div_const _))

/-- Continuity of `t ↦ optNuUnbounded P k (u t)` on `Icc 0 T`. -/
theorem continuousOn_optNuUnbounded {T : ℝ} {u : ℝ → StateVec} (hc_u : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ optNuUnbounded P k (u t)) (Icc 0 T) :=
  continuousOn_const.sup ((continuousOn_const.mul
    ((contOn_proj hc_u .S).sub (contOn_proj hc_u .R))).div_const _)
end NuControls

/-- Continuity of `t ↦ optAlpha P lam k t (z t) (u t) e` on `Icc 0 T`. -/
theorem continuousOn_optAlpha {lam : Policy} (k : PopulationGroup) {T : ℝ}
    (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → StateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) (e : SIRState) :
    ContinuousOn (fun t ↦ optAlpha P lam k t (z t) (u t) e) (Icc 0 T) := by
  cases e
  · have hcS := continuousOn_desiredSocialization (P := P) hlam k .S
    rw [show (fun t ↦ optAlpha P lam k t (z t) (u t) .S) = fun t ↦ max 0 (min 1
        ((2 * P.cLam k * desiredSocialization P lam k .S t + P.beta k * z t *
          (u t .S - u t .I)) / (2 * P.cLam k))) from funext fun t ↦ by
      simp only [optAlpha_S, optAlphaS_def, Dynamics.quadControlMinimizer_apply, coe_projIcc]]
    exact continuousOn_const.sup (continuousOn_const.inf (((continuousOn_const.mul hcS).add
      ((continuousOn_const.mul hc_z).mul
        ((contOn_proj hc_u .S).sub (contOn_proj hc_u .I)))).div_const _))
  · simpa only [optAlpha_I] using continuousOn_desiredSocialization (P := P) hlam k .I
  · simpa only [optAlpha_R] using continuousOn_desiredSocialization (P := P) hlam k .R

private lemma meas_mem_optAlpha {P : EpidemicParams} (hP : IsAdmissibleParams P) {lam : Policy}
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ}
    {u : ℝ → StateVec} (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) :
    (∀ e, Measurable (optAlphaControl P lam k hT z u e)) ∧
      (∀ e, ∀ t ∈ Icc 0 T, optAlphaControl P lam k hT z u e t ∈ Icc (0 : ℝ) 1) :=
  ⟨fun e ↦ (cont_projIcc hT (continuousOn_optAlpha P k hlam hc_z hc_u e)).measurable,
   fun e t ht ↦ optAlphaControl_of_mem P lam k hT z u e ht ▸
     optAlpha_mem_Icc hP hlam k ht (z t) (u t) e⟩

/-- Closed-loop bounded feedback controls satisfy `IsBoundedSIRControl` on `[0, T]`. -/
theorem isBoundedSIRControl_optControlsBounded {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → StateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) :
    IsBoundedSIRControl T V (optAlphaControl P lam k hT z u) (optNuBoundedControl P k hT hV u) :=
  let ⟨hm, hb⟩ := meas_mem_optAlpha hP k hT hlam hc_z hc_u
  ⟨hm, hb, (cont_projIcc hT (continuousOn_optNuBounded P k hV hc_u)).measurable,
    fun t ht ↦ optNuBoundedControl_of_mem P k hT hV u ht ▸ optNuBounded_mem_Icc P k hV (u t)⟩

/-- Closed-loop unbounded feedback controls satisfy `IsAdmissibleSIRControl` on `[0, T]`. -/
theorem isAdmissibleSIRControl_optControlsUnbounded {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T)
    (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ} {u : ℝ → StateVec}
    (hc_z : ContinuousOn z (Icc 0 T)) (hc_u : ContinuousOn u (Icc 0 T)) :
    IsAdmissibleSIRControl T (optAlphaControl P lam k hT z u) (optNuUnboundedControl P k hT u) :=
  let ⟨hm, hb⟩ := meas_mem_optAlpha hP k hT hlam hc_z hc_u
  let hc_nu := cont_projIcc hT (continuousOn_optNuUnbounded P k hc_u)
  ⟨hm, hb, hc_nu.measurable,
    fun t ht ↦ optNuUnboundedControl_of_mem P k hT u ht ▸ optNuUnbounded_nonneg P k (u t),
    (hc_nu.pow 2).continuousOn.integrableOn_Icc⟩
end FeedbackControls

/-! ### 3. Backward HJB drifts and coupled FBODE solutions (`\eqref{eq:FBODE}`) -/

section FBODEDefs
variable (P : EpidemicParams) (lam : Policy) (k : PopulationGroup)

/-- Backward HJB vector field `-H^k(..., optAlpha, nu)` for a given vaccination rule `nu`. -/
noncomputable def sirHJBDriftOf (nu : StateVec → ℝ) (t z : ℝ) (u : StateVec) : StateVec :=
  WithLp.toLp 2 fun e ↦ -sirHamiltonian P lam k t z e (optAlpha P lam k t z u e) (nu u) u

/-- Bounded backward HJB vector field `-H^k(..., optAlpha, optNuBounded)`. -/
noncomputable def sirHJBDriftBounded {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : StateVec) : StateVec :=
  sirHJBDriftOf P lam k (optNuBounded P k hV) t z u
lemma sirHJBDriftBounded_def {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : StateVec) :
    sirHJBDriftBounded P lam k hV t z u = WithLp.toLp 2 fun e ↦ -sirHamiltonian P lam k t z e
      (optAlpha P lam k t z u e) (optNuBounded P k hV u) u := rfl
@[simp, grind =] theorem sirHJBDriftBounded_S {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : StateVec) :
    sirHJBDriftBounded P lam k hV t z u .S =
      P.beta k * optAlphaS P lam k t z u * z * (u .S - u .I) + P.kappa k * optNuBounded P k hV u
        * (u .S - u .R) - P.cLam k * (desiredSocialization P lam k .S t -
        optAlphaS P lam k t z u) ^ 2 - P.cNu k * (optNuBounded P k hV u) ^ 2 := by
  change -sirHamiltonian P lam k t z .S (optAlpha P lam k t z u .S) _ u = _; simp; ring
@[simp, grind =] theorem sirHJBDriftBounded_I {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : StateVec) :
    sirHJBDriftBounded P lam k hV t z u .I = P.gamma k * (u .I - u .R) - P.cI k := by
  change -sirHamiltonian P lam k t z .I (optAlpha P lam k t z u .I) _ u = _; simp; ring
@[simp, grind =] theorem sirHJBDriftBounded_R {V : ℝ} (hV : 0 ≤ V) (t z : ℝ) (u : StateVec) :
    sirHJBDriftBounded P lam k hV t z u .R = P.eta k * (u .R - u .S) := by
  change -sirHamiltonian P lam k t z .R (optAlpha P lam k t z u .R) _ u = _; simp; ring

/-- Unbounded backward HJB vector field `-H^k(..., optAlpha, optNuUnbounded)`. -/
noncomputable def sirHJBDriftUnbounded (t z : ℝ) (u : StateVec) : StateVec :=
  sirHJBDriftOf P lam k (optNuUnbounded P k) t z u
lemma sirHJBDriftUnbounded_def (t z : ℝ) (u : StateVec) : sirHJBDriftUnbounded P lam k t z u =
    WithLp.toLp 2 fun e ↦ -sirHamiltonian P lam k t z e (optAlpha P lam k t z u e)
      (optNuUnbounded P k u) u := rfl
@[simp, grind =] theorem sirHJBDriftUnbounded_S (t z : ℝ) (u : StateVec) :
    sirHJBDriftUnbounded P lam k t z u .S =
      P.beta k * optAlphaS P lam k t z u * z * (u .S - u .I) + P.kappa k * optNuUnbounded P k u *
        (u .S - u .R) - P.cLam k * (desiredSocialization P lam k .S t -
        optAlphaS P lam k t z u) ^ 2 - P.cNu k * (optNuUnbounded P k u) ^ 2 := by
  change -sirHamiltonian P lam k t z .S (optAlpha P lam k t z u .S) _ u = _; simp; ring
@[simp, grind =] theorem sirHJBDriftUnbounded_I (t z : ℝ) (u : StateVec) :
    sirHJBDriftUnbounded P lam k t z u .I = P.gamma k * (u .I - u .R) - P.cI k := by
  change -sirHamiltonian P lam k t z .I (optAlpha P lam k t z u .I) _ u = _; simp; ring
@[simp, grind =] theorem sirHJBDriftUnbounded_R (t z : ℝ) (u : StateVec) :
    sirHJBDriftUnbounded P lam k t z u .R = P.eta k * (u .R - u .S) := by
  change -sirHamiltonian P lam k t z .R (optAlpha P lam k t z u .R) _ u = _; simp; ring

/-- Continuity of `t ↦ sirHJBDriftOf P lam k nu t (z t) (u t)` along continuous paths on `[0, T]`.
-/
theorem continuousOn_sirHJBDriftOf {T : ℝ} (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ}
    {u : ℝ → StateVec} {nu : StateVec → ℝ} (hc_z : ContinuousOn z (Icc 0 T))
    (hc_u : ContinuousOn u (Icc 0 T)) (hc_nu : ContinuousOn (fun t ↦ nu (u t)) (Icc 0 T)) :
    ContinuousOn (fun t ↦ sirHJBDriftOf P lam k nu t (z t) (u t)) (Icc 0 T) := by
  refine (PiLp.continuous_toLp 2 (fun _ : SIRState ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ ?_)
  have ha := continuousOn_optAlpha P k hlam hc_z hc_u e
  have hd := continuousOn_desiredSocialization (P := P) hlam k e
  have hrc : ContinuousOn (fun t ↦ runningCost P lam k t e (optAlpha P lam k t (z t) (u t) e)
      (nu (u t))) (Icc 0 T) := by
    cases e
    · simp only [runningCost_S]
      exact (continuousOn_const.mul ((hd.sub ha).pow 2)).add (continuousOn_const.mul (hc_nu.pow 2))
    · simp only [runningCost_I]; exact ((hd.sub ha).pow 2).add continuousOn_const
    · simp only [runningCost_R]; exact (hd.sub ha).pow 2
  have hgen (e' : SIRState) : ContinuousOn (fun t ↦ controlledSIRGenerator P k (z t)
      (optAlpha P lam k t (z t) (u t) e) (nu (u t)) e e' * u t e') (Icc 0 T) := by
    refine (?_ : ContinuousOn _ (Icc 0 T)).mul (contOn_proj hc_u e')
    cases e <;> cases e' <;> simp only [controlledSIRGenerator_S_S, controlledSIRGenerator_S_I,
      controlledSIRGenerator_S_R, controlledSIRGenerator_I_S, controlledSIRGenerator_I_I,
      controlledSIRGenerator_I_R, controlledSIRGenerator_R_S, controlledSIRGenerator_R_I,
      controlledSIRGenerator_R_R]
    · exact (((continuousOn_const.mul ha).mul hc_z).add (continuousOn_const.mul hc_nu)).neg
    · exact (continuousOn_const.mul ha).mul hc_z
    · exact continuousOn_const.mul hc_nu
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
  exact ((continuousOn_finsetSum _ fun e' _ ↦ hgen e').add hrc).neg

/-- Coupled forward-backward SIR differential equation system parametrized by `nu` and `drift`. -/
def sirFBODESolProp (nu : PopulationGroup → StateVec → ℝ)
    (drift : PopulationGroup → ℝ → ℝ → StateVec → StateVec) (T : ℝ)
    (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (p k) (Icc 0 T)) ∧ (∀ k, ContinuousOn (u k) (Icc 0 T)) ∧
  (∀ k, p k 0 = P.p0 k) ∧ (∀ k, u k T = 0) ∧
  (∀ k, ∀ t ∈ Icc 0 T, p k t ∈ ODE.massSimplex SIRState 1) ∧
  (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (p k) (controlledSIRDrift P k (z k t)
    (optAlpha P lam k t (z k t) (u k t) .S) (nu k (u k t)) (p k t)) t) ∧
  (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (u k) (drift k t (z k t) (u k t)) t) ∧
  (∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P
    (fun l s ↦ desiredSocialization P lam l .I s) p k t)

/-- Coupled bounded SIR FBODE solution predicate on `[0, T]`. -/
def IsBoundedSIRFBODESolution (T V : ℝ) (hV : 0 ≤ V) (p u : PopulationGroup → ℝ → StateVec)
    (z : PopulationGroup → ℝ → ℝ) : Prop := sirFBODESolProp P lam (fun k ↦ optNuBounded P k hV)
  (fun k ↦ sirHJBDriftBounded P lam k hV) T p u z
@[simp, grind =] theorem isBoundedSIRFBODESolution_iff (T V : ℝ) (hV : 0 ≤ V)
    (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ) :
    IsBoundedSIRFBODESolution P lam T V hV p u z ↔ (∀ k, ContinuousOn (p k) (Icc 0 T)) ∧
      (∀ k, ContinuousOn (u k) (Icc 0 T)) ∧ (∀ k, p k 0 = P.p0 k) ∧ (∀ k, u k T = 0) ∧
      (∀ k, ∀ t ∈ Icc 0 T, p k t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (p k) (controlledSIRDrift P k (z k t)
        (optAlpha P lam k t (z k t) (u k t) .S) (optNuBounded P k hV (u k t)) (p k t)) t) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (u k) (sirHJBDriftBounded P lam k hV t (z k t) (u k t)) t) ∧
      (∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P
        (fun l s ↦ desiredSocialization P lam l .I s) p k t) := Iff.rfl

/-- Coupled unbounded SIR FBODE solution predicate on `[0, T]`. -/
def IsSIRFBODESolution (T : ℝ) (p u : PopulationGroup → ℝ → StateVec)
    (z : PopulationGroup → ℝ → ℝ) : Prop := sirFBODESolProp P lam (fun k ↦ optNuUnbounded P k)
  (fun k ↦ sirHJBDriftUnbounded P lam k) T p u z
@[simp, grind =] theorem isSIRFBODESolution_iff (T : ℝ) (p u : PopulationGroup → ℝ → StateVec)
    (z : PopulationGroup → ℝ → ℝ) : IsSIRFBODESolution P lam T p u z ↔
      (∀ k, ContinuousOn (p k) (Icc 0 T)) ∧ (∀ k, ContinuousOn (u k) (Icc 0 T)) ∧
      (∀ k, p k 0 = P.p0 k) ∧ (∀ k, u k T = 0) ∧
      (∀ k, ∀ t ∈ Icc 0 T, p k t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (p k) (controlledSIRDrift P k (z k t)
        (optAlpha P lam k t (z k t) (u k t) .S) (optNuUnbounded P k (u k t)) (p k t)) t) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (u k) (sirHJBDriftUnbounded P lam k t (z k t) (u k t)) t) ∧
      (∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P
        (fun l s ↦ desiredSocialization P lam l .I s) p k t) := Iff.rfl
end FBODEDefs

end Papers.arxiv_2512_23188
