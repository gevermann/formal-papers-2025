module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WirtingerJacobian
public import PaperLib.Combinatorics.ElectricalNetwork.PowerFlow
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_17071.VoltageSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Line Current and Power Flow Sensitivities with Respect to Admittances

Formalization of Sections III-B and III-C (`\label{sec:diff-curr-wrt-w}` and
`\label{sec:diff-powerflow-wrt-w}`, Eqs. (15)--(28)) of Talkington, Turizo, Dorado-Rojas, Gupta,
and Molzahn, *Differentiating Through Power Flow Solutions for Admittance and Topology Control*
(`arXiv:2510.17071v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17071.voltageDiff`,
  `Papers.arxiv_2510_17071.shuntlessLineCurrent`,
  `Papers.arxiv_2510_17071.shuntlessLineCurrent_antisymm`,
  `Papers.arxiv_2510_17071.shuntlessLineCurrent_deriv_g`,
  `Papers.arxiv_2510_17071.shuntlessLineCurrent_deriv_b`,
  `Papers.arxiv_2510_17071.implicitShuntlessLineCurrent_deriv_g`,
  `Papers.arxiv_2510_17071.implicitShuntlessLineCurrent_deriv_b`: shuntless branch current
  phasors and real/imaginary admittance derivatives (Section III-B.1, Eqs. (15)--(17)),
  specialized to the implicit voltage solution branch `implicitComplexVoltage`.
- `Papers.arxiv_2510_17071.branchCurrents`,
  `Papers.arxiv_2510_17071.shuntCurrents`,
  `Papers.arxiv_2510_17071.augmentedCurrents`,
  `Papers.arxiv_2510_17071.augmentedCurrents_eq_branchShuntCurrent`,
  `Papers.arxiv_2510_17071.augmentedCurrents_wirtingerJacobian`,
  `Papers.arxiv_2510_17071.augmentedCurrents_conjWirtingerJacobian`,
  `Papers.arxiv_2510_17071.implicitAugmentedCurrents_wirtingerJacobian`,
  `Papers.arxiv_2510_17071.erratum_current_sensitivities_cross_block`,
  `Papers.arxiv_2510_17071.currentMagnitudes`,
  `Papers.arxiv_2510_17071.currentMagnitudes_wirtingerJacobian_apply`,
  `Papers.arxiv_2510_17071.currentMagnitudes_conjWirtingerJacobian_apply`: augmented branch and
  shunt current phasors, Wirtinger Jacobians, cross-block padding witness for Eq. (20), and
  current magnitude sensitivities (Section III-B.2, Eqs. (18)--(24)).
- `Papers.arxiv_2510_17071.polarActiveLineFlow`,
  `Papers.arxiv_2510_17071.polarReactiveLineFlow`,
  `Papers.arxiv_2510_17071.linePowerFlow_re_eq_polarActiveLineFlow`,
  `Papers.arxiv_2510_17071.linePowerFlow_im_eq_polarReactiveLineFlow`,
  `Papers.arxiv_2510_17071.linePowerFlow_deriv_g`,
  `Papers.arxiv_2510_17071.linePowerFlow_deriv_b`,
  `Papers.arxiv_2510_17071.sendingBusSelectionMatrix`,
  `Papers.arxiv_2510_17071.augmentedLinePowerFlows`,
  `Papers.arxiv_2510_17071.augmentedLinePowerFlows_wirtingerJacobian`,
  `Papers.arxiv_2510_17071.augmentedLinePowerFlows_conjWirtingerJacobian`: polar, rectangular,
  and shunt-augmented directional line power flows and their admittance sensitivities
  (Section III-C, Eqs. (25)--(28)).

## Source correspondence

Sections III-B and III-C of `main_r4.tex` (`arXiv:2510.17071v1`):
- `eq:dldg`, `eq:dldb` (Eqs. (15)--(17)): `shuntlessLineCurrent`,
  `shuntlessLineCurrent_deriv_g`, `shuntlessLineCurrent_deriv_b`.
- `eq:thm-line-curr-with-shunts`, `eq:current_sensitivities`, `eq:current_magnitude_sens`
  (Eqs. (18)--(24)): `augmentedCurrents`, `augmentedCurrents_wirtingerJacobian`,
  `augmentedCurrents_conjWirtingerJacobian`, `currentMagnitudes_wirtingerJacobian_apply`.
- `eq:complex_power_flow`, `eq:line-flows-with-shunts`, `eq:def:c-matrix`,
  `eq:line_flow_sensitivities` (Eqs. (25)--(28)): `polarActiveLineFlow`,
  `polarReactiveLineFlow`, `linePowerFlow_deriv_g`, `linePowerFlow_deriv_b`,
  `sendingBusSelectionMatrix`, `augmentedLinePowerFlows`,
  `augmentedLinePowerFlows_wirtingerJacobian`, `augmentedLinePowerFlows_conjWirtingerJacobian`.
-/

public section

open Filter Matrix Topology

namespace Papers.arxiv_2510_17071

/-! ### 1. Shuntless Line Current Sensitivities (Section III-B.1, Eqs. (15)--(17)) -/

section ShuntlessCurrents

/-- Voltage phasor difference `Δ_{ij} := x_i - x_j` across a directed branch `(i, j)`. -/
def voltageDiff {V : Type*} (x : V → ℂ) (i j : V) : ℂ :=
  x i - x j

theorem voltageDiff_def {V : Type*} (x : V → ℂ) (i j : V) :
    voltageDiff x i j = x i - x j := by rfl

@[simp, grind =]
theorem voltageDiff_apply {V : Type*} (x : V → ℂ) (i j : V) :
    voltageDiff x i j = x i - x j := by rfl

/-- Shuntless branch current phasor `u_{ij} = (g_{ij} + i b_{ij})(x_i - x_j)` (Eq. (15)). -/
def shuntlessLineCurrent {V E : Type*} (g b : E → ℝ) (fromNode toNode : E → V)
    (x : V → ℂ) (e : E) : ℂ :=
  ((g e : ℂ) + Complex.I * (b e : ℂ)) * voltageDiff x (fromNode e) (toNode e)

theorem shuntlessLineCurrent_def {V E : Type*} (g b : E → ℝ) (fromNode toNode : E → V)
    (x : V → ℂ) (e : E) :
    shuntlessLineCurrent g b fromNode toNode x e =
      ((g e : ℂ) + Complex.I * (b e : ℂ)) * voltageDiff x (fromNode e) (toNode e) := by rfl

@[simp, grind =]
theorem shuntlessLineCurrent_apply {V E : Type*} (g b : E → ℝ) (fromNode toNode : E → V)
    (x : V → ℂ) (e : E) :
    shuntlessLineCurrent g b fromNode toNode x e =
      ((g e : ℂ) + Complex.I * (b e : ℂ)) * (x (fromNode e) - x (toNode e)) := by rfl

/-- Antisymmetry `u_{ij} = -u_{ji}` of shuntless line currents under orientation reversal. -/
theorem shuntlessLineCurrent_antisymm {V E : Type*} (g b : E → ℝ) (fromNode toNode : E → V)
    (x : V → ℂ) (e : E) :
    shuntlessLineCurrent g b fromNode toNode x e =
      -shuntlessLineCurrent g b toNode fromNode x e := by
  simp only [shuntlessLineCurrent_apply]
  ring

private lemma hasDerivAt_voltageDiff {V : Type*} (x : ℝ → V → ℂ) (i j : V) (t₀ : ℝ)
    (hi : DifferentiableAt ℝ (fun t ↦ x t i) t₀)
    (hj : DifferentiableAt ℝ (fun t ↦ x t j) t₀) :
    HasDerivAt (fun t ↦ voltageDiff (x t) i j)
      (deriv (fun t ↦ voltageDiff (x t) i j) t₀) t₀ :=
  (hi.sub hj).hasDerivAt

/-- Partial derivative `∂u_{ij}/∂g_{kl}` of shuntless line current with respect to conductance
(Eq. (16)). -/
theorem shuntlessLineCurrent_deriv_g {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) (e e' : E)
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (fromNode e)) (g e'))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (toNode e)) (g e')) :
    deriv (fun t ↦ shuntlessLineCurrent (Function.update g e' t) b fromNode toNode
        (x (Function.update g e' t)) e) (g e') =
      (if e = e' then voltageDiff (x g) (fromNode e) (toNode e) else 0) +
        ((g e : ℂ) + Complex.I * (b e : ℂ)) *
          deriv (fun t ↦ voltageDiff (x (Function.update g e' t)) (fromNode e) (toNode e))
            (g e') := by
  have hy : HasDerivAt (fun t : ℝ ↦ (Function.update g e' t e : ℂ) + Complex.I * (b e : ℂ))
      (if e = e' then 1 else 0) (g e') := by
    by_cases h : e = e'
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      have hre : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (g e) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g e) (hasDerivAt_id (g e))).congr_deriv
          (by simp)
      simpa using hre.add_const (Complex.I * (b e : ℂ))
    · simp only [h, ↓reduceIte, Function.update_of_ne h]
      exact hasDerivAt_const (g e') _
  have hΔ := hasDerivAt_voltageDiff (fun t ↦ x (Function.update g e' t))
    (fromNode e) (toNode e) (g e') hfrom hto
  have hprod := hy.mul hΔ
  have hy0 : (Function.update g e' (g e') e : ℂ) + Complex.I * (b e : ℂ) =
      (g e : ℂ) + Complex.I * (b e : ℂ) := by
    simp [Function.update_eq_self]
  have hΔ0 : voltageDiff (x (Function.update g e' (g e'))) (fromNode e) (toNode e) =
      voltageDiff (x g) (fromNode e) (toNode e) := by
    simp [Function.update_eq_self]
  change deriv ((fun t : ℝ ↦ (Function.update g e' t e : ℂ) + Complex.I * (b e : ℂ)) *
      fun t : ℝ ↦ voltageDiff (x (Function.update g e' t)) (fromNode e) (toNode e)) (g e') = _
  rw [hprod.deriv, hy0, hΔ0]
  split_ifs <;> ring

/-- Self-branch conductance derivative `∂u_{ij}/∂g_{ij}` (first branch of Eq. (16)). -/
theorem shuntlessLineCurrent_deriv_g_self {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) (e : E)
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update g e t) (fromNode e)) (g e))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update g e t) (toNode e)) (g e)) :
    deriv (fun t ↦ shuntlessLineCurrent (Function.update g e t) b fromNode toNode
        (x (Function.update g e t)) e) (g e) =
      deriv (fun t ↦ voltageDiff (x (Function.update g e t)) (fromNode e) (toNode e)) (g e) *
        (g e : ℂ) +
        voltageDiff (x g) (fromNode e) (toNode e) +
        Complex.I *
          deriv (fun t ↦ voltageDiff (x (Function.update g e t)) (fromNode e) (toNode e)) (g e) *
          (b e : ℂ) := by
  rw [shuntlessLineCurrent_deriv_g g b fromNode toNode x e e hfrom hto]
  simp only [↓reduceIte]
  ring

/-- Off-branch conductance derivative `∂u_{ij}/∂g_{kl}` for `(i, j) ≠ (k, l)`
(second branch of Eq. (16)). -/
theorem shuntlessLineCurrent_deriv_g_of_ne {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) {e e' : E} (hne : e ≠ e')
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (fromNode e)) (g e'))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (toNode e)) (g e')) :
    deriv (fun t ↦ shuntlessLineCurrent (Function.update g e' t) b fromNode toNode
        (x (Function.update g e' t)) e) (g e') =
      deriv (fun t ↦ voltageDiff (x (Function.update g e' t)) (fromNode e) (toNode e)) (g e') *
        (g e : ℂ) +
        Complex.I *
          deriv (fun t ↦ voltageDiff (x (Function.update g e' t)) (fromNode e) (toNode e)) (g e') *
          (b e : ℂ) := by
  rw [shuntlessLineCurrent_deriv_g g b fromNode toNode x e e' hfrom hto]
  simp only [hne, ↓reduceIte]
  ring

/-- Partial derivative `∂u_{ij}/∂b_{kl}` of shuntless line current with respect to susceptance
(Eq. (17)). -/
theorem shuntlessLineCurrent_deriv_b {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) (e e' : E)
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update b e' t) (fromNode e)) (b e'))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update b e' t) (toNode e)) (b e')) :
    deriv (fun t ↦ shuntlessLineCurrent g (Function.update b e' t) fromNode toNode
        (x (Function.update b e' t)) e) (b e') =
      (if e = e' then Complex.I * voltageDiff (x b) (fromNode e) (toNode e) else 0) +
        ((g e : ℂ) + Complex.I * (b e : ℂ)) *
          deriv (fun t ↦ voltageDiff (x (Function.update b e' t)) (fromNode e) (toNode e))
            (b e') := by
  have hy : HasDerivAt (fun t : ℝ ↦ (g e : ℂ) + Complex.I * (Function.update b e' t e : ℂ))
      (if e = e' then Complex.I else 0) (b e') := by
    by_cases h : e = e'
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (b e) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (b e) (hasDerivAt_id (b e))).congr_deriv
          (by simp)
      simpa using (him.const_mul Complex.I).const_add (g e : ℂ)
    · simp only [h, ↓reduceIte, Function.update_of_ne h]
      exact hasDerivAt_const (b e') _
  have hΔ := hasDerivAt_voltageDiff (fun t ↦ x (Function.update b e' t))
    (fromNode e) (toNode e) (b e') hfrom hto
  have hprod := hy.mul hΔ
  have hy0 : (g e : ℂ) + Complex.I * (Function.update b e' (b e') e : ℂ) =
      (g e : ℂ) + Complex.I * (b e : ℂ) := by
    simp [Function.update_eq_self]
  have hΔ0 : voltageDiff (x (Function.update b e' (b e'))) (fromNode e) (toNode e) =
      voltageDiff (x b) (fromNode e) (toNode e) := by
    simp [Function.update_eq_self]
  change deriv ((fun t : ℝ ↦ (g e : ℂ) + Complex.I * (Function.update b e' t e : ℂ)) *
      fun t : ℝ ↦ voltageDiff (x (Function.update b e' t)) (fromNode e) (toNode e)) (b e') = _
  rw [hprod.deriv, hy0, hΔ0]
  split_ifs <;> ring

private lemma differentiableAt_implicitComplexVoltage_update_g
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (r : R) (k : Fin n) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ implicitComplexVoltage hCollapse (Function.update g₀ r t) b₀ k) (g₀ r) := by
  have hk := (differentiableAt_pi.mp (differentiableAt_implicitComplexVoltage hCollapse)) k
  have hline : HasDerivAt
      (fun t : ℝ ↦
        Function.update (complexWeightOfReal g₀ b₀) r ((t : ℂ) + Complex.I * (b₀ r : ℂ)))
      (Pi.single r (1 : ℂ)) (g₀ r) := by
    rw [hasDerivAt_pi]
    intro s
    by_cases hs : s = r
    · subst hs
      simp only [Function.update_self, Pi.single_eq_same]
      have hre : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (g₀ s) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g₀ s) (hasDerivAt_id (g₀ s))).congr_deriv
          (by simp)
      simpa using hre.add_const (Complex.I * (b₀ s : ℂ))
    · simp [hs, hasDerivAt_const]
  have heval :
      Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ)) =
        complexWeightOfReal g₀ b₀ := by
    ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  have hF : HasFDerivAt
      (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) k)
      (fderiv ℝ
        (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) k)
        (complexWeightOfReal g₀ b₀))
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ))) := by
    rw [heval]; exact hk.hasFDerivAt
  have hcomp := (hF.comp_hasDerivAt (g₀ r) hline).differentiableAt
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]
  congr 1
  · ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  · ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]

private lemma differentiableAt_implicitComplexVoltage_update_b
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (r : R) (k : Fin n) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ implicitComplexVoltage hCollapse g₀ (Function.update b₀ r t) k) (b₀ r) := by
  have hk := (differentiableAt_pi.mp (differentiableAt_implicitComplexVoltage hCollapse)) k
  have hline : HasDerivAt
      (fun t : ℝ ↦
        Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (t : ℂ)))
      (Pi.single r Complex.I) (b₀ r) := by
    rw [hasDerivAt_pi]
    intro s
    by_cases hs : s = r
    · subst hs
      simp only [Function.update_self, Pi.single_eq_same]
      have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (b₀ s) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (b₀ s) (hasDerivAt_id (b₀ s))).congr_deriv
          (by simp)
      simpa using (him.const_mul Complex.I).const_add (g₀ s : ℂ)
    · simp [hs, hasDerivAt_const]
  have heval :
      Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ)) =
        complexWeightOfReal g₀ b₀ := by
    ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  have hF : HasFDerivAt
      (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) k)
      (fderiv ℝ
        (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) k)
        (complexWeightOfReal g₀ b₀))
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ))) := by
    rw [heval]; exact hk.hasFDerivAt
  have hcomp := (hF.comp_hasDerivAt (b₀ r) hline).differentiableAt
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]
  congr 1
  · ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  · ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]

/-- Implicit-voltage specialization of Eq. (16): conductance derivative of shuntless line
currents evaluated along the implicit power-flow voltage branch `implicitComplexVoltage`. -/
theorem implicitShuntlessLineCurrent_deriv_g
    {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : E → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (fromNode toNode : E → Fin n) (e e' : E) :
    deriv (fun t ↦ shuntlessLineCurrent (Function.update g₀ e' t) b₀ fromNode toNode
        (implicitComplexVoltage hCollapse (Function.update g₀ e' t) b₀) e) (g₀ e') =
      (if e = e' then
        voltageDiff (implicitComplexVoltage hCollapse g₀ b₀) (fromNode e) (toNode e) else 0) +
        ((g₀ e : ℂ) + Complex.I * (b₀ e : ℂ)) *
          deriv (fun t ↦
            voltageDiff (implicitComplexVoltage hCollapse (Function.update g₀ e' t) b₀)
              (fromNode e) (toNode e)) (g₀ e') :=
  shuntlessLineCurrent_deriv_g g₀ b₀ fromNode toNode
    (fun g ↦ implicitComplexVoltage hCollapse g b₀) e e'
    (differentiableAt_implicitComplexVoltage_update_g hCollapse e' (fromNode e))
    (differentiableAt_implicitComplexVoltage_update_g hCollapse e' (toNode e))

/-- Implicit-voltage specialization of Eq. (17): susceptance derivative of shuntless line
currents evaluated along the implicit power-flow voltage branch `implicitComplexVoltage`. -/
theorem implicitShuntlessLineCurrent_deriv_b
    {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : E → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (fromNode toNode : E → Fin n) (e e' : E) :
    deriv (fun t ↦ shuntlessLineCurrent g₀ (Function.update b₀ e' t) fromNode toNode
        (implicitComplexVoltage hCollapse g₀ (Function.update b₀ e' t)) e) (b₀ e') =
      (if e = e' then
        Complex.I * voltageDiff (implicitComplexVoltage hCollapse g₀ b₀) (fromNode e) (toNode e)
      else 0) +
        ((g₀ e : ℂ) + Complex.I * (b₀ e : ℂ)) *
          deriv (fun t ↦
            voltageDiff (implicitComplexVoltage hCollapse g₀ (Function.update b₀ e' t))
              (fromNode e) (toNode e)) (b₀ e') :=
  shuntlessLineCurrent_deriv_b g₀ b₀ fromNode toNode
    (fun b ↦ implicitComplexVoltage hCollapse g₀ b) e e'
    (differentiableAt_implicitComplexVoltage_update_b hCollapse e' (fromNode e))
    (differentiableAt_implicitComplexVoltage_update_b hCollapse e' (toNode e))

end ShuntlessCurrents

/-! ### 2. Shunt & Phase-Shifting Current Sensitivities (Section III-B.2, Eqs. (18)--(24)) -/

section AugmentedCurrents

/-- Branch current phasors `u^{br} = diag(w^{br}) A x` (Eq. (18a)). -/
def branchCurrents {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (wBr : E → ℂ) (x : V → ℂ) : E → ℂ :=
  Matrix.diagonal wBr *ᵥ (A *ᵥ x)

theorem branchCurrents_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (wBr : E → ℂ) (x : V → ℂ) :
    branchCurrents A wBr x = Matrix.diagonal wBr *ᵥ (A *ᵥ x) := by rfl

@[simp, grind =]
theorem branchCurrents_apply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (wBr : E → ℂ) (x : V → ℂ) (e : E) :
    branchCurrents A wBr x e = wBr e * (A *ᵥ x) e := by
  simp [branchCurrents, Matrix.mulVec_diagonal]

/-- Shunt current phasors `u^{sh} = diag(w^{sh}) x` (Eq. (18a)). -/
def shuntCurrents {V : Type*} [Fintype V] [DecidableEq V] (wSh : V → ℂ) (x : V → ℂ) : V → ℂ :=
  Matrix.diagonal wSh *ᵥ x

theorem shuntCurrents_def {V : Type*} [Fintype V] [DecidableEq V] (wSh : V → ℂ) (x : V → ℂ) :
    shuntCurrents wSh x = Matrix.diagonal wSh *ᵥ x := by rfl

@[simp, grind =]
theorem shuntCurrents_apply {V : Type*} [Fintype V] [DecidableEq V] (wSh : V → ℂ) (x : V → ℂ)
    (u : V) :
    shuntCurrents wSh x u = wSh u * x u := by
  simp [shuntCurrents, Matrix.mulVec_diagonal]

/-- Concatenated branch-and-shunt current vector `u = [u^{br}; u^{sh}]` (Eq. (18)). -/
def augmentedCurrents {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) : E ⊕ V → ℂ :=
  Sum.elim (branchCurrents A (w ∘ Sum.inl) x) (shuntCurrents (w ∘ Sum.inr) x)

theorem augmentedCurrents_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) :
    augmentedCurrents A w x =
      Sum.elim (branchCurrents A (w ∘ Sum.inl) x) (shuntCurrents (w ∘ Sum.inr) x) := by rfl

@[simp, grind =]
theorem augmentedCurrents_apply_inl {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) (e : E) :
    augmentedCurrents A w x (Sum.inl e) = w (Sum.inl e) * (A *ᵥ x) e := by
  simp [augmentedCurrents]

@[simp, grind =]
theorem augmentedCurrents_apply_inr {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) (u : V) :
    augmentedCurrents A w x (Sum.inr u) = w (Sum.inr u) * x u := by
  simp [augmentedCurrents]

/-- Equivalence of `augmentedCurrents A w x` with `ElectricalNetwork.branchShuntCurrent` on the
block-stacked incidence matrix `[A; I_V]` (Eqs. (18a)--(18b)). -/
theorem augmentedCurrents_eq_branchShuntCurrent {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) :
    augmentedCurrents A w x =
      ElectricalNetwork.branchShuntCurrent (Matrix.of (Sum.elim A (1 : Matrix V V ℂ))) w x := by
  have hAtilde_inl : ∀ (e : E) (v : V),
      Matrix.of (Sum.elim A (1 : Matrix V V ℂ)) (Sum.inl e) v = A e v := fun _ _ ↦ rfl
  have hAtilde_inr : ∀ (u v : V),
      Matrix.of (Sum.elim A (1 : Matrix V V ℂ)) (Sum.inr u) v = if u = v then 1 else 0 := by
    intro u v
    change (1 : Matrix V V ℂ) u v = _
    simp [Matrix.one_apply]
  ext r
  rcases r with e | u
  · simp [ElectricalNetwork.branchShuntCurrent_apply, hAtilde_inl, Matrix.mulVec, dotProduct]
  · simp [ElectricalNetwork.branchShuntCurrent_apply, hAtilde_inr, Matrix.mulVec, dotProduct]

/-- Diagonal-voltage factorization `u = diag([A; I_V] x) w` (Eq. (18c)). -/
theorem augmentedCurrents_eq_diagonal_mulVec {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) (w : E ⊕ V → ℂ) (x : V → ℂ) :
    augmentedCurrents A w x =
      Matrix.diagonal (Matrix.of (Sum.elim A (1 : Matrix V V ℂ)) *ᵥ x) *ᵥ w := by
  rw [augmentedCurrents_eq_branchShuntCurrent,
    ElectricalNetwork.branchShuntCurrent_eq_diagonal_mulVec]

private lemma wirtingerCoord_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (r j : ι) :
    Complex.wirtingerCoord (fun w : ι → ℂ ↦ w r) z j = if r = j then 1 else 0 := by
  let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) r
  have hf : fderiv ℝ (fun w : ι → ℂ ↦ w r) z = L.restrictScalars ℝ :=
    (L.restrictScalars ℝ).fderiv
  rw [Complex.wirtingerCoord_apply, TauCeti.wirtingerDeriv_apply, hf]
  change (2 : ℂ)⁻¹ * (L (Pi.single j 1) - Complex.I * L (Complex.I • Pi.single j 1)) = _
  rw [L.map_smul, smul_eq_mul]
  simp only [L, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
  split_ifs
  · ring_nf; simp [Complex.I_sq]; norm_num
  · ring_nf

private lemma conjWirtingerCoord_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (r j : ι) :
    Complex.conjWirtingerCoord (fun w : ι → ℂ ↦ w r) z j = 0 := by
  let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) r
  have hf : fderiv ℝ (fun w : ι → ℂ ↦ w r) z = L.restrictScalars ℝ :=
    (L.restrictScalars ℝ).fderiv
  rw [Complex.conjWirtingerCoord_apply, TauCeti.conjWirtingerDeriv_apply, hf]
  change (2 : ℂ)⁻¹ * (L (Pi.single j 1) + Complex.I * L (Complex.I • Pi.single j 1)) = 0
  rw [L.map_smul, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

private lemma differentiableAt_mulVec_entry {ι V E : Type*} [Finite ι] [Fintype V]
    (A : Matrix E V ℂ) {x : (ι → ℂ) → V → ℂ} {z : ι → ℂ}
    (hx : DifferentiableAt ℝ x z) (e : E) :
    DifferentiableAt ℝ (fun w ↦ (A *ᵥ x w) e) z := by
  let _ := Fintype.ofFinite ι
  simp only [Matrix.mulVec, dotProduct]
  refine DifferentiableAt.fun_sum fun v _ ↦ ?_
  exact ((differentiableAt_pi.mp hx) v).const_mul (A e v)

private lemma wirtingerDeriv_fun_sum {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {s : Finset ι} {g : ι → V → W} {x : V}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    TauCeti.wirtingerDeriv (fun y ↦ ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (g i) x := by
  ext v
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum h, sum_apply,
    smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]

private lemma wirtingerDeriv_const_mul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ c * f y) x v = c * TauCeti.wirtingerDeriv f x v := by
  have hconst : DifferentiableAt ℝ (fun _ : V ↦ c) x := differentiableAt_const c
  have hprod := Complex.wirtingerDeriv_fun_mul hconst hf
  have happ := congrArg (fun L ↦ L v) hprod
  have hzero : TauCeti.wirtingerDeriv (fun _ : V ↦ c) x v = 0 := by simp
  simpa [hzero] using happ

private lemma conjWirtingerDeriv_const_mul_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ c * f y) x v = c * TauCeti.conjWirtingerDeriv f x v := by
  have hconst : DifferentiableAt ℝ (fun _ : V ↦ c) x := differentiableAt_const c
  have hprod := TauCeti.conjWirtingerDeriv_fun_mul hconst hf
  have happ := congrArg (fun L ↦ L v) hprod
  have hzero : TauCeti.conjWirtingerDeriv (fun _ : V ↦ c) x v = 0 := by simp
  simpa [hzero] using happ

private lemma wirtingerCoord_mulVec_entry {ι V E : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V]
    (A : Matrix E V ℂ) {x : (ι → ℂ) → V → ℂ} {z : ι → ℂ}
    (hx : DifferentiableAt ℝ x z) (e : E) (j : ι) :
    Complex.wirtingerCoord (fun w ↦ (A *ᵥ x w) e) z j =
      (A * Complex.wirtingerJacobian x z) e j := by
  rw [Complex.wirtingerCoord_apply, Matrix.mul_apply]
  have hfun : (fun w ↦ (A *ᵥ x w) e) = fun w ↦ ∑ v : V, A e v * x w v := by
    ext w; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  have hd : ∀ v ∈ (Finset.univ : Finset V),
      DifferentiableAt ℝ (fun w ↦ A e v * x w v) z :=
    fun v _ ↦ ((differentiableAt_pi.mp hx) v).const_mul (A e v)
  rw [wirtingerDeriv_fun_sum hd, sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [wirtingerDeriv_const_mul_apply (A e v) ((differentiableAt_pi.mp hx) v),
    Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]

private lemma conjWirtingerCoord_mulVec_entry {ι V E : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V]
    (A : Matrix E V ℂ) {x : (ι → ℂ) → V → ℂ} {z : ι → ℂ}
    (hx : DifferentiableAt ℝ x z) (e : E) (j : ι) :
    Complex.conjWirtingerCoord (fun w ↦ (A *ᵥ x w) e) z j =
      (A * Complex.conjWirtingerJacobian x z) e j := by
  rw [Complex.conjWirtingerCoord_apply, Matrix.mul_apply]
  have hfun : (fun w ↦ (A *ᵥ x w) e) = fun w ↦ ∑ v : V, A e v * x w v := by
    ext w; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  have hd : ∀ v ∈ (Finset.univ : Finset V),
      DifferentiableAt ℝ (fun w ↦ A e v * x w v) z :=
    fun v _ ↦ ((differentiableAt_pi.mp hx) v).const_mul (A e v)
  rw [TauCeti.conjWirtingerDeriv_fun_sum hd, sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [conjWirtingerDeriv_const_mul_apply (A e v) ((differentiableAt_pi.mp hx) v),
    Complex.conjWirtingerJacobian_apply, Complex.conjWirtingerCoord_apply]

/-- Branch-parameter block `∂u^{br}/∂w^{br} = diag(A x) + diag(w^{br}) A (∂x/∂w^{br})`
of Eq. (20a). -/
theorem branchCurrents_wirtingerJacobian_inl {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) (e e' : E) :
    Complex.wirtingerJacobian (fun z ↦ branchCurrents A (z ∘ Sum.inl) (x z)) w e (Sum.inl e') =
      (Matrix.diagonal (A *ᵥ x w) e e') +
        (Matrix.diagonal (w ∘ Sum.inl) * A * Complex.wirtingerJacobian x w) e (Sum.inl e') := by
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]
  have hcoord : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ z (Sum.inl e)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ⊕ V ↦ ℂ) (Sum.inl e)).differentiableAt
  have hmul : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ (A *ᵥ x z) e) w :=
    differentiableAt_mulVec_entry A hx e
  have hprod := Complex.wirtingerDeriv_fun_mul hcoord hmul
  have happ := congrArg (fun L ↦ L (Pi.single (Sum.inl e') 1)) hprod
  simp only [branchCurrents_apply, Function.comp_apply, add_apply, smul_apply,
    smul_eq_mul] at happ ⊢
  rw [happ, ← Complex.wirtingerCoord_apply, ← Complex.wirtingerCoord_apply,
    wirtingerCoord_coord, wirtingerCoord_mulVec_entry A hx e (Sum.inl e')]
  simp [Matrix.diagonal_apply, Matrix.mul_assoc, Matrix.diagonal_mul]
  ring

/-- Shunt-parameter cross-block `∂u^{br}/∂w^{sh} = diag(w^{br}) A (∂x/∂w^{sh})` of Eq. (20a). -/
theorem branchCurrents_wirtingerJacobian_inr {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) (e : E) (u' : V) :
    Complex.wirtingerJacobian (fun z ↦ branchCurrents A (z ∘ Sum.inl) (x z)) w e (Sum.inr u') =
      (Matrix.diagonal (w ∘ Sum.inl) * A * Complex.wirtingerJacobian x w) e (Sum.inr u') := by
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]
  have hcoord : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ z (Sum.inl e)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ⊕ V ↦ ℂ) (Sum.inl e)).differentiableAt
  have hmul : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ (A *ᵥ x z) e) w :=
    differentiableAt_mulVec_entry A hx e
  have hprod := Complex.wirtingerDeriv_fun_mul hcoord hmul
  have happ := congrArg (fun L ↦ L (Pi.single (Sum.inr u') 1)) hprod
  simp only [branchCurrents_apply, Function.comp_apply, add_apply, smul_apply,
    smul_eq_mul] at happ ⊢
  rw [happ, ← Complex.wirtingerCoord_apply, ← Complex.wirtingerCoord_apply,
    wirtingerCoord_coord, wirtingerCoord_mulVec_entry A hx e (Sum.inr u')]
  simp [Matrix.mul_assoc, Matrix.diagonal_mul]

/-- Branch-parameter cross-block `∂u^{sh}/∂w^{br} = diag(w^{sh}) (∂x/∂w^{br})` of Eq. (20b). -/
theorem shuntCurrents_wirtingerJacobian_inl {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) (u : V) (e' : E) :
    Complex.wirtingerJacobian (fun z ↦ shuntCurrents (z ∘ Sum.inr) (x z)) w u (Sum.inl e') =
      (Matrix.diagonal (w ∘ Sum.inr) * Complex.wirtingerJacobian x w) u (Sum.inl e') := by
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]
  have hcoord : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ z (Sum.inr u)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ⊕ V ↦ ℂ) (Sum.inr u)).differentiableAt
  have hprod := Complex.wirtingerDeriv_fun_mul hcoord ((differentiableAt_pi.mp hx) u)
  have happ := congrArg (fun L ↦ L (Pi.single (Sum.inl e') 1)) hprod
  simp only [shuntCurrents_apply, Function.comp_apply, add_apply, smul_apply,
    smul_eq_mul] at happ ⊢
  rw [happ, ← Complex.wirtingerCoord_apply, ← Complex.wirtingerCoord_apply,
    wirtingerCoord_coord, ← Complex.wirtingerJacobian_apply]
  simp [Matrix.diagonal_mul]

/-- Shunt-parameter block `∂u^{sh}/∂w^{sh} = diag(x) + diag(w^{sh}) (∂x/∂w^{sh})` of Eq. (20b). -/
theorem shuntCurrents_wirtingerJacobian_inr {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) (u u' : V) :
    Complex.wirtingerJacobian (fun z ↦ shuntCurrents (z ∘ Sum.inr) (x z)) w u (Sum.inr u') =
      Matrix.diagonal (x w) u u' +
        (Matrix.diagonal (w ∘ Sum.inr) * Complex.wirtingerJacobian x w) u (Sum.inr u') := by
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]
  have hcoord : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ z (Sum.inr u)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ⊕ V ↦ ℂ) (Sum.inr u)).differentiableAt
  have hprod := Complex.wirtingerDeriv_fun_mul hcoord ((differentiableAt_pi.mp hx) u)
  have happ := congrArg (fun L ↦ L (Pi.single (Sum.inr u') 1)) hprod
  simp only [shuntCurrents_apply, Function.comp_apply, add_apply, smul_apply,
    smul_eq_mul] at happ ⊢
  rw [happ, ← Complex.wirtingerCoord_apply, ← Complex.wirtingerCoord_apply,
    wirtingerCoord_coord, ← Complex.wirtingerJacobian_apply]
  simp [Matrix.diagonal_apply, Matrix.diagonal_mul]
  ring

/-- Complete Wirtinger Jacobian `∂u/∂w = diag([A; I_V] x) + diag(w) [A; I_V] (∂x/∂w)` of the
concatenated branch-and-shunt current vector (Eqs. (19)--(20)). -/
theorem augmentedCurrents_wirtingerJacobian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) :
    let Atilde : Matrix (E ⊕ V) V ℂ := Matrix.of (Sum.elim A (1 : Matrix V V ℂ))
    Complex.wirtingerJacobian (fun z ↦ augmentedCurrents A z (x z)) w =
      Matrix.diagonal (Atilde *ᵥ x w) +
        Matrix.diagonal w * Atilde * Complex.wirtingerJacobian x w := by
  intro Atilde
  ext r j
  have hAtilde_inl : ∀ (e : E) (v : V), Atilde (Sum.inl e) v = A e v := fun _ _ ↦ rfl
  have hAtilde_inr : ∀ (u v : V), Atilde (Sum.inr u) v = if u = v then 1 else 0 := by
    intro u v
    change (1 : Matrix V V ℂ) u v = _
    simp [Matrix.one_apply]
  rcases r with e | u
  · rcases j with e' | u'
    · have hb := branchCurrents_wirtingerJacobian_inl A hx e e'
      simp only [Complex.wirtingerJacobian_apply, augmentedCurrents, Sum.elim_inl] at hb ⊢
      rw [hb]
      simp [hAtilde_inl, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
    · have hb := branchCurrents_wirtingerJacobian_inr A hx e u'
      simp only [Complex.wirtingerJacobian_apply, augmentedCurrents, Sum.elim_inl] at hb ⊢
      rw [hb]
      simp [hAtilde_inl, Matrix.mul_apply, Matrix.diagonal_apply]
  · rcases j with e' | u'
    · have hs := shuntCurrents_wirtingerJacobian_inl hx u e'
      simp only [Complex.wirtingerJacobian_apply, augmentedCurrents, Sum.elim_inr] at hs ⊢
      rw [hs]
      simp [hAtilde_inr, Matrix.mul_apply, Matrix.diagonal_apply]
    · have hs := shuntCurrents_wirtingerJacobian_inr hx u u'
      simp only [Complex.wirtingerJacobian_apply, augmentedCurrents, Sum.elim_inr] at hs ⊢
      rw [hs]
      simp [hAtilde_inr, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]

/-- Conjugate Wirtinger Jacobian `∂u/∂\bar{w} = diag(w) [A; I_V] (∂x/∂\bar{w})` of the
concatenated branch-and-shunt current vector (Eqs. (21)--(22)). -/
theorem augmentedCurrents_conjWirtingerJacobian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix E V ℂ) {x : (E ⊕ V → ℂ) → V → ℂ} {w : E ⊕ V → ℂ}
    (hx : DifferentiableAt ℝ x w) :
    let Atilde : Matrix (E ⊕ V) V ℂ := Matrix.of (Sum.elim A (1 : Matrix V V ℂ))
    Complex.conjWirtingerJacobian (fun z ↦ augmentedCurrents A z (x z)) w =
      Matrix.diagonal w * Atilde * Complex.conjWirtingerJacobian x w := by
  intro Atilde
  ext r j
  rw [Complex.conjWirtingerJacobian_apply, Complex.conjWirtingerCoord_apply]
  have hcoord : DifferentiableAt ℝ (fun z : E ⊕ V → ℂ ↦ z r) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ⊕ V ↦ ℂ) r).differentiableAt
  have hmul : DifferentiableAt ℝ (fun z ↦ (Atilde *ᵥ x z) r) w :=
    differentiableAt_mulVec_entry Atilde hx r
  have hprod := TauCeti.conjWirtingerDeriv_fun_mul hcoord hmul
  have happ := congrArg (fun L ↦ L (Pi.single j 1)) hprod
  have hfun : (fun z ↦ augmentedCurrents A z (x z) r) = fun z ↦ z r * (Atilde *ᵥ x z) r := by
    ext z
    rw [augmentedCurrents_eq_branchShuntCurrent, ElectricalNetwork.branchShuntCurrent_apply]
  rw [hfun, happ]
  simp only [add_apply, smul_apply, smul_eq_mul, ← Complex.conjWirtingerCoord_apply]
  rw [conjWirtingerCoord_coord, conjWirtingerCoord_mulVec_entry Atilde hx r j]
  simp [Matrix.mul_assoc, Matrix.diagonal_mul]

/-- Implicit-voltage specialization of Eqs. (19)--(20): Wirtinger Jacobian of augmented branch and
shunt currents along the implicit power-flow voltage solution branch. -/
theorem implicitAugmentedCurrents_wirtingerJacobian
    {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E (Fin n) ℂ) {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : E ⊕ Fin n → ℝ}
    (hCollapse : NoVoltageCollapse
      (Matrix.of (Sum.elim A (1 : Matrix (Fin n) (Fin n) ℂ)))
      bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    let Atilde : Matrix (E ⊕ Fin n) (Fin n) ℂ :=
      Matrix.of (Sum.elim A (1 : Matrix (Fin n) (Fin n) ℂ))
    let w₀ : E ⊕ Fin n → ℂ := complexWeightOfReal g₀ b₀
    let xImpl : (E ⊕ Fin n → ℂ) → Fin n → ℂ :=
      fun z ↦ implicitComplexVoltage hCollapse (fun r ↦ (z r).re) (fun r ↦ (z r).im)
    Complex.wirtingerJacobian (fun z ↦ augmentedCurrents A z (xImpl z)) w₀ =
      Matrix.diagonal (Atilde *ᵥ xImpl w₀) +
        Matrix.diagonal w₀ * Atilde * Complex.wirtingerJacobian xImpl w₀ :=
  augmentedCurrents_wirtingerJacobian A (differentiableAt_implicitComplexVoltage hCollapse)

/-- Witness for the cross-block zero-padding discrepancy in Eq. (20a)--(20b) of
`arXiv:2510.17071v1`: for `n = 2` with slack bus `0` (`∂x_0/∂w^{sh}_1 = 0`), the branch count
`n.choose 2 = 1` and bus count `n = 2` differ from the total admittance parameter count
`n * (n + 1) / 2 = 3`, so `diag(A x)` (`1 × 1`) and `diag(x)` (`2 × 2`) require horizontal
zero-block padding `[diag(A x)  0]` and `[0  diag(x)]`, and the cross-block entry
`∂u^{br}_0/∂w^{sh}_1` equals `-w^{br}_0 (∂x_1/∂w^{sh}_1)` (nonzero whenever
`∂x_1/∂w^{sh}_1 ≠ 0` and `w^{br}_0 ≠ 0`). -/
theorem erratum_current_sensitivities_cross_block
    {x : (Fin 1 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ} {w : Fin 1 ⊕ Fin 2 → ℂ}
    (hx : DifferentiableAt ℝ x w) (hwBr : w (Sum.inl 0) = 1)
    (hx0 : Complex.wirtingerJacobian x w 0 (Sum.inr 1) = 0)
    (hx1 : Complex.wirtingerJacobian x w 1 (Sum.inr 1) ≠ 0) :
    let A₂ : Matrix (Fin 1) (Fin 2) ℂ :=
      ElectricalNetwork.generalizedIncidenceMatrix
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) 1 1
    (Nat.choose 2 2 ≠ 2 * (2 + 1) / 2 ∧ 2 ≠ 2 * (2 + 1) / 2) ∧
      Complex.wirtingerJacobian
        (fun z ↦ branchCurrents A₂ (z ∘ Sum.inl) (x z)) w 0 (Sum.inr 1) =
        -Complex.wirtingerJacobian x w 1 (Sum.inr 1) ∧
      Complex.wirtingerJacobian
        (fun z ↦ branchCurrents A₂ (z ∘ Sum.inl) (x z)) w 0 (Sum.inr 1) ≠ 0 := by
  intro A₂
  have h0 : A₂ 0 0 = 1 := by
    simp [A₂, ElectricalNetwork.generalizedIncidenceMatrix_apply]
  have h1 : A₂ 0 1 = -1 := by
    simp [A₂, ElectricalNetwork.generalizedIncidenceMatrix_apply]
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [branchCurrents_wirtingerJacobian_inr A₂ hx 0 1]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_two,
      Matrix.diagonal_apply, ↓reduceIte, Function.comp_apply, hwBr, h0, h1, hx0]
    ring
  · rw [branchCurrents_wirtingerJacobian_inr A₂ hx 0 1]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_two,
      Matrix.diagonal_apply, ↓reduceIte, Function.comp_apply, hwBr, h0, h1, hx0]
    intro h
    ring_nf at h
    apply hx1
    linear_combination -h

/-- Vector of branch and shunt current flow magnitudes `ℓ = |u|` (Eq. (23)). -/
noncomputable def currentMagnitudes {R : Type*} (u : R → ℂ) : R → ℝ :=
  fun r ↦ ‖u r‖

theorem currentMagnitudes_def {R : Type*} (u : R → ℂ) :
    currentMagnitudes u = fun r ↦ ‖u r‖ := by rfl

@[simp, grind =]
theorem currentMagnitudes_apply {R : Type*} (u : R → ℂ) (r : R) :
    currentMagnitudes u r = ‖u r‖ := by rfl

/-- Squared current magnitude identity `ℓ_r^2 = u_r \bar{u}_r` (Eq. (23)). -/
theorem currentMagnitudes_sq_eq {R : Type*} (u : R → ℂ) (r : R) :
    ((currentMagnitudes u r ^ 2 : ℝ) : ℂ) = u r * star (u r) := by
  rw [currentMagnitudes_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Entrywise Wirtinger Jacobian `∂ℓ/∂w` of the current magnitude vector (Eq. (24a)). -/
theorem currentMagnitudes_wirtingerJacobian_apply {ι R : Type*}
    [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (R → ℂ)} {w : ι → ℂ}
    (hu : DifferentiableAt ℝ u w) {r : R} (hur : u w r ≠ 0) (j : ι) :
    Complex.wirtingerJacobian (fun z ↦ fun s ↦ (currentMagnitudes (u z) s : ℂ)) w r j =
      ((2 * currentMagnitudes (u w) r : ℝ) : ℂ)⁻¹ *
        (star (u w r) * Complex.wirtingerJacobian u w r j +
          u w r * star (Complex.conjWirtingerJacobian u w r j)) := by
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerJacobian_apply,
    Complex.conjWirtingerJacobian_apply]
  simpa only [currentMagnitudes_apply] using
    Complex.wirtingerCoord_norm ((differentiableAt_pi.mp hu) r) hur j

/-- Entrywise conjugate Wirtinger Jacobian `∂ℓ/∂\bar{w}` of the current magnitude vector
(Eq. (24b)). -/
theorem currentMagnitudes_conjWirtingerJacobian_apply {ι R : Type*}
    [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (R → ℂ)} {w : ι → ℂ}
    (hu : DifferentiableAt ℝ u w) {r : R} (hur : u w r ≠ 0) (j : ι) :
    Complex.conjWirtingerJacobian (fun z ↦ fun s ↦ (currentMagnitudes (u z) s : ℂ)) w r j =
      ((2 * currentMagnitudes (u w) r : ℝ) : ℂ)⁻¹ *
        (star (u w r) * Complex.conjWirtingerJacobian u w r j +
          u w r * star (Complex.wirtingerJacobian u w r j)) := by
  rw [Complex.conjWirtingerJacobian_apply, Complex.conjWirtingerJacobian_apply,
    Complex.wirtingerJacobian_apply]
  simpa only [currentMagnitudes_apply] using
    Complex.conjWirtingerCoord_norm ((differentiableAt_pi.mp hu) r) hur j

end AugmentedCurrents

/-! ### 3. Line Power Flow Sensitivities (Section III-C, Eqs. (25)--(28)) -/

section LinePowerFlows

/-- Polar active power flow `p_{ij} = v_i r_{ij} (v_i cos φ_{ij} - v_j cos(δ_i - δ_j - φ_{ij}))`
across a shuntless line `(i, j)` with admittance `w_{ij} = r_{ij} exp(i φ_{ij})` (Eq. (25a)). -/
noncomputable def polarActiveLineFlow (v_i v_j δ_i δ_j r_ij φ_ij : ℝ) : ℝ :=
  v_i * r_ij * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij))

theorem polarActiveLineFlow_def :
    polarActiveLineFlow = fun v_i v_j δ_i δ_j r_ij φ_ij ↦
      v_i * r_ij * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) := by rfl

/-- Polar reactive power flow `q_{ij} = -v_i r_{ij} (v_i sin φ_{ij} + v_j sin(δ_i - δ_j - φ_{ij}))`
across a shuntless line `(i, j)` with admittance `w_{ij} = r_{ij} exp(i φ_{ij})` (Eq. (25b)). -/
noncomputable def polarReactiveLineFlow (v_i v_j δ_i δ_j r_ij φ_ij : ℝ) : ℝ :=
  -v_i * r_ij * (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij))

theorem polarReactiveLineFlow_def :
    polarReactiveLineFlow = fun v_i v_j δ_i δ_j r_ij φ_ij ↦
      -v_i * r_ij * (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij)) := by rfl

/-- Agreement of `(linePowerFlow x_i x_j w_{ij}).re` with `polarActiveLineFlow` (Eq. (25a)). -/
theorem linePowerFlow_re_eq_polarActiveLineFlow (v_i v_j δ_i δ_j φ_ij : ℝ) (w_ij : ℂ)
    (hw : w_ij = (‖w_ij‖ : ℂ) * Complex.exp (Complex.I * φ_ij)) :
    (ElectricalNetwork.linePowerFlow
      ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) w_ij).re =
      polarActiveLineFlow v_i v_j δ_i δ_j ‖w_ij‖ φ_ij :=
  ElectricalNetwork.linePowerFlow_re_polar v_i v_j δ_i δ_j φ_ij w_ij hw

/-- Agreement of `(linePowerFlow x_i x_j w_{ij}).im` with `polarReactiveLineFlow` (Eq. (25b)). -/
theorem linePowerFlow_im_eq_polarReactiveLineFlow (v_i v_j δ_i δ_j φ_ij : ℝ) (w_ij : ℂ)
    (hw : w_ij = (‖w_ij‖ : ℂ) * Complex.exp (Complex.I * φ_ij)) :
    (ElectricalNetwork.linePowerFlow
      ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) w_ij).im =
      polarReactiveLineFlow v_i v_j δ_i δ_j ‖w_ij‖ φ_ij := by
  rw [ElectricalNetwork.linePowerFlow_im_polar v_i v_j δ_i δ_j φ_ij w_ij hw, polarReactiveLineFlow]
  ring

/-- Analytical partial derivatives of `polarActiveLineFlow` with respect to `(v_i, v_j, δ_i, r_ij,
φ_ij)`. -/
theorem polarActiveLineFlow_partials (v_i v_j δ_i δ_j r_ij φ_ij : ℝ) :
    deriv (fun t ↦ polarActiveLineFlow t v_j δ_i δ_j r_ij φ_ij) v_i =
      r_ij * (2 * v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) ∧
    deriv (fun t ↦ polarActiveLineFlow v_i t δ_i δ_j r_ij φ_ij) v_j =
      -v_i * r_ij * Real.cos (δ_i - δ_j - φ_ij) ∧
    deriv (fun t ↦ polarActiveLineFlow v_i v_j t δ_j r_ij φ_ij) δ_i =
      v_i * v_j * r_ij * Real.sin (δ_i - δ_j - φ_ij) ∧
    deriv (fun t ↦ polarActiveLineFlow v_i v_j δ_i δ_j t φ_ij) r_ij =
      v_i * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) ∧
    deriv (fun t ↦ polarActiveLineFlow v_i v_j δ_i δ_j r_ij t) φ_ij =
      v_i * r_ij * (-v_i * Real.sin φ_ij - v_j * Real.sin (δ_i - δ_j - φ_ij)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [polarActiveLineFlow]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * r_ij) r_ij v_i := by
      simpa using (hasDerivAt_id v_i).mul_const r_ij
    have h2 : HasDerivAt
        (fun t : ℝ ↦ t * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij))
        (Real.cos φ_ij) v_i := by
      simpa using ((hasDerivAt_id v_i).mul_const (Real.cos φ_ij)).sub_const
        (v_j * Real.cos (δ_i - δ_j - φ_ij))
    have hprod : HasDerivAt
        (fun t : ℝ ↦ t * r_ij * (t * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)))
        (r_ij * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) +
          v_i * r_ij * Real.cos φ_ij)
        v_i :=
      h1.mul h2
    rw [hprod.deriv]; ring
  · dsimp only [polarActiveLineFlow]
    have h2 : HasDerivAt
        (fun t : ℝ ↦ v_i * Real.cos φ_ij - t * Real.cos (δ_i - δ_j - φ_ij))
        (-Real.cos (δ_i - δ_j - φ_ij)) v_j := by
      simpa using ((hasDerivAt_id v_j).mul_const (Real.cos (δ_i - δ_j - φ_ij))).const_sub
        (v_i * Real.cos φ_ij)
    rw [(h2.const_mul (v_i * r_ij)).deriv]; ring
  · dsimp only [polarActiveLineFlow]
    have harg : HasDerivAt (fun t : ℝ ↦ t - δ_j - φ_ij) 1 δ_i := by
      simpa using ((hasDerivAt_id δ_i).sub_const δ_j).sub_const φ_ij
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - δ_j - φ_ij))
        (-Real.sin (δ_i - δ_j - φ_ij) * 1) δ_i := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (δ_i - δ_j - φ_ij)).comp δ_i harg
    have h2 := (hcos.const_mul v_j).const_sub (v_i * Real.cos φ_ij)
    rw [(h2.const_mul (v_i * r_ij)).deriv]; ring
  · dsimp only [polarActiveLineFlow]
    have h1 : HasDerivAt (fun t : ℝ ↦ v_i * t) v_i r_ij := by
      simpa using (hasDerivAt_id r_ij).const_mul v_i
    rw [(h1.mul_const (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij))).deriv]
  · dsimp only [polarActiveLineFlow]
    have hcos1 : HasDerivAt (fun t : ℝ ↦ v_i * Real.cos t) (v_i * (-Real.sin φ_ij)) φ_ij :=
      (Real.hasDerivAt_cos φ_ij).const_mul v_i
    have harg : HasDerivAt (fun t : ℝ ↦ δ_i - δ_j - t) (-1) φ_ij := by
      simpa using (hasDerivAt_id φ_ij).const_sub (δ_i - δ_j)
    have hcos2 : HasDerivAt (fun t : ℝ ↦ v_j * Real.cos (δ_i - δ_j - t))
        (v_j * (-Real.sin (δ_i - δ_j - φ_ij) * -1)) φ_ij := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_cos (δ_i - δ_j - φ_ij)).comp φ_ij harg).const_mul v_j
    have hsub : HasDerivAt
        (fun t : ℝ ↦ v_i * r_ij * (v_i * Real.cos t - v_j * Real.cos (δ_i - δ_j - t)))
        (v_i * r_ij * (v_i * -Real.sin φ_ij - v_j * (-Real.sin (δ_i - δ_j - φ_ij) * -1)))
        φ_ij :=
      (hcos1.sub hcos2).const_mul (v_i * r_ij)
    rw [hsub.deriv]; ring

/-- Analytical partial derivatives of `polarReactiveLineFlow` with respect to `(v_i, v_j, δ_i,
r_ij, φ_ij)`. -/
theorem polarReactiveLineFlow_partials (v_i v_j δ_i δ_j r_ij φ_ij : ℝ) :
    deriv (fun t ↦ polarReactiveLineFlow t v_j δ_i δ_j r_ij φ_ij) v_i =
      -r_ij * (2 * v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij)) ∧
    deriv (fun t ↦ polarReactiveLineFlow v_i t δ_i δ_j r_ij φ_ij) v_j =
      -v_i * r_ij * Real.sin (δ_i - δ_j - φ_ij) ∧
    deriv (fun t ↦ polarReactiveLineFlow v_i v_j t δ_j r_ij φ_ij) δ_i =
      -v_i * v_j * r_ij * Real.cos (δ_i - δ_j - φ_ij) ∧
    deriv (fun t ↦ polarReactiveLineFlow v_i v_j δ_i δ_j t φ_ij) r_ij =
      -v_i * (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij)) ∧
    deriv (fun t ↦ polarReactiveLineFlow v_i v_j δ_i δ_j r_ij t) φ_ij =
      -v_i * r_ij * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [polarReactiveLineFlow]
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * r_ij) (-r_ij) v_i := by
      simpa using (hasDerivAt_id v_i).neg.mul_const r_ij
    have h2 : HasDerivAt
        (fun t : ℝ ↦ t * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij))
        (Real.sin φ_ij) v_i := by
      simpa using ((hasDerivAt_id v_i).mul_const (Real.sin φ_ij)).add_const
        (v_j * Real.sin (δ_i - δ_j - φ_ij))
    have hprod : HasDerivAt
        (fun t : ℝ ↦ -t * r_ij * (t * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij)))
        (-r_ij * (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij)) +
          -v_i * r_ij * Real.sin φ_ij)
        v_i :=
      h1.mul h2
    rw [hprod.deriv]; ring
  · dsimp only [polarReactiveLineFlow]
    have h2 : HasDerivAt
        (fun t : ℝ ↦ v_i * Real.sin φ_ij + t * Real.sin (δ_i - δ_j - φ_ij))
        (Real.sin (δ_i - δ_j - φ_ij)) v_j := by
      simpa using ((hasDerivAt_id v_j).mul_const (Real.sin (δ_i - δ_j - φ_ij))).const_add
        (v_i * Real.sin φ_ij)
    rw [(h2.const_mul (-v_i * r_ij)).deriv]
  · dsimp only [polarReactiveLineFlow]
    have harg : HasDerivAt (fun t : ℝ ↦ t - δ_j - φ_ij) 1 δ_i := by
      simpa using ((hasDerivAt_id δ_i).sub_const δ_j).sub_const φ_ij
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - δ_j - φ_ij))
        (Real.cos (δ_i - δ_j - φ_ij) * 1) δ_i := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (δ_i - δ_j - φ_ij)).comp δ_i harg
    have h2 := (hsin.const_mul v_j).const_add (v_i * Real.sin φ_ij)
    rw [(h2.const_mul (-v_i * r_ij)).deriv]; ring
  · dsimp only [polarReactiveLineFlow]
    have h1 : HasDerivAt (fun t : ℝ ↦ -v_i * t) (-v_i) r_ij := by
      simpa using (hasDerivAt_id r_ij).const_mul (-v_i)
    rw [(h1.mul_const (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij))).deriv]
  · dsimp only [polarReactiveLineFlow]
    have hsin1 : HasDerivAt (fun t : ℝ ↦ v_i * Real.sin t) (v_i * Real.cos φ_ij) φ_ij :=
      (Real.hasDerivAt_sin φ_ij).const_mul v_i
    have harg : HasDerivAt (fun t : ℝ ↦ δ_i - δ_j - t) (-1) φ_ij := by
      simpa using (hasDerivAt_id φ_ij).const_sub (δ_i - δ_j)
    have hsin2 : HasDerivAt (fun t : ℝ ↦ v_j * Real.sin (δ_i - δ_j - t))
        (v_j * (Real.cos (δ_i - δ_j - φ_ij) * -1)) φ_ij := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_sin (δ_i - δ_j - φ_ij)).comp φ_ij harg).const_mul v_j
    have hadd : HasDerivAt
        (fun t : ℝ ↦ -v_i * r_ij * (v_i * Real.sin t + v_j * Real.sin (δ_i - δ_j - t)))
        (-v_i * r_ij * (v_i * Real.cos φ_ij + v_j * (Real.cos (δ_i - δ_j - φ_ij) * -1)))
        φ_ij :=
      (hsin1.add hsin2).const_mul (-v_i * r_ij)
    rw [hadd.deriv]; ring

/-- Directional asymmetry `s_{ij} + s_{ji} = \bar{w}_{ij} ‖x_i - x_j‖^2` of rectangular line
power flows across a shuntless branch. -/
theorem linePowerFlow_add_rev_eq (x_i x_j w_ij : ℂ) :
    ElectricalNetwork.linePowerFlow x_i x_j w_ij +
      ElectricalNetwork.linePowerFlow x_j x_i w_ij =
      star w_ij * ((‖x_i - x_j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (x_i - x_j)]
  simp only [ElectricalNetwork.linePowerFlow_apply, star_mul', RCLike.star_def, star_sub]
  rw [map_sub]
  ring

/-- Rectangular line power flow derivative `∂s_{ij}/∂g_{kl} = (∂x_i/∂g_{kl}) \bar{u}_{ij} +
x_i \overline{(∂u_{ij}/∂g_{kl})}` (Eq. (26a)). -/
theorem linePowerFlow_deriv_g {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) (e e' : E)
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (fromNode e)) (g e'))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update g e' t) (toNode e)) (g e')) :
    let u : (E → ℝ) → ℂ :=
      fun g' ↦ shuntlessLineCurrent g' b fromNode toNode (x g') e
    deriv (fun t ↦
        ElectricalNetwork.linePowerFlow
          (x (Function.update g e' t) (fromNode e))
          (x (Function.update g e' t) (toNode e))
          ((Function.update g e' t e : ℂ) + Complex.I * (b e : ℂ))) (g e') =
      deriv (fun t ↦ x (Function.update g e' t) (fromNode e)) (g e') * star (u g) +
        x g (fromNode e) * star (deriv (fun t ↦ u (Function.update g e' t)) (g e')) := by
  intro u
  have hu_diff : DifferentiableAt ℝ (fun t ↦ u (Function.update g e' t)) (g e') := by
    refine DifferentiableAt.mul ?_ (hfrom.sub hto)
    by_cases h : e = e'
    · subst h
      simp only [Function.update_self]
      exact (Complex.ofRealCLM.differentiableAt.comp (g e) differentiableAt_id).add
        (differentiableAt_const _)
    · simp only [Function.update_of_ne h]
      exact differentiableAt_const _
  have hstar_u : HasDerivAt (fun t ↦ star (u (Function.update g e' t)))
      (star (deriv (fun t ↦ u (Function.update g e' t)) (g e'))) (g e') :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (g e') hu_diff.hasDerivAt).congr_deriv (by simp)
  have hprod : HasDerivAt
      (fun t ↦ x (Function.update g e' t) (fromNode e) * star (u (Function.update g e' t)))
      (deriv (fun t ↦ x (Function.update g e' t) (fromNode e)) (g e') *
          star (u (Function.update g e' (g e'))) +
        x (Function.update g e' (g e')) (fromNode e) *
          star (deriv (fun t ↦ u (Function.update g e' t)) (g e')))
      (g e') :=
    hfrom.hasDerivAt.mul hstar_u
  have hfun :
      (fun t ↦
        ElectricalNetwork.linePowerFlow
          (x (Function.update g e' t) (fromNode e))
          (x (Function.update g e' t) (toNode e))
          ((Function.update g e' t e : ℂ) + Complex.I * (b e : ℂ))) =
      fun t ↦ x (Function.update g e' t) (fromNode e) * star (u (Function.update g e' t)) := by
    ext t
    simp [u, ElectricalNetwork.linePowerFlow_apply, shuntlessLineCurrent_apply]
  have hx0 : x (Function.update g e' (g e')) (fromNode e) = x g (fromNode e) := by
    simp [Function.update_eq_self]
  have hu0 : u (Function.update g e' (g e')) = u g := by
    simp [Function.update_eq_self]
  rw [hfun, hprod.deriv, hx0, hu0]

/-- Rectangular line power flow derivative `∂s_{ij}/∂b_{kl} = (∂x_i/∂b_{kl}) \bar{u}_{ij} +
x_i \overline{(∂u_{ij}/∂b_{kl})}` (Eq. (26b)). -/
theorem linePowerFlow_deriv_b {V E : Type*} [DecidableEq E]
    (g b : E → ℝ) (fromNode toNode : E → V)
    (x : (E → ℝ) → V → ℂ) (e e' : E)
    (hfrom : DifferentiableAt ℝ (fun t ↦ x (Function.update b e' t) (fromNode e)) (b e'))
    (hto : DifferentiableAt ℝ (fun t ↦ x (Function.update b e' t) (toNode e)) (b e')) :
    let u : (E → ℝ) → ℂ :=
      fun b' ↦ shuntlessLineCurrent g b' fromNode toNode (x b') e
    deriv (fun t ↦
        ElectricalNetwork.linePowerFlow
          (x (Function.update b e' t) (fromNode e))
          (x (Function.update b e' t) (toNode e))
          ((g e : ℂ) + Complex.I * (Function.update b e' t e : ℂ))) (b e') =
      deriv (fun t ↦ x (Function.update b e' t) (fromNode e)) (b e') * star (u b) +
        x b (fromNode e) * star (deriv (fun t ↦ u (Function.update b e' t)) (b e')) := by
  intro u
  have hu_diff : DifferentiableAt ℝ (fun t ↦ u (Function.update b e' t)) (b e') := by
    refine DifferentiableAt.mul ?_ (hfrom.sub hto)
    by_cases h : e = e'
    · subst h
      simp only [Function.update_self]
      exact (differentiableAt_const _).add
        ((Complex.ofRealCLM.differentiableAt.comp (b e) differentiableAt_id).const_mul Complex.I)
    · simp only [Function.update_of_ne h]
      exact differentiableAt_const _
  have hstar_u : HasDerivAt (fun t ↦ star (u (Function.update b e' t)))
      (star (deriv (fun t ↦ u (Function.update b e' t)) (b e'))) (b e') :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (b e') hu_diff.hasDerivAt).congr_deriv (by simp)
  have hprod : HasDerivAt
      (fun t ↦ x (Function.update b e' t) (fromNode e) * star (u (Function.update b e' t)))
      (deriv (fun t ↦ x (Function.update b e' t) (fromNode e)) (b e') *
          star (u (Function.update b e' (b e'))) +
        x (Function.update b e' (b e')) (fromNode e) *
          star (deriv (fun t ↦ u (Function.update b e' t)) (b e')))
      (b e') :=
    hfrom.hasDerivAt.mul hstar_u
  have hfun :
      (fun t ↦
        ElectricalNetwork.linePowerFlow
          (x (Function.update b e' t) (fromNode e))
          (x (Function.update b e' t) (toNode e))
          ((g e : ℂ) + Complex.I * (Function.update b e' t e : ℂ))) =
      fun t ↦ x (Function.update b e' t) (fromNode e) * star (u (Function.update b e' t)) := by
    ext t
    simp [u, ElectricalNetwork.linePowerFlow_apply, shuntlessLineCurrent_apply]
  have hx0 : x (Function.update b e' (b e')) (fromNode e) = x b (fromNode e) := by
    simp [Function.update_eq_self]
  have hu0 : u (Function.update b e' (b e')) = u b := by
    simp [Function.update_eq_self]
  rw [hfun, hprod.deriv, hx0, hu0]

/-- Implicit-voltage specialization of Eq. (26a): conductance derivative of directional
rectangular line power flow along `implicitComplexVoltage`. -/
theorem implicitLinePowerFlow_deriv_g
    {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : E → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (fromNode toNode : E → Fin n) (e e' : E) :
    let xImpl : (E → ℝ) → Fin n → ℂ := fun g ↦ implicitComplexVoltage hCollapse g b₀
    let u : (E → ℝ) → ℂ := fun g' ↦ shuntlessLineCurrent g' b₀ fromNode toNode (xImpl g') e
    deriv (fun t ↦
        ElectricalNetwork.linePowerFlow
          (xImpl (Function.update g₀ e' t) (fromNode e))
          (xImpl (Function.update g₀ e' t) (toNode e))
          ((Function.update g₀ e' t e : ℂ) + Complex.I * (b₀ e : ℂ))) (g₀ e') =
      deriv (fun t ↦ xImpl (Function.update g₀ e' t) (fromNode e)) (g₀ e') * star (u g₀) +
        xImpl g₀ (fromNode e) * star (deriv (fun t ↦ u (Function.update g₀ e' t)) (g₀ e')) :=
  linePowerFlow_deriv_g g₀ b₀ fromNode toNode
    (fun g ↦ implicitComplexVoltage hCollapse g b₀) e e'
    (differentiableAt_implicitComplexVoltage_update_g hCollapse e' (fromNode e))
    (differentiableAt_implicitComplexVoltage_update_g hCollapse e' (toNode e))

/-- Sending-bus selection matrix `C_n ∈ ℂ^{(n(n-1)/2 + n + n(n-1)/2) × n}` (Eq. (27)),
extracting the sending bus voltage `x_i` for forward branches `(i, j)`,
bus `u` for shunts, and receiving-end sending bus `x_j` for reverse branches `(j, i)`. -/
def sendingBusSelectionMatrix (n : ℕ) :
    Matrix
      (ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n)
      (Fin n) ℂ :=
  Matrix.of fun r v ↦
    match r with
    | Sum.inl e => if v = e.1.1 then 1 else 0
    | Sum.inr (Sum.inl u) => if v = u then 1 else 0
    | Sum.inr (Sum.inr e) => if v = e.1.2 then 1 else 0

theorem sendingBusSelectionMatrix_def (n : ℕ) :
    sendingBusSelectionMatrix n =
      Matrix.of fun r v ↦
        match r with
        | Sum.inl e => if v = e.1.1 then 1 else 0
        | Sum.inr (Sum.inl u) => if v = u then 1 else 0
        | Sum.inr (Sum.inr e) => if v = e.1.2 then 1 else 0 := by rfl

@[simp, grind =]
theorem sendingBusSelectionMatrix_mulVec_inl (n : ℕ) (x : Fin n → ℂ)
    (e : ElectricalNetwork.OrderedPair n) :
    (sendingBusSelectionMatrix n *ᵥ x) (Sum.inl e) = x e.1.1 := by
  simp [sendingBusSelectionMatrix, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem sendingBusSelectionMatrix_mulVec_inr_inl (n : ℕ) (x : Fin n → ℂ) (u : Fin n) :
    (sendingBusSelectionMatrix n *ᵥ x) (Sum.inr (Sum.inl u)) = x u := by
  simp [sendingBusSelectionMatrix, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem sendingBusSelectionMatrix_mulVec_inr_inr (n : ℕ) (x : Fin n → ℂ)
    (e : ElectricalNetwork.OrderedPair n) :
    (sendingBusSelectionMatrix n *ᵥ x) (Sum.inr (Sum.inr e)) = x e.1.2 := by
  simp [sendingBusSelectionMatrix, Matrix.mulVec, dotProduct]

/-- Exact row count `n(n-1)/2 + n + n(n-1)/2 = n^2` of the augmented line power flow vector
`s^{fl}` (Eqs. (27)--(28)). -/
theorem card_augmentedLineFlowIndex (n : ℕ) :
    Fintype.card
      (ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n) = n * n := by
  simp only [Fintype.card_sum, Fintype.card_fin, ElectricalNetwork.card_orderedPair]
  have h2 := Nat.choose_two_right n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one] at h2
    have hmod : (m + 1) * m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · simp [Nat.mul_mod, hm]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp [Nat.mul_mod, hm1]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-- Concatenated directional current vector `[u^{br}; u^{sh}; -u^{br}]` appearing in
Eq. (28). -/
def augmentedFlowCurrents {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ) :
    ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n → ℂ :=
  Sum.elim
    (branchCurrents A (w ∘ Sum.inl) x)
    (Sum.elim (shuntCurrents (w ∘ Sum.inr) x) (-branchCurrents A (w ∘ Sum.inl) x))

theorem augmentedFlowCurrents_def {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ) :
    augmentedFlowCurrents A w x =
      Sum.elim
        (branchCurrents A (w ∘ Sum.inl) x)
        (Sum.elim (shuntCurrents (w ∘ Sum.inr) x) (-branchCurrents A (w ∘ Sum.inl) x)) := by rfl

/-- Concatenated forward branch, shunt, and reverse branch complex power flow vector
`s^{fl} = [s^{brd}; s^{sh}; s^{brr}] = diag(C_n x) \overline{[u; -u^{br}]}` (Eq. (28)). -/
def augmentedLinePowerFlows {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ) :
    ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n → ℂ :=
  Matrix.diagonal (sendingBusSelectionMatrix n *ᵥ x) *ᵥ star (augmentedFlowCurrents A w x)

theorem augmentedLinePowerFlows_def {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ) :
    augmentedLinePowerFlows A w x =
      Matrix.diagonal (sendingBusSelectionMatrix n *ᵥ x) *ᵥ
        star (augmentedFlowCurrents A w x) := by rfl

private lemma completeGraphIncidence_mulVec_apply (n : ℕ) (x : Fin n → ℂ)
    (e : ElectricalNetwork.OrderedPair n) :
    (ElectricalNetwork.completeGraphIncidence n *ᵥ x) e = x e.1.1 - x e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  simp only [Matrix.mulVec, dotProduct, ElectricalNetwork.completeGraphIncidence_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.1.1),
    ← Finset.add_sum_erase (Finset.univ.erase e.1.1) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩)]
  have hrest : ∑ v ∈ (Finset.univ.erase e.1.1).erase e.1.2,
      ((if v = e.1.1 then (1 : ℂ) else 0) - (if v = e.1.2 then 1 else 0)) * x v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv2 : v ≠ e.1.2 := (Finset.mem_erase.mp hv).1
    have hv1 : v ≠ e.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [hv1, hv2]
  simp [hne, hne.symm, hrest]
  ring

/-- On a shuntless complete-graph branch `e = (i, j)`, the forward block of
`augmentedLinePowerFlows` agrees with `ElectricalNetwork.linePowerFlow x_i x_j w_{ij}`. -/
theorem augmentedLinePowerFlows_complete_inl (n : ℕ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ)
    (e : ElectricalNetwork.OrderedPair n) :
    augmentedLinePowerFlows (ElectricalNetwork.completeGraphIncidence n) w x (Sum.inl e) =
      ElectricalNetwork.linePowerFlow (x e.1.1) (x e.1.2) (w (Sum.inl e)) := by
  simp only [augmentedLinePowerFlows, augmentedFlowCurrents, Matrix.mulVec_diagonal,
    sendingBusSelectionMatrix_mulVec_inl, Pi.star_apply, Sum.elim_inl, branchCurrents_apply,
    Function.comp_apply, completeGraphIncidence_mulVec_apply, ElectricalNetwork.linePowerFlow_apply]

/-- On a shuntless complete-graph branch `e = (i, j)`, the reverse block of
`augmentedLinePowerFlows` agrees with `ElectricalNetwork.linePowerFlow x_j x_i w_{ij}`. -/
theorem augmentedLinePowerFlows_complete_inr_inr (n : ℕ)
    (w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) (x : Fin n → ℂ)
    (e : ElectricalNetwork.OrderedPair n) :
    augmentedLinePowerFlows (ElectricalNetwork.completeGraphIncidence n) w x
        (Sum.inr (Sum.inr e)) =
      ElectricalNetwork.linePowerFlow (x e.1.2) (x e.1.1) (w (Sum.inl e)) := by
  simp only [augmentedLinePowerFlows, augmentedFlowCurrents, Matrix.mulVec_diagonal,
    sendingBusSelectionMatrix_mulVec_inr_inr, Pi.star_apply, Sum.elim_inr, Pi.neg_apply,
    branchCurrents_apply, Function.comp_apply, completeGraphIncidence_mulVec_apply,
    star_neg, star_mul', RCLike.star_def, star_sub, ElectricalNetwork.linePowerFlow_apply]
  ring

private lemma differentiableAt_augmentedFlowCurrents {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    {x : (ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) → Fin n → ℂ}
    {w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ}
    (hx : DifferentiableAt ℝ x w) :
    DifferentiableAt ℝ (fun z ↦ augmentedFlowCurrents A z (x z)) w := by
  rw [differentiableAt_pi]
  intro k
  have haug : DifferentiableAt ℝ (fun z ↦ augmentedCurrents A z (x z)) w := by
    rw [differentiableAt_pi]
    intro r
    have hfun : (fun z ↦ augmentedCurrents A z (x z) r) =
        fun z ↦ z r * (Matrix.of (Sum.elim A (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x z) r := by
      ext z
      rw [augmentedCurrents_eq_branchShuntCurrent, ElectricalNetwork.branchShuntCurrent_apply]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ElectricalNetwork.OrderedPair n ⊕ Fin n ↦ ℂ) r).differentiableAt.mul
      (differentiableAt_mulVec_entry
        (Matrix.of (Sum.elim A (1 : Matrix (Fin n) (Fin n) ℂ))) hx r)
  rcases k with e | u | e
  · exact (differentiableAt_pi.mp haug) (Sum.inl e)
  · exact (differentiableAt_pi.mp haug) (Sum.inr u)
  · exact ((differentiableAt_pi.mp haug) (Sum.inl e)).neg

/-- Wirtinger Jacobian `∂s^{fl}/∂w` of the concatenated branch-and-shunt line power flow vector
(Eq. (28a)). -/
theorem augmentedLinePowerFlows_wirtingerJacobian {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    {x : (ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) → Fin n → ℂ}
    {w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ}
    (hx : DifferentiableAt ℝ x w) :
    let uFl : (ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) →
        ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n → ℂ :=
      fun z ↦ augmentedFlowCurrents A z (x z)
    let Cn : Matrix
        (ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n)
        (Fin n) ℂ := sendingBusSelectionMatrix n
    Complex.wirtingerJacobian (fun z ↦ augmentedLinePowerFlows A z (x z)) w =
      Matrix.diagonal (star ∘ uFl w) * Cn * Complex.wirtingerJacobian x w +
        Matrix.diagonal (Cn *ᵥ x w) * (Complex.conjWirtingerJacobian uFl w).map star := by
  intro uFl Cn
  ext k j
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_apply]
  have hCx : DifferentiableAt ℝ (fun z ↦ (Cn *ᵥ x z) k) w :=
    differentiableAt_mulVec_entry Cn hx k
  have hu_k : DifferentiableAt ℝ (fun z ↦ uFl z k) w :=
    (differentiableAt_pi.mp (differentiableAt_augmentedFlowCurrents A hx)) k
  have hstar_u : DifferentiableAt ℝ (fun z ↦ star (uFl z k)) w :=
    Complex.conjCLE.differentiableAt.comp w hu_k
  have hprod := Complex.wirtingerDeriv_fun_mul hCx hstar_u
  have happ := congrArg (fun L ↦ L (Pi.single j 1)) hprod
  have hfun : (fun z ↦ augmentedLinePowerFlows A z (x z) k) =
      fun z ↦ (Cn *ᵥ x z) k * star (uFl z k) := by
    ext z
    simp [augmentedLinePowerFlows, Cn, uFl, Matrix.mulVec_diagonal]
  rw [hfun, happ]
  simp only [add_apply, smul_apply, smul_eq_mul, ← Complex.wirtingerCoord_apply]
  rw [wirtingerCoord_mulVec_entry Cn hx k j, Complex.wirtingerCoord_apply,
    Complex.wirtingerDeriv_star_apply, ← Complex.conjWirtingerCoord_apply,
    ← Complex.conjWirtingerJacobian_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Function.comp_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum, mul_assoc]
  rw [add_comm]

/-- Conjugate Wirtinger Jacobian `∂s^{fl}/∂\bar{w}` of the concatenated branch-and-shunt line
power flow vector (Eq. (28b)). -/
theorem augmentedLinePowerFlows_conjWirtingerJacobian {n : ℕ}
    (A : Matrix (ElectricalNetwork.OrderedPair n) (Fin n) ℂ)
    {x : (ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) → Fin n → ℂ}
    {w : ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ}
    (hx : DifferentiableAt ℝ x w) :
    let uFl : (ElectricalNetwork.OrderedPair n ⊕ Fin n → ℂ) →
        ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n → ℂ :=
      fun z ↦ augmentedFlowCurrents A z (x z)
    let Cn : Matrix
        (ElectricalNetwork.OrderedPair n ⊕ Fin n ⊕ ElectricalNetwork.OrderedPair n)
        (Fin n) ℂ := sendingBusSelectionMatrix n
    Complex.conjWirtingerJacobian (fun z ↦ augmentedLinePowerFlows A z (x z)) w =
      Matrix.diagonal (star ∘ uFl w) * Cn * Complex.conjWirtingerJacobian x w +
        Matrix.diagonal (Cn *ᵥ x w) * (Complex.wirtingerJacobian uFl w).map star := by
  intro uFl Cn
  ext k j
  rw [Complex.conjWirtingerJacobian_apply, Complex.conjWirtingerCoord_apply]
  have hCx : DifferentiableAt ℝ (fun z ↦ (Cn *ᵥ x z) k) w :=
    differentiableAt_mulVec_entry Cn hx k
  have hu_k : DifferentiableAt ℝ (fun z ↦ uFl z k) w :=
    (differentiableAt_pi.mp (differentiableAt_augmentedFlowCurrents A hx)) k
  have hstar_u : DifferentiableAt ℝ (fun z ↦ star (uFl z k)) w :=
    Complex.conjCLE.differentiableAt.comp w hu_k
  have hprod := TauCeti.conjWirtingerDeriv_fun_mul hCx hstar_u
  have happ := congrArg (fun L ↦ L (Pi.single j 1)) hprod
  have hfun : (fun z ↦ augmentedLinePowerFlows A z (x z) k) =
      fun z ↦ (Cn *ᵥ x z) k * star (uFl z k) := by
    ext z
    simp [augmentedLinePowerFlows, Cn, uFl, Matrix.mulVec_diagonal]
  rw [hfun, happ]
  simp only [add_apply, smul_apply, smul_eq_mul, ← Complex.conjWirtingerCoord_apply]
  rw [conjWirtingerCoord_mulVec_entry Cn hx k j, Complex.conjWirtingerCoord_apply,
    Complex.conjWirtingerDeriv_star_apply, ← Complex.wirtingerCoord_apply,
    ← Complex.wirtingerJacobian_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Function.comp_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum, mul_assoc]
  rw [add_comm]

end LinePowerFlows

end Papers.arxiv_2510_17071
