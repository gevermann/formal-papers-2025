module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BellmanHJB.Verification
public import Papers.arxiv_2501_13085.PositivityConservativity

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled Production–Destruction Systems: Dynamic Programming and HJB Verification

Formalizes the finite-horizon Bolza optimal control problem, value function, Bellman dynamic
programming principle, backward Hamilton–Jacobi–Bellman (HJB) viscosity characterization and
uniqueness, classical feedback verification, and value-function non-differentiability of
Sections 2.1–2.2 (lines 330–395) of S. Cacace, A. Oliviero, and M. Pezzella, *"Modified Patankar
Semi-Lagrangian Scheme for the Optimal Control of Production-Destruction Systems"*
(`arXiv:2501.13085v1`) in `namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- Trajectory, Bolza cost & optimality: `cpdsTrajectory`, `isCPDSSolutionOn_cpdsTrajectory`,
  `eqOn_cpdsTrajectory_of_isCPDSSolutionOn`, `cpdsCostFunctional`,
  `cpdsCostFunctional_eq_of_isCPDSSolutionOn`, `IsOptimalCPDSControl`.
- Value function, regularity & Bellman DPP: `cpdsValueFunction`, `cpdsValueFunction_terminal`,
  `cpdsValueFunction_le_cpdsCostFunctional`, `le_cpdsValueFunction_iff`,
  `isOptimalCPDSControl_iff_eq_cpdsValueFunction`, `abs_cpdsValueFunction_le`,
  `continuousOn_cpdsValueFunction`, `abs_cpdsValueFunction_sub_space_le`,
  `abs_cpdsValueFunction_sub_time_le`, `cpds_valueFunction_dpp`, `cpds_dpp_subsimplex_upper`,
  `cpds_dpp_subsimplex_lower`.
- Backward HJB, viscosity uniqueness & feedback synthesis: `cpdsHamiltonian`,
  `inner_cpdsField_eq_vecMul_transpose_dotProduct`, `cpdsHamiltonian_eq_sSup_matrix`,
  `exists_mem_eq_cpdsHamiltonian`, `isBackwardHJSolutionOn_cpdsValueFunction`,
  `eq_cpdsValueFunction_of_isBackwardHJSolutionOn`, `IsCPDSFeedbackMaximizer`,
  `exists_cpdsFeedbackMaximizer`, `cpds_feedback_verification`,
  `cpds_nonsmooth_valueFunction_witness`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), lines 330–395:
- Eqs. (2.11)–(2.12) (lines 332–343): `cpdsTrajectory`,
  `cpdsCostFunctional`, `cpdsCostFunctional_eq_of_isCPDSSolutionOn`, `IsOptimalCPDSControl`.
- Eq. (2.13) (lines 349–354): `cpdsValueFunction`, `cpdsValueFunction_terminal`,
  `abs_cpdsValueFunction_le`, `continuousOn_cpdsValueFunction`,
  `abs_cpdsValueFunction_sub_space_le`, `abs_cpdsValueFunction_sub_time_le`,
  `cpds_nonsmooth_valueFunction_witness`.
- Theorem 4, Eq. (2.14) (lines 355–365): `cpds_valueFunction_dpp`,
  `cpds_dpp_subsimplex_upper`, `cpds_dpp_subsimplex_lower`.
- Eqs. (2.15)–(2.17) (lines 366–395):
  `cpdsHamiltonian`, `cpdsHamiltonian_eq_sSup_matrix`, `exists_mem_eq_cpdsHamiltonian`,
  `isBackwardHJSolutionOn_cpdsValueFunction`, `eq_cpdsValueFunction_of_isBackwardHJSolutionOn`,
  `IsCPDSFeedbackMaximizer`, `exists_cpdsFeedbackMaximizer`, `cpds_feedback_verification`.
-/

@[expose] public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2501_13085

/-! ### 1. Controlled trajectory, finite-horizon cost functional, and optimal controls -/

section CostFunctionalDefs

variable {N M : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)

/-- Global Carathéodory trajectory `y_{y₀, t₀}(·; α)` of the CPDS from `(y₀, t₀)` under `α`. -/
noncomputable def cpdsTrajectory (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀

/-- Definitional unfolding of `cpdsTrajectory`. -/
theorem cpdsTrajectory_def (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    cpdsTrajectory P D Pc Dc α t₀ y₀ = Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀ := rfl

/-- Initial-state identity `cpdsTrajectory P D Pc Dc α t₀ y₀ t₀ = y₀`. -/
@[simp, grind =]
theorem cpdsTrajectory_initial (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) : cpdsTrajectory P D Pc Dc α t₀ y₀ t₀ = y₀ :=
  Dynamics.controlledSol_initial _ _ _ _

/-- Finite-horizon Bolza cost functional `J_{y₀, t₀}(α)` along `cpdsTrajectory`. -/
noncomputable def cpdsCostFunctional
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin M)) : ℝ :=
  Dynamics.bolzaObjective (cpdsField P D Pc Dc) ℓ φ tf y₀ t₀ α

/-- Definitional unfolding of `cpdsCostFunctional`. -/
theorem cpdsCostFunctional_def (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin M)) : cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α =
      Dynamics.bolzaObjective (cpdsField P D Pc Dc) ℓ φ tf y₀ t₀ α := rfl

/-- Explicit integral-plus-terminal representation of `cpdsCostFunctional` on `cpdsTrajectory`. -/
theorem cpdsCostFunctional_eq_trajectory
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin M)) : cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α =
      (∫ t in t₀..tf, ℓ (cpdsTrajectory P D Pc Dc α t₀ y₀ t) (α t) t) +
        φ (cpdsTrajectory P D Pc Dc α t₀ y₀ tf) := rfl

/-- Global optimality of `αStar ∈ Dynamics.admissibleControls A` for `cpdsCostFunctional`. -/
def IsOptimalCPDSControl (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (αStar : ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  αStar ∈ Dynamics.admissibleControls A ∧ ∀ α ∈ Dynamics.admissibleControls A,
    cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ αStar ≤ cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α

/-- Definitional unfolding of `IsOptimalCPDSControl`. -/
theorem isOptimalCPDSControl_def (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (αStar : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsOptimalCPDSControl P D Pc Dc A ℓ φ tf y₀ t₀ αStar =
      (αStar ∈ Dynamics.admissibleControls A ∧ ∀ α ∈ Dynamics.admissibleControls A,
        cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ αStar ≤
          cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α) := rfl

end CostFunctionalDefs

section CostFunctionalProps

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}

/-- Equivalence characterization of `IsOptimalCPDSControl`. -/
@[simp, grind =]
theorem isOptimalCPDSControl_iff {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {tf t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin N)}
    {αStar : ℝ → EuclideanSpace ℝ (Fin M)} :
    IsOptimalCPDSControl P D Pc Dc A ℓ φ tf y₀ t₀ αStar ↔
      αStar ∈ Dynamics.admissibleControls A ∧ ∀ α ∈ Dynamics.admissibleControls A,
        cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ αStar ≤
          cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α := Iff.rfl

/-- `cpdsTrajectory` solves the Carathéodory CPDS initial-value problem on `[t₀, ∞)`. -/
theorem isCPDSSolutionOn_cpdsTrajectory (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    IsCPDSSolutionOn P D Pc Dc α t₀ y₀ (cpdsTrajectory P D Pc Dc α t₀ y₀) :=
  isCPDSSolutionOn_controlledSol hLP hLD hA hPc hDc ht₀ hα y₀

/-- Any Carathéodory solution `y` of the CPDS agrees with `cpdsTrajectory` on `[t₀, ∞)`. -/
theorem eqOn_cpdsTrajectory_of_isCPDSSolutionOn (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) {y₀ : EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) :
    EqOn y (cpdsTrajectory P D Pc Dc α t₀ y₀) (Ici t₀) :=
  eqOn_controlledSol_of_isCPDSSolutionOn hLP hLD hA hPc hDc ht₀ hα hy

/-- Evaluation of `cpdsCostFunctional` along any Carathéodory solution `y` on `[t₀, tf]`. -/
theorem cpdsCostFunctional_eq_of_isCPDSSolutionOn (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A) {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {t₀ tf : ℝ} (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y₀ : EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) :
    cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ α =
      (∫ t in t₀..tf, ℓ (y t) (α t) t) + φ (y tf) := by
  have heq := eqOn_cpdsTrajectory_of_isCPDSSolutionOn hLP hLD hA hPc hDc ht₀ hα hy
  rw [cpdsCostFunctional_eq_trajectory, ← heq htf]; congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [heq (uIcc_of_le htf ▸ ht).1]

end CostFunctionalProps

/-! ### 2. Value function, regularity, and Bellman's Dynamic Programming Principle -/

section ValueFunctionDefs

variable {N M : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)

/-- Finite-horizon value function `v(x, t) = inf_{α ∈ admissibleControls A} J_{x, t}(α)`. -/
noncomputable def cpdsValueFunction (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  Dynamics.valueFunction (cpdsField P D Pc Dc) A ℓ φ tf x t

/-- Definitional unfolding of `cpdsValueFunction`. -/
theorem cpdsValueFunction_def (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    cpdsValueFunction P D Pc Dc A ℓ φ tf x t =
      Dynamics.valueFunction (cpdsField P D Pc Dc) A ℓ φ tf x t := rfl

/-- Greatest-lower-bound definition of `cpdsValueFunction` over `Dynamics.admissibleControls A`. -/
theorem cpdsValueFunction_eq_sInf (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    cpdsValueFunction P D Pc Dc A ℓ φ tf x t =
      sInf ((cpdsCostFunctional P D Pc Dc ℓ φ tf x t) '' Dynamics.admissibleControls A) := rfl

end ValueFunctionDefs

section ValueFunctionAndDPP

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}
  {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
  {φ : EuclideanSpace ℝ (Fin N) → ℝ} {tf : ℝ}

/-- Terminal condition `cpdsValueFunction P D Pc Dc A ℓ φ tf x tf = φ x` when `A` is nonempty. -/
@[simp, grind =]
theorem cpdsValueFunction_terminal (hA_ne : A.Nonempty)
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (tf : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    cpdsValueFunction P D Pc Dc A ℓ φ tf x tf = φ x :=
  Dynamics.valueFunction_terminal hA_ne ℓ φ tf x

/-- Upper bound `cpdsValueFunction ≤ cpdsCostFunctional` for every admissible control `α`. -/
theorem cpdsValueFunction_le_cpdsCostFunctional (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {t : ℝ} (ht : 0 ≤ t) (httf : t ≤ tf)
    (x : EuclideanSpace ℝ (Fin N)) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) :
    cpdsValueFunction P D Pc Dc A ℓ φ tf x t ≤ cpdsCostFunctional P D Pc Dc ℓ φ tf x t α := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.valueFunction_le_bolzaObjective hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_cont hℓ_bdd hφ_bdd ht httf x hα

/-- Greatest-lower-bound characterization of `c ≤ cpdsValueFunction P D Pc Dc A ℓ φ tf x t`. -/
theorem le_cpdsValueFunction_iff (hA_ne : A.Nonempty) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {t c : ℝ} (ht : 0 ≤ t) (httf : t ≤ tf)
    (x : EuclideanSpace ℝ (Fin N)) : c ≤ cpdsValueFunction P D Pc Dc A ℓ φ tf x t ↔
      ∀ α ∈ Dynamics.admissibleControls A, c ≤ cpdsCostFunctional P D Pc Dc ℓ φ tf x t α := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.le_valueFunction_iff hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_cont hℓ_bdd hφ_bdd ht httf x

/-- An admissible control `αStar` is optimal iff its Bolza cost equals `cpdsValueFunction`. -/
theorem isOptimalCPDSControl_iff_eq_cpdsValueFunction (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    (y₀ : EuclideanSpace ℝ (Fin N)) (αStar : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsOptimalCPDSControl P D Pc Dc A ℓ φ tf y₀ t₀ αStar ↔
      αStar ∈ Dynamics.admissibleControls A ∧ cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ αStar =
        cpdsValueFunction P D Pc Dc A ℓ φ tf y₀ t₀ := by
  refine ⟨fun ⟨hαStar, hmin⟩ ↦ ⟨hαStar, le_antisymm ?_
    (cpdsValueFunction_le_cpdsCostFunctional hLP hLD hA hPc hDc hℓ_cont hℓ_bdd hφ_bdd
      ht₀ htf y₀ hαStar)⟩, fun ⟨hαStar, heq⟩ ↦ ⟨hαStar, fun α hα ↦ heq.trans_le
    (cpdsValueFunction_le_cpdsCostFunctional hLP hLD hA hPc hDc hℓ_cont hℓ_bdd hφ_bdd
      ht₀ htf y₀ hα)⟩⟩
  exact (le_cpdsValueFunction_iff ⟨αStar 0, hαStar.2 0 le_rfl⟩ hLP hLD hA hPc hDc hℓ_cont
    hℓ_bdd hφ_bdd ht₀ htf y₀).mpr hmin

/-- Uniform supremum bound `|cpdsValueFunction ... x t| ≤ (tf - t) * Mℓ + Mφ` on `[0, tf] × ℝ^N`. -/
theorem abs_cpdsValueFunction_le (hA_ne : A.Nonempty) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    {Mℓ Mφ : ℝ} (hMℓ0 : 0 ≤ Mℓ) (hMℓ : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ z, |φ z| ≤ Mφ) {t : ℝ} (ht : 0 ≤ t) (httf : t ≤ tf)
    (x : EuclideanSpace ℝ (Fin N)) :
    |cpdsValueFunction P D Pc Dc A ℓ φ tf x t| ≤ (tf - t) * Mℓ + Mφ := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.abs_valueFunction_le hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_cont hMℓ0 hMℓ hMφ0 hMφ ht httf x

/-- Space-time continuity of `cpdsValueFunction` on `Icc 0 tf ×ˢ univ`. -/
theorem continuousOn_cpdsValueFunction (hA_ne : A.Nonempty) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_uc : UniformContinuous φ) (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      cpdsValueFunction P D Pc Dc A ℓ φ tf q.2 q.1) (Icc 0 tf ×ˢ univ) := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.continuousOn_valueFunction hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_uc hℓ_bdd hφ_uc hφ_bdd

/-- Spatial Lipschitz regularity of `cpdsValueFunction` under spatially Lipschitz costs. -/
theorem abs_cpdsValueFunction_sub_space_le {Lℓ Lφ : ℝ≥0} (hA_ne : A.Nonempty)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D) (hA : IsCompact A)
    (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_lip : ∀ a ∈ A, ∀ s ∈ Icc 0 tf, LipschitzWith Lℓ (fun x ↦ ℓ x a s))
    (hφ_lip : LipschitzWith Lφ φ) :
    ∃ K : ℝ≥0, ∀ {t : ℝ}, 0 ≤ t → t ≤ tf → ∀ x₁ x₂ : EuclideanSpace ℝ (Fin N),
      |cpdsValueFunction P D Pc Dc A ℓ φ tf x₁ t - cpdsValueFunction P D Pc Dc A ℓ φ tf x₂ t| ≤
        ((tf - t) * (Lℓ : ℝ) + (Lφ : ℝ)) * Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖ := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact ⟨K, fun ht httf x₁ x₂ ↦ Dynamics.abs_valueFunction_sub_space_le hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_cont hℓ_lip hφ_lip ht httf x₁ x₂⟩

/-- Local-in-space temporal Lipschitz regularity of `cpdsValueFunction` on `Icc 0 tf`. -/
theorem abs_cpdsValueFunction_sub_time_le {Lℓ Lφ : ℝ≥0} {Mℓ Mφ : ℝ} (hA_ne : A.Nonempty)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D) (hA : IsCompact A)
    (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_lip : ∀ a ∈ A, ∀ r ∈ Icc 0 tf, LipschitzWith Lℓ (fun x ↦ ℓ x a r))
    (hMℓ0 : 0 ≤ Mℓ) (hMℓ : ∀ z, ∀ a ∈ A, ∀ r ∈ Icc 0 tf, |ℓ z a r| ≤ Mℓ)
    (hφ_lip : LipschitzWith Lφ φ) (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ z, |φ z| ≤ Mφ) :
    ∃ K : ℝ≥0, ∃ C₀ ≥ 0, ∀ {t s : ℝ}, t ∈ Icc 0 tf → s ∈ Icc 0 tf →
      ∀ x : EuclideanSpace ℝ (Fin N),
        |cpdsValueFunction P D Pc Dc A ℓ φ tf x t - cpdsValueFunction P D Pc Dc A ℓ φ tf x s| ≤
          (Mℓ + (tf * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * tf)) *
            |t - s| := by
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  obtain ⟨C₀, hC₀0, hC₀⟩ := Dynamics.exists_norm_zero_le_of_isCompact hA hF_cont
  exact ⟨K, C₀, hC₀0, fun ht hs x ↦ Dynamics.abs_valueFunction_sub_time_le hA_ne hA hF_cont
    hF_lip hC₀ hℓ_cont hℓ_lip hMℓ0 hMℓ hφ_lip hMφ0 hMφ ht hs x⟩

/-- Bellman's Dynamic Programming Principle for CPDS on `0 ≤ t ≤ τ ≤ tf`. -/
theorem cpds_valueFunction_dpp (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA_ne : A.Nonempty) (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) (hτtf : τ ≤ tf)
    (x : EuclideanSpace ℝ (Fin N)) :
    cpdsValueFunction P D Pc Dc A ℓ φ tf x t =
      sInf ((fun α ↦ (∫ s in t..τ, ℓ (cpdsTrajectory P D Pc Dc α t x s) (α s) s) +
        cpdsValueFunction P D Pc Dc A ℓ φ tf (cpdsTrajectory P D Pc Dc α t x τ) τ) ''
          Dynamics.admissibleControls A) := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.valueFunction_dpp hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_cont hℓ_bdd hφ_bdd ht htτ hτtf x

/-- Constant-control dynamic programming upper inequality restricted to `invariantSubsimplex y₀`. -/
theorem cpds_dpp_subsimplex_upper (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A) (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {y₀ : EuclideanSpace ℝ (Fin N)} {t₀ t₁ t₂ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ∈ Icc t₀ tf) (ht₂ : t₂ ∈ Icc t₀ tf) (ht₁₂ : t₁ ≤ t₂)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ invariantSubsimplex y₀)
    {a : EuclideanSpace ℝ (Fin M)} (ha : a ∈ A) :
    let γ := cpdsTrajectory P D Pc Dc (fun _ ↦ a) t₁ y
    (∀ s ∈ Icc t₁ t₂, γ s ∈ invariantSubsimplex y₀) ∧
    (∀ s ∈ Icc t₁ t₂,
      IntervalIntegrable
        (fun τ ↦ WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P (γ τ)) (D (γ τ)) (Pc a) (Dc a)))
        volume t₁ s ∧
      γ s = y + ∫ τ in t₁..s,
        WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P (γ τ)) (D (γ τ)) (Pc a) (Dc a))) ∧
    IntervalIntegrable (fun τ ↦ ℓ (γ τ) a τ) volume t₁ t₂ ∧
    cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ ≤
      (∫ s in t₁..t₂, ℓ (γ s) a s) + cpdsValueFunction P D Pc Dc A ℓ φ tf (γ t₂) t₂ := by
  have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁.1
  have hα := Dynamics.const_mem_admissibleControls ha
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  have hy_sol := isCPDSSolutionOn_cpdsTrajectory hLP hLD hA hPc hDc ht₁0 hα y
  refine ⟨fun s hs ↦ (cpds_mem_invariantSubsimplex_of_trace_eq_zero hPDS hLP hLD hA hPc hDc
      hPc_nonneg h_trace ht₁0 hy hα hy_sol hs.1).1,
    fun s hs ↦ ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((Dynamics.isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₁0 hs.1)
        |>.integrableOn_comp (Dynamics.continuousOn_controlledSol_Icc hA hF_cont hF_lip
          hα ht₁0 hs.1 y)), hy_sol.eq_add_intervalIntegral hs.1⟩,
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
      (Dynamics.integrableOn_runningCost hA hF_cont hF_lip
        (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc ht₁0 ht₂.2))))
        hα ht₁0 ht₁₂ y), ?_⟩
  rw [cpds_valueFunction_dpp hLP hLD ⟨a, ha⟩ hA hPc hDc hℓ_cont hℓ_bdd hφ_bdd ht₁0 ht₁₂ ht₂.2 y]
  exact csInf_le (Dynamics.bddBelow_dpp_image ⟨a, ha⟩ hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd
    ht₁0 ht₁₂ ht₂.2 y) (mem_image_of_mem _ hα)

/-- Approximate-minimizer dynamic programming lower inequality on `invariantSubsimplex y₀`. -/
theorem cpds_dpp_subsimplex_lower (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA_ne : A.Nonempty) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A) (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {y₀ : EuclideanSpace ℝ (Fin N)} {t₀ t₁ t₂ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ∈ Icc t₀ tf) (ht₂ : t₂ ∈ Icc t₀ tf) (ht₁₂ : t₁ ≤ t₂)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ invariantSubsimplex y₀) {η : ℝ} (hη : 0 < η) :
    ∃ α ∈ Dynamics.admissibleControls A,
      let γ := cpdsTrajectory P D Pc Dc α t₁ y
      (∀ s ∈ Icc t₁ t₂, α s ∈ A ∧ γ s ∈ invariantSubsimplex y₀) ∧
      (∀ s ∈ Icc t₁ t₂,
        IntervalIntegrable
          (fun τ ↦
            WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P (γ τ)) (D (γ τ)) (Pc (α τ)) (Dc (α τ))))
          volume t₁ s ∧
        γ s = y + ∫ τ in t₁..s,
          WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P (γ τ)) (D (γ τ)) (Pc (α τ)) (Dc (α τ)))) ∧
      IntervalIntegrable (fun τ ↦ ℓ (γ τ) (α τ) τ) volume t₁ t₂ ∧
      (∫ s in t₁..t₂, ℓ (γ s) (α s) s) + cpdsValueFunction P D Pc Dc A ℓ φ tf (γ t₂) t₂ ≤
        cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ + η := by
  have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁.1
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  have hdpp := cpds_valueFunction_dpp hLP hLD hA_ne hA hPc hDc hℓ_cont hℓ_bdd hφ_bdd
    ht₁0 ht₁₂ ht₂.2 y
  have hlt : cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ <
      cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ + η := by linarith
  conv_lhs at hlt => rw [hdpp]
  obtain ⟨_, ⟨α, hα, rfl⟩, hα_lt⟩ := (csInf_lt_iff
    (Dynamics.bddBelow_dpp_image hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht₁0 ht₁₂ ht₂.2 y)
    ((Dynamics.nonempty_admissibleControls hA_ne).image _)).mp hlt
  have hy_sol := isCPDSSolutionOn_cpdsTrajectory hLP hLD hA hPc hDc ht₁0 hα y
  exact ⟨α, hα, fun s hs ↦ ⟨hα.2 s (ht₁0.trans hs.1),
      (cpds_mem_invariantSubsimplex_of_trace_eq_zero hPDS hLP hLD hA hPc hDc hPc_nonneg h_trace
        ht₁0 hy hα hy_sol hs.1).1⟩,
    fun s hs ↦ ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((Dynamics.isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₁0 hs.1)
        |>.integrableOn_comp (Dynamics.continuousOn_controlledSol_Icc hA hF_cont hF_lip
          hα ht₁0 hs.1 y)), hy_sol.eq_add_intervalIntegral hs.1⟩,
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
      (Dynamics.integrableOn_runningCost hA hF_cont hF_lip
        (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc ht₁0 ht₂.2))))
        hα ht₁0 ht₁₂ y), hα_lt.le⟩

end ValueFunctionAndDPP

/-! ### 3. Backward HJB equation, viscosity uniqueness, and classical feedback synthesis -/

section HamiltonianAndFeedbackDefs

variable {N M : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)

/-- Backward HJB Hamiltonian
`H(t, x, p) = sup_{a ∈ A} (-⟪cpdsField P D Pc Dc x a, p⟫_ℝ - ℓ x a t)`. -/
noncomputable def cpdsHamiltonian (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Dynamics.bellmanHamiltonian (cpdsField P D Pc Dc) A ℓ t x p

/-- Definitional unfolding of `cpdsHamiltonian`. -/
theorem cpdsHamiltonian_def (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin N)) :
    cpdsHamiltonian P D Pc Dc A ℓ t x p =
      Dynamics.bellmanHamiltonian (cpdsField P D Pc Dc) A ℓ t x p := rfl

/-- Feedback control policy `αStar(x, t)` maximizing `cpdsHamiltonian` along `gradient (w t) x`. -/
def IsCPDSFeedbackMaximizer (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (tf : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (αStar : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), αStar x t ∈ A ∧
    -⟪cpdsField P D Pc Dc x (αStar x t), gradient (w t) x⟫_ℝ - ℓ x (αStar x t) t =
      cpdsHamiltonian P D Pc Dc A ℓ t x (gradient (w t) x)

/-- Definitional unfolding of `IsCPDSFeedbackMaximizer`. -/
theorem isCPDSFeedbackMaximizer_def (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (tf : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (αStar : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin M)) :
    IsCPDSFeedbackMaximizer P D Pc Dc A ℓ tf w αStar =
      (∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), αStar x t ∈ A ∧
        -⟪cpdsField P D Pc Dc x (αStar x t), gradient (w t) x⟫_ℝ - ℓ x (αStar x t) t =
          cpdsHamiltonian P D Pc Dc A ℓ t x (gradient (w t) x)) := rfl

end HamiltonianAndFeedbackDefs

section BackwardHJBAndFeedback

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}
  {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
  {φ : EuclideanSpace ℝ (Fin N) → ℝ} {tf : ℝ}

/-- Equivalence characterization of `IsCPDSFeedbackMaximizer`. -/
@[simp, grind =]
theorem isCPDSFeedbackMaximizer_iff {w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {αStar : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin M)} :
    IsCPDSFeedbackMaximizer P D Pc Dc A ℓ tf w αStar ↔
      ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), αStar x t ∈ A ∧
        -⟪cpdsField P D Pc Dc x (αStar x t), gradient (w t) x⟫_ℝ - ℓ x (αStar x t) t =
          cpdsHamiltonian P D Pc Dc A ℓ t x (gradient (w t) x) := Iff.rfl

/-- Matrix-transpose dot-product identity for `⟪cpdsField P D Pc Dc x a, p⟫_ℝ`. -/
theorem inner_cpdsField_eq_vecMul_transpose_dotProduct
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (x p : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) :
    ⟪cpdsField P D Pc Dc x a, p⟫_ℝ =
      ((1 : Fin N → ℝ) ᵥ* (P x ⊙ Pc a - D x ⊙ Dc a)ᵀ) ⬝ᵥ p.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, cpdsField_apply, dotProduct, Matrix.vecMul,
    Pi.one_apply, one_mul, Matrix.transpose_apply, Matrix.sub_apply, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Hadamard matrix-transpose supremum representation of `cpdsHamiltonian`. -/
theorem cpdsHamiltonian_eq_sSup_matrix
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin M)))
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin N)) :
    cpdsHamiltonian P D Pc Dc A ℓ t x p =
      sSup ((fun a ↦ -((1 : Fin N → ℝ) ᵥ* (P x ⊙ Pc a - D x ⊙ Dc a)ᵀ ⬝ᵥ p.ofLp) - ℓ x a t) ''
        A) := by
  simp_rw [cpdsHamiltonian_def, Dynamics.bellmanHamiltonian_def,
    inner_cpdsField_eq_vecMul_transpose_dotProduct]

/-- Attainment of the supremum in `cpdsHamiltonian` on a nonempty compact control set `A`. -/
theorem exists_mem_eq_cpdsHamiltonian (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A) {t : ℝ} {x p : EuclideanSpace ℝ (Fin N)}
    (hℓ_a : ContinuousOn (fun a ↦ ℓ x a t) A) :
    ∃ a ∈ A, cpdsHamiltonian P D Pc Dc A ℓ t x p =
      -⟪cpdsField P D Pc Dc x a, p⟫_ℝ - ℓ x a t := by
  have hcont := continuousOn_uncurry_cpdsField (P := fun _ ↦ P x) (D := fun _ ↦ D x)
    continuous_const continuous_const hPc hDc
  simpa only [cpdsHamiltonian_def, Dynamics.bellmanHamiltonian_def, cpdsField_def] using
    Dynamics.exists_mem_eq_bellmanHamiltonian hA_ne hA hcont hℓ_a (x := x) (p := p)

/-- The CPDS value function solves the backward HJB equation in the Crandall–Lions viscosity sense
on `Ioo 0 tf ×ˢ univ`. -/
theorem isBackwardHJSolutionOn_cpdsValueFunction (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA_ne : A.Nonempty) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) :
    Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 tf) univ
      (fun t x ↦ cpdsValueFunction P D Pc Dc A ℓ φ tf x t) := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.isBackwardHJSolutionOn_valueFunction hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_uc hℓ_bdd hφ_bdd

/-- Global viscosity uniqueness for the backward CPDS HJB terminal-value problem. -/
theorem eq_cpdsValueFunction_of_isBackwardHJSolutionOn (htf : 0 < tf) (hLP : LipschitzWith LP P)
    (hLD : LipschitzWith LD D) (hA_ne : A.Nonempty) (hA : IsCompact A) (hPc : ContinuousOn Pc A)
    (hDc : ContinuousOn Dc A)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_uc : UniformContinuous φ) (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 tf ×ˢ univ))
    (hu_bdd : ∃ Mu, ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ Mu)
    (hu_sol : Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 tf) univ u)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin N), u tf x = φ x) :
    ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N),
      u t x = cpdsValueFunction P D Pc Dc A ℓ φ tf x t := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact Dynamics.eq_valueFunction_of_isBackwardHJSolutionOn htf hA_ne hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc)
    hF_lip hℓ_uc hℓ_bdd hφ_uc hφ_bdd hu_cont hu_bdd hu_sol hu_term

/-- Existence of a pointwise feedback maximizer `αStar` over a nonempty compact control set `A`. -/
theorem exists_cpdsFeedbackMaximizer (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    ∃ αStar : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin M),
      IsCPDSFeedbackMaximizer P D Pc Dc A ℓ tf w αStar := by
  classical
  have hex : ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), ∃ a ∈ A,
      cpdsHamiltonian P D Pc Dc A ℓ t x (gradient (w t) x) =
        -⟪cpdsField P D Pc Dc x a, gradient (w t) x⟫_ℝ - ℓ x a t := fun t ht x ↦
    exists_mem_eq_cpdsHamiltonian hA_ne hA hPc hDc
      (hℓ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun a ha ↦ ⟨mem_univ x, ha, ht⟩)
  refine ⟨fun x t ↦ if ht : t ∈ Icc 0 tf then (hex t ht x).choose else hA_ne.some, fun t ht x ↦ ?_⟩
  simp only [ht, ↓reduceDIte]
  exact ⟨(hex t ht x).choose_spec.1, (hex t ht x).choose_spec.2.symm⟩

/-- Classical $C^1$ feedback verification for CPDS: an admissible open-loop realization `αOpen` of
a feedback maximizer `αStar` achieves `w t₀ y₀ = cpdsValueFunction` and is globally optimal. -/
theorem cpds_feedback_verification (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    {y₀ : EuclideanSpace ℝ (Fin N)} {w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {αStar : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin M)}
    {αOpen : ℝ → EuclideanSpace ℝ (Fin M)}
    (hw_cd : ∀ t ∈ Icc t₀ tf, ∀ x, ContDiffAt ℝ 1 (Function.uncurry w) (t, x))
    (hw_term : ∀ x, w tf x = φ x)
    (hw_pde : ∀ t ∈ Icc t₀ tf, ∀ x,
      -deriv (fun s ↦ w s x) t + cpdsHamiltonian P D Pc Dc A ℓ t x (gradient (w t) x) = 0)
    (hαStar : IsCPDSFeedbackMaximizer P D Pc Dc A ℓ tf w αStar)
    (hαOpen : αOpen ∈ Dynamics.admissibleControls A)
    (hαOpen_eq : ∀ s ∈ Icc t₀ tf, αOpen s = αStar (cpdsTrajectory P D Pc Dc αOpen t₀ y₀ s) s) :
    cpdsCostFunctional P D Pc Dc ℓ φ tf y₀ t₀ αOpen = w t₀ y₀ ∧
      w t₀ y₀ = cpdsValueFunction P D Pc Dc A ℓ φ tf y₀ t₀ ∧
      IsOptimalCPDSControl P D Pc Dc A ℓ φ tf y₀ t₀ αOpen := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  obtain ⟨hcost, hval⟩ := Dynamics.bolzaObjective_eq_valueFunction_of_feedback
    ⟨αOpen 0, hαOpen.2 0 le_rfl⟩ hA
    (continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc) hF_lip hℓ_cont ht₀ htf
    hw_cd hw_term hw_pde (fun t ht x ↦ (hαStar t ⟨ht₀.trans ht.1, ht.2⟩ x).2) hαOpen hαOpen_eq
  exact ⟨hcost, hval, (isOptimalCPDSControl_iff_eq_cpdsValueFunction hLP hLD hA hPc hDc hℓ_cont
    hℓ_bdd hφ_bdd ht₀ htf y₀ αOpen).mpr ⟨hαOpen, hcost.trans hval⟩⟩

end BackwardHJBAndFeedback

/-! ### 4. Value-function non-differentiability on a positive conservative CPDS -/

section NonsmoothValueFunctionWitness

private noncomputable def clampFour (r : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 4 (by norm_num) r : ℝ)
private lemma clampFour_bounds (r : ℝ) : 0 ≤ clampFour r ∧ clampFour r ≤ 4 :=
  (Set.projIcc (0 : ℝ) 4 (by norm_num) r).2
private lemma clampFour_of_mem {r : ℝ} (hr : r ∈ Icc 0 4) : clampFour r = r := by
  simp [clampFour, Set.projIcc_of_mem _ hr]
private lemma abs_clampFour_sub_le (a b : ℝ) : |clampFour a - clampFour b| ≤ |a - b| := by
  simpa [clampFour, Subtype.dist_eq, Real.dist_eq] using
    (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 4)).dist_le_mul a b

/-- Two-species (`N = 2`, `M = 1`) positive conservative CPDS with linear rates on `[0, 4]²`,
compact control interval `A = [0, 1]`, zero running cost, and smooth bounded terminal cost
`φ(x) = exp(-(x_0 - 1)^2)` whose value function `x ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 x 0`
fails to be differentiable at `(1, 1)`. -/
theorem cpds_nonsmooth_valueFunction_witness :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (LP LD : ℝ≥0)
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsPDSRateSystem P D ∧ LipschitzWith LP P ∧ LipschitzWith LD D ∧
      IsCompact A ∧ A.Nonempty ∧ ContinuousOn Pc A ∧ ContinuousOn Dc A ∧
      IsPositiveCPDS P D Pc Dc A ∧ IsConservativeCPDS P D Pc Dc A ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∃ Mφ ≥ 0, ∀ x, |φ x| ≤ Mφ) ∧ (∀ x a t, ℓ x a t = 0) ∧
      ¬ DifferentiableAt ℝ (fun x ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 x 0)
          (WithLp.toLp 2 ![1, 1]) := by
  let P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then clampFour (x 1) else if i = 1 ∧ j = 0 then clampFour (x 0) else 0
  let D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (P x)ᵀ
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun a ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then a 0 else if i = 1 ∧ j = 0 then 1 - a 0 else 0
  let Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun a ↦ (Pc a)ᵀ
  let A : Set (EuclideanSpace ℝ (Fin 1)) := ODE.boxCube (Fin 1) 0 1
  let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-(x 0 - 1) ^ 2)
  have hLP : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Matrix.norm_le_iff (norm_nonneg _)]
    intro i j; simp only [P, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs]; exact (abs_clampFour_sub_le (x 1) (z 1)).trans
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) 1)
    · rw [Real.norm_eq_abs]; exact (abs_clampFour_sub_le (x 0) (z 0)).trans
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) 0)
    · simp [norm_nonneg]
  have hLD : LipschitzWith 1 D := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [dist_eq_norm, show D x - D z = (P x - P z)ᵀ by ext; simp [D], Matrix.norm_transpose,
      ← dist_eq_norm]; exact hLP.dist_le_mul x z
  have hPDS : IsPDSRateSystem P D := by
    have hP_nn (x : EuclideanSpace ℝ (Fin 2)) : (P x).IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]; intro i j; simp only [P, Matrix.of_apply]; split_ifs
      · exact (clampFour_bounds (x 1)).1
      · exact (clampFour_bounds (x 0)).1
      · exact le_rfl
    refine ⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩,
        hLP.continuous.continuousOn, hLD.continuous.continuousOn⟩,
      fun _ _ ↦ by simp [D], fun _ _ i ↦ by fin_cases i <;> simp [P, D, Function.swap],
      fun _ _ _ _ hxj ↦ ?_⟩
    simp only [P, Matrix.of_apply]; split_ifs with h1 h2
    · rw [h1.2] at hxj; simp [hxj, clampFour]
    · rw [h2.2] at hxj; simp [hxj, clampFour]
    · rfl
  have hA : IsCompact A := isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 1) 0 1)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun a ha ↦ by
      rw [← sq_le_sq₀ (norm_nonneg a) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have ha0 := ODE.mem_boxCube_iff.mp ha 0; nlinarith⟩)
  have hA_ne : A.Nonempty := ⟨WithLp.toLp 2 ![0], ODE.mem_boxCube_iff.mpr fun i ↦ by
    fin_cases i; exact ⟨le_rfl, zero_le_one⟩⟩
  have hPc_cont : Continuous Pc := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    simp only [Pc, Matrix.of_apply]; split_ifs <;> fun_prop
  have hDc_cont : Continuous Dc := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp hPc_cont)
  have hPc_nn : ∀ a ∈ A, ∀ i j : Fin 2, i ≠ j → 0 ≤ Pc a i j := fun a ha i j _ ↦ by
    obtain ⟨ha0, ha1⟩ := ODE.mem_boxCube_iff.mp ha 0
    simp only [Pc, Matrix.of_apply]; split_ifs <;> linarith
  have hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ := fun _ _ ↦ by ext; simp [Dc]
  have hpos := isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD hA hPc_cont.continuousOn
    hDc_cont.continuousOn hPc_nn
  have hcons := isConservativeCPDS_of_transpose hPDS hLP hLD hA hPc_cont.continuousOn
    hDc_cont.continuousOn hPc_nn hPcDc
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := Real.contDiff_exp.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).neg)
  have hφ_bdd : ∃ Mφ ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), |φ x| ≤ Mφ := ⟨1, zero_le_one, fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x 0 - 1)])⟩
  have hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, |ℓ z a s| ≤ Mℓ :=
    ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [ℓ]⟩
  refine ⟨P, D, Pc, Dc, A, 1, 1, ℓ, φ, hPDS, hLP, hLD, hA, hA_ne, hPc_cont.continuousOn,
    hDc_cont.continuousOn, hpos, hcons, hφ_cd, hφ_bdd, fun _ _ _ ↦ rfl, fun hdiff ↦ ?_⟩
  let xBase : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let xh : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ xBase + h • dir
  have hxh_eq (h : ℝ) : xh h 0 = 1 + h ∧ xh h 1 = 1 - h :=
    ⟨by change 1 + h * 1 = 1 + h; ring, by change 1 + h * (-1) = 1 - h; ring⟩
  have h_ode_integral : ∀ {h : ℝ}, h ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      ∀ {α : ℝ → EuclideanSpace ℝ (Fin 1)}, α ∈ Dynamics.admissibleControls A →
      let y := cpdsTrajectory P D Pc Dc α 0 (xh h)
      (1 + h) ≤ Real.exp 1 * y 1 0 ∧ Real.exp 1 * y 1 0 ≤ (1 + h) + 2 * (Real.exp 1 - 1) ∧
        (∀ c : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, α s 0 = c) →
          Real.exp 1 * y 1 0 = (1 + h) + 2 * c * (Real.exp 1 - 1)) := by
    intro h hh α hα y
    have hxh_nn : xh h ∈ ODE.nonnegOrthant (Fin 2) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · linarith [(hxh_eq h).1, hh.1]
      · linarith [(hxh_eq h).2, hh.2]
    have hmass2 : totalMass (xh h) = 2 := by
      rw [totalMass_def, Fin.sum_univ_two, (hxh_eq h).1, (hxh_eq h).2]; ring
    have hy_sol : IsCPDSSolutionOn P D Pc Dc α 0 (xh h) y :=
      isCPDSSolutionOn_cpdsTrajectory hLP hLD hA hPc_cont.continuousOn hDc_cont.continuousOn
        le_rfl hα (xh h)
    let Ψ : ℝ → ℝ := fun s ↦ Real.exp s * y s 0
    have hy0_ac : AbsolutelyContinuousOnInterval (fun s ↦ y s 0) 0 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).lipschitzWith.comp_absolutelyContinuousOnInterval
        (hy_sol.absolutelyContinuousOnInterval zero_le_one)
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul hy0_ac
    have hΨ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 1), deriv Ψ s = 2 * α s 0 * Real.exp s := by
      filter_upwards [hy_sol.ae_hasDerivAt zero_le_one, ae_restrict_mem measurableSet_Icc]
        with s hys hs
      have htr0 : ∀ z ∈ ODE.nonnegOrthant (Fin 2), ∀ a ∈ A, (P z * ((Pc a)ᵀ - Dc a)).trace = 0 :=
        fun _ _ a ha ↦ by rw [hPcDc a ha, Matrix.transpose_transpose, sub_self,
          Matrix.mul_zero, Matrix.trace_zero]
      have hbox := cpds_mem_omegaZeroBox_of_trace_eq_zero hPDS hLP hLD hA hPc_cont.continuousOn
        hDc_cont.continuousOn hPc_nn htr0 le_rfl hxh_nn hα hy_sol hs.1
      have hsum : y s 0 + y s 1 = 2 := by
        have hm := hcons.totalMass_eq le_rfl hxh_nn hα hy_sol hs.1
        rw [totalMass_def, Fin.sum_univ_two, hmass2] at hm; exact hm
      have hc0 : clampFour (y s 0) = y s 0 :=
        clampFour_of_mem ⟨(hbox 0).1, ((hbox 0).2.trans_eq hmass2).trans (by norm_num)⟩
      have hc1 : clampFour (y s 1) = y s 1 :=
        clampFour_of_mem ⟨(hbox 1).1, ((hbox 1).2.trans_eq hmass2).trans (by norm_num)⟩
      have hfield0 : cpdsField P D Pc Dc (y s) (α s) 0 = 2 * α s 0 - y s 0 := by
        rw [cpdsField_apply, Fin.sum_univ_two]
        simp only [P, D, Pc, Dc, Matrix.transpose_apply, Matrix.of_apply, hc0, hc1]
        norm_num; linear_combination (α s 0) * hsum
      have hy0_d : HasDerivAt (fun r ↦ y r 0) (2 * α s 0 - y s 0) s :=
        hfield0 ▸ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hys
      exact (((Real.hasDerivAt_exp s).mul hy0_d).congr_deriv (by ring)).deriv
    have hΨ_sub : Ψ 1 - Ψ 0 = Real.exp 1 * y 1 0 - (1 + h) := by simp [Ψ, y, (hxh_eq h).1]
    have hint_exp : (∫ s in (0 : ℝ)..1, Real.exp s) = Real.exp 1 - 1 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_exp s)
        (Real.continuous_exp.intervalIntegrable 0 1)).trans (by simp)
    have hlow : 0 ≤ Ψ 1 - Ψ 0 := by
      rw [← hΨ_ac.integral_deriv_eq_sub]
      refine (intervalIntegral.integral_mono_ae_restrict zero_le_one
        (intervalIntegrable_const (c := (0 : ℝ))) hΨ_ac.intervalIntegrable_deriv ?_).trans'
        (by simp)
      filter_upwards [hΨ_deriv, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
      rw [hs]
      exact mul_nonneg (mul_nonneg zero_le_two (ODE.mem_boxCube_iff.mp (hα.2 s hs_mem.1) 0).1)
        (Real.exp_nonneg s)
    have hhigh : Ψ 1 - Ψ 0 ≤ 2 * (Real.exp 1 - 1) := by
      rw [← hΨ_ac.integral_deriv_eq_sub, ← hint_exp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hΨ_ac.intervalIntegrable_deriv
        ((Real.continuous_exp.const_mul 2).intervalIntegrable 0 1) ?_
      filter_upwards [hΨ_deriv, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
      rw [hs]; nlinarith [Real.exp_pos s, (ODE.mem_boxCube_iff.mp (hα.2 s hs_mem.1) 0).2]
    refine ⟨by linarith, by linarith, fun c hc ↦ ?_⟩
    have hae : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 → deriv Ψ s = (2 * c) * Real.exp s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_deriv] with s hs hmem
      rw [uIoc_of_le zero_le_one] at hmem; rw [hs ⟨hmem.1.le, hmem.2⟩, hc s ⟨hmem.1.le, hmem.2⟩]
    have heq_int : (∫ s in (0 : ℝ)..1, deriv Ψ s) = 2 * c * (Real.exp 1 - 1) := by
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul, hint_exp]
    linarith [hΨ_ac.integral_deriv_eq_sub]
  let c₀ : ℝ := 1 - Real.exp (-1)
  let c₁ : ℝ := Real.exp (-1)
  have hexp_mul : Real.exp 1 * c₁ = 1 := by
    dsimp only [c₁]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hc₁_pos : 0 < c₁ := Real.exp_pos (-1)
  have hval_formula : ∀ h ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      cpdsValueFunction P D Pc Dc A ℓ φ 1 (xh h) 0 = Real.exp (-((c₀ + c₁ * |h|) ^ 2)) := by
    intro h hh; refine le_antisymm ?_ ?_
    · let aVal : ℝ := if 0 ≤ h then 1 else 0
      let aVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![aVal]
      have haVec : aVec ∈ A := ODE.mem_boxCube_iff.mpr fun i ↦ by
        fin_cases i; dsimp only [aVec, aVal]; split_ifs <;> simp [zero_le_one]
      have hαc := Dynamics.const_mem_admissibleControls haVec
      have hle := cpdsValueFunction_le_cpdsCostFunctional hLP hLD hA hPc_cont.continuousOn
        hDc_cont.continuousOn continuousOn_const hℓ_bdd hφ_bdd le_rfl zero_le_one (xh h) hαc
      have hy1 := (h_ode_integral hh hαc).2.2 aVal fun _ _ ↦ rfl
      have hcost : cpdsCostFunctional P D Pc Dc ℓ φ 1 (xh h) 0 (fun _ ↦ aVec) =
          Real.exp (-((c₀ + c₁ * |h|) ^ 2)) := by
        rw [cpdsCostFunctional_eq_trajectory]
        simp only [ℓ, intervalIntegral.integral_zero, zero_add, φ]; congr 1; congr 1
        have hy_val : cpdsTrajectory P D Pc Dc (fun _ ↦ aVec) 0 (xh h) 1 0 =
            (1 + h) * c₁ + 2 * aVal * (1 - c₁) := by
          have hm := congrArg (· * c₁) hy1; dsimp only at hm
          linear_combination hm - (cpdsTrajectory P D Pc Dc (fun _ ↦ aVec) 0 (xh h) 1 0 -
            2 * aVal) * hexp_mul
        rw [hy_val]; dsimp only [aVal, c₀]; split_ifs with hh0
        · rw [abs_of_nonneg hh0]; ring
        · rw [abs_of_neg (not_le.mp hh0)]; ring
      exact hle.trans_eq hcost
    · rw [le_cpdsValueFunction_iff hA_ne hLP hLD hA hPc_cont.continuousOn hDc_cont.continuousOn
        continuousOn_const hℓ_bdd hφ_bdd le_rfl zero_le_one (xh h)]
      intro α hα; rw [cpdsCostFunctional_eq_trajectory]
      simp only [ℓ, intervalIntegral.integral_zero, zero_add, φ]
      obtain ⟨hlow, hhigh, _⟩ := h_ode_integral hh hα
      set y1 := cpdsTrajectory P D Pc Dc α 0 (xh h) 1 0
      have hy_low : (1 + h) * c₁ ≤ y1 := by
        have hm := mul_le_mul_of_nonneg_right hlow hc₁_pos.le
        rw [mul_right_comm, hexp_mul, one_mul] at hm; exact hm
      have hy_high : y1 ≤ (1 + h) * c₁ + 2 * (1 - c₁) := by
        have hm := mul_le_mul_of_nonneg_right hhigh hc₁_pos.le
        have hrhs : (1 + h + 2 * (Real.exp 1 - 1)) * c₁ = (1 + h) * c₁ + 2 * (1 - c₁) := by
          linear_combination 2 * hexp_mul
        rw [mul_right_comm, hexp_mul, one_mul, hrhs] at hm; exact hm
      have habs_le : |y1 - 1| ≤ c₀ + c₁ * |h| := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;> dsimp only [c₀] <;> nlinarith [hc₁_pos, le_abs_self h, neg_le_abs h]
      have hsq_le : (y1 - 1) ^ 2 ≤ (c₀ + c₁ * |h|) ^ 2 := by
        rw [← sq_abs (y1 - 1)]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs_le
      exact Real.exp_le_exp.mpr (by linarith)
  have hline : DifferentiableAt ℝ
      (fun h : ℝ ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 (xh h) 0) 0 := by
    have hdiff' : DifferentiableAt ℝ
        (fun x ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 x 0) (xh 0) := by
      simpa [xh, xBase] using hdiff
    exact hdiff'.comp 0 ((differentiableAt_id.smul_const dir).const_add xBase)
  have hr_deriv : HasDerivAt (fun h : ℝ ↦ Real.exp (-((c₀ + c₁ * h) ^ 2)))
      (-2 * c₀ * c₁ * Real.exp (-(c₀ ^ 2))) 0 :=
    (((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀ :
      HasDerivAt (fun h : ℝ ↦ c₀ + c₁ * h) c₁ 0).pow 2).neg.exp).congr_deriv (by norm_num; ring)
  have hl_deriv : HasDerivAt (fun h : ℝ ↦ Real.exp (-((c₀ + c₁ * (-h)) ^ 2)))
      (2 * c₀ * c₁ * Real.exp (-(c₀ ^ 2))) 0 :=
    (((by simpa using ((hasDerivAt_id (0 : ℝ)).neg.const_mul c₁).const_add c₀ :
      HasDerivAt (fun h : ℝ ↦ c₀ + c₁ * (-h)) (-c₁) 0).pow 2).neg.exp).congr_deriv
      (by norm_num; ring)
  have hd_pos : HasDerivWithinAt (fun h : ℝ ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 (xh h) 0)
      (-2 * c₀ * c₁ * Real.exp (-(c₀ ^ 2))) (Ioi 0) 0 := by
    refine hr_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with h hh hh0
      rw [hval_formula h (Ioo_subset_Icc_self hh), abs_of_pos (mem_Ioi.mp hh0)]
    · rw [hval_formula 0 (by norm_num), abs_zero]
  have hd_neg : HasDerivWithinAt (fun h : ℝ ↦ cpdsValueFunction P D Pc Dc A ℓ φ 1 (xh h) 0)
      (2 * c₀ * c₁ * Real.exp (-(c₀ ^ 2))) (Iio 0) 0 := by
    refine hl_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with h hh hh0
      rw [hval_formula h (Ioo_subset_Icc_self hh), abs_of_neg (mem_Iio.mp hh0)]
    · rw [hval_formula 0 (by norm_num), abs_zero, neg_zero]
  have heq1 := ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Ioi (0 : ℝ))
    hline.hasDerivAt.hasDerivWithinAt hd_pos).symm
  have heq2 := ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv (Iio (0 : ℝ))
    hline.hasDerivAt.hasDerivWithinAt hd_neg).symm
  linarith [mul_pos (mul_pos hc₀_pos hc₁_pos) (Real.exp_pos (-(c₀ ^ 2)))]

end NonsmoothValueFunctionWitness

end Papers.arxiv_2501_13085
