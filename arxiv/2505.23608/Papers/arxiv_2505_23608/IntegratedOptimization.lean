module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2505_23608.PassiveAndThreeMass
public import Papers.arxiv_2505_23608.StabilityAnalysis
public import Papers.arxiv_2505_23608.ThreeMassStability
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_23608.DelayedResonator
import Papers.arxiv_2505_23608.StructuralAnalysis

/-!
# Simultaneous Structural Optimization and Delayed Resonator Control Design

Constrained multi-objective structural-control co-design formulation, exact elimination of the
delayed-resonator gain and delay variables `(g, τ)` via minimum-nonnegative-delay synthesis,
stacked linear box constraints, and constructive joint feasibility on a three-mass non-collocated
chain, formalized under standard Lean axioms from `arXiv:2505.23608v1` (`main_revised.tex`).

## Main declarations

- `Papers.arxiv_2505_23608.maxLinkEnergy`, `maxLinkEnergyPrefix`,
  `sec4NominalParams_maxLinkEnergy_at_last`, `sec4NominalChain_maxLinkEnergy_at_last`:
  worst-case link elastic potential energy across all `d + 1` links versus the `d`-link prefix,
  and strict attainment at link `4` (`3 : Fin 4`) on the nominal three-mass parameters.
- `Papers.arxiv_2505_23608.integratedObjective`, `integratedObjective_nonneg`: normalized
  convex-weighted multi-objective criterion balancing link fatigue and actuation power.
- `Papers.arxiv_2505_23608.targetStageChainPhasor`, `targetStageMaxLinkEnergy`,
  `targetStageAbsorberEnergyMax`, `targetStageAbsorberEnergyMaxActionReaction`,
  `targetStageActuationPowerMax`, `targetStageActuationPowerMaxActionReaction`,
  `closedLoopMaxLinkEnergy`, `closedLoopAbsorberEnergyMax`, `closedLoopActuationPowerMax`,
  `closedLoop_quantities_eq_targetStage`, `closedLoop_actionReaction_quantities_eq_targetStage`:
  exact agreement between closed-loop DDAE steady-state performance quantities and analytical
  target-stage formulas.
- `Papers.arxiv_2505_23608.IsMinDelayRealization`, `isMinDelayRealization_iff_eq_drMinDelayPair`,
  `fullFeasibleSet`, `reducedFeasibleSet`, `fullToReducedEquiv`, `isMinOn_reduced_iff_full`,
  `sInf_fullDesignObjective_eq_reduced`: bijection and exact global-optimum equivalence between
  the full `(g, τ, θ)` design problem and the reduced `θ` structural optimization problem (together
  with Newtonian action-reaction counterparts).
- `Papers.arxiv_2505_23608.stackedBoxMatrix`, `stackedBoxBound`, `stackedBox_mulVec_le_iff`,
  `sec5NominalChain`, `sec5NominalResonator`, `sec5Nominal_mem_box`: stacked `[I_n; -I_n]` linear
  box-constraint encoding and five-mass benchmark nominal feasibility.
- `Papers.arxiv_2505_23608.ddaeDiffIdxThreeEquivFin8`, `closedLoopDiffMatrixA_threeMass_reindex`,
  `closedLoopDiffMatrixB_threeMass_reindex`, `feasibleThreeMass_linear_constraints`,
  `feasibleThreeMass_targetStageAbsorberEnergyMax_le`,
  `exists_feasible_noncollocated_three_mass_design`: coordinate reindexing to `Fin 8`, constraint
  verification, and joint non-vacuity of the full and reduced feasible design sets.

## Source correspondence

- `main_revised.tex` Section 3, lines 784–858 (`eq:optimization:criterion-maxW`–
  `mini:multiobject-minimisation-problem-transformed`).
- `main_revised.tex` Section 4, lines 948–950 (link-energy maximum at `i = 4` and absorber mass
  budget `m_a ≤ 0.2 (m_1 + m_2 + m_3)`).
- `main_revised.tex` Section 5, lines 956–1127 (`section:case-study`,
  `tab:masses-decision-variables`).

## Formalization Notes

In `eq:optimization:criterion-maxW`, `mini:multiobject-minimisation-problem`, and
`mini:multiobject-minimisation-problem-transformed` (`main_revised.tex` lines 805, 826, 838), the
index range inside `\max\{W_{i,\max} : 1 \le i \le d\}` omits the `(d + 1)`-st right-base link,
whereas Proposition 2, Section 3 line 787 (`i = 1, ..., d + 1`), Section 4 line 950 (where for
`d = 3` the maximum is attained at `i = 4`), and Section 5 line 1057 (`i = 1, ..., 6` for `d = 5`)
include all `d + 1` links. `maxLinkEnergy` takes the maximum over `Fin (d + 1)`, while
`maxLinkEnergyPrefix` records the literal `Fin d` prefix, and
`sec4NominalChain_maxLinkEnergy_at_last` proves strict separation on the nominal `d = 3` setup.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

/-! ### Worst-Case Structural Link-Fatigue Criterion -/

/-- Worst-case steady-state maximal elastic potential energy `max_{ℓ ∈ Fin (d + 1)} W_{ℓ,max}`
across all `d + 1` chain links. -/
noncomputable def maxLinkEnergy {d : ℕ} (P : MassSpringChain d) (xVec : Fin d → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin (d + 1))).sup' Finset.univ_nonempty (linkEnergyMax P xVec)

theorem maxLinkEnergy_def {d : ℕ} (P : MassSpringChain d) (xVec : Fin d → ℂ) :
    maxLinkEnergy P xVec =
      (Finset.univ : Finset (Fin (d + 1))).sup' Finset.univ_nonempty (linkEnergyMax P xVec) := by
  rfl

/-- Every individual link energy `W_{ℓ,max}` is bounded above by `maxLinkEnergy`. -/
theorem linkEnergyMax_le_maxLinkEnergy {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) :
    linkEnergyMax P xVec ℓ ≤ maxLinkEnergy P xVec := by
  rw [maxLinkEnergy_def]
  exact Finset.le_sup' (linkEnergyMax P xVec) (Finset.mem_univ ℓ)

/-- Nonnegativity of `maxLinkEnergy` when link stiffnesses are nonnegative. -/
theorem maxLinkEnergy_nonneg {d : ℕ} {P : MassSpringChain d}
    (hk : ∀ ℓ : Fin (d + 1), 0 ≤ P.stiffness ℓ) (xVec : Fin d → ℂ) :
    0 ≤ maxLinkEnergy P xVec := by
  refine le_trans ?_ (linkEnergyMax_le_maxLinkEnergy P xVec 0)
  rw [linkEnergyMax_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (hk 0)) (sq_nonneg _)

/-- Prefix link-energy maximum `max_{i ∈ Fin d} W_{i,max}` over only the first `d` links
(excluding the right-boundary link `Fin.last d`). -/
noncomputable def maxLinkEnergyPrefix {d : ℕ} [NeZero d]
    (P : MassSpringChain d) (xVec : Fin d → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
    (fun i : Fin d ↦ linkEnergyMax P xVec i.castSucc)

theorem maxLinkEnergyPrefix_def {d : ℕ} [NeZero d]
    (P : MassSpringChain d) (xVec : Fin d → ℂ) :
    maxLinkEnergyPrefix P xVec =
      (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
        (fun i : Fin d ↦ linkEnergyMax P xVec i.castSucc) := by rfl

/-- The `d`-link prefix maximum never exceeds the full `(d + 1)`-link maximum `maxLinkEnergy`. -/
theorem maxLinkEnergyPrefix_le_maxLinkEnergy {d : ℕ} [NeZero d]
    (P : MassSpringChain d) (xVec : Fin d → ℂ) :
    maxLinkEnergyPrefix P xVec ≤ maxLinkEnergy P xVec := by
  rw [maxLinkEnergyPrefix_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    linkEnergyMax_le_maxLinkEnergy P xVec i.castSucc

/-- On the nominal three-mass experimental parameters (`m = [1.49, 0.509, 1.11]`,
`c = [4.35, 0.85, 1.85, 4.95]`, `k = [1001, 749, 711, 950]`, `ω = 26.389`, `f⃗_d = 2`), at the
stopped target stage (`xVec 1 = 0`) the fourth link `3 : Fin 4` strictly exceeds
`maxLinkEnergyPrefix` and uniquely attains `maxLinkEnergy`. -/
theorem sec4NominalParams_maxLinkEnergy_at_last (faVec : ℂ) (xVec : Fin 3 → ℂ) :
    let P : MassSpringChain 3 :=
      ⟨![149 / 100, 509 / 1000, 111 / 100],
       ![435 / 100, 85 / 100, 185 / 100, 495 / 100],
       ![1001, 749, 711, 950]⟩
    let ω : ℝ := 26389 / 1000
    let fdVec : ℂ := 2
    IsPhasorBalance P 0 ω fdVec faVec xVec → xVec 1 = 0 →
      maxLinkEnergyPrefix P xVec < linkEnergyMax P xVec 3 ∧
        maxLinkEnergy P xVec = linkEnergyMax P xVec 3 := by
  intro P ω fdVec hBal hx1
  have hP : P.IsPhysicallyPositive := by
    rw [MassSpringChain.isPhysicallyPositive_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [P],
      fun ℓ ↦ by fin_cases ℓ <;> norm_num [P],
      fun ℓ ↦ by fin_cases ℓ <;> norm_num [P]⟩
  have hω : ω ≠ 0 := by norm_num [ω]
  have hfd_sq : ‖fdVec‖ ^ 2 = 4 := by
    have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
    dsimp [fdVec]; rw [hnorm]; norm_num
  have h0 := threeMass_linkEnergyMax_zero P fdVec faVec xVec hP hω hBal hx1
  have h1 := threeMass_linkEnergyMax_one P fdVec faVec xVec hP hω hBal hx1
  have h2 := threeMass_linkEnergyMax_two P fdVec faVec xVec hP hω hBal hx1
  have h3 := threeMass_linkEnergyMax_three P fdVec faVec xVec hP hω hBal hx1
  rw [hfd_sq] at h0 h1 h2 h3
  have hlt0 : linkEnergyMax P xVec 0 < linkEnergyMax P xVec 3 := by rw [h0, h3]; norm_num [P, ω]
  have hlt1 : linkEnergyMax P xVec 1 < linkEnergyMax P xVec 3 := by rw [h1, h3]; norm_num [P, ω]
  have hlt2 : linkEnergyMax P xVec 2 < linkEnergyMax P xVec 3 := by rw [h2, h3]; norm_num [P, ω]
  refine ⟨?_, le_antisymm ?_ (linkEnergyMax_le_maxLinkEnergy P xVec 3)⟩
  · rw [maxLinkEnergyPrefix_def, Finset.sup'_lt_iff]
    intro i _; fin_cases i
    · exact hlt0
    · exact hlt1
    · exact hlt2
  · rw [maxLinkEnergy_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
    fin_cases ℓ
    · exact hlt0.le
    · exact hlt1.le
    · exact hlt2.le
    · exact le_rfl

/-- At the stopped target stage (`xVec 1 = 0`) of `sec4NominalChain`, link `3 : Fin 4` strictly
exceeds the `d`-link prefix `maxLinkEnergyPrefix` and equals `maxLinkEnergy`. -/
theorem sec4NominalChain_maxLinkEnergy_at_last (faVec : ℂ) (xVec : Fin 3 → ℂ)
    (hBal : IsPhasorBalance sec4NominalChain 0 sec4NominalOmega sec4NominalDisturbance faVec xVec)
    (hx1 : xVec 1 = 0) :
    maxLinkEnergyPrefix sec4NominalChain xVec < linkEnergyMax sec4NominalChain xVec 3 ∧
      maxLinkEnergy sec4NominalChain xVec = linkEnergyMax sec4NominalChain xVec 3 := by
  simp only [sec4NominalChain_def, sec4NominalOmega_def, sec4NominalDisturbance_def] at hBal ⊢
  exact sec4NominalParams_maxLinkEnergy_at_last faVec xVec hBal hx1

/-! ### Normalized Multi-Objective Criterion -/

/-- Normalized convex-weighted multi-objective cost
`J = γ (W_max / W_nom) + (1 - γ) (P_max / P_nom)`. -/
noncomputable def integratedObjective (γ Wnom Pnom Wmax Pmax : ℝ) : ℝ :=
  γ * (Wmax / Wnom) + (1 - γ) * (Pmax / Pnom)

theorem integratedObjective_def :
    integratedObjective =
      fun γ Wnom Pnom Wmax Pmax : ℝ ↦ γ * (Wmax / Wnom) + (1 - γ) * (Pmax / Pnom) := by rfl

@[simp]
theorem integratedObjective_apply (γ Wnom Pnom Wmax Pmax : ℝ) :
    integratedObjective γ Wnom Pnom Wmax Pmax =
      γ * (Wmax / Wnom) + (1 - γ) * (Pmax / Pnom) := by rfl

/-- Nonnegativity of `integratedObjective` for weight `γ ∈ [0, 1]`, positive nominal scalings
`Wnom, Pnom > 0`, and nonnegative objective terms `Wmax, Pmax ≥ 0`. -/
theorem integratedObjective_nonneg {γ Wnom Pnom Wmax Pmax : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hWnom : 0 < Wnom) (hPnom : 0 < Pnom)
    (hW : 0 ≤ Wmax) (hP : 0 ≤ Pmax) :
    0 ≤ integratedObjective γ Wnom Pnom Wmax Pmax := by
  rw [integratedObjective_apply]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  positivity

/-! ### Target-Stage Analytical Quantities vs Closed-Loop DDAE Quantities -/

/-- Analytical steady-state chain displacement phasor
`x⃗ = A(ω)⁻¹ (f⃗_d B_d + f⃗_{a,stop} B_a)` at the target vibration-suppression stage. -/
noncomputable def targetStageChainPhasor {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : Fin d → ℂ :=
  (P.dynamicStiffness ω)⁻¹ *ᵥ
    (fdVec • disturbanceInput ℂ d + stoppedAbsorberForce P p s ω fdVec • absorberInput ℂ p)

theorem targetStageChainPhasor_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageChainPhasor P p s ω fdVec =
      (P.dynamicStiffness ω)⁻¹ *ᵥ
        (fdVec • disturbanceInput ℂ d +
          stoppedAbsorberForce P p s ω fdVec • absorberInput ℂ p) := by rfl

/-- Worst-case link elastic energy `max_{ℓ} W_{ℓ,max}` evaluated on `targetStageChainPhasor`. -/
noncomputable def targetStageMaxLinkEnergy {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℝ :=
  maxLinkEnergy P (targetStageChainPhasor P p s ω fdVec)

theorem targetStageMaxLinkEnergy_def {d : ℕ}
    (P : MassSpringChain d) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageMaxLinkEnergy P p s ω fdVec =
      maxLinkEnergy P (targetStageChainPhasor P p s ω fdVec) := by rfl

/-- Analytical target-stage maximal absorber link energy `W_{a,max}` under `+B_a` coupling
(`ddaeA0` / `drTransferQ`). -/
noncomputable def targetStageAbsorberEnergyMax {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℝ :=
  let fa := stoppedAbsorberForce P p s ω fdVec
  absorberLinkEnergyMax R (-fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2))
    (P.absorberAttachmentReceptance p s ω * fa)

theorem targetStageAbsorberEnergyMax_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageAbsorberEnergyMax P R p s ω fdVec =
      let fa := stoppedAbsorberForce P p s ω fdVec
      absorberLinkEnergyMax R (-fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2))
        (P.absorberAttachmentReceptance p s ω * fa) := by rfl

/-- Analytical target-stage maximal absorber link energy `W_{a,max}` under Newtonian
action-reaction coupling (`ddaeA0ActionReaction` / `drTransferQActionReaction`). -/
noncomputable def targetStageAbsorberEnergyMaxActionReaction {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℝ :=
  let fa := stoppedAbsorberForce P p s ω fdVec
  absorberLinkEnergyMax R (fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2))
    (P.absorberAttachmentReceptance p s ω * fa)

theorem targetStageAbsorberEnergyMaxActionReaction_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageAbsorberEnergyMaxActionReaction P R p s ω fdVec =
      let fa := stoppedAbsorberForce P p s ω fdVec
      absorberLinkEnergyMax R (fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2))
        (P.absorberAttachmentReceptance p s ω * fa) := by rfl

/-- Analytical target-stage peak actuation power `P_{max}` under `+B_a` coupling
(`ddaeA0` / `drTransferQ`). -/
noncomputable def targetStageActuationPowerMax {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℝ :=
  let fa := stoppedAbsorberForce P p s ω fdVec
  let xa := -fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2)
  let xp := P.absorberAttachmentReceptance p s ω * fa
  actuationPowerMax ω (drTransferQ P R p s ω * xa) xp xa

theorem targetStageActuationPowerMax_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageActuationPowerMax P R p s ω fdVec =
      let fa := stoppedAbsorberForce P p s ω fdVec
      let xa := -fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2)
      let xp := P.absorberAttachmentReceptance p s ω * fa
      actuationPowerMax ω (drTransferQ P R p s ω * xa) xp xa := by rfl

/-- Analytical target-stage peak actuation power `P_{max}` under Newtonian action-reaction
coupling (`ddaeA0ActionReaction` / `drTransferQActionReaction`). -/
noncomputable def targetStageActuationPowerMaxActionReaction {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) : ℝ :=
  let fa := stoppedAbsorberForce P p s ω fdVec
  let xa := fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2)
  let xp := P.absorberAttachmentReceptance p s ω * fa
  actuationPowerMax ω (drTransferQActionReaction P R p s ω * xa) xp xa

theorem targetStageActuationPowerMaxActionReaction_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p s : Fin d) (ω : ℝ) (fdVec : ℂ) :
    targetStageActuationPowerMaxActionReaction P R p s ω fdVec =
      let fa := stoppedAbsorberForce P p s ω fdVec
      let xa := fa / ((R.mass : ℂ) * (ω : ℂ) ^ 2)
      let xp := P.absorberAttachmentReceptance p s ω * fa
      actuationPowerMax ω (drTransferQActionReaction P R p s ω * xa) xp xa := by rfl

/-- Closed-loop steady-state worst-case link elastic energy evaluated directly on
`closedLoopPhasor`. -/
noncomputable def closedLoopMaxLinkEnergy {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (g τ ω : ℝ) (fdVec : ℂ) : ℝ :=
  let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
  maxLinkEnergy P (fun i ↦ xExtVec (Sum.inl (Sum.inl i)))

theorem closedLoopMaxLinkEnergy_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (g τ ω : ℝ) (fdVec : ℂ) :
    closedLoopMaxLinkEnergy P R A0 g τ ω fdVec =
      let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
      maxLinkEnergy P (fun i ↦ xExtVec (Sum.inl (Sum.inl i))) := by rfl

/-- Closed-loop steady-state maximal absorber link elastic energy evaluated directly on
`closedLoopPhasor`. -/
noncomputable def closedLoopAbsorberEnergyMax {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (p : Fin d) (g τ ω : ℝ) (fdVec : ℂ) : ℝ :=
  let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
  absorberLinkEnergyMax R (xExtVec (Sum.inr 0)) (xExtVec (Sum.inl (Sum.inl p)))

theorem closedLoopAbsorberEnergyMax_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (p : Fin d) (g τ ω : ℝ) (fdVec : ℂ) :
    closedLoopAbsorberEnergyMax P R A0 p g τ ω fdVec =
      let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
      absorberLinkEnergyMax R (xExtVec (Sum.inr 0)) (xExtVec (Sum.inl (Sum.inl p))) := by rfl

/-- Closed-loop steady-state peak actuation power evaluated directly on `closedLoopPhasor`. -/
noncomputable def closedLoopActuationPowerMax {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (p : Fin d) (g τ ω : ℝ) (fdVec : ℂ) : ℝ :=
  let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
  actuationPowerMax ω (xExtVec (Sum.inr 3)) (xExtVec (Sum.inl (Sum.inl p)))
    (xExtVec (Sum.inr 0))

theorem closedLoopActuationPowerMax_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (p : Fin d) (g τ ω : ℝ) (fdVec : ℂ) :
    closedLoopActuationPowerMax P R A0 p g τ ω fdVec =
      let xExtVec := closedLoopPhasor (ddaeE P R) A0 (ddaeA1 g) τ ω fdVec
      actuationPowerMax ω (xExtVec (Sum.inr 3)) (xExtVec (Sum.inl (Sum.inl p)))
        (xExtVec (Sum.inr 0)) := by rfl

private theorem closedLoop_chain_and_control_drift {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) {ω g τ : ℝ} (fdVec : ℂ)
    (hP : P.IsPhysicallyPositive) (hω : 0 < ω)
    (hunit : IsUnit (ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ)))) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g)
      τ ω fdVec
    (fun i ↦ xExtVec (Sum.inl (Sum.inl i))) =
        (P.dynamicStiffness ω)⁻¹ *ᵥ
          (fdVec • disturbanceInput ℂ d +
            ((chainSign : ℂ) * xExtVec (Sum.inr 2)) • absorberInput ℂ p) ∧
      xExtVec (Sum.inr 3) =
        ((g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) * xExtVec (Sum.inr 0) := by
  intro xExtVec
  have hsol : ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ)) *ᵥ xExtVec = fdVec • (Complex.ofReal ∘ ddaeB d) := by
    rw [show xExtVec = closedLoopPhasor _ _ _ _ _ _ from rfl, closedLoopPhasor_def,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  let xVec : Fin d → ℂ := fun i ↦ xExtVec (Sum.inl (Sum.inl i))
  let dxVec : Fin d → ℂ := fun i ↦ xExtVec (Sum.inl (Sum.inr i))
  have hdx : ∀ i : Fin d, dxVec i = Complex.I * (ω : ℂ) * xVec i := fun i ↦ by
    have hrow := congr_fun hsol (Sum.inl (Sum.inl i))
    have hlhs : (ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
        (Complex.I * (ω : ℂ)) *ᵥ xExtVec) (Sum.inl (Sum.inl i)) =
        Complex.I * (ω : ℂ) * xVec i - dxVec i := by
      simp [xVec, dxVec, ddaePencil_def, ddaeE_def, ddaeDriftMatrix_def, ddaeA1_def,
        Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite Complex.ofReal]
      ring
    have hrhs : (fdVec • (Complex.ofReal ∘ ddaeB d)) (Sum.inl (Sum.inl i)) = 0 := by
      simp [ddaeB_def]
    rw [hlhs, hrhs] at hrow
    linear_combination -hrow
  have hbal : P.dynamicStiffness ω *ᵥ xVec =
      fdVec • disturbanceInput ℂ d +
        ((chainSign : ℂ) * xExtVec (Sum.inr 2)) • absorberInput ℂ p := by
    ext i
    have hrow := congr_fun hsol (Sum.inl (Sum.inr i))
    have hlhs : (ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
        (Complex.I * (ω : ℂ)) *ᵥ xExtVec) (Sum.inl (Sum.inr i)) =
        Complex.I * (ω : ℂ) * (P.mass i : ℂ) * dxVec i +
          (P.stiffnessMatrix.map Complex.ofReal *ᵥ xVec) i +
          (P.dampingMatrix.map Complex.ofReal *ᵥ dxVec) i -
          (chainSign : ℂ) * absorberInput ℂ p i * xExtVec (Sum.inr 2) := by
      simp only [xVec, dxVec, ddaePencil_def, ddaeE_def, ddaeDriftMatrix_def, ddaeA1_def,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]
      by_cases hip : i = p <;>
        (simp [Matrix.diagonal_apply, apply_ite Complex.ofReal, sub_eq_add_neg, add_mul,
          ite_mul, Finset.sum_add_distrib, hip]; ring)
    have hrhs : (fdVec • (Complex.ofReal ∘ ddaeB d)) (Sum.inl (Sum.inr i)) =
        fdVec * disturbanceInput ℂ d i := by
      simp [ddaeB_def, disturbanceInput_apply, apply_ite Complex.ofReal]
    rw [hlhs, hrhs, hdx i, show dxVec = (Complex.I * (ω : ℂ)) • xVec from funext hdx,
      Matrix.mulVec_smul] at hrow
    rw [MassSpringChain.dynamicStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hM_i : (P.massMatrix.map Complex.ofReal *ᵥ xVec) i = (P.mass i : ℂ) * xVec i := by
      rw [MassSpringChain.massMatrix_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.diagonal, hj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [hM_i]
    linear_combination hrow - (ω : ℂ) ^ 2 * (P.mass i : ℂ) * xVec i * Complex.I_sq
  have hDSM_unit := dynamicStiffness_isUnit_of_pos_damping P hω.ne'
    ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).2.1
  have hx_eq : xVec = (P.dynamicStiffness ω)⁻¹ *ᵥ
      (fdVec • disturbanceInput ℂ d +
        ((chainSign : ℂ) * xExtVec (Sum.inr 2)) • absorberInput ℂ p) := by
    rw [← hbal, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hDSM_unit), Matrix.one_mulVec]
  have hu_eq : xExtVec (Sum.inr 3) =
      ((g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) * xExtVec (Sum.inr 0) := by
    have hrow := congr_fun hsol (Sum.inr 3)
    have hlhs : (ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
        (Complex.I * (ω : ℂ)) *ᵥ xExtVec) (Sum.inr 3) =
        xExtVec (Sum.inr 3) -
          Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (g : ℂ) * xExtVec (Sum.inr 0) := by
      simp [ddaePencil_def, ddaeE_def, ddaeDriftMatrix_def, ddaeA1_def, Matrix.mulVec,
        dotProduct, Matrix.diagonal_apply, Fin.sum_univ_four, apply_ite Complex.ofReal]
      ring
    have hrhs : (fdVec • (Complex.ofReal ∘ ddaeB d)) (Sum.inr 3) = 0 := by
      simp [ddaeB_def]
    rw [hlhs, hrhs, show -(Complex.I * (ω : ℂ)) * (τ : ℂ) =
      -Complex.I * (ω : ℂ) * (τ : ℂ) by ring] at hrow
    linear_combination hrow
  exact ⟨hx_eq, hu_eq⟩

/-- Exact agreement between closed-loop DDAE performance quantities and analytical target-stage
quantities under `ddaeA0` and `drTransferQ` whenever the closed-loop spectral abscissa satisfies
`α ≤ ξ_α < 0` and `(g, τ)` satisfies `g e^{-i ω τ} = Q(ω)`. -/
theorem closedLoop_quantities_eq_targetStage {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ ξα : ℝ} (fdVec : ℂ)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hτ : 0 ≤ τ) (hξ : ξα < 0)
    (hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ≤ ξα)
    (hDR : (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = drTransferQ P R p s ω) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ω fdVec
    xExtVec (Sum.inl (Sum.inl s)) = 0 ∧
      closedLoopMaxLinkEnergy P R (ddaeA0 P R p) g τ ω fdVec =
        targetStageMaxLinkEnergy P p s ω fdVec ∧
      closedLoopAbsorberEnergyMax P R (ddaeA0 P R p) p g τ ω fdVec =
        targetStageAbsorberEnergyMax P R p s ω fdVec ∧
      closedLoopActuationPowerMax P R (ddaeA0 P R p) p g τ ω fdVec =
        targetStageActuationPowerMax P R p s ω fdVec := by
  intro xExtVec
  have hunit := (isUnit_ddaePencil_imag_of_spectralAbscissa_le P R p g τ ξα ω
    ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).1
    ((DelayedResonator.isPhysicallyPositive_iff R).mp hR).1 hτ hξ).1 hα
  obtain ⟨hxs, hfa, hxa, hxp⟩ := closedLoop_stopped_of_drTransferQ P R hP hR hω hps hDR hunit
  have hunit' : IsUnit (ddaePencil (ddaeE P R) (ddaeDriftMatrix 1 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ))) := by rwa [← ddaeA0_def]
  obtain ⟨hx_chain, hu⟩ := closedLoop_chain_and_control_drift 1 P R p fdVec hP hω hunit'
  simp only [← ddaeA0_def] at hx_chain hu
  refine ⟨hxs, ?_, ?_, ?_⟩
  · rw [closedLoopMaxLinkEnergy_def, targetStageMaxLinkEnergy_def, targetStageChainPhasor_def]
    dsimp only; rw [hx_chain, hfa]; simp
  · rw [closedLoopAbsorberEnergyMax_def, targetStageAbsorberEnergyMax_def]
    dsimp only; rw [hxa, hxp, hfa]
  · rw [closedLoopActuationPowerMax_def, targetStageActuationPowerMax_def]
    dsimp only; rw [hu, hDR, hxa, hxp, hfa]

/-- Exact agreement between closed-loop DDAE performance quantities and analytical target-stage
quantities under Newtonian action-reaction coupling (`ddaeA0ActionReaction` and
`drTransferQActionReaction`). -/
theorem closedLoop_actionReaction_quantities_eq_targetStage {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ ξα : ℝ} (fdVec : ℂ)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hτ : 0 ≤ τ) (hξ : ξα < 0)
    (hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ≤ ξα)
    (hDR : (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      drTransferQActionReaction P R p s ω) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ω fdVec
    xExtVec (Sum.inl (Sum.inl s)) = 0 ∧
      closedLoopMaxLinkEnergy P R (ddaeA0ActionReaction P R p) g τ ω fdVec =
        targetStageMaxLinkEnergy P p s ω fdVec ∧
      closedLoopAbsorberEnergyMax P R (ddaeA0ActionReaction P R p) p g τ ω fdVec =
        targetStageAbsorberEnergyMaxActionReaction P R p s ω fdVec ∧
      closedLoopActuationPowerMax P R (ddaeA0ActionReaction P R p) p g τ ω fdVec =
        targetStageActuationPowerMaxActionReaction P R p s ω fdVec := by
  intro xExtVec
  have hunit := (isUnit_ddaePencil_imag_of_spectralAbscissa_le P R p g τ ξα ω
    ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).1
    ((DelayedResonator.isPhysicallyPositive_iff R).mp hR).1 hτ hξ).2 hα
  obtain ⟨hxs, hfa, hxa, hxp⟩ :=
    closedLoop_stopped_of_drTransferQActionReaction P R hP hR hω hps hDR hunit
  have hunit' : IsUnit (ddaePencil (ddaeE P R) (ddaeDriftMatrix (-1) 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ))) := by rwa [← ddaeA0ActionReaction_def]
  obtain ⟨hx_chain, hu⟩ := closedLoop_chain_and_control_drift (-1) P R p fdVec hP hω hunit'
  simp only [← ddaeA0ActionReaction_def] at hx_chain hu
  have hxa' : closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ω fdVec
      (Sum.inr 0) = stoppedAbsorberForce P p s ω fdVec / ((R.mass : ℂ) * (ω : ℂ) ^ 2) := by
    rw [hxa, hfa, neg_neg]
  have hxp' : closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ω fdVec
      (Sum.inl (Sum.inl p)) =
      P.absorberAttachmentReceptance p s ω * stoppedAbsorberForce P p s ω fdVec := by
    rw [hxp, hfa]; ring
  refine ⟨hxs, ?_, ?_, ?_⟩
  · rw [closedLoopMaxLinkEnergy_def, targetStageMaxLinkEnergy_def, targetStageChainPhasor_def]
    dsimp only
    rw [hx_chain, hfa]
    congr 2
    simp
  · rw [closedLoopAbsorberEnergyMax_def, targetStageAbsorberEnergyMaxActionReaction_def]
    dsimp only; rw [hxa', hxp']
  · rw [closedLoopActuationPowerMax_def, targetStageActuationPowerMaxActionReaction_def]
    dsimp only; rw [hu, hDR, hxa', hxp']

/-! ### Minimum-Delay Realization and Full-to-Reduced Optimization Equivalence -/

/-- Predicate expressing that `(g, τ)` belongs to the delayed-resonator synthesis branch set for
`Q` at frequency `ω`, has nonnegative delay `τ ≥ 0`, and achieves the minimum delay among all
nonnegative-delay branch realizations. -/
def IsMinDelayRealization (Q : ℂ) (ω g τ : ℝ) : Prop :=
  IsInDrBranchSet Q ω g τ ∧ 0 ≤ τ ∧
    ∀ g' τ' : ℝ, IsInDrBranchSet Q ω g' τ' → 0 ≤ τ' → τ ≤ τ'

@[simp]
theorem isMinDelayRealization_iff (Q : ℂ) (ω g τ : ℝ) :
    IsMinDelayRealization Q ω g τ ↔
      IsInDrBranchSet Q ω g τ ∧ 0 ≤ τ ∧
        ∀ g' τ' : ℝ, IsInDrBranchSet Q ω g' τ' → 0 ≤ τ' → τ ≤ τ' :=
  Iff.rfl

/-- For every `Q : ℂ` and `0 < ω`, `(g, τ)` is a minimum-nonnegative-delay branch realization if
and only if `(g, τ) = drMinDelayPair Q ω`. -/
theorem isMinDelayRealization_iff_eq_drMinDelayPair {Q : ℂ} {ω : ℝ}
    (hω : 0 < ω) (g τ : ℝ) :
    IsMinDelayRealization Q ω g τ ↔ (g, τ) = drMinDelayPair Q ω := by
  obtain ⟨hBr0, hτ0, _⟩ := drMinDelayPair_spec Q hω
  constructor
  · rintro ⟨hBr, hτ, hmin⟩
    obtain ⟨hle, heq_g⟩ := drMinDelayPair_unique Q hω hBr hτ
    have hτ_eq : τ = (drMinDelayPair Q ω).2 := le_antisymm (hmin _ _ hBr0 hτ0) hle
    exact Prod.ext (heq_g hτ_eq) hτ_eq
  · rintro hpair
    have hg : g = (drMinDelayPair Q ω).1 := congr_arg Prod.fst hpair
    have hτ : τ = (drMinDelayPair Q ω).2 := congr_arg Prod.snd hpair
    rw [hg, hτ, isMinDelayRealization_iff]
    exact ⟨hBr0, hτ0, fun g' τ' hBr' hτ' ↦ (drMinDelayPair_unique Q hω hBr' hτ').1⟩

section OptimizationEquivalence

variable {Θ : Type*} {d m n : ℕ}
  (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
  (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

/-- Feasible set of the full `(g, τ, θ)` co-design problem under `ddaeA0` and `drTransferQ`. -/
def fullFeasibleSet (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) : Set (ℝ × ℝ × Θ) :=
  {x | (chainOf x.2.2).IsPhysicallyPositive ∧ (resonatorOf x.2.2).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec x.2.2) k ≤ b k) ∧
    ddaeSpectralAbscissa (ddaeE (chainOf x.2.2) (resonatorOf x.2.2))
      (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) (ddaeA1 x.1) x.2.1 ≤ ξα ∧
    closedLoopAbsorberEnergyMax (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec ≤ ξa ∧
    IsMinDelayRealization (drTransferQ (chainOf x.2.2) (resonatorOf x.2.2) p s ω) ω x.1 x.2.1}

theorem fullFeasibleSet_def (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) :
    fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa =
      {x | (chainOf x.2.2).IsPhysicallyPositive ∧ (resonatorOf x.2.2).IsPhysicallyPositive ∧
        (∀ k : Fin m, (A *ᵥ paramVec x.2.2) k ≤ b k) ∧
        ddaeSpectralAbscissa (ddaeE (chainOf x.2.2) (resonatorOf x.2.2))
          (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) (ddaeA1 x.1) x.2.1 ≤ ξα ∧
        closedLoopAbsorberEnergyMax (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec ≤ ξa ∧
        IsMinDelayRealization (drTransferQ (chainOf x.2.2) (resonatorOf x.2.2) p s ω)
          ω x.1 x.2.1} := by rfl

/-- Feasible set of the full `(g, τ, θ)` co-design problem under Newtonian action-reaction
coupling (`ddaeA0ActionReaction` and `drTransferQActionReaction`). -/
def fullFeasibleSetActionReaction (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) :
    Set (ℝ × ℝ × Θ) :=
  {x | (chainOf x.2.2).IsPhysicallyPositive ∧ (resonatorOf x.2.2).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec x.2.2) k ≤ b k) ∧
    ddaeSpectralAbscissa (ddaeE (chainOf x.2.2) (resonatorOf x.2.2))
      (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) (ddaeA1 x.1) x.2.1 ≤ ξα ∧
    closedLoopAbsorberEnergyMax (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec ≤ ξa ∧
    IsMinDelayRealization
      (drTransferQActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p s ω) ω x.1 x.2.1}

theorem fullFeasibleSetActionReaction_def (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) :
    fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa =
      {x | (chainOf x.2.2).IsPhysicallyPositive ∧ (resonatorOf x.2.2).IsPhysicallyPositive ∧
        (∀ k : Fin m, (A *ᵥ paramVec x.2.2) k ≤ b k) ∧
        ddaeSpectralAbscissa (ddaeE (chainOf x.2.2) (resonatorOf x.2.2))
          (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) (ddaeA1 x.1) x.2.1 ≤ ξα ∧
        closedLoopAbsorberEnergyMax (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p)
          p x.1 x.2.1 ω fdVec ≤ ξa ∧
        IsMinDelayRealization
          (drTransferQActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p s ω)
          ω x.1 x.2.1} := by rfl

/-- Reduced structural feasible set on `Θ` obtained by substituting `drMinDelayPair` under
`ddaeA0` and `drTransferQ`. -/
def reducedFeasibleSet (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) : Set Θ :=
  {θ | (chainOf θ).IsPhysicallyPositive ∧ (resonatorOf θ).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec θ) k ≤ b k) ∧
    (let gt := drMinDelayPair (drTransferQ (chainOf θ) (resonatorOf θ) p s ω) ω
     ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ))
       (ddaeA0 (chainOf θ) (resonatorOf θ) p) (ddaeA1 gt.1) gt.2 ≤ ξα) ∧
    targetStageAbsorberEnergyMax (chainOf θ) (resonatorOf θ) p s ω fdVec ≤ ξa}

theorem reducedFeasibleSet_def (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) :
    reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa =
      {θ | (chainOf θ).IsPhysicallyPositive ∧ (resonatorOf θ).IsPhysicallyPositive ∧
        (∀ k : Fin m, (A *ᵥ paramVec θ) k ≤ b k) ∧
        (let gt := drMinDelayPair (drTransferQ (chainOf θ) (resonatorOf θ) p s ω) ω
         ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ))
           (ddaeA0 (chainOf θ) (resonatorOf θ) p) (ddaeA1 gt.1) gt.2 ≤ ξα) ∧
        targetStageAbsorberEnergyMax (chainOf θ) (resonatorOf θ) p s ω fdVec ≤ ξa} := by rfl

/-- Reduced structural feasible set on `Θ` under Newtonian action-reaction coupling
(`ddaeA0ActionReaction` and `drTransferQActionReaction`). -/
def reducedFeasibleSetActionReaction (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) : Set Θ :=
  {θ | (chainOf θ).IsPhysicallyPositive ∧ (resonatorOf θ).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec θ) k ≤ b k) ∧
    (let gt := drMinDelayPair (drTransferQActionReaction (chainOf θ) (resonatorOf θ) p s ω) ω
     ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ))
       (ddaeA0ActionReaction (chainOf θ) (resonatorOf θ) p) (ddaeA1 gt.1) gt.2 ≤ ξα) ∧
    targetStageAbsorberEnergyMaxActionReaction (chainOf θ) (resonatorOf θ) p s ω fdVec ≤ ξa}

theorem reducedFeasibleSetActionReaction_def (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) :
    reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa =
      {θ | (chainOf θ).IsPhysicallyPositive ∧ (resonatorOf θ).IsPhysicallyPositive ∧
        (∀ k : Fin m, (A *ᵥ paramVec θ) k ≤ b k) ∧
        (let gt := drMinDelayPair
          (drTransferQActionReaction (chainOf θ) (resonatorOf θ) p s ω) ω
         ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ))
           (ddaeA0ActionReaction (chainOf θ) (resonatorOf θ) p) (ddaeA1 gt.1) gt.2 ≤ ξα) ∧
        targetStageAbsorberEnergyMaxActionReaction (chainOf θ) (resonatorOf θ) p s ω fdVec ≤
          ξa} := by rfl

end OptimizationEquivalence

/-- Objective function `J(g, τ, θ)` of the full co-design problem under `ddaeA0`. -/
noncomputable def fullDesignObjective {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (x : ℝ × ℝ × Θ) : ℝ :=
  integratedObjective γ Wnom Pnom
    (closedLoopMaxLinkEnergy (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) x.1 x.2.1 ω fdVec)
    (closedLoopActuationPowerMax (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec)

theorem fullDesignObjective_def {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (x : ℝ × ℝ × Θ) :
    fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom x =
      integratedObjective γ Wnom Pnom
        (closedLoopMaxLinkEnergy (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) x.1 x.2.1 ω fdVec)
        (closedLoopActuationPowerMax (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0 (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec) := by rfl

/-- Objective function `J(g, τ, θ)` of the full co-design problem under `ddaeA0ActionReaction`. -/
noncomputable def fullDesignObjectiveActionReaction {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (x : ℝ × ℝ × Θ) : ℝ :=
  integratedObjective γ Wnom Pnom
    (closedLoopMaxLinkEnergy (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) x.1 x.2.1 ω fdVec)
    (closedLoopActuationPowerMax (chainOf x.2.2) (resonatorOf x.2.2)
      (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec)

theorem fullDesignObjectiveActionReaction_def {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (x : ℝ × ℝ × Θ) :
    fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom x =
      integratedObjective γ Wnom Pnom
        (closedLoopMaxLinkEnergy (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) x.1 x.2.1 ω fdVec)
        (closedLoopActuationPowerMax (chainOf x.2.2) (resonatorOf x.2.2)
          (ddaeA0ActionReaction (chainOf x.2.2) (resonatorOf x.2.2) p) p x.1 x.2.1 ω fdVec) := by
  rfl

/-- Objective function `J(θ)` of the reduced structural optimization problem under `ddaeA0` /
`drTransferQ`. -/
noncomputable def reducedDesignObjective {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (θ : Θ) : ℝ :=
  integratedObjective γ Wnom Pnom
    (targetStageMaxLinkEnergy (chainOf θ) p s ω fdVec)
    (targetStageActuationPowerMax (chainOf θ) (resonatorOf θ) p s ω fdVec)

theorem reducedDesignObjective_def {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (θ : Θ) :
    reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom θ =
      integratedObjective γ Wnom Pnom
        (targetStageMaxLinkEnergy (chainOf θ) p s ω fdVec)
        (targetStageActuationPowerMax (chainOf θ) (resonatorOf θ) p s ω fdVec) := by rfl

/-- Objective function `J(θ)` of the reduced structural optimization problem under Newtonian
action-reaction coupling (`ddaeA0ActionReaction` / `drTransferQActionReaction`). -/
noncomputable def reducedDesignObjectiveActionReaction {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (θ : Θ) : ℝ :=
  integratedObjective γ Wnom Pnom
    (targetStageMaxLinkEnergy (chainOf θ) p s ω fdVec)
    (targetStageActuationPowerMaxActionReaction (chainOf θ) (resonatorOf θ) p s ω fdVec)

theorem reducedDesignObjectiveActionReaction_def {Θ : Type*} {d : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (γ Wnom Pnom : ℝ) (θ : Θ) :
    reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom θ =
      integratedObjective γ Wnom Pnom
        (targetStageMaxLinkEnergy (chainOf θ) p s ω fdVec)
        (targetStageActuationPowerMaxActionReaction (chainOf θ) (resonatorOf θ) p s ω fdVec) := by
  rfl

private def fullFeasibleSetAux {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A0Of : Θ → Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (QOf : Θ → ℂ)
    (p : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) : Set (ℝ × ℝ × Θ) :=
  {x | (chainOf x.2.2).IsPhysicallyPositive ∧ (resonatorOf x.2.2).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec x.2.2) k ≤ b k) ∧
    ddaeSpectralAbscissa (ddaeE (chainOf x.2.2) (resonatorOf x.2.2))
      (A0Of x.2.2) (ddaeA1 x.1) x.2.1 ≤ ξα ∧
    closedLoopAbsorberEnergyMax (chainOf x.2.2) (resonatorOf x.2.2)
      (A0Of x.2.2) p x.1 x.2.1 ω fdVec ≤ ξa ∧
    IsMinDelayRealization (QOf x.2.2) ω x.1 x.2.1}

private def reducedFeasibleSetAux {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A0Of : Θ → Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (QOf : Θ → ℂ) (targetWaOf : Θ → ℝ)
    (ω ξα ξa : ℝ) : Set Θ :=
  {θ | (chainOf θ).IsPhysicallyPositive ∧ (resonatorOf θ).IsPhysicallyPositive ∧
    (∀ k : Fin m, (A *ᵥ paramVec θ) k ≤ b k) ∧
    (let gt := drMinDelayPair (QOf θ) ω
     ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ))
       (A0Of θ) (ddaeA1 gt.1) gt.2 ≤ ξα) ∧
    targetWaOf θ ≤ ξa}

private noncomputable def fullToReducedEquivAux {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A0Of : Θ → Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (QOf : Θ → ℂ) (targetWaOf : Θ → ℝ)
    (p : Fin d) {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa : ℝ) (hω : 0 < ω)
    (hWaEq : ∀ (θ : Θ) (g τ : ℝ),
      (chainOf θ).IsPhysicallyPositive → (resonatorOf θ).IsPhysicallyPositive → 0 ≤ τ →
      ddaeSpectralAbscissa (ddaeE (chainOf θ) (resonatorOf θ)) (A0Of θ) (ddaeA1 g) τ ≤ ξα →
      (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = QOf θ →
      closedLoopAbsorberEnergyMax (chainOf θ) (resonatorOf θ) (A0Of θ) p g τ ω fdVec =
        targetWaOf θ) :
    fullFeasibleSetAux chainOf resonatorOf paramVec A b A0Of QOf p ω fdVec ξα ξa ≃
      reducedFeasibleSetAux chainOf resonatorOf paramVec A b A0Of QOf targetWaOf ω ξα ξa where
  toFun x := ⟨x.1.2.2, by
    rcases x with ⟨⟨g, τ, θ⟩, hP, hR, hlin, hα, hWa, hMin⟩
    have hpair := (isMinDelayRealization_iff_eq_drMinDelayPair hω g τ).mp hMin
    have hg : g = (drMinDelayPair (QOf θ) ω).1 := congr_arg Prod.fst hpair
    have hτ : τ = (drMinDelayPair (QOf θ) ω).2 := congr_arg Prod.snd hpair
    have hDR := dr_branch_imp_characteristic_eq (QOf θ) hω.ne' hMin.1
    exact ⟨hP, hR, hlin, by simpa [← hg, ← hτ] using hα,
      by rwa [← hWaEq θ g τ hP hR hMin.2.1 hα hDR]⟩⟩
  invFun y := ⟨((drMinDelayPair (QOf y.1) ω).1, (drMinDelayPair (QOf y.1) ω).2, y.1), by
    rcases y with ⟨θ, hP, hR, hlin, hα, hWa⟩
    set gt := drMinDelayPair (QOf θ) ω
    have hMin : IsMinDelayRealization (QOf θ) ω gt.1 gt.2 :=
      (isMinDelayRealization_iff_eq_drMinDelayPair hω gt.1 gt.2).mpr rfl
    have hDR := dr_branch_imp_characteristic_eq (QOf θ) hω.ne' hMin.1
    exact ⟨hP, hR, hlin, hα, by rwa [hWaEq θ gt.1 gt.2 hP hR hMin.2.1 hα hDR], hMin⟩⟩
  left_inv := by
    rintro ⟨⟨g, τ, θ⟩, _, _, _, _, _, hMin⟩
    have hpair := (isMinDelayRealization_iff_eq_drMinDelayPair hω g τ).mp hMin
    ext
    · exact (congr_arg Prod.fst hpair).symm
    · exact (congr_arg Prod.snd hpair).symm
    · rfl
  right_inv := by rintro ⟨_, _⟩; rfl

/-- Canonical bijection between `fullFeasibleSet` and `reducedFeasibleSet` obtained by projecting
`(g, τ, θ) ↦ θ` and reconstructing `(g, τ) = drMinDelayPair (drTransferQ ...) ω`. -/
noncomputable def fullToReducedEquiv {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) :
    fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ≃
      reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa :=
  fullToReducedEquivAux chainOf resonatorOf paramVec A b
    (fun θ ↦ ddaeA0 (chainOf θ) (resonatorOf θ) p)
    (fun θ ↦ drTransferQ (chainOf θ) (resonatorOf θ) p s ω)
    (fun θ ↦ targetStageAbsorberEnergyMax (chainOf θ) (resonatorOf θ) p s ω fdVec)
    p fdVec ξa hω fun θ _ _ hP hR hτ hα hDR ↦
      (closedLoop_quantities_eq_targetStage (chainOf θ) (resonatorOf θ) fdVec
        hP hR hω hps hτ hξα hα hDR).2.2.1

/-- Canonical bijection between `fullFeasibleSetActionReaction` and
`reducedFeasibleSetActionReaction`. -/
noncomputable def fullToReducedActionReactionEquiv {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) :
    fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ≃
      reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa :=
  fullToReducedEquivAux chainOf resonatorOf paramVec A b
    (fun θ ↦ ddaeA0ActionReaction (chainOf θ) (resonatorOf θ) p)
    (fun θ ↦ drTransferQActionReaction (chainOf θ) (resonatorOf θ) p s ω)
    (fun θ ↦ targetStageAbsorberEnergyMaxActionReaction (chainOf θ) (resonatorOf θ) p s ω fdVec)
    p fdVec ξa hω fun θ _ _ hP hR hτ hα hDR ↦
      (closedLoop_actionReaction_quantities_eq_targetStage (chainOf θ) (resonatorOf θ) fdVec
        hP hR hω hps hτ hξα hα hDR).2.2.1

/-- Exact equality of `fullDesignObjective` and `reducedDesignObjective` on every feasible
`(g, τ, θ) ∈ fullFeasibleSet`. -/
theorem fullDesignObjective_eq_reduced_of_mem {Θ : Type*} {d m n : ℕ}
    {chainOf : Θ → MassSpringChain d} {resonatorOf : Θ → DelayedResonator}
    {paramVec : Θ → Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p s : Fin d} {ω : ℝ} {fdVec : ℂ} {ξα ξa : ℝ} (γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) {x : ℝ × ℝ × Θ}
    (hx : x ∈ fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) :
    fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom x =
      reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom x.2.2 := by
  rcases hx with ⟨hP, hR, _, hα, _, hMin⟩
  have hDR := dr_branch_imp_characteristic_eq _ hω.ne' hMin.1
  obtain ⟨_, hW, _, hPmax⟩ := closedLoop_quantities_eq_targetStage
    (chainOf x.2.2) (resonatorOf x.2.2) fdVec hP hR hω hps hMin.2.1 hξα hα hDR
  rw [fullDesignObjective_def, reducedDesignObjective_def, hW, hPmax]

/-- Exact objective preservation across `(fullToReducedEquiv ...).symm`. -/
theorem fullDesignObjective_symm_eq_reduced {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0)
    (y : reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) :
    fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom
        ((fullToReducedEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα).symm y).1 =
      reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom y.1 := by
  let x := (fullToReducedEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα).symm y
  have hx := fullDesignObjective_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2
  have hθ : x.1.2.2 = y.1 :=
    congr_arg Subtype.val
      ((fullToReducedEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα).apply_symm_apply
        y)
  rwa [hθ] at hx

/-- Exact equality of `fullDesignObjectiveActionReaction` and
`reducedDesignObjectiveActionReaction` on every feasible
`(g, τ, θ) ∈ fullFeasibleSetActionReaction`. -/
theorem fullDesignObjectiveActionReaction_eq_reduced_of_mem {Θ : Type*} {d m n : ℕ}
    {chainOf : Θ → MassSpringChain d} {resonatorOf : Θ → DelayedResonator}
    {paramVec : Θ → Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p s : Fin d} {ω : ℝ} {fdVec : ℂ} {ξα ξa : ℝ} (γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) {x : ℝ × ℝ × Θ}
    (hx : x ∈ fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) :
    fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom x =
      reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom x.2.2 := by
  rcases hx with ⟨hP, hR, _, hα, _, hMin⟩
  have hDR := dr_branch_imp_characteristic_eq _ hω.ne' hMin.1
  obtain ⟨_, hW, _, hPmax⟩ := closedLoop_actionReaction_quantities_eq_targetStage
    (chainOf x.2.2) (resonatorOf x.2.2) fdVec hP hR hω hps hMin.2.1 hξα hα hDR
  rw [fullDesignObjectiveActionReaction_def, reducedDesignObjectiveActionReaction_def, hW, hPmax]

/-- Exact objective preservation across `(fullToReducedActionReactionEquiv ...).symm`. -/
theorem fullDesignObjectiveActionReaction_symm_eq_reduced {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0)
    (y : reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) :
    fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom
        ((fullToReducedActionReactionEquiv chainOf resonatorOf paramVec A b fdVec ξa
          hω hps hξα).symm y).1 =
      reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom y.1 := by
  let x := (fullToReducedActionReactionEquiv chainOf resonatorOf paramVec A b fdVec ξa
    hω hps hξα).symm y
  have hx := fullDesignObjectiveActionReaction_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2
  have hθ : x.1.2.2 = y.1 :=
    congr_arg Subtype.val
      ((fullToReducedActionReactionEquiv chainOf resonatorOf paramVec A b fdVec ξa
        hω hps hξα).apply_symm_apply y)
  rwa [hθ] at hx

private theorem actuationPowerMax_nonneg (ω : ℝ) (uVec xpVec xaVec : ℂ) :
    0 ≤ actuationPowerMax ω uVec xpVec xaVec := by
  rw [actuationPowerMax_def]; exact le_max_of_le_left (abs_nonneg _)

/-- Lower boundedness (`0 ∈ lowerBounds`) of the full and reduced objective image sets for
`γ ∈ [0, 1]` and `Wnom, Pnom > 0`. -/
theorem bddBelow_designObjective_images {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p s : Fin d) (ω : ℝ) (fdVec : ℂ) (ξα ξa : ℝ) {γ Wnom Pnom : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hWnom : 0 < Wnom) (hPnom : 0 < Pnom) :
    BddBelow (fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom ''
        fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) ∧
      BddBelow (reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom ''
        reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) ∧
      BddBelow (fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom ''
        fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) ∧
      BddBelow (reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom ''
        reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hk := fun ℓ ↦ ((MassSpringChain.isPhysicallyPositive_iff _).mp hx.1).2.2 ℓ |>.le
    rw [fullDesignObjective_def, closedLoopMaxLinkEnergy_def, closedLoopActuationPowerMax_def]
    dsimp only
    exact integratedObjective_nonneg hγ0 hγ1 hWnom hPnom
      (maxLinkEnergy_nonneg hk _) (actuationPowerMax_nonneg _ _ _ _)
  · rintro _ ⟨θ, hθ, rfl⟩
    have hk := fun ℓ ↦ ((MassSpringChain.isPhysicallyPositive_iff _).mp hθ.1).2.2 ℓ |>.le
    rw [reducedDesignObjective_def, targetStageMaxLinkEnergy_def, targetStageActuationPowerMax_def]
    dsimp only
    exact integratedObjective_nonneg hγ0 hγ1 hWnom hPnom
      (maxLinkEnergy_nonneg hk _) (actuationPowerMax_nonneg _ _ _ _)
  · rintro _ ⟨x, hx, rfl⟩
    have hk := fun ℓ ↦ ((MassSpringChain.isPhysicallyPositive_iff _).mp hx.1).2.2 ℓ |>.le
    rw [fullDesignObjectiveActionReaction_def, closedLoopMaxLinkEnergy_def,
      closedLoopActuationPowerMax_def]
    dsimp only
    exact integratedObjective_nonneg hγ0 hγ1 hWnom hPnom
      (maxLinkEnergy_nonneg hk _) (actuationPowerMax_nonneg _ _ _ _)
  · rintro _ ⟨θ, hθ, rfl⟩
    have hk := fun ℓ ↦ ((MassSpringChain.isPhysicallyPositive_iff _).mp hθ.1).2.2 ℓ |>.le
    rw [reducedDesignObjectiveActionReaction_def, targetStageMaxLinkEnergy_def,
      targetStageActuationPowerMaxActionReaction_def]
    dsimp only
    exact integratedObjective_nonneg hγ0 hγ1 hWnom hPnom
      (maxLinkEnergy_nonneg hk _) (actuationPowerMax_nonneg _ _ _ _)

private theorem eq_image_and_isMinOn_of_equiv {X Y : Type*}
    {SX : Set X} {SY : Set Y} (e : SX ≃ SY) {f : X → ℝ} {g : Y → ℝ}
    (hf : ∀ x : SX, f x.1 = g (e x).1) :
    (f '' SX = g '' SY) ∧
      ∀ y : SY, IsMinOn g SY y.1 ↔ IsMinOn f SX (e.symm y).1 := by
  have hfsym : ∀ y : SY, f (e.symm y).1 = g y.1 := fun y ↦ by
    simpa [e.apply_symm_apply y] using hf (e.symm y)
  refine ⟨Set.ext fun v ↦ ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, (hf ⟨x, hx⟩).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, hfsym ⟨y, hy⟩⟩
  · rw [isMinOn_iff, isMinOn_iff, hfsym y]
    exact ⟨fun hmin x hx ↦ (hf ⟨x, hx⟩) ▸ hmin (e ⟨x, hx⟩).1 (e ⟨x, hx⟩).2,
      fun hmin z hz ↦ (hfsym ⟨z, hz⟩) ▸ hmin (e.symm ⟨z, hz⟩).1 (e.symm ⟨z, hz⟩).2⟩

/-- Global-minimizer (`IsMinOn`) equivalence between the reduced structural design problem and the
full `(g, τ, θ)` co-design problem under `ddaeA0` and `drTransferQ`. -/
theorem isMinOn_reduced_iff_full {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) (θ : Θ) :
    (θ ∈ reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ∧
        IsMinOn (reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom)
          (reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) θ) ↔
      (let gt := drMinDelayPair (drTransferQ (chainOf θ) (resonatorOf θ) p s ω) ω
       (gt.1, gt.2, θ) ∈ fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ∧
        IsMinOn (fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom)
          (fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa)
          (gt.1, gt.2, θ)) := by
  let e := fullToReducedEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα
  have hEq := (eq_image_and_isMinOn_of_equiv e fun x ↦
    fullDesignObjective_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2).2
  dsimp only
  refine ⟨fun ⟨hθ, hmin⟩ ↦ ⟨(e.symm ⟨θ, hθ⟩).2, (hEq ⟨θ, hθ⟩).mp hmin⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  have hθ : θ ∈ reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa :=
    (e ⟨_, hx⟩).2
  exact ⟨hθ, (hEq ⟨θ, hθ⟩).mpr hmin⟩

/-- Global-minimizer (`IsMinOn`) equivalence between the reduced structural design problem and the
full `(g, τ, θ)` co-design problem under `ddaeA0ActionReaction` and
`drTransferQActionReaction`. -/
theorem isMinOn_reducedActionReaction_iff_full {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) (θ : Θ) :
    (θ ∈ reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ∧
        IsMinOn (reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom)
          (reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa)
          θ) ↔
      (let gt := drMinDelayPair (drTransferQActionReaction (chainOf θ) (resonatorOf θ) p s ω) ω
       (gt.1, gt.2, θ) ∈
          fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa ∧
        IsMinOn (fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom)
          (fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa)
          (gt.1, gt.2, θ)) := by
  let e := fullToReducedActionReactionEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα
  have hEq := (eq_image_and_isMinOn_of_equiv e fun x ↦
    fullDesignObjectiveActionReaction_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2).2
  dsimp only
  refine ⟨fun ⟨hθ, hmin⟩ ↦ ⟨(e.symm ⟨θ, hθ⟩).2, (hEq ⟨θ, hθ⟩).mp hmin⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  have hθ :
      θ ∈ reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa :=
    (e ⟨_, hx⟩).2
  exact ⟨hθ, (hEq ⟨θ, hθ⟩).mpr hmin⟩

/-- Exact equality of optimal objective infima (`sInf`) between the full `(g, τ, θ)` co-design
problem and the reduced `θ` structural optimization problem under `ddaeA0` and `drTransferQ`. -/
theorem sInf_fullDesignObjective_eq_reduced {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) :
    sInf (fullDesignObjective chainOf resonatorOf p ω fdVec γ Wnom Pnom ''
        fullFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) =
      sInf (reducedDesignObjective chainOf resonatorOf p s ω fdVec γ Wnom Pnom ''
        reducedFeasibleSet chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) := by
  let e := fullToReducedEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα
  exact congr_arg sInf (eq_image_and_isMinOn_of_equiv e fun x ↦
    fullDesignObjective_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2).1

/-- Exact equality of optimal objective infima (`sInf`) between the full `(g, τ, θ)` co-design
problem and the reduced `θ` structural optimization problem under Newtonian action-reaction
coupling (`ddaeA0ActionReaction` and `drTransferQActionReaction`). -/
theorem sInf_fullDesignObjectiveActionReaction_eq_reduced {Θ : Type*} {d m n : ℕ}
    (chainOf : Θ → MassSpringChain d) (resonatorOf : Θ → DelayedResonator)
    (paramVec : Θ → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p s : Fin d} {ω : ℝ} (fdVec : ℂ) {ξα : ℝ} (ξa γ Wnom Pnom : ℝ)
    (hω : 0 < ω) (hps : p < s) (hξα : ξα < 0) :
    sInf (fullDesignObjectiveActionReaction chainOf resonatorOf p ω fdVec γ Wnom Pnom ''
        fullFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) =
      sInf (reducedDesignObjectiveActionReaction chainOf resonatorOf p s ω fdVec γ Wnom Pnom ''
        reducedFeasibleSetActionReaction chainOf resonatorOf paramVec A b p s ω fdVec ξα ξa) := by
  let e := fullToReducedActionReactionEquiv chainOf resonatorOf paramVec A b fdVec ξa hω hps hξα
  exact congr_arg sInf (eq_image_and_isMinOn_of_equiv e fun x ↦
    fullDesignObjectiveActionReaction_eq_reduced_of_mem γ Wnom Pnom hω hps hξα x.2).1

/-! ### Stacked Linear Box Constraints and Five-Mass Case-Study Setup -/

/-- Stacked `(2 n) × n` box-constraint matrix `[I_n; -I_n]`. -/
def stackedBoxMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    if k.val < n then (if k.val = j.val then 1 else 0)
    else (if k.val - n = j.val then -1 else 0)

theorem stackedBoxMatrix_def (n : ℕ) :
    stackedBoxMatrix n = Matrix.of fun k j ↦
      if k.val < n then (if k.val = j.val then 1 else 0)
      else (if k.val - n = j.val then -1 else 0) := by rfl

/-- Stacked `(2 n)`-dimensional right-hand side vector `[θ^{ub}; -θ^{lb}]` encoding
`θ^{lb} ≤ θ ≤ θ^{ub}` via `A θ ≤ b`. -/
def stackedBoxBound {n : ℕ} (lb ub : Fin n → ℝ) (k : Fin (2 * n)) : ℝ :=
  if h : k.val < n then ub ⟨k.val, h⟩ else -lb ⟨k.val - n, by omega⟩

theorem stackedBoxBound_def {n : ℕ} (lb ub : Fin n → ℝ) :
    stackedBoxBound lb ub = fun k : Fin (2 * n) ↦
      if h : k.val < n then ub ⟨k.val, h⟩ else -lb ⟨k.val - n, by omega⟩ := by rfl

@[simp]
theorem stackedBoxBound_apply {n : ℕ} (lb ub : Fin n → ℝ) (k : Fin (2 * n)) :
    stackedBoxBound lb ub k =
      if h : k.val < n then ub ⟨k.val, h⟩ else -lb ⟨k.val - n, by omega⟩ := by rfl

private theorem stackedBoxMatrix_mulVec_apply {n : ℕ} (θ : Fin n → ℝ) (k : Fin (2 * n)) :
    (stackedBoxMatrix n *ᵥ θ) k =
      if h : k.val < n then θ ⟨k.val, h⟩ else -θ ⟨k.val - n, by omega⟩ := by
  rw [stackedBoxMatrix_def, Matrix.mulVec, dotProduct]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
    · simp [hk]
    · intro j _ hj; simp [hk, show k.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single ⟨k.val - n, by omega⟩]
    · simp [hk]
    · intro j _ hj; simp [hk, show k.val - n ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact equivalence between the stacked linear inequality system
`[I_n; -I_n] θ ≤ [θ^{ub}; -θ^{lb}]` and componentwise box bounds `θ^{lb}_i ≤ θ_i ≤ θ^{ub}_i`. -/
theorem stackedBox_mulVec_le_iff {n : ℕ} (lb ub θ : Fin n → ℝ) :
    (∀ k : Fin (2 * n), (stackedBoxMatrix n *ᵥ θ) k ≤ stackedBoxBound lb ub k) ↔
      ∀ i : Fin n, lb i ≤ θ i ∧ θ i ≤ ub i := by
  constructor
  · intro hk i
    have hub := hk ⟨i.val, by omega⟩
    rw [stackedBoxMatrix_mulVec_apply, stackedBoxBound_apply] at hub
    simp only [i.isLt, ↓reduceDIte, Fin.eta] at hub
    have hlb := hk ⟨n + i.val, by omega⟩
    rw [stackedBoxMatrix_mulVec_apply, stackedBoxBound_apply] at hlb
    have hnotlt : ¬ n + i.val < n := by omega
    simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at hlb
    exact ⟨by linarith, hub⟩
  · intro hi k
    rw [stackedBoxMatrix_mulVec_apply, stackedBoxBound_apply]
    split_ifs with hk
    · exact (hi ⟨k.val, hk⟩).2
    · exact neg_le_neg (hi ⟨k.val - n, by omega⟩).1

/-- Nominal five-mass chain (`d = 5`) from the numerical case study:
`m = [1, 1, 1, 1, 2]`, `c_1 = ... = c_6 = 2`, `k_1 = ... = k_6 = 750`. -/
noncomputable def sec5NominalChain : MassSpringChain 5 where
  mass := ![1, 1, 1, 1, 2]
  damping := fun _ ↦ 2
  stiffness := fun _ ↦ 750

theorem sec5NominalChain_def :
    sec5NominalChain =
      { mass := ![1, 1, 1, 1, 2]
        damping := fun _ ↦ 2
        stiffness := fun _ ↦ 750 } := by
  rfl

/-- Nominal delayed resonator `(m_a, c_a, k_a) = (0.5, 2, 700)` from the five-mass benchmark. -/
noncomputable def sec5NominalResonator : DelayedResonator := ⟨1 / 2, 2, 700⟩

theorem sec5NominalResonator_def :
    sec5NominalResonator = { mass := 1 / 2, damping := 2, stiffness := 700 } := by rfl

/-- Nine-dimensional decision vector `θ = [m_a, c_a, k_a, k_1, k_2, k_3, k_4, k_5, k_6]ᵀ` of the
five-mass numerical case study. -/
def sec5ParamVec (R : DelayedResonator) (k : Fin 6 → ℝ) : Fin 9 → ℝ :=
  ![R.mass, R.damping, R.stiffness, k 0, k 1, k 2, k 3, k 4, k 5]

theorem sec5ParamVec_def (R : DelayedResonator) (k : Fin 6 → ℝ) :
    sec5ParamVec R k = ![R.mass, R.damping, R.stiffness, k 0, k 1, k 2, k 3, k 4, k 5] := by rfl

/-- Lower box bounds `θ^{lb} = [0.2, 1, 400, 400, 400, 400, 400, 400, 400]ᵀ` of the five-mass
case study. -/
noncomputable def sec5LowerBound : Fin 9 → ℝ := ![1 / 5, 1, 400, 400, 400, 400, 400, 400, 400]

theorem sec5LowerBound_def :
    sec5LowerBound = ![1 / 5, 1, 400, 400, 400, 400, 400, 400, 400] := by rfl

/-- Upper box bounds `θ^{ub} = [2, 10, 2000, 2000, 2000, 2000, 2000, 2000, 2000]ᵀ` of the
five-mass case study. -/
noncomputable def sec5UpperBound : Fin 9 → ℝ := ![2, 10, 2000, 2000, 2000, 2000, 2000, 2000, 2000]

theorem sec5UpperBound_def :
    sec5UpperBound = ![2, 10, 2000, 2000, 2000, 2000, 2000, 2000, 2000] := by rfl

/-- Strict physical positivity of `sec5NominalChain`. -/
theorem sec5NominalChain_isPhysicallyPositive : sec5NominalChain.IsPhysicallyPositive := by
  rw [MassSpringChain.isPhysicallyPositive_iff, sec5NominalChain_def]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Strict physical positivity of `sec5NominalResonator`. -/
theorem sec5NominalResonator_isPhysicallyPositive :
    sec5NominalResonator.IsPhysicallyPositive := by
  rw [DelayedResonator.isPhysicallyPositive_iff, sec5NominalResonator_def]; norm_num

/-- The nominal five-mass decision vector `θ⁰` satisfies all 18 stacked box inequalities
`[I_9; -I_9] θ⁰ ≤ [θ^{ub}; -θ^{lb}]`. -/
theorem sec5Nominal_mem_box :
    let θ0 := sec5ParamVec sec5NominalResonator sec5NominalChain.stiffness
    ∀ k : Fin 18,
      (stackedBoxMatrix 9 *ᵥ θ0) k ≤ stackedBoxBound sec5LowerBound sec5UpperBound k := by
  intro θ0
  exact (stackedBox_mulVec_le_iff sec5LowerBound sec5UpperBound θ0).mpr fun i ↦ by
    fin_cases i <;>
      norm_num [θ0, sec5ParamVec_def, sec5NominalResonator_def, sec5NominalChain_def,
        sec5LowerBound_def, sec5UpperBound_def]

/-! ### Three-Mass State-Space Reindexing and Constructive Joint Feasibility -/

/-- Explicit coordinate bijection `DdaeDiffIdx 3 ≃ Fin 8` ordering the 8 differential states as
`(x₀, x₁, x₂, x'₀, x'₁, x'₂, x_a, x'_a)`. -/
def ddaeDiffIdxThreeEquivFin8 : DdaeDiffIdx 3 ≃ Fin 8 where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr i) => ⟨i.val + 3, by omega⟩
    | Sum.inr k => ⟨k.val + 6, by omega⟩
  invFun idx :=
    if h1 : idx.val < 3 then Sum.inl (Sum.inl ⟨idx.val, h1⟩)
    else if h2 : idx.val < 6 then Sum.inl (Sum.inr ⟨idx.val - 3, by omega⟩)
    else Sum.inr ⟨idx.val - 6, by omega⟩
  left_inv := by
    rintro ((i | i) | k)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases k <;> rfl
  right_inv idx := by fin_cases idx <;> rfl

theorem ddaeDiffIdxThreeEquivFin8_apply (idx : DdaeDiffIdx 3) :
    ddaeDiffIdxThreeEquivFin8 idx =
      match idx with
      | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
      | Sum.inl (Sum.inr i) => ⟨i.val + 3, by omega⟩
      | Sum.inr k => ⟨k.val + 6, by omega⟩ := by rfl

/-- Explicit `8 × 8` reindexed form of `closedLoopDiffMatrixA (-1) P R 0` for any 3-mass chain `P`
and delayed resonator `R`. -/
theorem closedLoopDiffMatrixA_threeMass_reindex (P : MassSpringChain 3) (R : DelayedResonator) :
    Matrix.reindex ddaeDiffIdxThreeEquivFin8 ddaeDiffIdxThreeEquivFin8
        (closedLoopDiffMatrixA (-1) P R 0) =
      Matrix.of fun i j : Fin 8 ↦
        match i.val with
        | 0 => if j.val = 3 then 1 else 0
        | 1 => if j.val = 4 then 1 else 0
        | 2 => if j.val = 5 then 1 else 0
        | 3 =>
          match j.val with
          | 0 => -(P.stiffness 0 + P.stiffness 1 + R.stiffness) / P.mass 0
          | 1 => P.stiffness 1 / P.mass 0
          | 3 => -(P.damping 0 + P.damping 1 + R.damping) / P.mass 0
          | 4 => P.damping 1 / P.mass 0
          | 6 => R.stiffness / P.mass 0
          | 7 => R.damping / P.mass 0
          | _ => 0
        | 4 =>
          match j.val with
          | 0 => P.stiffness 1 / P.mass 1
          | 1 => -(P.stiffness 1 + P.stiffness 2) / P.mass 1
          | 2 => P.stiffness 2 / P.mass 1
          | 3 => P.damping 1 / P.mass 1
          | 4 => -(P.damping 1 + P.damping 2) / P.mass 1
          | 5 => P.damping 2 / P.mass 1
          | _ => 0
        | 5 =>
          match j.val with
          | 1 => P.stiffness 2 / P.mass 2
          | 2 => -(P.stiffness 2 + P.stiffness 3) / P.mass 2
          | 4 => P.damping 2 / P.mass 2
          | 5 => -(P.damping 2 + P.damping 3) / P.mass 2
          | _ => 0
        | 6 => if j.val = 7 then 1 else 0
        | 7 =>
          match j.val with
          | 0 => R.stiffness / R.mass
          | 3 => R.damping / R.mass
          | 6 => -R.stiffness / R.mass
          | 7 => -R.damping / R.mass
          | _ => 0
        | _ => 0 := by
  ext i j
  obtain ⟨r, rfl⟩ := ddaeDiffIdxThreeEquivFin8.surjective i
  obtain ⟨c, rfl⟩ := ddaeDiffIdxThreeEquivFin8.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rcases r with ((r | r) | r)
  · fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixA_def]
  · (fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixA_def,
        MassSpringChain.stiffnessMatrix_apply, MassSpringChain.dampingMatrix_apply,
        chainTridiagonal_apply, absorberInput_apply, ddaeFaCoeff0_def]) <;> ring
  · (fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixA_def, ddaeFaCoeff0_def]) <;>
      ring

/-- Explicit `8 × 8` reindexed form of `closedLoopDiffMatrixB (-1) P R 0 g` for any 3-mass chain
`P`, delayed resonator `R`, and feedback gain `g`. -/
theorem closedLoopDiffMatrixB_threeMass_reindex
    (P : MassSpringChain 3) (R : DelayedResonator) (g : ℝ) :
    Matrix.reindex ddaeDiffIdxThreeEquivFin8 ddaeDiffIdxThreeEquivFin8
        (closedLoopDiffMatrixB (-1) P R 0 g) =
      Matrix.of fun i j : Fin 8 ↦
        match i.val with
        | 3 => if j.val = 6 then -g / P.mass 0 else 0
        | 7 => if j.val = 6 then g / R.mass else 0
        | _ => 0 := by
  ext i j
  obtain ⟨r, rfl⟩ := ddaeDiffIdxThreeEquivFin8.surjective i
  obtain ⟨c, rfl⟩ := ddaeDiffIdxThreeEquivFin8.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rcases r with ((r | r) | r)
  · fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixB_def]
  · (fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixB_def, absorberInput_apply]);
      ring
  · (fin_cases r <;> rcases c with ((c | c) | c) <;> fin_cases c <;>
      simp [ddaeDiffIdxThreeEquivFin8_apply, closedLoopDiffMatrixB_def]);
      ring

/-- Full 14-dimensional structural parameter vector
`[m_1, m_2, m_3, c_1, c_2, c_3, c_4, k_1, k_2, k_3, k_4, m_a, c_a, k_a]ᵀ` of a 3-mass chain and
delayed resonator. -/
def threeMassParamVec (θ : MassSpringChain 3 × DelayedResonator) : Fin 14 → ℝ :=
  ![θ.1.mass 0, θ.1.mass 1, θ.1.mass 2,
    θ.1.damping 0, θ.1.damping 1, θ.1.damping 2, θ.1.damping 3,
    θ.1.stiffness 0, θ.1.stiffness 1, θ.1.stiffness 2, θ.1.stiffness 3,
    θ.2.mass, θ.2.damping, θ.2.stiffness]

theorem threeMassParamVec_def (θ : MassSpringChain 3 × DelayedResonator) :
    threeMassParamVec θ =
      ![θ.1.mass 0, θ.1.mass 1, θ.1.mass 2,
        θ.1.damping 0, θ.1.damping 1, θ.1.damping 2, θ.1.damping 3,
        θ.1.stiffness 0, θ.1.stiffness 1, θ.1.stiffness 2, θ.1.stiffness 3,
        θ.2.mass, θ.2.damping, θ.2.stiffness] := by rfl

/-- Combined `30 × 14` linear inequality matrix encoding positive box bounds `[1/10, 20]` on all
14 structural parameters (rows `0..27`), the 20% absorber mass budget `5 m_a ≤ m_1 + m_2 + m_3`
(row `28`), and `m_a ≤ m_1` (row `29`). -/
def threeMassConstraintMatrix : Matrix (Fin 30) (Fin 14) ℝ :=
  Matrix.of fun k j ↦
    if hk : k.val < 28 then stackedBoxMatrix 14 ⟨k.val, hk⟩ j
    else if k.val = 28 then
      if j.val = 11 then 5 else if j.val < 3 then -1 else 0
    else
      if j.val = 11 then 1 else if j.val = 0 then -1 else 0

theorem threeMassConstraintMatrix_def :
    threeMassConstraintMatrix = Matrix.of fun k j ↦
      if hk : k.val < 28 then stackedBoxMatrix 14 ⟨k.val, hk⟩ j
      else if k.val = 28 then
        if j.val = 11 then 5 else if j.val < 3 then -1 else 0
      else
        if j.val = 11 then 1 else if j.val = 0 then -1 else 0 := by rfl

/-- Right-hand side vector `b : Fin 30 → ℝ` pairing `[1/10, 20]` box bounds on rows `0..27` with
`0` on the mass-ratio rows `28` and `29`. -/
noncomputable def threeMassConstraintBound (k : Fin 30) : ℝ :=
  if hk : k.val < 28 then stackedBoxBound (fun _ : Fin 14 ↦ 1 / 10) (fun _ ↦ 20) ⟨k.val, hk⟩
  else 0

theorem threeMassConstraintBound_def :
    threeMassConstraintBound = fun k : Fin 30 ↦
      if hk : k.val < 28 then stackedBoxBound (fun _ : Fin 14 ↦ 1 / 10) (fun _ ↦ 20) ⟨k.val, hk⟩
      else 0 := by rfl

/-- Satisfaction of all 30 linear box and mass-budget inequalities `A *ᵥ θ ≤ b` by
`(feasibleThreeMassChain, feasibleThreeMassResonator)`. -/
theorem feasibleThreeMass_linear_constraints :
    let θ := (feasibleThreeMassChain, feasibleThreeMassResonator)
    ∀ k : Fin 30,
      (threeMassConstraintMatrix *ᵥ threeMassParamVec θ) k ≤ threeMassConstraintBound k := by
  intro θ k
  by_cases hk : k.val < 28
  · have hmul : (threeMassConstraintMatrix *ᵥ threeMassParamVec θ) k =
        (stackedBoxMatrix 14 *ᵥ threeMassParamVec θ) ⟨k.val, hk⟩ := by
      simp [threeMassConstraintMatrix_def, Matrix.mulVec, dotProduct, hk]
    have hbnd : threeMassConstraintBound k =
        stackedBoxBound (fun _ : Fin 14 ↦ 1 / 10) (fun _ ↦ 20) ⟨k.val, hk⟩ := by
      simp [threeMassConstraintBound_def, hk]
    rw [hmul, hbnd]
    refine (stackedBox_mulVec_le_iff (fun _ : Fin 14 ↦ 1 / 10) (fun _ ↦ 20)
      (threeMassParamVec θ)).mpr ?_ ⟨k.val, hk⟩
    intro i; fin_cases i <;>
      norm_num [θ, threeMassParamVec_def, feasibleThreeMassChain_def,
        feasibleThreeMassResonator_def]
  · rcases (by omega : k.val = 28 ∨ k.val = 29) with hk28 | hk29
    · have hk' : k = ⟨28, by decide⟩ := Fin.ext hk28
      rw [hk']
      simp only [threeMassConstraintMatrix_def, threeMassConstraintBound_def,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ,
        Fin.isValue, threeMassParamVec_def, θ, feasibleThreeMassChain_def,
        feasibleThreeMassResonator_def]; norm_num
    · have hk' : k = ⟨29, by decide⟩ := Fin.ext hk29
      rw [hk']
      simp only [threeMassConstraintMatrix_def, threeMassConstraintBound_def,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ,
        Fin.isValue, threeMassParamVec_def, θ, feasibleThreeMassChain_def,
        feasibleThreeMassResonator_def]; norm_num

/-- At unit harmonic disturbance `f⃗_d = 1` and `ω = 1`, the absorber link energy of
`(feasibleThreeMassChain, feasibleThreeMassResonator)` satisfies the conservative durability bound
`W_{a,max} ≤ 1 / 100`. -/
theorem feasibleThreeMass_targetStageAbsorberEnergyMax_le :
    targetStageAbsorberEnergyMaxActionReaction feasibleThreeMassChain feasibleThreeMassResonator
        0 1 feasibleThreeMassOmega 1 ≤ 1 / 100 := by
  have hfa : stoppedAbsorberForce feasibleThreeMassChain 0 1 feasibleThreeMassOmega 1 =
      -(14 + 38 * Complex.I) / (30 + 85 * Complex.I) := by
    rw [threeMass_stoppedAbsorberForce feasibleThreeMassChain 1
      feasibleThreeMassChain_isPhysicallyPositive (by norm_num [feasibleThreeMassOmega_eq])]
    apply Complex.ext <;>
      norm_num [feasibleThreeMassChain_def, feasibleThreeMassOmega_eq,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [targetStageAbsorberEnergyMaxActionReaction_def]
  dsimp only
  rw [absorberLinkEnergyMax_def, hfa, feasibleThreeMass_absorberAttachmentReceptance,
    Complex.sq_norm, Complex.normSq_apply, feasibleThreeMassResonator_def,
    feasibleThreeMassOmega_eq]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem exists_feasible_noncollocated_three_mass_design_of_matrix_eq
    (hM0 : feasibleM0 =
      Matrix.reindex ddaeDiffIdxThreeEquivFin8 ddaeDiffIdxThreeEquivFin8
        (closedLoopDiffMatrixA (-1) feasibleThreeMassChain feasibleThreeMassResonator 0))
    (hM1 : feasibleM1 =
      Matrix.reindex ddaeDiffIdxThreeEquivFin8 ddaeDiffIdxThreeEquivFin8
        (closedLoopDiffMatrixB (-1) feasibleThreeMassChain feasibleThreeMassResonator 0
          feasibleGain)) :
    let P := feasibleThreeMassChain
    let R := feasibleThreeMassResonator
    let ω := feasibleThreeMassOmega
    let Q := drTransferQActionReaction P R 0 1 ω
    let gt := drMinDelayPair Q ω
    0 < gt.2 ∧
      ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 ≤
        -1 / 50 ∧
      closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 ω 1
        (Sum.inl (Sum.inl 1)) = 0 ∧
      (P, R) ∈ reducedFeasibleSetActionReaction Prod.fst Prod.snd threeMassParamVec
        threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1 (-1 / 50) (1 / 100) ∧
      (gt.1, gt.2, (P, R)) ∈ fullFeasibleSetActionReaction Prod.fst Prod.snd threeMassParamVec
        threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1 (-1 / 50) (1 / 100) := by
  intro P R ω Q gt
  have hP := feasibleThreeMassChain_isPhysicallyPositive
  have hR := feasibleThreeMassResonator_isPhysicallyPositive
  obtain ⟨hmP, _, _⟩ := (MassSpringChain.isPhysicallyPositive_iff P).mp hP
  obtain ⟨hmR, _, _⟩ := (DelayedResonator.isPhysicallyPositive_iff R).mp hR
  have hg_eq : gt.1 = feasibleGain := feasibleThreeMass_drMinDelayPair_fst
  obtain ⟨hτ_pos, hτ_lt⟩ := feasibleThreeMass_drMinDelayPair_snd_bounds
  change 0 < gt.2 at hτ_pos
  change gt.2 < 1 / 1000 at hτ_lt
  have hdet_eq : ∀ z : ℂ,
      ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 z =
        (((∏ i : Fin 3, P.mass i) * R.mass : ℝ) : ℂ) *
          (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
            (feasibleM0.map Complex.ofReal +
              Complex.exp (-z * (gt.2 : ℂ)) • feasibleM1.map Complex.ofReal)).det := fun z ↦ by
    rw [ddaeCharQuasipoly_actionReaction_eq_diff_det P R 0 gt.1 gt.2 z
      (fun i ↦ (hmP i).ne') hmR.ne']
    congr 1
    rw [← Matrix.det_reindex_self ddaeDiffIdxThreeEquivFin8]
    congr 1
    rw [hg_eq, closedLoopDiffMatrix_def, hM0, hM1]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P, R]
    · have hne : ddaeDiffIdxThreeEquivFin8.symm i ≠ ddaeDiffIdxThreeEquivFin8.symm j :=
        fun h ↦ hij (ddaeDiffIdxThreeEquivFin8.symm.injective h)
      simp [P, R, hij, hne]
  have hmass_ne : (((∏ i : Fin 3, P.mass i) * R.mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hmP i).ne') hmR.ne')
  have hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 ≤
      -1 / 50 := by
    rw [ddaeSpectralAbscissa_actionReaction_le_iff P R 0 gt.1 gt.2 (-1 / 50)
      hmP hmR hτ_pos.le (by norm_num)]
    refine ⟨?_, ?_⟩
    · obtain ⟨x₀, _, hx₀⟩ := feasible_exists_charRoot gt.2
      exact ⟨(x₀ : ℂ), by rw [hdet_eq, hx₀, mul_zero]⟩
    · intro z hz
      rw [hdet_eq, mul_eq_zero] at hz
      exact feasible_charRoot_re_le hτ_pos.le hτ_lt.le (hz.resolve_left hmass_ne)
  have hω_pos : 0 < ω := by norm_num [ω, feasibleThreeMassOmega_eq]
  have hps : (0 : Fin 3) < 1 := by decide
  have hMin : IsMinDelayRealization Q ω gt.1 gt.2 :=
    (isMinDelayRealization_iff_eq_drMinDelayPair hω_pos gt.1 gt.2).mpr rfl
  have hDR := dr_branch_imp_characteristic_eq Q hω_pos.ne' hMin.1
  obtain ⟨hxs, _, hWa_eq, _⟩ := closedLoop_actionReaction_quantities_eq_targetStage P R 1
    hP hR hω_pos hps hτ_pos.le (by norm_num : (-1 / 50 : ℝ) < 0) hα hDR
  have hWa_le := feasibleThreeMass_targetStageAbsorberEnergyMax_le
  have hred : (P, R) ∈ reducedFeasibleSetActionReaction Prod.fst Prod.snd threeMassParamVec
      threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1 (-1 / 50) (1 / 100) :=
    ⟨hP, hR, feasibleThreeMass_linear_constraints, hα, hWa_le⟩
  have hfull : (gt.1, gt.2, (P, R)) ∈ fullFeasibleSetActionReaction Prod.fst Prod.snd
      threeMassParamVec threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1
        (-1 / 50) (1 / 100) :=
    ⟨hP, hR, feasibleThreeMass_linear_constraints, hα, hWa_eq.symm ▸ hWa_le, hMin⟩
  exact ⟨hτ_pos, hα, hxs, hred, hfull⟩

/-- Constructive joint non-vacuity and feasibility theorem for the full and reduced three-mass
non-collocated delayed-resonator co-design problems: `(feasibleThreeMassChain,
feasibleThreeMassResonator)` at `ω = 1` achieves a strictly positive delay `0 < τ₀`, uniform
negative DDAE spectral abscissa `ddaeSpectralAbscissa ≤ -1 / 50`, closed-loop target suppression
`x⃗₁ = 0`, all 30 linear box and absorber-mass constraints, absorber link durability
`W_{a,max} ≤ 1 / 100`, and membership in both `reducedFeasibleSetActionReaction` and
`fullFeasibleSetActionReaction`. -/
theorem exists_feasible_noncollocated_three_mass_design :
    let P := feasibleThreeMassChain
    let R := feasibleThreeMassResonator
    let ω := feasibleThreeMassOmega
    let Q := drTransferQActionReaction P R 0 1 ω
    let gt := drMinDelayPair Q ω
    0 < gt.2 ∧
      ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 ≤
        -1 / 50 ∧
      closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R 0) (ddaeA1 gt.1) gt.2 ω 1
        (Sum.inl (Sum.inl 1)) = 0 ∧
      (P, R) ∈ reducedFeasibleSetActionReaction Prod.fst Prod.snd threeMassParamVec
        threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1 (-1 / 50) (1 / 100) ∧
      (gt.1, gt.2, (P, R)) ∈ fullFeasibleSetActionReaction Prod.fst Prod.snd threeMassParamVec
        threeMassConstraintMatrix threeMassConstraintBound 0 1 ω 1 (-1 / 50) (1 / 100) :=
  exists_feasible_noncollocated_three_mass_design_of_matrix_eq
    (feasibleM0_def.trans (closedLoopDiffMatrixA_threeMass_reindex _ _).symm)
    (feasibleM1_def.trans (closedLoopDiffMatrixB_threeMass_reindex _ _ _).symm)

end Papers.arxiv_2505_23608
