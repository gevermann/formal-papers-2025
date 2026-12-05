module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.BendersDecomposition.AroSubproblemDuality
public import Papers.arxiv_2503_17839.RobustStochasticModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ARO Worst-Case Dual Merge and ARSO Coupled Scenario Dual Subproblem

Formalization of unconditional ARO dual feasibility, the Eq. (13) `max-min` to joint `max` merge
for `aroLpRecourse`, probability-scaled scenario duality for the coupled Adaptive Robust Stochastic
Optimization (ARSO) dual subproblem (Eq. (18) and Appendix C `\label{appendix:dspARSO}`), and a
strict separation proof showing Algorithm 2's independent per-scenario dual subproblems strictly
overestimate coupled `arsoLpRecourse`.

## Main declarations

- **ARO dual feasibility and Eq. (13) merge**: `exists_aroDualFeasible`,
  `aroLpRecourse_eq_sSup_dualObj`.
- **Probability-scaled scenario carrier and ARSO duals**: `DistributionGrid.withScaledScenario`
  (with field-wise `@[simp]` lemmas), `ArsoDualFeasible`, `arsoDualObj`,
  `exists_arsoDualFeasible`.
- **ARSO fixed-load duality and Eq. (18) / Appendix C merge**: `arso_fixedLoad_weak_duality`,
  `arso_fixedLoad_strong_duality`, `arsoLpRecourse_eq_sSup_dualObj`.
- **Coupled vs. literal Algorithm 2 independent subproblems**:
  `literalArsoIndependentSubproblemVal`, `arsoLpRecourse_le_literalIndependent`,
  `exists_arsoLpRecourse_lt_literalIndependent`.

## Source correspondence

Corresponds to Section 5.1, Section 5.2, and Appendix C of
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

Algorithm 2 evaluates an independent `DSP` inside its scenario
loop `for s ∈ S`, yielding `literalArsoIndependentSubproblemVal` rather than the coupled
uncertainty-first objective `arsoLpRecourse` of Eq. (9) and Appendix C. We prove
`arsoLpRecourse ≤ literalArsoIndependentSubproblemVal` in general and construct a concrete strict
gap `15 < 20`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### 1. Unconditional ARO Dual Feasibility and Worst-Case Merge -/

section AroDualMerge

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Every `DistributionGrid` unconditionally admits a feasible `AroDualVars`, constructed with
zero nodal/branch multipliers and `min 0 cost` upper-bound multipliers. -/
theorem exists_aroDualFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) :
    ∃ μ : AroDualVars B L T R, AroDualFeasible G μ := by
  refine ⟨{
    a := 0, b := 0, c := 0, d := 0, e := 0,
    f := fun i t ↦ min 0 (G.gridPrice i t),
    gMin := 0, gMax := 0, hMin := 0, hMax := 0,
    iDual := fun _ _ ↦ min 0 G.pvOpCost,
    j := 0, kMin := 0, kMax := 0, lDual := 0,
    mDual := fun _ _ ↦ min 0 G.batOpCost,
    nMin := 0, nMax := 0 }, ?_⟩
  rw [aroDualFeasible_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ min_le_left _ _, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ min_le_left _ _, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ min_le_left _ _, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by split_ifs <;> simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma slotOpCost_upper_bound [Fintype L] [DecidableEq B]
    {G' : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    {w : B → Fin T → ℝ} (hy : IsContinuousDispatchFeasible G' x y) (hyw : y.w = w)
    {pvAbs : Fin T → ℝ} (hpv : ∀ t, |G'.pvAvail t| ≤ pvAbs t) (i : B) (t : Fin T) :
    slotOpCost G' y i t ≤
      max 0 (G'.gridPrice i t) * G'.genPmax i +
      max 0 G'.pvOpCost * (pvAbs t * |x.gammaPv i|) +
      max 0 G'.batOpCost * max 0 (G'.maxBatPower * (1 - w i t) -
        G'.maxBatPower * (1 - x.nuBat i)) := by
  rw [isContinuousDispatchFeasible_iff] at hy
  rcases hy with ⟨_, _, hpg, _, _, _, _, _, _, hpvLim, _, _, _, _, hds, _, hpg0, hpv0, _, hds0, _,
    _⟩
  rw [slotOpCost_apply]
  have h1 : G'.gridPrice i t * y.pg i t ≤ max 0 (G'.gridPrice i t) * G'.genPmax i := by
    rcases le_total 0 (G'.gridPrice i t) with hc | hc
    · rw [max_eq_right hc]
      exact mul_le_mul_of_nonneg_left (hpg i t) hc
    · rw [max_eq_left hc, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hc (hpg0 i t)
  have h2 : G'.pvOpCost * y.pv i t ≤ max 0 G'.pvOpCost * (pvAbs t * |x.gammaPv i|) := by
    have hpvLe : y.pv i t ≤ pvAbs t * |x.gammaPv i| := by
      have hga : G'.pvAvail t * x.gammaPv i ≤ pvAbs t * |x.gammaPv i| :=
        (le_abs_self _).trans ((abs_mul (G'.pvAvail t) (x.gammaPv i)).symm ▸
          mul_le_mul (hpv t) (le_refl _) (abs_nonneg _) ((abs_nonneg _).trans (hpv t)))
      exact (hpvLim i t).trans hga
    rcases le_total 0 G'.pvOpCost with hc | hc
    · rw [max_eq_right hc]; exact mul_le_mul_of_nonneg_left hpvLe hc
    · rw [max_eq_left hc, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg hc (hpv0 i t)
  have h3 : G'.batOpCost * y.ds i t ≤ max 0 G'.batOpCost *
      max 0 (G'.maxBatPower * (1 - w i t) - G'.maxBatPower * (1 - x.nuBat i)) := by
    have hdsLe : y.ds i t ≤
        max 0 (G'.maxBatPower * (1 - w i t) - G'.maxBatPower * (1 - x.nuBat i)) := by
      have h := hds i t; rw [hyw] at h; exact h.trans (le_max_right _ _)
    rcases le_total 0 G'.batOpCost with hc | hc
    · rw [max_eq_right hc]; exact mul_le_mul_of_nonneg_left hdsLe hc
    · rw [max_eq_left hc, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg hc (hds0 i t)
  exact add_le_add (add_le_add h1 h2) h3

lemma bddAbove_aroLpRecourse_image [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    BddAbove ((fun u : UncertaintyPoint B T ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) ''
      decomposedBudgetedSet U βpl βpv) := by
  let pvAbs : Fin T → ℝ := fun t ↦ max |U.nomPV t| (U.nomPV t + U.devPV t)
  let hi : ℝ := max 0 (∑ i : B, ∑ t : Fin T, (max 0 (G.gridPrice i t) * G.genPmax i +
    max 0 G.pvOpCost * (pvAbs t * |x.gammaPv i|) +
    max 0 G.batOpCost * max 0 (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i))))
  refine ⟨hi, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases hNe : { y : DispatchSchedule B L T |
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w }.Nonempty
  · obtain ⟨y, hy, hyw⟩ := hNe
    have hpv : ∀ t, |(G.withLoadsAndPv u.pl u.pv).pvAvail t| ≤ pvAbs t := fun t ↦ by
      rw [DistributionGrid.withLoadsAndPv_pvAvail]
      rw [mem_decomposedBudgetedSet_iff, mem_decomposedPvSet_iff] at hu
      rw [abs_of_nonneg (hu.2.1 t)]
      exact (by linarith [(abs_le.mp (hu.2.2.1 t)).2] : u.pv t ≤ U.nomPV t + U.devPV t).trans
        (le_max_right _ _)
    have hCost : totalOpCost (G.withLoadsAndPv u.pl u.pv) y ≤ hi := by
      rw [totalOpCost_eq]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_)
        (le_max_right _ _)
      have hSlot := slotOpCost_upper_bound hy hyw hpv i t
      simpa only [DistributionGrid.withLoadsAndPv_gridPrice,
        DistributionGrid.withLoadsAndPv_genPmax, DistributionGrid.withLoadsAndPv_pvOpCost,
        DistributionGrid.withLoadsAndPv_batOpCost, DistributionGrid.withLoadsAndPv_maxBatPower]
        using hSlot
    exact (lpRecourse_le (bddBelow_lpRecourse_set _ x w) hy hyw).trans hCost
  · have hEmpty : { z : ℝ | ∃ y,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧
        y.w = w ∧ totalOpCost (G.withLoadsAndPv u.pl u.pv) y = z } = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, hyw, _⟩; exact hNe ⟨y, hy, hyw⟩
    dsimp only
    rw [lpRecourse_eq, hEmpty, Real.sInf_empty]
    exact le_max_left _ _

/-- Eq. (13) worst-case merge for continuous-relaxation ARO recourse: minimizing over dispatch
under the worst-case realization in `decomposedBudgetedSet` equals jointly maximizing the dual
objective `aroDualObj` over uncertainty realizations and feasible dual multipliers. -/
theorem aroLpRecourse_eq_sSup_dualObj [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (hP : ∀ u ∈ decomposedBudgetedSet U βpl βpv,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w) :
    aroLpRecourse G U βpl βpv x w =
      sSup ((fun p : UncertaintyPoint B T × AroDualVars B L T R ↦
        aroDualObj G x w p.1 p.2) ''
          (decomposedBudgetedSet U βpl βpv ×ˢ {μ | AroDualFeasible G μ})) := by
  let Uset := decomposedBudgetedSet U βpl βpv
  let Dset : Set (AroDualVars B L T R) := {μ | AroDualFeasible G μ}
  have hDne : Dset.Nonempty := exists_aroDualFeasible G
  have hBddU := bddAbove_aroLpRecourse_image G U βpl βpv x w
  obtain ⟨hi, hhi⟩ := hBddU
  have hWeakPair : ∀ p ∈ Uset ×ˢ Dset,
      aroDualObj G x w p.1 p.2 ≤ lpRecourse (G.withLoadsAndPv p.1.pl p.1.pv) x w := by
    rintro ⟨u, μ⟩ ⟨hu, hμ⟩
    exact le_lpRecourse (hP u hu) fun y hy hyw ↦ aro_single_weak_duality G x w u y μ hy hyw hμ
  have hBddPair : BddAbove ((fun p : UncertaintyPoint B T × AroDualVars B L T R ↦
      aroDualObj G x w p.1 p.2) '' (Uset ×ˢ Dset)) :=
    ⟨hi, by
      rintro _ ⟨p, hp, rfl⟩
      exact (hWeakPair p hp).trans (hhi ⟨p.1, hp.1, rfl⟩)⟩
  by_cases hUne : Uset.Nonempty
  · rw [aroLpRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hUne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have hEq := (aro_single_strong_duality G x w u (hP u hu) hDne).1
      have hRecEq : lpRecourse (G.withLoadsAndPv u.pl u.pv) x w =
          sSup ((aroDualObj G x w u ·) '' Dset) := by
        rw [lpRecourse_eq]; exact hEq
      rw [hRecEq]
      refine csSup_le (hDne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact le_csSup hBddPair ⟨(u, μ), ⟨hu, hμ⟩, rfl⟩
    · refine csSup_le ((hUne.prod hDne).image _) ?_
      rintro _ ⟨⟨u, μ⟩, ⟨hu, hμ⟩, rfl⟩
      exact (hWeakPair (u, μ) ⟨hu, hμ⟩).trans (le_csSup ⟨hi, hhi⟩ ⟨u, hu, rfl⟩)
  · have hUempty : Uset = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
    simp [aroLpRecourse_apply, Uset, hUempty]

end AroDualMerge

/-! ### 2. Probability-Scaled Scenario Carrier and ARSO Dual Duality -/

section ArsoDualDefs

variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Scenario-scaled grid for scenario `s` of `sc`, keeping `loadQ := sc.loadQ s` and
`pvAvail := sc.pvAvail s` while scaling all operational cost coefficients (`gridPrice`, `pvOpCost`,
`batOpCost`) by the scenario probability weight `sc.prob s`. -/
def DistributionGrid.withScaledScenario (G : DistributionGrid B L T R)
    (sc : ScenarioEnsemble B S T) (s : S) : DistributionGrid B L T R :=
  { G with
    loadQ := sc.loadQ s
    pvAvail := sc.pvAvail s
    gridPrice := fun i t ↦ sc.prob s * sc.gridPrice s i t
    pvOpCost := sc.prob s * G.pvOpCost
    batOpCost := sc.prob s * G.batOpCost }

theorem DistributionGrid.withScaledScenario_def (G : DistributionGrid B L T R)
    (sc : ScenarioEnsemble B S T) (s : S) :
    G.withScaledScenario sc s = { G with
      loadQ := sc.loadQ s, pvAvail := sc.pvAvail s,
      gridPrice := fun i t ↦ sc.prob s * sc.gridPrice s i t,
      pvOpCost := sc.prob s * G.pvOpCost, batOpCost := sc.prob s * G.batOpCost } := rfl

namespace DistributionGrid
section ScaledScenarioSimp
variable (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
@[simp] theorem withScaledScenario_fromBus :
    (G.withScaledScenario sc s).fromBus = G.fromBus := rfl
@[simp] theorem withScaledScenario_toBus :
    (G.withScaledScenario sc s).toBus = G.toBus := rfl
@[simp] theorem withScaledScenario_lineRes :
    (G.withScaledScenario sc s).lineRes = G.lineRes := rfl
@[simp] theorem withScaledScenario_lineReact :
    (G.withScaledScenario sc s).lineReact = G.lineReact := rfl
@[simp] theorem withScaledScenario_thermA :
    (G.withScaledScenario sc s).thermA = G.thermA := rfl
@[simp] theorem withScaledScenario_thermB :
    (G.withScaledScenario sc s).thermB = G.thermB := rfl
@[simp] theorem withScaledScenario_thermC :
    (G.withScaledScenario sc s).thermC = G.thermC := rfl
@[simp] theorem withScaledScenario_lineSmax :
    (G.withScaledScenario sc s).lineSmax = G.lineSmax := rfl
@[simp] theorem withScaledScenario_loadP :
    (G.withScaledScenario sc s).loadP = G.loadP := rfl
@[simp] theorem withScaledScenario_loadQ :
    (G.withScaledScenario sc s).loadQ = sc.loadQ s := rfl
@[simp] theorem withScaledScenario_genPmax :
    (G.withScaledScenario sc s).genPmax = G.genPmax := rfl
@[simp] theorem withScaledScenario_genQmin :
    (G.withScaledScenario sc s).genQmin = G.genQmin := rfl
@[simp] theorem withScaledScenario_genQmax :
    (G.withScaledScenario sc s).genQmax = G.genQmax := rfl
@[simp] theorem withScaledScenario_voltMin :
    (G.withScaledScenario sc s).voltMin = G.voltMin := rfl
@[simp] theorem withScaledScenario_voltMax :
    (G.withScaledScenario sc s).voltMax = G.voltMax := rfl
@[simp] theorem withScaledScenario_angleMin :
    (G.withScaledScenario sc s).angleMin = G.angleMin := rfl
@[simp] theorem withScaledScenario_angleMax :
    (G.withScaledScenario sc s).angleMax = G.angleMax := rfl
@[simp] theorem withScaledScenario_pvAvail :
    (G.withScaledScenario sc s).pvAvail = sc.pvAvail s := rfl
@[simp] theorem withScaledScenario_socMin :
    (G.withScaledScenario sc s).socMin = G.socMin := rfl
@[simp] theorem withScaledScenario_socMax :
    (G.withScaledScenario sc s).socMax = G.socMax := rfl
@[simp] theorem withScaledScenario_socInit :
    (G.withScaledScenario sc s).socInit = G.socInit := rfl
@[simp] theorem withScaledScenario_effCh :
    (G.withScaledScenario sc s).effCh = G.effCh := rfl
@[simp] theorem withScaledScenario_effDs :
    (G.withScaledScenario sc s).effDs = G.effDs := rfl
@[simp] theorem withScaledScenario_maxBatPower :
    (G.withScaledScenario sc s).maxBatPower = G.maxBatPower := rfl
@[simp] theorem withScaledScenario_deltaT :
    (G.withScaledScenario sc s).deltaT = G.deltaT := rfl
@[simp] theorem withScaledScenario_capMin :
    (G.withScaledScenario sc s).capMin = G.capMin := rfl
@[simp] theorem withScaledScenario_capMax :
    (G.withScaledScenario sc s).capMax = G.capMax := rfl
@[simp] theorem withScaledScenario_maxPvCount :
    (G.withScaledScenario sc s).maxPvCount = G.maxPvCount := rfl
@[simp] theorem withScaledScenario_maxBatCount :
    (G.withScaledScenario sc s).maxBatCount = G.maxBatCount := rfl
@[simp] theorem withScaledScenario_pvMargCost :
    (G.withScaledScenario sc s).pvMargCost = G.pvMargCost := rfl
@[simp] theorem withScaledScenario_pvInstCost :
    (G.withScaledScenario sc s).pvInstCost = G.pvInstCost := rfl
@[simp] theorem withScaledScenario_batMargCost :
    (G.withScaledScenario sc s).batMargCost = G.batMargCost := rfl
@[simp] theorem withScaledScenario_batInstCost :
    (G.withScaledScenario sc s).batInstCost = G.batInstCost := rfl
@[simp] theorem withScaledScenario_gridPrice :
    (G.withScaledScenario sc s).gridPrice = fun i t ↦ sc.prob s * sc.gridPrice s i t := rfl
@[simp] theorem withScaledScenario_pvOpCost :
    (G.withScaledScenario sc s).pvOpCost = sc.prob s * G.pvOpCost := rfl
@[simp] theorem withScaledScenario_batOpCost :
    (G.withScaledScenario sc s).batOpCost = sc.prob s * G.batOpCost := rfl
end ScaledScenarioSimp
end DistributionGrid

/-- Dual feasibility for the continuous-relaxation ARSO operational subproblem: each scenario's
multiplier vector `μ s` is dual feasible for the probability-scaled scenario grid
`G.withScaledScenario sc s`. -/
def ArsoDualFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (μ : S → AroDualVars B L T R) : Prop :=
  ∀ s : S, AroDualFeasible (G.withScaledScenario sc s) (μ s)

theorem arsoDualFeasible_def [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (μ : S → AroDualVars B L T R) :
    ArsoDualFeasible G sc μ = ∀ s : S, AroDualFeasible (G.withScaledScenario sc s) (μ s) := rfl

@[simp, grind =]
theorem arsoDualFeasible_iff [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (μ : S → AroDualVars B L T R) :
    ArsoDualFeasible G sc μ ↔ ∀ s : S, AroDualFeasible (G.withScaledScenario sc s) (μ s) := Iff.rfl

/-- Total dual objective of the coupled continuous-relaxation ARSO operational subproblem at
investment `x`, scenario-indexed charging-mode indicators `w : S → B → Fin T → ℝ`, active load
profile `pl`, and scenario multipliers `μ`. -/
def arsoDualObj [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) : ℝ :=
  ∑ s : S, aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ (μ s)

theorem arsoDualObj_def [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) :
    arsoDualObj G sc x w pl μ =
      ∑ s : S, aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ (μ s) :=
  rfl

@[simp, grind =]
theorem arsoDualObj_apply [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) :
    arsoDualObj G sc x w pl μ =
      ∑ s : S, aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ (μ s) :=
  rfl

/-- Unconditional dual feasibility for the coupled ARSO operational subproblem. -/
theorem exists_arsoDualFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) :
    ∃ μ : S → AroDualVars B L T R, ArsoDualFeasible G sc μ := by
  have h : ∀ s : S, ∃ ν : AroDualVars B L T R,
      AroDualFeasible (G.withScaledScenario sc s) ν :=
    fun s ↦ exists_aroDualFeasible (G.withScaledScenario sc s)
  choose μ hμ using h
  exact ⟨μ, hμ⟩

private lemma isContinuousDispatchFeasible_scaled_iff [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (pl : B → Fin T → ℝ) (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    IsContinuousDispatchFeasible ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s))
      x y ↔ IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y := by
  simp only [isContinuousDispatchFeasible_iff,
    DistributionGrid.withLoadsAndPv_lineRes, DistributionGrid.withLoadsAndPv_lineReact,
    DistributionGrid.withLoadsAndPv_thermA, DistributionGrid.withLoadsAndPv_thermB,
    DistributionGrid.withLoadsAndPv_thermC, DistributionGrid.withLoadsAndPv_lineSmax,
    DistributionGrid.withLoadsAndPv_loadP, DistributionGrid.withLoadsAndPv_loadQ,
    DistributionGrid.withLoadsAndPv_genPmax, DistributionGrid.withLoadsAndPv_genQmin,
    DistributionGrid.withLoadsAndPv_genQmax, DistributionGrid.withLoadsAndPv_voltMin,
    DistributionGrid.withLoadsAndPv_voltMax, DistributionGrid.withLoadsAndPv_angleMin,
    DistributionGrid.withLoadsAndPv_angleMax, DistributionGrid.withLoadsAndPv_pvAvail,
    DistributionGrid.withLoadsAndPv_socMin, DistributionGrid.withLoadsAndPv_socMax,
    DistributionGrid.withLoadsAndPv_socInit, DistributionGrid.withLoadsAndPv_effCh,
    DistributionGrid.withLoadsAndPv_effDs, DistributionGrid.withLoadsAndPv_maxBatPower,
    DistributionGrid.withLoadsAndPv_deltaT,
    DistributionGrid.withScaledScenario_lineRes, DistributionGrid.withScaledScenario_lineReact,
    DistributionGrid.withScaledScenario_thermA, DistributionGrid.withScaledScenario_thermB,
    DistributionGrid.withScaledScenario_thermC, DistributionGrid.withScaledScenario_lineSmax,
    DistributionGrid.withScaledScenario_loadQ, DistributionGrid.withScaledScenario_genPmax,
    DistributionGrid.withScaledScenario_genQmin, DistributionGrid.withScaledScenario_genQmax,
    DistributionGrid.withScaledScenario_voltMin, DistributionGrid.withScaledScenario_voltMax,
    DistributionGrid.withScaledScenario_angleMin, DistributionGrid.withScaledScenario_angleMax,
    DistributionGrid.withScaledScenario_socMin, DistributionGrid.withScaledScenario_socMax,
    DistributionGrid.withScaledScenario_socInit, DistributionGrid.withScaledScenario_effCh,
    DistributionGrid.withScaledScenario_effDs, DistributionGrid.withScaledScenario_maxBatPower,
    DistributionGrid.withScaledScenario_deltaT,
    DistributionGrid.withLoadAndScenarioPv_lineRes,
    DistributionGrid.withLoadAndScenarioPv_lineReact,
    DistributionGrid.withLoadAndScenarioPv_thermA, DistributionGrid.withLoadAndScenarioPv_thermB,
    DistributionGrid.withLoadAndScenarioPv_thermC, DistributionGrid.withLoadAndScenarioPv_lineSmax,
    DistributionGrid.withLoadAndScenarioPv_loadP, DistributionGrid.withLoadAndScenarioPv_loadQ,
    DistributionGrid.withLoadAndScenarioPv_genPmax, DistributionGrid.withLoadAndScenarioPv_genQmin,
    DistributionGrid.withLoadAndScenarioPv_genQmax, DistributionGrid.withLoadAndScenarioPv_voltMin,
    DistributionGrid.withLoadAndScenarioPv_voltMax, DistributionGrid.withLoadAndScenarioPv_angleMin,
    DistributionGrid.withLoadAndScenarioPv_angleMax, DistributionGrid.withLoadAndScenarioPv_pvAvail,
    DistributionGrid.withLoadAndScenarioPv_socMin, DistributionGrid.withLoadAndScenarioPv_socMax,
    DistributionGrid.withLoadAndScenarioPv_socInit, DistributionGrid.withLoadAndScenarioPv_effCh,
    DistributionGrid.withLoadAndScenarioPv_effDs,
    DistributionGrid.withLoadAndScenarioPv_maxBatPower,
    DistributionGrid.withLoadAndScenarioPv_deltaT, netActiveInj_apply, netReactiveInj_apply]
  have h1 : ∀ i t,
      (∑ l : L with ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)).fromBus l = i,
          y.lineP l t) -
        (∑ l : L with ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)).toBus l = i,
          y.lineP l t) =
      (∑ l : L with (G.withLoadAndScenarioPv pl sc s).fromBus l = i, y.lineP l t) -
        (∑ l : L with (G.withLoadAndScenarioPv pl sc s).toBus l = i, y.lineP l t) := fun i t ↦ by
    congr 1
  have h2 : ∀ i t,
      (∑ l : L with ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)).fromBus l = i,
          y.lineQ l t) -
        (∑ l : L with ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)).toBus l = i,
          y.lineQ l t) =
      (∑ l : L with (G.withLoadAndScenarioPv pl sc s).fromBus l = i, y.lineQ l t) -
        (∑ l : L with (G.withLoadAndScenarioPv pl sc s).toBus l = i, y.lineQ l t) := fun i t ↦ by
    congr 1
  simp_rw [h1, h2, DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus,
    DistributionGrid.withScaledScenario_fromBus, DistributionGrid.withScaledScenario_toBus,
    DistributionGrid.withLoadAndScenarioPv_fromBus, DistributionGrid.withLoadAndScenarioPv_toBus]

private lemma aroDualObj_scaled_eq [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (x : InvestmentPlan B) (w pl : B → Fin T → ℝ) (ν : AroDualVars B L T R) :
    aroDualObj (G.withScaledScenario sc s) x w ⟨pl, sc.pvAvail s⟩ ν =
      aroDualObj (G.withLoadAndScenarioPv pl sc s) x w ⟨pl, sc.pvAvail s⟩ ν :=
  rfl

private lemma totalOpCost_scaled_eq [Fintype B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (pl : B → Fin T → ℝ) (y : DispatchSchedule B L T) :
    totalOpCost ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) y =
      sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) y := by
  simp only [totalOpCost_eq, slotOpCost_apply,
    DistributionGrid.withLoadsAndPv_gridPrice, DistributionGrid.withLoadsAndPv_pvOpCost,
    DistributionGrid.withLoadsAndPv_batOpCost,
    DistributionGrid.withScaledScenario_gridPrice, DistributionGrid.withScaledScenario_pvOpCost,
    DistributionGrid.withScaledScenario_batOpCost,
    DistributionGrid.withLoadAndScenarioPv_gridPrice,
    DistributionGrid.withLoadAndScenarioPv_pvOpCost,
    DistributionGrid.withLoadAndScenarioPv_batOpCost]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Scenario-wise weak duality for ARSO with probability-scaled scenario multipliers: each
`aroDualObj` term bounds `sc.prob s * totalOpCost` on every feasible scenario dispatch schedule
with `y.w = w`. -/
theorem arso_scenario_weak_duality [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (x : InvestmentPlan B) (w pl : B → Fin T → ℝ) (y : DispatchSchedule B L T)
    (ν : AroDualVars B L T R)
    (hy : IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y) (hyw : y.w = w)
    (hν : AroDualFeasible (G.withScaledScenario sc s) ν) :
    aroDualObj (G.withLoadAndScenarioPv pl sc s) x w ⟨pl, sc.pvAvail s⟩ ν ≤
      sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) y := by
  rw [← aroDualObj_scaled_eq, ← totalOpCost_scaled_eq]
  exact aro_single_weak_duality (G.withScaledScenario sc s) x w ⟨pl, sc.pvAvail s⟩ y ν
    ((isContinuousDispatchFeasible_scaled_iff G sc s pl x y).mpr hy) hyw hν

/-- Weak duality for the coupled ARSO operational subproblem at fixed active-load realization `pl`:
`arsoDualObj G sc x w pl μ` lower-bounds the expected operational cost over every scenario-indexed
family of feasible continuous dispatch schedules `(y s)` with `(y s).w = w s`. -/
theorem arso_fixedLoad_weak_duality [Fintype B] [Fintype L] [Fintype R] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (y : S → DispatchSchedule B L T) (μ : S → AroDualVars B L T R)
    (hy : ∀ s : S, IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x (y s))
    (hyw : ∀ s : S, (y s).w = w s) (hμ : ArsoDualFeasible G sc μ) :
    arsoDualObj G sc x w pl μ ≤
      ∑ s : S, sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) (y s) :=
  Finset.sum_le_sum fun s _ ↦
    arso_scenario_weak_duality G sc s x (w s) pl (y s) (μ s) (hy s) (hyw s) (hμ s)

private lemma arso_scenario_dual_le_weighted_lpRecourse [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (x : InvestmentPlan B) (w pl : B → Fin T → ℝ) (ν : AroDualVars B L T R)
    (hProb : 0 ≤ sc.prob s)
    (hPs : ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w)
    (hν : AroDualFeasible (G.withScaledScenario sc s) ν) :
    aroDualObj (G.withLoadAndScenarioPv pl sc s) x w ⟨pl, sc.pvAvail s⟩ ν ≤
      sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x w := by
  rcases hProb.eq_or_lt with hp0 | hpPos
  · obtain ⟨y, hy, hyw⟩ := hPs
    have h := arso_scenario_weak_duality G sc s x w pl y ν hy hyw hν
    rw [← hp0, zero_mul] at h ⊢
    exact h
  · rw [← div_le_iff₀' hpPos]
    refine le_lpRecourse hPs fun y hy hyw ↦ ?_
    rw [div_le_iff₀' hpPos]
    exact arso_scenario_weak_duality G sc s x w pl y ν hy hyw hν

/-- Strong LP duality and simultaneous primal/dual attainment for the coupled ARSO operational
subproblem at fixed active-load realization `pl` and nonnegative scenario weights `sc.prob`. -/
theorem arso_fixedLoad_strong_duality [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (hP : ∀ s : S, ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) :
    (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) =
      sSup ((arsoDualObj G sc x w pl ·) '' {μ | ArsoDualFeasible G sc μ}) ∧
    ∃ (yStar : S → DispatchSchedule B L T) (μStar : S → AroDualVars B L T R),
      (∀ s : S, IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x (yStar s)) ∧
      (∀ s : S, (yStar s).w = w s) ∧ ArsoDualFeasible G sc μStar ∧
      (∑ s : S, sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) (yStar s)) =
        arsoDualObj G sc x w pl μStar := by
  have hSc : ∀ s : S,
      ∃ (yS : DispatchSchedule B L T) (μS : AroDualVars B L T R),
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x yS ∧
        yS.w = w s ∧ AroDualFeasible (G.withScaledScenario sc s) μS ∧
        sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) yS =
          aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ μS :=
    fun s ↦ by
      obtain ⟨y₀, hy₀, hyw₀⟩ := hP s
      have hPs : ∃ y : DispatchSchedule B L T,
          IsContinuousDispatchFeasible
            ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) x y ∧ y.w = w s :=
        ⟨y₀, (isContinuousDispatchFeasible_scaled_iff G sc s pl x y₀).mpr hy₀, hyw₀⟩
      obtain ⟨-, yS, μS, hyS, hySw, hμS, hEq⟩ :=
        aro_single_strong_duality (G.withScaledScenario sc s) x (w s) ⟨pl, sc.pvAvail s⟩ hPs
          (exists_aroDualFeasible (G.withScaledScenario sc s))
      rw [totalOpCost_scaled_eq, aroDualObj_scaled_eq] at hEq
      exact ⟨yS, μS, (isContinuousDispatchFeasible_scaled_iff G sc s pl x yS).mp hyS, hySw, hμS,
        hEq⟩
  choose yStar μStar hyStar hyStarW hμStar hEqS using hSc
  have hRecEq : ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) =
      arsoDualObj G sc x w pl μStar := by
    rw [arsoDualObj_apply]
    refine Finset.sum_congr rfl fun s _ ↦ le_antisymm ?_ ?_
    · calc sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)
          ≤ sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) (yStar s) :=
            mul_le_mul_of_nonneg_left
              (lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) (hyStar s) (hyStarW s)) (hProb s)
        _ = aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ (μStar s) :=
            hEqS s
    · exact arso_scenario_dual_le_weighted_lpRecourse G sc s x (w s) pl (μStar s) (hProb s)
        (hP s) (hμStar s)
  have hSupEq : arsoDualObj G sc x w pl μStar =
      sSup ((arsoDualObj G sc x w pl ·) '' {μ | ArsoDualFeasible G sc μ}) := by
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s),
          ?_⟩
        ⟨μStar, hμStar, rfl⟩
      rintro _ ⟨μ, hμ, rfl⟩
      exact Finset.sum_le_sum fun s _ ↦
        arso_scenario_dual_le_weighted_lpRecourse G sc s x (w s) pl (μ s) (hProb s) (hP s) (hμ s)
    · refine csSup_le ⟨_, μStar, hμStar, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      rw [← hRecEq]
      exact Finset.sum_le_sum fun s _ ↦
        arso_scenario_dual_le_weighted_lpRecourse G sc s x (w s) pl (μ s) (hProb s) (hP s) (hμ s)
  refine ⟨hRecEq.trans hSupEq, yStar, μStar, hyStar, hyStarW, hμStar, ?_⟩
  rw [arsoDualObj_apply]
  exact Finset.sum_congr rfl fun s _ ↦ hEqS s

private lemma bddAbove_scenario_weighted_lpRecourse [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (hProb : 0 ≤ sc.prob s) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    ∃ hi : ℝ, ∀ pl : B → Fin T → ℝ,
      sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x w ≤ hi := by
  let hiSc : ℝ := max 0 (∑ i : B, ∑ t : Fin T,
    (max 0 (sc.gridPrice s i t) * G.genPmax i +
     max 0 G.pvOpCost * (|sc.pvAvail s t| * |x.gammaPv i|) +
     max 0 G.batOpCost * max 0 (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i))))
  refine ⟨sc.prob s * hiSc, fun pl ↦ mul_le_mul_of_nonneg_left ?_ hProb⟩
  by_cases hNe : { y : DispatchSchedule B L T |
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w }.Nonempty
  · obtain ⟨y, hy, hyw⟩ := hNe
    have hCost : totalOpCost (G.withLoadAndScenarioPv pl sc s) y ≤ hiSc := by
      rw [totalOpCost_eq]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_)
        (le_max_right _ _)
      have hSlot := slotOpCost_upper_bound hy hyw
        (fun t ↦ by rw [DistributionGrid.withLoadAndScenarioPv_pvAvail]) i t
      simpa only [DistributionGrid.withLoadAndScenarioPv_gridPrice,
        DistributionGrid.withLoadAndScenarioPv_genPmax,
        DistributionGrid.withLoadAndScenarioPv_pvOpCost,
        DistributionGrid.withLoadAndScenarioPv_batOpCost,
        DistributionGrid.withLoadAndScenarioPv_maxBatPower] using hSlot
    exact (lpRecourse_le (bddBelow_lpRecourse_set _ x w) hy hyw).trans hCost
  · have hEmpty : { z : ℝ | ∃ y,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧
        y.w = w ∧ totalOpCost (G.withLoadAndScenarioPv pl sc s) y = z } = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, hyw, _⟩; exact hNe ⟨y, hy, hyw⟩
    rw [lpRecourse_eq, hEmpty, Real.sInf_empty]
    exact le_max_left _ _

lemma bddAbove_arsoLpRecourse_image [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    BddAbove ((fun pl ↦ ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x
        (w s)) '' decomposedLoadSet U βpl) := by
  have hSc : ∀ s : S, ∃ hi : ℝ, ∀ pl,
      sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) ≤ hi :=
    fun s ↦ bddAbove_scenario_weighted_lpRecourse G sc s (hProb s) x (w s)
  choose hi hhi using hSc
  refine ⟨∑ s : S, hi s, ?_⟩
  rintro _ ⟨pl, _, rfl⟩
  exact Finset.sum_le_sum fun s _ ↦ hhi s pl

/-- Eq. (18) / Appendix C worst-case merge for continuous-relaxation ARSO recourse: under
nonnegative scenario probabilities and complete fixed-`w` scenario recourse, `arsoLpRecourse`
equals jointly maximizing `arsoDualObj` over `(pl, μ) ∈ decomposedLoadSet ×ˢ ArsoDualFeasible`. -/
theorem arsoLpRecourse_eq_sSup_dualObj [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (βpl : ℝ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ)
    (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (hP : ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) :
    arsoLpRecourse G sc U βpl x w =
      sSup ((fun p : (B → Fin T → ℝ) × (S → AroDualVars B L T R) ↦
        arsoDualObj G sc x w p.1 p.2) ''
          (decomposedLoadSet U βpl ×ˢ {μ | ArsoDualFeasible G sc μ})) := by
  let Lset := decomposedLoadSet U βpl
  let Dset : Set (S → AroDualVars B L T R) := {μ | ArsoDualFeasible G sc μ}
  have hDne : Dset.Nonempty := exists_arsoDualFeasible G sc
  have hBddL := bddAbove_arsoLpRecourse_image G sc U βpl hProb x w
  obtain ⟨hi, hhi⟩ := hBddL
  have hWeakPair : ∀ p ∈ Lset ×ˢ Dset,
      arsoDualObj G sc x w p.1 p.2 ≤
        ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv p.1 sc s) x (w s) := by
    rintro ⟨pl, μ⟩ ⟨hpl, hμ⟩
    rw [arsoDualObj_apply]
    exact Finset.sum_le_sum fun s _ ↦
      arso_scenario_dual_le_weighted_lpRecourse G sc s x (w s) pl (μ s) (hProb s) (hP pl hpl s)
        (hμ s)
  have hBddPair : BddAbove ((fun p : (B → Fin T → ℝ) × (S → AroDualVars B L T R) ↦
      arsoDualObj G sc x w p.1 p.2) '' (Lset ×ˢ Dset)) :=
    ⟨hi, by rintro _ ⟨p, hp, rfl⟩; exact (hWeakPair p hp).trans (hhi ⟨p.1, hp.1, rfl⟩)⟩
  by_cases hLne : Lset.Nonempty
  · rw [arsoLpRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hLne.image _) ?_
      rintro _ ⟨pl, hpl, rfl⟩
      dsimp only
      rw [(arso_fixedLoad_strong_duality G sc x w pl hProb (hP pl hpl)).1]
      refine csSup_le (hDne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact le_csSup hBddPair ⟨(pl, μ), ⟨hpl, hμ⟩, rfl⟩
    · refine csSup_le ((hLne.prod hDne).image _) ?_
      rintro _ ⟨⟨pl, μ⟩, ⟨hpl, hμ⟩, rfl⟩
      exact (hWeakPair (pl, μ) ⟨hpl, hμ⟩).trans (le_csSup ⟨hi, hhi⟩ ⟨pl, hpl, rfl⟩)
  · have hLempty : Lset = ∅ := Set.not_nonempty_iff_eq_empty.mp hLne
    simp [arsoLpRecourse_apply, Lset, hLempty]

end ArsoDualDefs

/-! ### 3. Coupled ARSO Recourse vs. Independent Per-Scenario Algorithm 2 Subproblems -/

section ArsoIndependentVsCoupled

variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Literal Algorithm 2 scenario-independent subproblem sum `∑ s, max_{pl ∈ L} θ_s(pl)`, in
which each scenario `s` independently chooses its own worst-case active-load realization `pl`. -/
noncomputable def literalArsoIndependentSubproblemVal [Fintype B] [Fintype L] [DecidableEq B]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (βpl : ℝ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) : ℝ :=
  ∑ s : S, sSup ((fun pl ↦ sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ''
    decomposedLoadSet U βpl)

theorem literalArsoIndependentSubproblemVal_def [Fintype B] [Fintype L] [DecidableEq B]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (βpl : ℝ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    literalArsoIndependentSubproblemVal G sc U βpl x w =
      ∑ s : S, sSup ((fun pl ↦ sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ''
        decomposedLoadSet U βpl) := rfl

/-- The coupled ARSO recourse never exceeds the literal Algorithm 2 independent per-scenario
subproblem sum (`max_{pl} ∑_s ≤ ∑_s max_{pl_s}`). -/
theorem arsoLpRecourse_le_literalIndependent [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    arsoLpRecourse G sc U βpl x w ≤ literalArsoIndependentSubproblemVal G sc U βpl x w := by
  by_cases hLne : (decomposedLoadSet U βpl).Nonempty
  · rw [arsoLpRecourse_apply, literalArsoIndependentSubproblemVal_def]
    refine csSup_le (hLne.image _) ?_
    rintro _ ⟨pl, hpl, rfl⟩
    refine Finset.sum_le_sum fun s _ ↦ ?_
    obtain ⟨hi, hhi⟩ := bddAbove_scenario_weighted_lpRecourse G sc s (hProb s) x (w s)
    exact le_csSup ⟨hi, by rintro _ ⟨pl', _, rfl⟩; exact hhi pl'⟩ ⟨pl, hpl, rfl⟩
  · have hEmpty : decomposedLoadSet U βpl = ∅ := Set.not_nonempty_iff_eq_empty.mp hLne
    simp [arsoLpRecourse_apply, literalArsoIndependentSubproblemVal_def, hEmpty]

/-- Concrete strict separation witness (`15 < 20`) showing that Algorithm 2's independent
scenario `DSP` sum strictly overestimates the coupled ARSO recourse `arsoLpRecourse`. -/
theorem exists_arsoLpRecourse_lt_literalIndependent :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 2 (Fin 1))
      (sc : ScenarioEnsemble (Fin 1) (Fin 2) 2) (U : ForecastDeviation (Fin 1) 2)
      (βpl : ℝ) (x : InvestmentPlan (Fin 1)) (w : Fin 2 → Fin 1 → Fin 2 → ℝ),
      Optimization.IsProbWeights sc.prob ∧
      IsInvestmentFeasible G x ∧
      (∀ pl ∈ decomposedLoadSet U βpl, ∀ s : Fin 2,
        ∃ y : DispatchSchedule (Fin 1) (Fin 0) 2,
          IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) ∧
      arsoLpRecourse G sc U βpl x w < literalArsoIndependentSubproblemVal G sc U βpl x w := by
  let G : DistributionGrid (Fin 1) (Fin 0) 2 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![ ![1, 1] ], loadQ := ![ ![0, 0] ], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![0, 0],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![ ![10, 0] ],
    pvOpCost := 0, batOpCost := 0 }
  let sc : ScenarioEnsemble (Fin 1) (Fin 2) 2 := {
    prob := ![1 / 2, 1 / 2],
    loadP := ![ ![ ![1, 1] ], ![ ![1, 1] ] ],
    loadQ := ![ ![ ![0, 0] ], ![ ![0, 0] ] ],
    pvAvail := ![ ![0, 0], ![0, 0] ],
    gridPrice := ![ ![ ![10, 0] ], ![ ![0, 10] ] ] }
  let U : ForecastDeviation (Fin 1) 2 := {
    nomPL := ![ ![1, 1] ], devPL := ![ ![1, 1] ], nomPV := ![0, 0], devPV := ![0, 0] }
  let x : InvestmentPlan (Fin 1) := {
    nuPv := ![0], nuBat := ![0], gammaPv := ![0], gammaBat := ![0] }
  let w : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ ↦ ![ ![0, 0] ]
  have hProb : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s <;> norm_num [sc], by simp [Fin.sum_univ_two, sc]; norm_num⟩
  have hx : IsInvestmentFeasible G x := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x]
    · simp [G, x]
    · fin_cases i; simp [G, x]
    · simp [G, x]
  have hFeas : ∀ pl ∈ decomposedLoadSet U 1, ∀ s : Fin 2,
      ∃ y : DispatchSchedule (Fin 1) (Fin 0) 2,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s := by
    intro pl hpl s
    rw [mem_decomposedLoadSet_iff] at hpl
    have hBox0 : pl 0 0 ≤ 2 := by
      have h := (abs_le.mp (hpl.2.1 0 0)).2; simp only [U] at h; norm_num at h; linarith
    have hBox1 : pl 0 1 ≤ 2 := by
      have h := (abs_le.mp (hpl.2.1 0 1)).2; simp only [U] at h; norm_num at h; linarith
    let y : DispatchSchedule (Fin 1) (Fin 0) 2 := {
      pg := pl, pv := 0, ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w s, qg := 0,
      lineP := Fin.elim0, lineQ := Fin.elim0 }
    refine ⟨y, ?_, rfl⟩
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i _ _ ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; simp [y, netActiveInj_apply]
    · fin_cases i; fin_cases t <;> fin_cases s <;>
        simp [DistributionGrid.withLoadAndScenarioPv_def, G, y, netReactiveInj_apply, sc]
    · fin_cases i; fin_cases t <;>
        · simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]; linarith
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; fin_cases t <;> fin_cases s <;>
        simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y, sc]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y, w]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y, w]
    · fin_cases i; fin_cases t <;> simp [y, w, x]
    · exact hpl.1 i t
    · simp [y]
    · simp [y]
    · simp [y]
    · simp [y]
    · fin_cases i; fin_cases t <;> norm_num [y, w]
  have hCostEq : ∀ (pl : Fin 1 → Fin 2 → ℝ) (s : Fin 2) (y : DispatchSchedule (Fin 1) (Fin 0) 2),
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y → y.w = w s →
      totalOpCost (G.withLoadAndScenarioPv pl sc s) y =
        (if s = 0 then 10 * pl 0 0 else 10 * pl 0 1) := by
    intro pl s y hy _
    rw [isContinuousDispatchFeasible_iff] at hy
    rcases hy with ⟨hp, -, -, -, -, -, -, -, -, hpv, -, -, -, hch, hds, -, -, hpv0, hch0, hds0, -,
      _⟩
    have hpvEq : ∀ t : Fin 2, y.pv 0 t = 0 := fun t ↦ by
      have h1 := hpv 0 t; have h2 := hpv0 0 t
      have hsc0 : sc.pvAvail s t = 0 := by fin_cases s <;> fin_cases t <;> rfl
      simp only [DistributionGrid.withLoadAndScenarioPv_pvAvail, hsc0, zero_mul] at h1
      linarith
    have hchEq : ∀ t : Fin 2, y.ch 0 t = 0 := fun t ↦ by
      have h1 := hch 0 t; have h2 := hch0 0 t
      simp only [G, DistributionGrid.withLoadAndScenarioPv_maxBatPower, zero_mul] at h1; linarith
    have hdsEq : ∀ t : Fin 2, y.ds 0 t = 0 := fun t ↦ by
      have h1 := hds 0 t; have h2 := hds0 0 t
      simp only [G, DistributionGrid.withLoadAndScenarioPv_maxBatPower, zero_mul, sub_zero] at h1
      linarith
    have hpgEq : ∀ t : Fin 2, y.pg 0 t = pl 0 t := fun t ↦ by
      have h := hp 0 t
      rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l),
        Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)] at h
      simp only [netActiveInj_apply, DistributionGrid.withLoadAndScenarioPv_loadP, hpvEq t,
        hchEq t, hdsEq t] at h
      linarith
    rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [slotOpCost_apply, DistributionGrid.withLoadAndScenarioPv_gridPrice,
      DistributionGrid.withLoadAndScenarioPv_pvOpCost,
      DistributionGrid.withLoadAndScenarioPv_batOpCost, G, hpgEq 0, hpgEq 1, hpvEq 0, hpvEq 1,
      hdsEq 0, hdsEq 1, mul_zero, add_zero]
    fin_cases s <;> simp [sc]
  have hRecEq : ∀ pl ∈ decomposedLoadSet U 1, ∀ s : Fin 2,
      lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) =
        (if s = 0 then 10 * pl 0 0 else 10 * pl 0 1) := by
    intro pl hpl s
    obtain ⟨y, hy, hyw⟩ := hFeas pl hpl s
    refine le_antisymm ?_ ?_
    · exact (lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) hy hyw).trans_eq
        (hCostEq pl s y hy hyw)
    · exact le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' hyw' ↦ (hCostEq pl s y' hy' hyw').ge
  let pl0 : Fin 1 → Fin 2 → ℝ := ![ ![2, 1] ]
  let pl1 : Fin 1 → Fin 2 → ℝ := ![ ![1, 2] ]
  have hpl0Mem : pl0 ∈ decomposedLoadSet U 1 := by
    rw [mem_decomposedLoadSet_iff]
    refine ⟨fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [pl0],
      fun i t ↦ by fin_cases i; (fin_cases t <;> simp [pl0, U]); norm_num,
      fun i ↦ by fin_cases i; simp [Fin.sum_univ_two, pl0, U]; norm_num⟩
  have hpl1Mem : pl1 ∈ decomposedLoadSet U 1 := by
    rw [mem_decomposedLoadSet_iff]
    refine ⟨fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [pl1],
      fun i t ↦ by fin_cases i; (fin_cases t <;> simp [pl1, U]); norm_num,
      fun i ↦ by fin_cases i; simp [Fin.sum_univ_two, pl1, U]; norm_num⟩
  have hCoupledLe : arsoLpRecourse G sc U 1 x w ≤ 15 := by
    rw [arsoLpRecourse_apply]
    refine csSup_le ⟨_, pl0, hpl0Mem, rfl⟩ ?_
    rintro _ ⟨pl, hpl, rfl⟩
    dsimp only
    rw [Fin.sum_univ_two, hRecEq pl hpl 0, hRecEq pl hpl 1]
    simp only [↓reduceIte, Fin.reduceEq, sc, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mem_decomposedLoadSet_iff] at hpl
    have hsum := hpl.2.2 0
    rw [Fin.sum_univ_two] at hsum
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at hsum
    have hsumLe : (pl 0 0 - 1) + (pl 0 1 - 1) ≤ 1 :=
      (add_le_add (le_abs_self _) (le_abs_self _)).trans hsum
    linarith
  have hIndepGe : 20 ≤ literalArsoIndependentSubproblemVal G sc U 1 x w := by
    rw [literalArsoIndependentSubproblemVal_def, Fin.sum_univ_two]
    obtain ⟨hi0, hhi0⟩ := bddAbove_scenario_weighted_lpRecourse G sc 0 (hProb.nonneg 0) x (w 0)
    obtain ⟨hi1, hhi1⟩ := bddAbove_scenario_weighted_lpRecourse G sc 1 (hProb.nonneg 1) x (w 1)
    have hB0 : BddAbove ((fun pl ↦ sc.prob 0 *
        lpRecourse (G.withLoadAndScenarioPv pl sc 0) x (w 0)) '' decomposedLoadSet U 1) :=
      ⟨hi0, by rintro _ ⟨pl, _, rfl⟩; exact hhi0 pl⟩
    have hB1 : BddAbove ((fun pl ↦ sc.prob 1 *
        lpRecourse (G.withLoadAndScenarioPv pl sc 1) x (w 1)) '' decomposedLoadSet U 1) :=
      ⟨hi1, by rintro _ ⟨pl, _, rfl⟩; exact hhi1 pl⟩
    have hS0 : 10 ≤ sSup ((fun pl ↦ sc.prob 0 *
        lpRecourse (G.withLoadAndScenarioPv pl sc 0) x (w 0)) '' decomposedLoadSet U 1) := by
      refine le_trans ?_ (le_csSup hB0 ⟨pl0, hpl0Mem, rfl⟩)
      dsimp only
      rw [hRecEq pl0 hpl0Mem 0]
      simp [sc, pl0]
      norm_num
    have hS1 : 10 ≤ sSup ((fun pl ↦ sc.prob 1 *
        lpRecourse (G.withLoadAndScenarioPv pl sc 1) x (w 1)) '' decomposedLoadSet U 1) := by
      refine le_trans ?_ (le_csSup hB1 ⟨pl1, hpl1Mem, rfl⟩)
      dsimp only
      rw [hRecEq pl1 hpl1Mem 1]
      simp [sc, pl1]
      norm_num
    linarith
  exact ⟨G, sc, U, 1, x, w, hProb, hx, hFeas, by linarith⟩

end ArsoIndependentVsCoupled

end Papers.arxiv_2503_17839
