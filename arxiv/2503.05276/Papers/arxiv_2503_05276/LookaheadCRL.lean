module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umur Hasturk, Albert H. Schrotenboer, Kees
   Jan Roodbergen, Evrim Ursavas, "Constrained Reinforcement Learning for the Dynamic Inventory
   Routing Problem under Stochastic Supply and Demand", arXiv:2503.05276,
   https://arxiv.org/abs/2503.05276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05276.Defs
public import PaperLib.Optimization.StochasticProgramming.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lookahead-Based Constrained Reinforcement Learning: MIQP Formulation, Repair, and Reductions

This module formalizes the two-stage finite-scenario `T`-epoch Lookahead-based Constrained
Reinforcement Learning (LCRL) mathematical program for the Dynamic Inventory Routing Problem
(`arXiv:2503.05276`, Section 4.1, Section 6.3, Section 6.5, and Appendix B), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2503_05276.lcrlEpochActionCost`, `Papers.arxiv_2503_05276.lcrlEpochStateCost`,
  `Papers.arxiv_2503_05276.lcrlObjective`: per-epoch action/state costs and total expected
  lookahead objective over finite scenario set `Ω`, bridged to `Optimization.uniformWeights`,
  `Optimization.scenarioExpectation`, `Optimization.twoStageObjective`, and `TauCeti.finiteMean`.
* `Papers.arxiv_2503_05276.IsTerminalPostState`,
  `Papers.arxiv_2503_05276.IsLookaheadInventoryChain`,
  `Papers.arxiv_2503_05276.IsPrintedLCRLFeasible`: verbatim printed LCRL constraint set.
* `Papers.arxiv_2503_05276.exists_printedLCRLFeasible_neg_terminal_supplier`,
  `Papers.arxiv_2503_05276.not_bddBelow_lcrlObjective_printed`,
  `Papers.arxiv_2503_05276.not_bddBelow_lcrlObjective_printed_viBenchmark`,
  `Papers.arxiv_2503_05276.not_bddBelow_lcrlObjective_printed_largeBenchmark`: verification that
  under the verbatim printed constraints (omitting lookahead supplier availability), terminal
  supplier stock can become negative and the objective is unbounded below for `0 < T` and `ρ > 0`.
* `Papers.arxiv_2503_05276.IsLCRLFeasible`, `Papers.arxiv_2503_05276.noActionLCRLPlan`,
  `Papers.arxiv_2503_05276.isLCRLFeasible_noActionLCRLPlan`,
  `Papers.arxiv_2503_05276.supplier_nonneg_of_isLCRLFeasible`,
  `Papers.arxiv_2503_05276.terminal_nonneg_of_isLCRLFeasible`,
  `Papers.arxiv_2503_05276.bddBelow_lcrlObjective`,
  `Papers.arxiv_2503_05276.exists_isLeast_lcrlObjective`: repaired capacitated-supplier LCRL
  feasible set, constructive feasibility, supplier/terminal non-negativity, and global MIQP minimum
  attainment for any continuous post-decision value approximation `vHat`.
* `Papers.arxiv_2503_05276.lcrl_zero_horizon_iff`,
  `Papers.arxiv_2503_05276.lcrlObjective_zero_horizon_eq`,
  `Papers.arxiv_2503_05276.exists_tight_lostSales_oneStep_lcrl`,
  `Papers.arxiv_2503_05276.exists_isLeast_lcrlObjective_viBenchmark`,
  `Papers.arxiv_2503_05276.exists_isLeast_lcrlObjective_largeBenchmark`: `T = 0` reduction to
  one-step CRL, `T = 1` customer stochasticity-cost recovery via tight lost sales, and benchmark
  minimum attainment.

## Source correspondence

* Section 4.1 (`\label{sect:LCRL}`, `\label{LMIP-start}`–`\label{LMIP-end}`, lines 509–554) —
  `lcrlEpochActionCost`, `lcrlEpochStateCost`, `lcrlObjective`, `IsTerminalPostState`,
  `IsLookaheadInventoryChain`, `IsPrintedLCRLFeasible`, `IsLCRLFeasible`, `lcrl_zero_horizon_iff`,
  `lcrlObjective_zero_horizon_eq`.
* Section 6.3 (line 973), Section 6.5 (line 1195), and Appendix B (`\label{sec:instGen}`,
  line 1318) — one-step lookahead `T = 1`, `|\Omega| = 20`, `exists_tight_lostSales_oneStep_lcrl`,
  `exists_isLeast_lcrlObjective_viBenchmark`, `exists_isLeast_lcrlObjective_largeBenchmark`.

## Formalization Notes

* In Section 4.1 (`arXiv:2503.05276`, lines 528–530, `\label{new-start}`–`\label{new-end}`),
  the lookahead-epoch constraints state customer capacity, vehicle capacity, and fleet-size limits
  for epochs `t ∈ {1, …, T}` and scenarios `ω ∈ Ω`, while omitting the lookahead counterpart
  `∑_{j=0}^N a_{j, t, ω} ≤ x_{0, t, ω}` of the first-stage supplier availability constraint
  `\label{old-start}`. Without this per-epoch supplier bound, lookahead external sales `a_{0, T, ω}`
  can be chosen arbitrarily large: terminal post-decision supplier inventory `s'_{0, ω}` becomes
  strictly negative (`exists_printedLCRLFeasible_neg_terminal_supplier`, outside `[0, ∞)` for
  `√s'_{0, ω}`), and for `ρ > 0` with linear or zero terminal value approximation of supplier slope
  `> -ρ`, the printed LCRL objective is unbounded below (`not_bddBelow_lcrlObjective_printed`),
  including on `viBenchmarkInstance` and `largeBenchmarkInstance`. `IsLCRLFeasible` restores the
  per-epoch supplier availability bound and guarantees non-negative supplier/terminal inventories
  together with global MIQP attainment.
-/

@[expose] public section

namespace Papers.arxiv_2503_05276

/-! ### 1. LCRL Objective Function and Uniform-Scenario Expectation Bridges -/

section Objective

variable {N T : ℕ} {Ω : Type*}

/-- Per-epoch, per-scenario lookahead action cost `-ρ a_{0, t, ω} + ∑ᵢ cᵢᵀ(b_{i, t, ω})`. -/
noncomputable def lcrlEpochActionCost (inst : DIRPInstance N) (p : LCRLPlan N T Ω)
    (t : Fin T) (ω : Ω) : ℝ := actionCost inst (p.a t ω) (p.b t ω)

lemma lcrlEpochActionCost_def (inst : DIRPInstance N) (p : LCRLPlan N T Ω) (t : Fin T) (ω : Ω) :
    lcrlEpochActionCost inst p t ω = actionCost inst (p.a t ω) (p.b t ω) := rfl
@[simp, grind =] lemma lcrlEpochActionCost_apply (inst : DIRPInstance N) (p : LCRLPlan N T Ω)
    (t : Fin T) (ω : Ω) :
    lcrlEpochActionCost inst p t ω = actionCost inst (p.a t ω) (p.b t ω) := rfl

/-- Per-epoch, per-scenario lookahead inventory holding and lost-sales cost
`h_s x_{0, t, ω} + ∑ᵢ (h_c x_{i, t, ω} + ℓ η_{i, t, ω})`. -/
noncomputable def lcrlEpochStateCost (inst : DIRPInstance N) (p : LCRLPlan N T Ω)
    (t : Fin T) (ω : Ω) : ℝ :=
  inst.supplierHoldCost * p.x t ω 0 +
    ∑ i : Fin N, (inst.custHoldCost * p.x t ω i.succ + inst.lostSalePenalty * p.η t ω i)

lemma lcrlEpochStateCost_def (inst : DIRPInstance N) (p : LCRLPlan N T Ω) (t : Fin T) (ω : Ω) :
    lcrlEpochStateCost inst p t ω = inst.supplierHoldCost * p.x t ω 0 +
      ∑ i : Fin N, (inst.custHoldCost * p.x t ω i.succ + inst.lostSalePenalty * p.η t ω i) := rfl
@[simp, grind =] lemma lcrlEpochStateCost_apply (inst : DIRPInstance N) (p : LCRLPlan N T Ω)
    (t : Fin T) (ω : Ω) :
    lcrlEpochStateCost inst p t ω = inst.supplierHoldCost * p.x t ω 0 +
      ∑ i : Fin N, (inst.custHoldCost * p.x t ω i.succ + inst.lostSalePenalty * p.η t ω i) := rfl

lemma lcrlEpochStateCost_nonneg {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {p : LCRLPlan N T Ω} {t : Fin T} {ω : Ω} (hx0 : 0 ≤ p.x t ω 0)
    (hx : ∀ i : Fin N, 0 ≤ p.x t ω i.succ) (hη : ∀ i : Fin N, 0 ≤ p.η t ω i) :
    0 ≤ lcrlEpochStateCost inst p t ω := by
  rw [lcrlEpochStateCost_def]
  exact add_nonneg (mul_nonneg hw.supplierHoldCost_nonneg hx0) (Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg hw.custHoldCost_nonneg (hx i))
      (mul_nonneg hw.lostSalePenalty_nonneg (hη i)))

/-- Total two-stage `T`-epoch LCRL objective over finite scenario set `Ω`, combining immediate
first-stage action cost, uniform-scenario lookahead action and holding/lost-sales costs, and
expected terminal value approximation `vHat`. -/
noncomputable def lcrlObjective [Fintype Ω] (inst : DIRPInstance N)
    (vHat : (Fin (N + 1) → ℝ) → ℝ) (p : LCRLPlan N T Ω) : ℝ :=
  actionCost inst p.a0 p.b0 +
    (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω, actionCost inst (p.a t ω) (p.b t ω) +
    (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω,
      (inst.supplierHoldCost * p.x t ω 0 +
        ∑ i : Fin N, (inst.custHoldCost * p.x t ω i.succ + inst.lostSalePenalty * p.η t ω i)) +
    (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, vHat (p.sEnd ω)

lemma lcrlObjective_def [Fintype Ω] (inst : DIRPInstance N)
    (vHat : (Fin (N + 1) → ℝ) → ℝ) (p : LCRLPlan N T Ω) :
    lcrlObjective inst vHat p = actionCost inst p.a0 p.b0 +
      (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω, actionCost inst (p.a t ω) (p.b t ω) +
      (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω,
        (inst.supplierHoldCost * p.x t ω 0 +
          ∑ i : Fin N, (inst.custHoldCost * p.x t ω i.succ + inst.lostSalePenalty * p.η t ω i)) +
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, vHat (p.sEnd ω) := rfl

lemma lcrlObjective_eq_epochCosts [Fintype Ω] (inst : DIRPInstance N)
    (vHat : (Fin (N + 1) → ℝ) → ℝ) (p : LCRLPlan N T Ω) :
    lcrlObjective inst vHat p = actionCost inst p.a0 p.b0 +
      (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω, lcrlEpochActionCost inst p t ω +
      (1 / (Fintype.card Ω : ℝ)) * ∑ t : Fin T, ∑ ω : Ω, lcrlEpochStateCost inst p t ω +
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, vHat (p.sEnd ω) := rfl

private lemma one_div_card_mul_sum_eq_finiteMean [Fintype Ω] (f : Ω → ℝ) :
    (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, f ω = TauCeti.finiteMean ℝ f := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, one_div]

private lemma one_div_card_mul_sum_eq_scenarioExpectation [Fintype Ω] (f : Ω → ℝ) :
    (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, f ω =
      Optimization.scenarioExpectation (Optimization.uniformWeights Ω) f := by
  rw [Optimization.scenarioExpectation_uniformWeights_eq_finiteMean,
    one_div_card_mul_sum_eq_finiteMean]

/-- Uniform-scenario average identity bridging `(1 / |Ω|) * ∑ ω, f ω` to both
`Optimization.scenarioExpectation (Optimization.uniformWeights Ω) f` and `TauCeti.finiteMean ℝ f`
under `[Nonempty Ω]`. -/
theorem uniformScenarioAvg_eq_scenarioExpectation_and_finiteMean [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) :
    Optimization.IsProbWeights (Optimization.uniformWeights Ω) ∧
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, f ω =
        Optimization.scenarioExpectation (Optimization.uniformWeights Ω) f ∧
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, f ω = TauCeti.finiteMean ℝ f :=
  ⟨Optimization.isProbWeights_uniformWeights Ω, one_div_card_mul_sum_eq_scenarioExpectation f,
    one_div_card_mul_sum_eq_finiteMean f⟩

/-- Decomposition of `lcrlObjective` into `TauCeti.finiteMean` sample averages across `Ω`. -/
theorem lcrlObjective_eq_finiteMean [Fintype Ω] (inst : DIRPInstance N)
    (vHat : (Fin (N + 1) → ℝ) → ℝ) (p : LCRLPlan N T Ω) :
    lcrlObjective inst vHat p = actionCost inst p.a0 p.b0 +
      TauCeti.finiteMean ℝ (fun ω ↦ ∑ t : Fin T, lcrlEpochActionCost inst p t ω) +
      TauCeti.finiteMean ℝ (fun ω ↦ ∑ t : Fin T, lcrlEpochStateCost inst p t ω) +
      TauCeti.finiteMean ℝ (fun ω ↦ vHat (p.sEnd ω)) := by
  rw [lcrlObjective_eq_epochCosts, Finset.sum_comm (f := fun t ω ↦ lcrlEpochActionCost inst p t ω),
    Finset.sum_comm (f := fun t ω ↦ lcrlEpochStateCost inst p t ω),
    one_div_card_mul_sum_eq_finiteMean, one_div_card_mul_sum_eq_finiteMean,
    one_div_card_mul_sum_eq_finiteMean]

/-- Representation of `lcrlObjective` as an `Optimization.twoStageObjective` under
`Optimization.uniformWeights Ω`. -/
theorem lcrlObjective_eq_twoStageObjective_uniformWeights [Fintype Ω]
    (inst : DIRPInstance N) (vHat : (Fin (N + 1) → ℝ) → ℝ) (p : LCRLPlan N T Ω) :
    lcrlObjective inst vHat p =
      Optimization.twoStageObjective (fun q : LCRLPlan N T Ω ↦ actionCost inst q.a0 q.b0)
        (Optimization.uniformWeights Ω)
        (fun ω q ↦ (∑ t : Fin T, (lcrlEpochActionCost inst q t ω + lcrlEpochStateCost inst q t ω)) +
          vHat (q.sEnd ω)) p := by
  rw [Optimization.twoStageObjective_def,
    Optimization.recourseObjective_uniformWeights_eq_finiteMean, lcrlObjective_eq_finiteMean,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [smul_eq_mul, Finset.sum_add_distrib]; ring

/-- Type synonym bundling the real-valued decision components `(a0, a, x, η, sEnd)` of an
`LCRLPlan N T Ω` for a fixed integer dispatch pair `(b0, b)`. -/
abbrev LCRLRealVars (N T : ℕ) (Ω : Type*) : Type _ :=
  (Fin (N + 1) → ℝ) × (Fin T → Ω → Fin (N + 1) → ℝ) × (Fin T → Ω → Fin (N + 1) → ℝ) ×
    (Fin T → Ω → Fin N → ℝ) × (Ω → Fin (N + 1) → ℝ)

/-- Reassemble an `LCRLPlan N T Ω` from integer vehicle dispatches `(b0, b)` and `r`. -/
def planOfRealVars (b0 : Fin N → ℕ) (b : Fin T → Ω → Fin N → ℕ) (r : LCRLRealVars N T Ω) :
    LCRLPlan N T Ω := ⟨r.1, b0, r.2.1, b, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩

/-- Extract the real decision tuple `(a0, a, x, η, sEnd)` of `p : LCRLPlan N T Ω`. -/
def realVarsOfPlan (p : LCRLPlan N T Ω) : LCRLRealVars N T Ω := (p.a0, p.a, p.x, p.η, p.sEnd)

@[simp, grind =] lemma planOfRealVars_realVarsOfPlan (p : LCRLPlan N T Ω) :
    planOfRealVars p.b0 p.b (realVarsOfPlan p) = p := rfl
@[simp, grind =] lemma realVarsOfPlan_planOfRealVars (b0 : Fin N → ℕ) (b : Fin T → Ω → Fin N → ℕ)
    (r : LCRLRealVars N T Ω) : realVarsOfPlan (planOfRealVars b0 b r) = r := rfl

private lemma cont_rv_a0 (j : Fin (N + 1)) : Continuous (fun r : LCRLRealVars N T Ω ↦ r.1 j) :=
  (continuous_apply j).comp continuous_fst
private lemma cont_rv_aVec (t : Fin T) (ω : Ω) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.1 t ω) :=
  (continuous_apply ω).comp ((continuous_apply t).comp (continuous_fst.comp continuous_snd))
private lemma cont_rv_a (t : Fin T) (ω : Ω) (j : Fin (N + 1)) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.1 t ω j) :=
  (continuous_apply j).comp (cont_rv_aVec t ω)
private lemma cont_rv_x (t : Fin T) (ω : Ω) (j : Fin (N + 1)) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.2.1 t ω j) :=
  (continuous_apply j).comp ((continuous_apply ω).comp
    ((continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
private lemma cont_rv_η (t : Fin T) (ω : Ω) (i : Fin N) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.2.2.1 t ω i) :=
  (continuous_apply i).comp ((continuous_apply ω).comp ((continuous_apply t).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
private lemma cont_rv_sVec (ω : Ω) : Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.2.2.2 ω) :=
  (continuous_apply ω).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
private lemma cont_rv_s (ω : Ω) (j : Fin (N + 1)) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ r.2.2.2.2 ω j) :=
  (continuous_apply j).comp (cont_rv_sVec ω)

/-- For any fixed integer vehicle schedule `(b0, b)` and continuous `vHat`, `lcrlObjective` is
continuous in the real decision variables `(a0, a, x, η, sEnd)`. -/
theorem continuous_lcrlObjective_realVars [Fintype Ω] (inst : DIRPInstance N)
    {vHat : (Fin (N + 1) → ℝ) → ℝ} (hv : Continuous vHat)
    (b0 : Fin N → ℕ) (b : Fin T → Ω → Fin N → ℕ) :
    Continuous (fun r : LCRLRealVars N T Ω ↦ lcrlObjective inst vHat (planOfRealVars b0 b r)) := by
  refine ((((continuous_actionCost_left inst b0).comp continuous_fst).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦
      continuous_finsetSum Finset.univ fun ω _ ↦
        (continuous_actionCost_left inst (b t ω)).comp (cont_rv_aVec t ω)))).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦
      continuous_finsetSum Finset.univ fun ω _ ↦
        (continuous_const.mul (cont_rv_x t ω 0)).add (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_const.mul (cont_rv_x t ω i.succ)).add
            (continuous_const.mul (cont_rv_η t ω i)))))).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun ω _ ↦ hv.comp (cont_rv_sVec ω)))

end Objective

/-! ### 2. Verbatim Printed LCRL Constraint Set -/

section Constraints

variable {N T : ℕ} {Ω : Type*}

/-- Terminal post-decision state assignment at the end of the `T`-epoch lookahead horizon:
for `0 < T`, `s'_{0, ω} = x_{0, T, ω} - ∑ⱼ a_{j, T, ω}` and `s'_{i, ω} = x_{i, T, ω} + a_{i, T, ω}`;
for `T = 0` (empty lookahead set), `s'_ω = postDecisionState x0 p.a0`. -/
def IsTerminalPostState (x0 : Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) : Prop :=
  if hT : 0 < T then
    ∀ ω : Ω,
      p.sEnd ω 0 = p.x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω 0 -
          ∑ j : Fin (N + 1), p.a ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω j ∧
        ∀ i : Fin N, p.sEnd ω i.succ = p.x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω i.succ +
          p.a ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω i.succ
  else ∀ ω : Ω, p.sEnd ω = postDecisionState x0 p.a0

lemma isTerminalPostState_def (x0 : Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) :
    IsTerminalPostState x0 p = if hT : 0 < T then
      ∀ ω : Ω, p.sEnd ω 0 = p.x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω 0 -
          ∑ j : Fin (N + 1), p.a ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω j ∧
        ∀ i : Fin N, p.sEnd ω i.succ = p.x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω i.succ +
          p.a ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω i.succ
    else ∀ ω : Ω, p.sEnd ω = postDecisionState x0 p.a0 := rfl

@[simp, grind =] lemma isTerminalPostState_zero (x0 : Fin (N + 1) → ℝ) (p : LCRLPlan N 0 Ω) :
    IsTerminalPostState x0 p ↔ ∀ ω : Ω, p.sEnd ω = postDecisionState x0 p.a0 := by
  simp [IsTerminalPostState]

@[simp, grind =] lemma isTerminalPostState_succ {m : ℕ} (x0 : Fin (N + 1) → ℝ)
    (p : LCRLPlan N (m + 1) Ω) :
    IsTerminalPostState x0 p ↔
      ∀ ω : Ω, p.sEnd ω = postDecisionState (p.x (Fin.last m) ω) (p.a (Fin.last m) ω) := by
  have hpos : 0 < m + 1 := Nat.succ_pos m
  have hidx : (⟨m + 1 - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  simp only [IsTerminalPostState, hpos, dite_true, hidx]
  refine forall_congr' fun ω ↦ ⟨fun h ↦ ?_, fun h ↦
    ⟨by rw [h, postDecisionState_zero], fun i ↦ by rw [h, postDecisionState_succ]⟩⟩
  ext j; refine Fin.cases (by rw [postDecisionState_zero]; exact h.1)
    (fun i ↦ by rw [postDecisionState_succ]; exact h.2 i) j

lemma isTerminalPostState_one (x0 : Fin (N + 1) → ℝ) (p : LCRLPlan N 1 Ω) :
    IsTerminalPostState x0 p ↔ ∀ ω : Ω, p.sEnd ω = postDecisionState (p.x 0 ω) (p.a 0 ω) :=
  isTerminalPostState_succ (m := 0) x0 p

lemma isTerminalPostState_of_pos {x0 : Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} (hT : 0 < T) :
    IsTerminalPostState x0 p ↔ ∀ ω : Ω, p.sEnd ω =
      postDecisionState (p.x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω)
        (p.a ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  exact isTerminalPostState_succ x0 p

/-- Inter-epoch supplier and customer inventory balance equations across the lookahead horizon
`t : Fin T` and scenarios `ω : Ω` under supply/demand realizations `φ`. -/
def IsLookaheadInventoryChain (x0 : Fin (N + 1) → ℝ) (φ : Fin T → Ω → Fin (N + 1) → ℝ)
    (p : LCRLPlan N T Ω) : Prop :=
  ∀ (t : Fin T) (ω : Ω),
    if _ht : t.val = 0 then
      p.x t ω 0 = x0 0 + φ t ω 0 - ∑ j : Fin (N + 1), p.a0 j ∧
        ∀ i : Fin N, p.x t ω i.succ = x0 i.succ - φ t ω i.succ + p.a0 i.succ + p.η t ω i
    else
      p.x t ω 0 = p.x ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω 0 + φ t ω 0 -
          ∑ j : Fin (N + 1), p.a ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω j ∧
        ∀ i : Fin N, p.x t ω i.succ =
          p.x ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω i.succ - φ t ω i.succ +
            p.a ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω i.succ + p.η t ω i

lemma isLookaheadInventoryChain_def (x0 : Fin (N + 1) → ℝ) (φ : Fin T → Ω → Fin (N + 1) → ℝ)
    (p : LCRLPlan N T Ω) :
    IsLookaheadInventoryChain x0 φ p = ∀ (t : Fin T) (ω : Ω),
      if _ht : t.val = 0 then
        p.x t ω 0 = x0 0 + φ t ω 0 - ∑ j : Fin (N + 1), p.a0 j ∧
          ∀ i : Fin N, p.x t ω i.succ = x0 i.succ - φ t ω i.succ + p.a0 i.succ + p.η t ω i
      else
        p.x t ω 0 = p.x ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω 0 + φ t ω 0 -
            ∑ j : Fin (N + 1), p.a ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω j ∧
          ∀ i : Fin N, p.x t ω i.succ =
            p.x ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω i.succ - φ t ω i.succ +
              p.a ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩ ω i.succ + p.η t ω i := rfl

@[simp] lemma isLookaheadInventoryChain_zero (x0 : Fin (N + 1) → ℝ)
    (φ : Fin 0 → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N 0 Ω) :
    IsLookaheadInventoryChain x0 φ p := fun t ↦ Fin.elim0 t

lemma IsLookaheadInventoryChain.epoch_zero {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω}
    (h : IsLookaheadInventoryChain x0 φ p) {t : Fin T} (ht : t.val = 0) (ω : Ω) :
    p.x t ω 0 = x0 0 + φ t ω 0 - ∑ j : Fin (N + 1), p.a0 j ∧
      ∀ i : Fin N, p.x t ω i.succ = x0 i.succ - φ t ω i.succ + p.a0 i.succ + p.η t ω i := by
  simpa [IsLookaheadInventoryChain, ht] using h t ω

lemma IsLookaheadInventoryChain.epoch_succ {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω}
    (h : IsLookaheadInventoryChain x0 φ p) {k : ℕ} (hk : k + 1 < T) (ω : Ω) :
    p.x ⟨k + 1, hk⟩ ω 0 = p.x ⟨k, Nat.lt_of_succ_lt hk⟩ ω 0 + φ ⟨k + 1, hk⟩ ω 0 -
        ∑ j : Fin (N + 1), p.a ⟨k, Nat.lt_of_succ_lt hk⟩ ω j ∧
      ∀ i : Fin N, p.x ⟨k + 1, hk⟩ ω i.succ =
        p.x ⟨k, Nat.lt_of_succ_lt hk⟩ ω i.succ - φ ⟨k + 1, hk⟩ ω i.succ +
          p.a ⟨k, Nat.lt_of_succ_lt hk⟩ ω i.succ + p.η ⟨k + 1, hk⟩ ω i := by
  simpa [IsLookaheadInventoryChain, Nat.succ_ne_zero k] using h ⟨k + 1, hk⟩ ω

/-- Verbatim feasibility predicate encoding literally all printed constraints of the LCRL model
(without the per-epoch lookahead supplier availability bound). -/
def IsPrintedLCRLFeasible (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) : Prop :=
  IsFeasibleActionPair inst x0 p.a0 p.b0 ∧
    (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.x t ω i.succ + p.a t ω i.succ ≤ inst.cap i.succ) ∧
    (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.a t ω i.succ ≤ inst.vehicleCap * (p.b t ω i : ℝ)) ∧
    (∀ (t : Fin T) (ω : Ω), ∑ i : Fin N, p.b t ω i ≤ inst.fleetSize) ∧
    IsLookaheadInventoryChain x0 φ p ∧ IsTerminalPostState x0 p ∧
    (∀ (t : Fin T) (ω : Ω) (j : Fin (N + 1)), 0 ≤ p.a t ω j) ∧
    (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.x t ω i.succ ∧ p.x t ω i.succ ≤ inst.cap i.succ) ∧
    (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.η t ω i)

lemma isPrintedLCRLFeasible_def (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) :
    IsPrintedLCRLFeasible inst x0 φ p = (IsFeasibleActionPair inst x0 p.a0 p.b0 ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.x t ω i.succ + p.a t ω i.succ ≤ inst.cap i.succ) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.a t ω i.succ ≤ inst.vehicleCap * (p.b t ω i : ℝ)) ∧
      (∀ (t : Fin T) (ω : Ω), ∑ i : Fin N, p.b t ω i ≤ inst.fleetSize) ∧
      IsLookaheadInventoryChain x0 φ p ∧ IsTerminalPostState x0 p ∧
      (∀ (t : Fin T) (ω : Ω) (j : Fin (N + 1)), 0 ≤ p.a t ω j) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.x t ω i.succ ∧ p.x t ω i.succ ≤ inst.cap i.succ) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.η t ω i)) := rfl

@[simp, grind =] lemma isPrintedLCRLFeasible_iff {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} :
    IsPrintedLCRLFeasible inst x0 φ p ↔ IsFeasibleActionPair inst x0 p.a0 p.b0 ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.x t ω i.succ + p.a t ω i.succ ≤ inst.cap i.succ) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), p.a t ω i.succ ≤ inst.vehicleCap * (p.b t ω i : ℝ)) ∧
      (∀ (t : Fin T) (ω : Ω), ∑ i : Fin N, p.b t ω i ≤ inst.fleetSize) ∧
      IsLookaheadInventoryChain x0 φ p ∧ IsTerminalPostState x0 p ∧
      (∀ (t : Fin T) (ω : Ω) (j : Fin (N + 1)), 0 ≤ p.a t ω j) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.x t ω i.succ ∧ p.x t ω i.succ ≤ inst.cap i.succ) ∧
      (∀ (t : Fin T) (ω : Ω) (i : Fin N), 0 ≤ p.η t ω i) := Iff.rfl

end Constraints

/-! ### 3. Zero-Dispatch Trajectory Helpers and Verbatim-Model Counterexamples -/

section Counterexamples

variable {N T : ℕ} {Ω : Type*}

/-- Recursive zero-dispatch pre-decision inventory at step `k < T`: supplier accumulates inflows
`φ` without overflow truncation, and each customer tracks `posPart (x_prev - φ)`. -/
noncomputable def zeroDispatchState (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (ω : Ω) : (k : ℕ) → k < T → Fin (N + 1) → ℝ
  | 0, hk => Fin.cons (x0 0 + φ ⟨0, hk⟩ ω 0) (fun i ↦ posPart (x0 i.succ - φ ⟨0, hk⟩ ω i.succ))
  | k + 1, hk =>
      let prev := zeroDispatchState x0 φ ω k (Nat.lt_of_succ_lt hk)
      Fin.cons (prev 0 + φ ⟨k + 1, hk⟩ ω 0) (fun i ↦ posPart (prev i.succ - φ ⟨k + 1, hk⟩ ω i.succ))

/-- Associated tight customer lost-sales variable `negPart (x_prev - φ)` along the zero-dispatch
trajectory. -/
noncomputable def zeroDispatchLostSales (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (ω : Ω) : (k : ℕ) → k < T → Fin N → ℝ
  | 0, hk => fun i ↦ negPart (x0 i.succ - φ ⟨0, hk⟩ ω i.succ)
  | k + 1, hk => fun i ↦
      negPart (zeroDispatchState x0 φ ω k (Nat.lt_of_succ_lt hk) i.succ - φ ⟨k + 1, hk⟩ ω i.succ)

private lemma zeroDispatchLostSales_nonneg (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (ω : Ω) :
    ∀ (k : ℕ) (hk : k < T) (i : Fin N), 0 ≤ zeroDispatchLostSales x0 φ ω k hk i
  | 0, _, _ => negPart_nonneg _
  | _ + 1, _, _ => negPart_nonneg _

private lemma sum_filter_val_le_zero (g : Fin T → ℝ) (hm : 0 < T) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ 0), g τ = g ⟨0, hm⟩ := by
  have hfilt : (Finset.univ.filter fun τ : Fin T ↦ τ.val ≤ 0) = {⟨0, hm⟩} := by
    ext τ; simp [Fin.ext_iff]
  rw [hfilt, Finset.sum_singleton]

private lemma sum_filter_val_le_succ (g : Fin T → ℝ) {m : ℕ} (hm : m + 1 < T) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ m + 1), g τ =
      g ⟨m + 1, hm⟩ + ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ m), g τ := by
  have hfilt : (Finset.univ.filter fun τ : Fin T ↦ τ.val ≤ m + 1) =
      insert ⟨m + 1, hm⟩ (Finset.univ.filter fun τ : Fin T ↦ τ.val ≤ m) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]

private lemma zeroDispatchState_supplier_eq (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (ω : Ω) :
    ∀ (m : ℕ) (hm : m < T), zeroDispatchState x0 φ ω m hm 0 =
      x0 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ m), φ τ ω 0
  | 0, hm => by simp only [zeroDispatchState, Fin.cons_zero]; rw [sum_filter_val_le_zero _ hm]
  | m + 1, hm => by
      simp only [zeroDispatchState, Fin.cons_zero,
        zeroDispatchState_supplier_eq x0 φ ω m (Nat.lt_of_succ_lt hm),
        sum_filter_val_le_succ _ hm]; ring

private lemma zeroDispatchState_supplier_bounds {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ0 : ∀ t ω, 0 ≤ φ t ω 0) (ω : Ω) (k : ℕ) (hk : k < T) :
    0 ≤ zeroDispatchState x0 φ ω k hk 0 ∧
      zeroDispatchState x0 φ ω k hk 0 ≤ x0 0 + ∑ τ : Fin T, φ τ ω 0 := by
  rw [zeroDispatchState_supplier_eq x0 φ ω k hk]
  exact ⟨add_nonneg (nonneg_of_mem_stateSpace hx0 0) (Finset.sum_nonneg fun τ _ ↦ hφ0 τ ω),
    add_le_add_right (Finset.sum_le_univ_sum_of_nonneg fun τ ↦ hφ0 τ ω) _⟩

private lemma zeroDispatchState_cust_bounds {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω (i : Fin N), 0 ≤ φ t ω i.succ) (ω : Ω) :
    ∀ (k : ℕ) (hk : k < T) (i : Fin N),
      0 ≤ zeroDispatchState x0 φ ω k hk i.succ ∧
        zeroDispatchState x0 φ ω k hk i.succ ≤ inst.cap i.succ
  | 0, hk, i => by
      simp only [zeroDispatchState, Fin.cons_succ]
      refine ⟨posPart_nonneg _, ?_⟩; rw [posPart_def]
      exact max_le (by linarith [le_cap_of_mem_stateSpace hx0 i.succ, hφ ⟨0, hk⟩ ω i])
        (hw.cap_nonneg i.succ)
  | k + 1, hk, i => by
      simp only [zeroDispatchState, Fin.cons_succ]
      have hprev := zeroDispatchState_cust_bounds hw hx0 hφ ω k (Nat.lt_of_succ_lt hk) i
      refine ⟨posPart_nonneg _, ?_⟩; rw [posPart_def]
      exact max_le (by linarith [hprev.2, hφ ⟨k + 1, hk⟩ ω i]) (hw.cap_nonneg i.succ)

private noncomputable def terminalSaleLCRLPlan (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (M : Ω → ℝ) : LCRLPlan N T Ω :=
  ⟨0, 0, fun t ω ↦ if t.val + 1 = T then Fin.cons (M ω) (0 : Fin N → ℝ) else 0, 0,
    fun t ω ↦ zeroDispatchState x0 φ ω t.val t.isLt,
    fun t ω ↦ zeroDispatchLostSales x0 φ ω t.val t.isLt,
    fun ω ↦ if hT : 0 < T then
      postDecisionState (zeroDispatchState x0 φ ω (T - 1) (Nat.sub_lt hT Nat.one_pos))
        (Fin.cons (M ω) (0 : Fin N → ℝ)) else x0⟩

private lemma isPrintedLCRLFeasible_terminalSaleLCRLPlan {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {M : Ω → ℝ} (hM : ∀ ω, 0 ≤ M ω) :
    IsPrintedLCRLFeasible inst x0 φ (terminalSaleLCRLPlan x0 φ M) := by
  have ha_succ : ∀ (t : Fin T) (ω : Ω) (i : Fin N),
      (terminalSaleLCRLPlan x0 φ M).a t ω i.succ = 0 := by
    intro t ω i; dsimp [terminalSaleLCRLPlan]; split_ifs <;> simp
  have hcust := fun ω k hk i ↦
    zeroDispatchState_cust_bounds hw hx0 (fun t ω' i' ↦ hφ t ω' i'.succ) ω k hk i
  rw [isPrintedLCRLFeasible_iff]
  refine ⟨mem_feasibleActionPairs_iff.mp (zero_mem_feasibleActionPairs hx0),
    fun t ω i ↦ by rw [ha_succ, add_zero]; exact (hcust ω t.val t.isLt i).2,
    fun t ω i ↦ by rw [ha_succ]; dsimp [terminalSaleLCRLPlan]; simp,
    fun _ _ ↦ by dsimp [terminalSaleLCRLPlan]; simp, ?_, ?_, ?_,
    fun t ω i ↦ hcust ω t.val t.isLt i,
    fun t ω i ↦ zeroDispatchLostSales_nonneg x0 φ ω t.val t.isLt i⟩
  · intro ⟨k, hk⟩ ω
    cases k with
    | zero =>
      simp only [↓reduceDIte, terminalSaleLCRLPlan, zeroDispatchState, zeroDispatchLostSales,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero]
      exact ⟨trivial, fun i ↦ by linarith [posPart_sub_negPart (x0 i.succ - φ ⟨0, hk⟩ ω i.succ)]⟩
    | succ k =>
      rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k))]
      dsimp only [terminalSaleLCRLPlan]
      simp only [Nat.add_sub_cancel, hk.ne, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero,
        sub_zero, add_zero, zeroDispatchState, zeroDispatchLostSales, Fin.cons_zero, Fin.cons_succ]
      refine ⟨trivial, fun i ↦ ?_⟩
      linarith [posPart_sub_negPart
        (zeroDispatchState x0 φ ω k (Nat.lt_of_succ_lt hk) i.succ - φ ⟨k + 1, hk⟩ ω i.succ)]
  · by_cases hT : 0 < T
    · rw [isTerminalPostState_of_pos hT]; intro ω
      simp [terminalSaleLCRLPlan, hT, Nat.sub_add_cancel hT]
    · obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT
      rw [isTerminalPostState_zero]; intro ω; simp [terminalSaleLCRLPlan]
  · intro t ω j; dsimp [terminalSaleLCRLPlan]; split_ifs
    · exact Fin.cases (by simpa using hM ω) (fun _ ↦ by simp) j
    · simp

/-- Under the verbatim printed LCRL constraints (which omit `∑ⱼ a_{j, t, ω} ≤ x_{0, t, ω}`),
whenever `0 < T` there exists a printed-feasible plan whose terminal post-decision supplier stock
`p.sEnd ω 0` is strictly negative in every scenario `ω : Ω`. -/
theorem exists_printedLCRLFeasible_neg_terminal_supplier
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) (hT : 0 < T)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    ∃ p : LCRLPlan N T Ω, IsPrintedLCRLFeasible inst x0 φ p ∧ ∀ ω : Ω, p.sEnd ω 0 < 0 := by
  let M : Ω → ℝ := fun ω ↦ x0 0 + (∑ τ : Fin T, φ τ ω 0) + 1
  have hM : ∀ ω, 0 ≤ M ω := fun ω ↦ by
    have hs : 0 ≤ ∑ τ : Fin T, φ τ ω 0 := Finset.sum_nonneg fun τ _ ↦ hφ τ ω 0
    linarith [nonneg_of_mem_stateSpace hx0 0]
  refine ⟨terminalSaleLCRLPlan x0 φ M,
    isPrintedLCRLFeasible_terminalSaleLCRLPlan hw hx0 hφ hM, fun ω ↦ ?_⟩
  have hsup := (zeroDispatchState_supplier_bounds hx0 (fun t ω' ↦ hφ t ω' 0) ω
    (T - 1) (Nat.sub_lt hT Nat.one_pos)).2
  dsimp [terminalSaleLCRLPlan]
  rw [dite_eq_left_of_eq_true (eq_true hT), postDecisionState_zero, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  linarith

private lemma lcrlObjective_terminalSaleLCRLPlan [Fintype Ω] [Nonempty Ω]
    (inst : DIRPInstance N) (hT : 0 < T) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (c : Fin (N + 1) → ℝ) (M : ℝ) :
    lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j)
        (terminalSaleLCRLPlan x0 φ (fun _ ↦ M)) =
      lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j)
          (terminalSaleLCRLPlan x0 φ (fun _ ↦ 0)) - (inst.salePrice + c 0) * M := by
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have ha_sum : ∀ μ : ℝ, ∑ t : Fin T, ∑ ω : Ω,
      actionCost inst ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).a t ω)
        ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).b t ω) =
      (Fintype.card Ω : ℝ) * (-inst.salePrice * μ) := fun μ ↦ by
    rw [Finset.sum_eq_single tLast]
    · have hlast : tLast.val + 1 = T := Nat.sub_add_cancel hT
      have hterm : ∀ ω : Ω, actionCost inst ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).a tLast ω)
          ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).b tLast ω) = -inst.salePrice * μ := fun ω ↦ by
        rw [actionCost_def]; simp [terminalSaleLCRLPlan, hlast]
      simp [hterm, nsmul_eq_mul]
    · intro t _ ht_ne
      have hnot : t.val + 1 ≠ T := fun heq ↦ ht_ne (by ext; dsimp [tLast]; omega)
      have hzero : ∀ ω : Ω, actionCost inst ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).a t ω)
          ((terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).b t ω) = 0 := fun ω ↦ by
        have ha0 : (terminalSaleLCRLPlan x0 φ (fun _ ↦ μ)).a t ω = 0 := by
          simp [terminalSaleLCRLPlan, hnot]
        rw [ha0]; exact actionCost_zero inst
      simp [hzero]
    · exact fun hmem ↦ absurd (Finset.mem_univ tLast) hmem
  have hv_sum :
      (∑ ω : Ω, ∑ j : Fin (N + 1), c j * (terminalSaleLCRLPlan x0 φ (fun _ ↦ M)).sEnd ω j) =
        (∑ ω : Ω, ∑ j : Fin (N + 1), c j * (terminalSaleLCRLPlan x0 φ (fun _ ↦ 0)).sEnd ω j) -
          (Fintype.card Ω : ℝ) * (c 0 * M) := by
    have hdiff : ∀ ω : Ω,
        (∑ j : Fin (N + 1), c j * (terminalSaleLCRLPlan x0 φ (fun _ ↦ M)).sEnd ω j) =
          (∑ j : Fin (N + 1), c j * (terminalSaleLCRLPlan x0 φ (fun _ ↦ 0)).sEnd ω j) -
            c 0 * M := by
      intro ω; dsimp [terminalSaleLCRLPlan]
      rw [dite_eq_left_of_eq_true (eq_true hT), dite_eq_left_of_eq_true (eq_true hT)]
      simp only [Fin.sum_univ_succ, postDecisionState_zero, postDecisionState_succ, Fin.cons_zero,
        Fin.cons_succ, Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero]; ring
    simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lcrlObjective_def, lcrlObjective_def, ha_sum M, ha_sum 0, hv_sum]
  dsimp only [terminalSaleLCRLPlan]
  field_simp [hcard_ne]; ring

/-- For any well-posed DIRP instance with positive horizon `0 < T`, nonempty finite scenario set
`Ω`, initial state `x0 ∈ stateSpace inst`, non-negative realizations `φ`, and linear terminal value
approximation `s ↦ ∑ⱼ cⱼ sⱼ` with `0 < inst.salePrice + c 0`, the printed LCRL objective is
unbounded below on `IsPrintedLCRLFeasible`. -/
theorem not_bddBelow_lcrlObjective_printed_linear [Fintype Ω] [Nonempty Ω]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) (hT : 0 < T)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {c : Fin (N + 1) → ℝ} (hc : 0 < inst.salePrice + c 0) :
    (∀ B : ℝ, ∃ p : LCRLPlan N T Ω, IsPrintedLCRLFeasible inst x0 φ p ∧
        lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j) p < B) ∧
      ¬ BddBelow (lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j) ''
        {p | IsPrintedLCRLFeasible inst x0 φ p}) := by
  have hall : ∀ B : ℝ, ∃ p : LCRLPlan N T Ω, IsPrintedLCRLFeasible inst x0 φ p ∧
      lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j) p < B := fun B ↦ by
    let C0 := lcrlObjective inst (fun s ↦ ∑ j : Fin (N + 1), c j * s j)
      (terminalSaleLCRLPlan x0 φ (fun _ ↦ 0))
    let M : ℝ := max 0 ((C0 - B + 1) / (inst.salePrice + c 0))
    have hM1 : (C0 - B + 1) / (inst.salePrice + c 0) ≤ M := le_max_right _ _
    have hmul : C0 - B + 1 ≤ (inst.salePrice + c 0) * M := by
      have := mul_le_mul_of_nonneg_left hM1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    refine ⟨terminalSaleLCRLPlan x0 φ (fun _ ↦ M),
      isPrintedLCRLFeasible_terminalSaleLCRLPlan hw hx0 hφ (fun _ ↦ le_max_left _ _), ?_⟩
    rw [lcrlObjective_terminalSaleLCRLPlan inst hT x0 φ c M]
    change C0 - (inst.salePrice + c 0) * M < B; linarith
  refine ⟨hall, fun ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨p, hp, hlt⟩ := hall (B - 1)
  linarith [hB ⟨p, hp, rfl⟩]

/-- Under the initial zero value-function approximation `vHat = 0` (`w = 0` in CRL initialization),
any well-posed DIRP instance with `0 < inst.salePrice` and `0 < T` has a printed LCRL objective
unbounded below on `IsPrintedLCRLFeasible`. -/
theorem not_bddBelow_lcrlObjective_printed [Fintype Ω] [Nonempty Ω]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) (hρ : 0 < inst.salePrice)
    (hT : 0 < T) {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    (∀ B : ℝ, ∃ p : LCRLPlan N T Ω,
        IsPrintedLCRLFeasible inst x0 φ p ∧ lcrlObjective inst 0 p < B) ∧
      ¬ BddBelow (lcrlObjective inst 0 '' {p | IsPrintedLCRLFeasible inst x0 φ p}) := by
  have hv0 : (0 : (Fin (N + 1) → ℝ) → ℝ) =
      fun s ↦ ∑ j : Fin (N + 1), (0 : Fin (N + 1) → ℝ) j * s j := by ext s; simp
  rw [hv0]; exact not_bddBelow_lcrlObjective_printed_linear hw hT hx0 hφ (by simpa using hρ)

/-- Concrete benchmark counterexample on `viBenchmarkInstance` (`N = 3, q = 2, ρ = 2.5, T = 1,
Ω = Fin 20`): the printed LCRL objective with `vHat = 0` is unbounded below. -/
theorem not_bddBelow_lcrlObjective_printed_viBenchmark
    {x0 : Fin 4 → ℝ} (hx0 : x0 ∈ stateSpace viBenchmarkInstance)
    {φ : Fin 1 → Fin 20 → Fin 4 → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    ¬ BddBelow (lcrlObjective viBenchmarkInstance 0 ''
      {p : LCRLPlan 3 1 (Fin 20) | IsPrintedLCRLFeasible viBenchmarkInstance x0 φ p}) :=
  (not_bddBelow_lcrlObjective_printed isWellPosedDIRP_viBenchmarkInstance
    (by change 0 < (2.5 : ℝ); norm_num) Nat.one_pos hx0 hφ).2

/-- Concrete benchmark counterexample on `largeBenchmarkInstance` (`N = 9, q = 5, ρ = 2.5, T = 1,
Ω = Fin 20`): the printed LCRL objective with `vHat = 0` is unbounded below. -/
theorem not_bddBelow_lcrlObjective_printed_largeBenchmark
    {x0 : Fin 10 → ℝ} (hx0 : x0 ∈ stateSpace largeBenchmarkInstance)
    {φ : Fin 1 → Fin 20 → Fin 10 → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    ¬ BddBelow (lcrlObjective largeBenchmarkInstance 0 ''
      {p : LCRLPlan 9 1 (Fin 20) | IsPrintedLCRLFeasible largeBenchmarkInstance x0 φ p}) :=
  (not_bddBelow_lcrlObjective_printed isWellPosedDIRP_largeBenchmarkInstance
    (by change 0 < (2.5 : ℝ); norm_num) Nat.one_pos hx0 hφ).2

end Counterexamples

/-! ### 4. Repaired Capacitated-Supplier LCRL Formulation and Global MIQP Attainment -/

section RepairedLCRL

variable {N T : ℕ} {Ω : Type*}

/-- Repaired LCRL feasibility predicate augmenting `IsPrintedLCRLFeasible` with the per-epoch
lookahead supplier availability constraint `∑ⱼ a_{j, t, ω} ≤ x_{0, t, ω}`. -/
def IsLCRLFeasible (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) : Prop :=
  IsPrintedLCRLFeasible inst x0 φ p ∧
    ∀ (t : Fin T) (ω : Ω), ∑ j : Fin (N + 1), p.a t ω j ≤ p.x t ω 0

lemma isLCRLFeasible_def (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N T Ω) :
    IsLCRLFeasible inst x0 φ p =
      (IsPrintedLCRLFeasible inst x0 φ p ∧
        ∀ (t : Fin T) (ω : Ω), ∑ j : Fin (N + 1), p.a t ω j ≤ p.x t ω 0) := rfl

@[simp, grind =] lemma isLCRLFeasible_iff {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} :
    IsLCRLFeasible inst x0 φ p ↔
      IsPrintedLCRLFeasible inst x0 φ p ∧
        ∀ (t : Fin T) (ω : Ω), ∑ j : Fin (N + 1), p.a t ω j ≤ p.x t ω 0 := Iff.rfl

lemma IsLCRLFeasible.printed {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} (h : IsLCRLFeasible inst x0 φ p) :
    IsPrintedLCRLFeasible inst x0 φ p := h.1

lemma IsLCRLFeasible.supplier_cap {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} (h : IsLCRLFeasible inst x0 φ p)
    (t : Fin T) (ω : Ω) : ∑ j : Fin (N + 1), p.a t ω j ≤ p.x t ω 0 := h.2 t ω

/-- Under `IsLCRLFeasible`, every lookahead epoch `t` and scenario `ω` satisfies the full
single-period feasibility predicate `IsFeasibleActionPair inst (p.x t ω) (p.a t ω) (p.b t ω)`. -/
theorem IsLCRLFeasible.epoch_isFeasibleActionPair {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N T Ω} (h : IsLCRLFeasible inst x0 φ p)
    (t : Fin T) (ω : Ω) : IsFeasibleActionPair inst (p.x t ω) (p.a t ω) (p.b t ω) :=
  ⟨h.supplier_cap t ω, h.1.2.1 t ω, h.1.2.2.1 t ω, h.1.2.2.2.1 t ω, h.1.2.2.2.2.2.2.1 t ω⟩

/-- Constructive zero-action, zero-dispatch lookahead plan tracking cumulative supplier inflows and
tight customer `posPart` / `negPart` balances across all epochs and scenarios. -/
noncomputable def noActionLCRLPlan (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : LCRLPlan N T Ω where
  a0 := 0
  b0 := 0
  a := 0
  b := 0
  x := fun t ω ↦ zeroDispatchState x0 φ ω t.val t.isLt
  η := fun t ω ↦ zeroDispatchLostSales x0 φ ω t.val t.isLt
  sEnd := fun ω ↦
    if hT : 0 < T then zeroDispatchState x0 φ ω (T - 1) (Nat.sub_lt hT Nat.one_pos) else x0

@[simp, grind =] lemma noActionLCRLPlan_a0 (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : (noActionLCRLPlan x0 φ).a0 = 0 := rfl
@[simp, grind =] lemma noActionLCRLPlan_b0 (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : (noActionLCRLPlan x0 φ).b0 = 0 := rfl
@[simp, grind =] lemma noActionLCRLPlan_a (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : (noActionLCRLPlan x0 φ).a = 0 := rfl
@[simp, grind =] lemma noActionLCRLPlan_b (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : (noActionLCRLPlan x0 φ).b = 0 := rfl

private lemma noActionLCRLPlan_eq_terminalSale_zero (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) :
    noActionLCRLPlan x0 φ = terminalSaleLCRLPlan x0 φ (fun _ ↦ 0) := by
  have hcons0 : (Fin.cons (0 : ℝ) (0 : Fin N → ℝ) : Fin (N + 1) → ℝ) = 0 := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp
  ext <;> dsimp [noActionLCRLPlan, terminalSaleLCRLPlan]
  · split_ifs <;> simp [hcons0]
  · split_ifs with hT
    · rw [hcons0, postDecisionState_zero_action]
    · rfl

/-- Constructive feasibility of `noActionLCRLPlan` for the repaired LCRL model whenever
`IsWellPosedDIRP inst`, `x0 ∈ stateSpace inst`, and `0 ≤ φ t ω j`. -/
theorem isLCRLFeasible_noActionLCRLPlan {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    IsLCRLFeasible inst x0 φ (noActionLCRLPlan x0 φ) := by
  refine ⟨?_, fun t ω ↦ ?_⟩
  · rw [noActionLCRLPlan_eq_terminalSale_zero]
    exact isPrintedLCRLFeasible_terminalSaleLCRLPlan hw hx0 hφ (fun _ ↦ le_rfl)
  · dsimp [noActionLCRLPlan]
    simpa using (zeroDispatchState_supplier_bounds hx0 (fun τ ω' ↦ hφ τ ω' 0) ω t.val t.isLt).1

/-- The repaired LCRL feasible region is nonempty for every well-posed instance, valid initial
state `x0 ∈ stateSpace inst`, and non-negative realization array `φ`. -/
theorem lcrlFeasible_nonempty {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j) :
    {p : LCRLPlan N T Ω | IsLCRLFeasible inst x0 φ p}.Nonempty :=
  ⟨noActionLCRLPlan x0 φ, isLCRLFeasible_noActionLCRLPlan hw hx0 hφ⟩

/-- Under zero supply and demand realizations `φ = 0`, the constant-state plan `idleLCRLPlan x0`
satisfies `IsLCRLFeasible inst x0 0`. -/
theorem isLCRLFeasible_idleLCRLPlan {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst) :
    IsLCRLFeasible inst x0 (0 : Fin T → Ω → Fin (N + 1) → ℝ) (idleLCRLPlan x0) := by
  let p : LCRLPlan N T Ω := idleLCRLPlan x0
  change IsLCRLFeasible inst x0 0 p
  have ha0 : p.a0 = 0 := rfl
  have hb0 : p.b0 = 0 := rfl
  have ha : p.a = 0 := rfl
  have hb : p.b = 0 := rfl
  have hx : p.x = fun _ _ ↦ x0 := rfl
  have hη : p.η = 0 := rfl
  have hs : p.sEnd = fun _ ↦ x0 := rfl
  refine ⟨⟨ha0 ▸ hb0 ▸ mem_feasibleActionPairs_iff.mp (zero_mem_feasibleActionPairs hx0),
    fun _ _ i ↦ by simp [hx, ha, le_cap_of_mem_stateSpace hx0 i.succ],
    fun _ _ _ ↦ by simp [ha, hb], fun _ _ ↦ by simp [hb],
    fun t ω ↦ by split_ifs <;> simp [hx, ha0, ha, hη], ?_,
    fun _ _ _ ↦ by simp [ha],
    fun _ _ i ↦ by simp [hx, nonneg_of_mem_stateSpace hx0 i.succ,
      le_cap_of_mem_stateSpace hx0 i.succ],
    fun _ _ _ ↦ by simp [hη]⟩,
    fun _ _ ↦ by simp [ha, hx, nonneg_of_mem_stateSpace hx0 0]⟩
  by_cases hT : 0 < T
  · rw [isTerminalPostState_of_pos hT]; intro ω; simp [hs, hx, ha]
  · obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT
    rw [isTerminalPostState_zero]; intro ω; simp [hs, ha0]

private lemma supplier_bounds_aux {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} {φ : Fin T → Ω → Fin (N + 1) → ℝ}
    (hφ0 : ∀ t ω, 0 ≤ φ t ω 0) {p : LCRLPlan N T Ω}
    (hp : IsLCRLFeasible inst x0 φ p) (ω : Ω) :
    ∀ (k : ℕ) (hk : k < T),
      0 ≤ p.x ⟨k, hk⟩ ω 0 ∧
        p.x ⟨k, hk⟩ ω 0 ≤
          x0 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ k), φ τ ω 0
  | 0, hk => by
      have heq := (hp.1.2.2.2.2.1.epoch_zero (t := ⟨0, hk⟩) rfl ω).1
      have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), p.a0 j :=
        Finset.sum_nonneg fun j _ ↦ hp.1.1.action_nonneg j
      rw [sum_filter_val_le_zero _ hk]
      exact ⟨by linarith [hp.1.1.sum_le_supplier, hφ0 ⟨0, hk⟩ ω], by linarith⟩
  | k + 1, hk => by
      let hk' := Nat.lt_of_succ_lt hk
      have ih := supplier_bounds_aux hφ0 hp ω k hk'
      have heq := (hp.1.2.2.2.2.1.epoch_succ hk ω).1
      have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), p.a ⟨k, hk'⟩ ω j :=
        Finset.sum_nonneg fun j _ ↦ hp.1.2.2.2.2.2.2.1 ⟨k, hk'⟩ ω j
      rw [sum_filter_val_le_succ _ hk]
      exact ⟨by linarith [hp.2 ⟨k, hk'⟩ ω, hφ0 ⟨k + 1, hk⟩ ω], by linarith⟩

/-- Every plan `p` feasible for the repaired LCRL model maintains non-negative pre-decision
supplier inventory bounded above by cumulative supply `x0 0 + ∑ τ, φ τ ω 0`. -/
theorem supplier_nonneg_of_isLCRLFeasible {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ0 : ∀ t ω, 0 ≤ φ t ω 0)
    {p : LCRLPlan N T Ω} (hp : IsLCRLFeasible inst x0 φ p) (t : Fin T) (ω : Ω) :
    0 ≤ p.x t ω 0 ∧ p.x t ω 0 ≤ x0 0 + ∑ τ : Fin T, φ τ ω 0 := by
  have hb := supplier_bounds_aux hφ0 hp ω t.val t.isLt
  have hle : ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val ≤ t.val), φ τ ω 0 ≤
      ∑ τ : Fin T, φ τ ω 0 :=
    Finset.sum_le_univ_sum_of_nonneg fun τ ↦ hφ0 τ ω
  exact ⟨hb.1, hb.2.trans (by linarith)⟩

/-- Every plan `p` feasible for the repaired LCRL model induces non-negative terminal post-decision
inventories `0 ≤ p.sEnd ω j` (ensuring `√s'_{j, ω}` is well-defined on `[0, ∞)`), with customer
stocks bounded by `inst.cap i.succ` and supplier stock bounded by `x0 0 + ∑ τ, φ τ ω 0`. -/
theorem terminal_nonneg_of_isLCRLFeasible {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ0 : ∀ t ω, 0 ≤ φ t ω 0)
    {p : LCRLPlan N T Ω} (hp : IsLCRLFeasible inst x0 φ p) (ω : Ω) :
    (∀ j : Fin (N + 1), 0 ≤ p.sEnd ω j) ∧
      (∀ i : Fin N, p.sEnd ω i.succ ≤ inst.cap i.succ) ∧
      p.sEnd ω 0 ≤ x0 0 + ∑ τ : Fin T, φ τ ω 0 := by
  by_cases hT : 0 < T
  · let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    have hEnd := (isTerminalPostState_of_pos hT).mp hp.1.2.2.2.2.2.1 ω
    have hsup := supplier_nonneg_of_isLCRLFeasible hφ0 hp tLast ω
    have hcap := hp.2 tLast ω
    have ha_nn : ∀ j : Fin (N + 1), 0 ≤ p.a tLast ω j := hp.1.2.2.2.2.2.2.1 tLast ω
    have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), p.a tLast ω j := Finset.sum_nonneg fun j _ ↦ ha_nn j
    have hj_nn : ∀ j : Fin (N + 1), 0 ≤ postDecisionState (p.x tLast ω) (p.a tLast ω) j := by
      intro j; refine Fin.cases ?_ ?_ j
      · rw [postDecisionState_zero]; linarith
      · intro i; rw [postDecisionState_succ]
        exact add_nonneg (hp.1.2.2.2.2.2.2.2.1 tLast ω i).1 (ha_nn i.succ)
    rw [hEnd]
    refine ⟨hj_nn, fun i ↦ ?_, ?_⟩
    · rw [postDecisionState_succ]; exact hp.1.2.1 tLast ω i
    · rw [postDecisionState_zero]; linarith
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    have hEnd := (isTerminalPostState_zero x0 p).mp hp.1.2.2.2.2.2.1 ω
    have hmem : postDecisionState x0 p.a0 ∈ stateSpace inst :=
      postDecisionState_mem_stateSpace hx0 ⟨p.b0, hp.1.1⟩
    rw [hEnd]
    refine ⟨fun j ↦ nonneg_of_mem_stateSpace hmem j,
      fun i ↦ le_cap_of_mem_stateSpace hmem i.succ, ?_⟩
    have hsum0 : (∑ τ : Fin 0, φ τ ω 0) = 0 := Finset.sum_empty
    rw [postDecisionState_zero, hsum0, add_zero]
    have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), p.a0 j :=
      Finset.sum_nonneg fun j _ ↦ hp.1.1.action_nonneg j
    linarith

/-- Explicit coordinate upper bound `p.η t ω i ≤ inst.cap i.succ + φ t ω i.succ` on customer
lost-sales variables for any feasible LCRL plan. -/
theorem lostSales_le_of_isLCRLFeasible {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ}
    {p : LCRLPlan N T Ω} (hp : IsLCRLFeasible inst x0 φ p)
    (t : Fin T) (ω : Ω) (i : Fin N) :
    p.η t ω i ≤ inst.cap i.succ + φ t ω i.succ := by
  have hx_le : p.x t ω i.succ ≤ inst.cap i.succ := (hp.1.2.2.2.2.2.2.2.1 t ω i).2
  by_cases ht : t.val = 0
  · have heq := (hp.1.2.2.2.2.1.epoch_zero ht ω).2 i
    have hx0_nn : 0 ≤ x0 i.succ := nonneg_of_mem_stateSpace hx0 i.succ
    have ha0_nn : 0 ≤ p.a0 i.succ := hp.1.1.action_nonneg i.succ
    linarith
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht
    have hk : k + 1 < T := by omega
    have ht_eq : t = ⟨k + 1, hk⟩ := Fin.ext hk_eq
    subst ht_eq
    have heq := (hp.1.2.2.2.2.1.epoch_succ hk ω).2 i
    have hprev_nn : 0 ≤ p.x ⟨k, Nat.lt_of_succ_lt hk⟩ ω i.succ :=
      (hp.1.2.2.2.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩ ω i).1
    have ha_nn : 0 ≤ p.a ⟨k, Nat.lt_of_succ_lt hk⟩ ω i.succ :=
      hp.1.2.2.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩ ω i.succ
    linarith

private def lcrlRealBox (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) : Set (LCRLRealVars N T Ω) :=
  let uSup : Ω → ℝ := fun ω ↦ x0 0 + ∑ τ : Fin T, φ τ ω 0
  (Set.pi Set.univ fun _ : Fin (N + 1) ↦ Set.Icc 0 (x0 0)) ×ˢ
    (Set.pi Set.univ fun _ : Fin T ↦ Set.pi Set.univ fun ω : Ω ↦
      Set.pi Set.univ fun _ : Fin (N + 1) ↦ Set.Icc 0 (uSup ω)) ×ˢ
    (Set.pi Set.univ fun _ : Fin T ↦ Set.pi Set.univ fun ω : Ω ↦
      Set.pi Set.univ fun j : Fin (N + 1) ↦ Set.Icc 0 (max (uSup ω) (inst.cap j))) ×ˢ
    (Set.pi Set.univ fun t : Fin T ↦ Set.pi Set.univ fun ω : Ω ↦
      Set.pi Set.univ fun i : Fin N ↦ Set.Icc 0 (inst.cap i.succ + φ t ω i.succ)) ×ˢ
    (Set.pi Set.univ fun ω : Ω ↦
      Set.pi Set.univ fun j : Fin (N + 1) ↦ Set.Icc 0 (max (uSup ω) (inst.cap j)))

private lemma isCompact_lcrlRealBox (inst : DIRPInstance N)
    (x0 : Fin (N + 1) → ℝ) (φ : Fin T → Ω → Fin (N + 1) → ℝ) :
    IsCompact (lcrlRealBox inst x0 φ) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma realVarsOfPlan_mem_lcrlRealBox {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ0 : ∀ t ω, 0 ≤ φ t ω 0)
    {p : LCRLPlan N T Ω} (hp : IsLCRLFeasible inst x0 φ p) :
    realVarsOfPlan p ∈ lcrlRealBox inst x0 φ := by
  dsimp [lcrlRealBox, realVarsOfPlan]
  refine ⟨fun j _ ↦ ⟨hp.1.1.action_nonneg j, hp.1.1.action_le_supplier j⟩,
    fun t _ ω _ j _ ↦ ?_, fun t _ ω _ j _ ↦ ?_, fun t _ ω _ i _ ↦ ?_, fun ω _ j _ ↦ ?_⟩
  · have hsup := (supplier_nonneg_of_isLCRLFeasible hφ0 hp t ω).2
    have hfe := hp.epoch_isFeasibleActionPair t ω
    exact ⟨hfe.action_nonneg j, (hfe.action_le_supplier j).trans hsup⟩
  · refine Fin.cases ?_ ?_ j
    · have hsup := supplier_nonneg_of_isLCRLFeasible hφ0 hp t ω
      exact ⟨hsup.1, hsup.2.trans (le_max_left _ _)⟩
    · intro i
      have hcust := hp.1.2.2.2.2.2.2.2.1 t ω i
      exact ⟨hcust.1, hcust.2.trans (le_max_right _ _)⟩
  · exact ⟨hp.1.2.2.2.2.2.2.2.2 t ω i, lostSales_le_of_isLCRLFeasible hx0 hp t ω i⟩
  · have hterm := terminal_nonneg_of_isLCRLFeasible hx0 hφ0 hp ω
    refine Fin.cases ?_ ?_ j
    · exact ⟨hterm.1 0, hterm.2.2.trans (le_max_left _ _)⟩
    · intro i
      exact ⟨hterm.1 i.succ, (hterm.2.1 i).trans (le_max_right _ _)⟩

private lemma isClosed_forall {α β : Type*} [TopologicalSpace α] {P : β → α → Prop}
    (h : ∀ b, IsClosed {x | P b x}) : IsClosed {x | ∀ b, P b x} := by
  simpa [Set.ofPred_forall] using isClosed_iInter h

/-- For any fixed integer vehicle schedule `(b0, b)`, the real feasible fiber of `IsLCRLFeasible`
is closed. -/
theorem isClosed_lcrlRealFiber (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin T → Ω → Fin (N + 1) → ℝ) (b0 : Fin N → ℕ) (b : Fin T → Ω → Fin N → ℕ) :
    IsClosed {r : LCRLRealVars N T Ω | IsLCRLFeasible inst x0 φ (planOfRealVars b0 b r)} := by
  have h0 : IsClosed {r : LCRLRealVars N T Ω | IsFeasibleActionPair inst x0 r.1 b0} :=
    (isClosed_feasibleActionFiber inst x0 b0).preimage continuous_fst
  have h1 : IsClosed {r : LCRLRealVars N T Ω |
      ∀ t ω (i : Fin N), r.2.2.1 t ω i.succ + r.2.1 t ω i.succ ≤ inst.cap i.succ} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun i ↦
      isClosed_le ((cont_rv_x t ω i.succ).add (cont_rv_a t ω i.succ)) continuous_const
  have h2 : IsClosed {r : LCRLRealVars N T Ω |
      ∀ t ω (i : Fin N), r.2.1 t ω i.succ ≤ inst.vehicleCap * (b t ω i : ℝ)} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun i ↦
      isClosed_le (cont_rv_a t ω i.succ) continuous_const
  have h3 : IsClosed {r : LCRLRealVars N T Ω | ∀ t ω, ∑ i : Fin N, b t ω i ≤ inst.fleetSize} :=
    isClosed_const
  have h4 : IsClosed {r : LCRLRealVars N T Ω |
      IsLookaheadInventoryChain x0 φ (planOfRealVars b0 b r)} := by
    refine isClosed_forall fun t ↦ isClosed_forall fun ω ↦ ?_
    dsimp only [planOfRealVars]; split_ifs
    · exact (isClosed_eq (cont_rv_x t ω 0)
        ((continuous_const (y := x0 0 + φ t ω 0)).sub
          (continuous_finsetSum Finset.univ fun j _ ↦ cont_rv_a0 j))).inter
        (isClosed_forall fun i ↦ isClosed_eq (cont_rv_x t ω i.succ)
          (((continuous_const (y := x0 i.succ - φ t ω i.succ)).add (cont_rv_a0 i.succ)).add
            (cont_rv_η t ω i)))
    · let prev : Fin T := ⟨t.val - 1, (Nat.sub_le t.val 1).trans_lt t.isLt⟩
      exact (isClosed_eq (cont_rv_x t ω 0)
        (((cont_rv_x prev ω 0).add (continuous_const (y := φ t ω 0))).sub
          (continuous_finsetSum Finset.univ fun j _ ↦ cont_rv_a prev ω j))).inter
        (isClosed_forall fun i ↦ isClosed_eq (cont_rv_x t ω i.succ)
          ((((cont_rv_x prev ω i.succ).sub (continuous_const (y := φ t ω i.succ))).add
            (cont_rv_a prev ω i.succ)).add (cont_rv_η t ω i)))
  have h5 : IsClosed {r : LCRLRealVars N T Ω |
      IsTerminalPostState x0 (planOfRealVars b0 b r)} := by
    by_cases hT : 0 < T
    · let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      have heq : {r : LCRLRealVars N T Ω | IsTerminalPostState x0 (planOfRealVars b0 b r)} =
          {r | ∀ ω j, r.2.2.2.2 ω j = postDecisionState (r.2.2.1 tLast ω) (r.2.1 tLast ω) j} := by
        ext r; simp [isTerminalPostState_of_pos hT, planOfRealVars, funext_iff]; rfl
      rw [heq]; refine isClosed_forall fun ω ↦ isClosed_forall fun j ↦ isClosed_eq (cont_rv_s ω j)
        (((continuous_apply j).comp continuous_postDecisionState).comp
          ((continuous_pi fun k ↦ cont_rv_x tLast ω k).prodMk (cont_rv_aVec tLast ω)))
    · obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT
      have heq : {r : LCRLRealVars N 0 Ω | IsTerminalPostState x0 (planOfRealVars b0 b r)} =
          {r | ∀ ω j, r.2.2.2.2 ω j = postDecisionState x0 r.1 j} := by
        ext r; simp [isTerminalPostState_zero, planOfRealVars, funext_iff]
      rw [heq]; refine isClosed_forall fun ω ↦ isClosed_forall fun j ↦ isClosed_eq (cont_rv_s ω j)
        (((continuous_apply j).comp continuous_postDecisionState).comp
          (continuous_const.prodMk continuous_fst))
  have h6 : IsClosed {r : LCRLRealVars N T Ω | ∀ t ω j, 0 ≤ r.2.1 t ω j} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun j ↦
      isClosed_le continuous_const (cont_rv_a t ω j)
  have h7 : IsClosed {r : LCRLRealVars N T Ω |
      ∀ t ω (i : Fin N), 0 ≤ r.2.2.1 t ω i.succ ∧ r.2.2.1 t ω i.succ ≤ inst.cap i.succ} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun i ↦
      (isClosed_le continuous_const (cont_rv_x t ω i.succ)).inter
        (isClosed_le (cont_rv_x t ω i.succ) continuous_const)
  have h8 : IsClosed {r : LCRLRealVars N T Ω | ∀ t ω i, 0 ≤ r.2.2.2.1 t ω i} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun i ↦
      isClosed_le continuous_const (cont_rv_η t ω i)
  have h9 : IsClosed {r : LCRLRealVars N T Ω |
      ∀ t ω, ∑ j : Fin (N + 1), r.2.1 t ω j ≤ r.2.2.1 t ω 0} :=
    isClosed_forall fun t ↦ isClosed_forall fun ω ↦
      isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦ cont_rv_a t ω j) (cont_rv_x t ω 0)
  exact (h0.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8)))))))
    ).inter h9

/-- For any fixed integer vehicle schedule `(b0, b)`, the real decision fiber of `IsLCRLFeasible`
is compact. -/
theorem isCompact_lcrlRealFiber {inst : DIRPInstance N}
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ0 : ∀ t ω, 0 ≤ φ t ω 0)
    (b0 : Fin N → ℕ) (b : Fin T → Ω → Fin N → ℕ) :
    IsCompact {r : LCRLRealVars N T Ω | IsLCRLFeasible inst x0 φ (planOfRealVars b0 b r)} :=
  (isCompact_lcrlRealBox inst x0 φ).of_isClosed_subset
    (isClosed_lcrlRealFiber inst x0 φ b0 b) fun _ hr ↦
      realVarsOfPlan_mem_lcrlRealBox hx0 hφ0 hr

/-- Finite enumeration of all fleet-feasible first-stage and lookahead integer vehicle schedules
`(b0, b)` over a finite scenario set `Ω`. -/
noncomputable def lcrlVehicleScheduleFinset [Fintype Ω] (N T fleetSize : ℕ) :
    Finset ((Fin N → ℕ) × (Fin T → Ω → Fin N → ℕ)) :=
  let _ : DecidableEq Ω := Classical.decEq Ω
  feasibleVehicleFinset N fleetSize ×ˢ
    Fintype.piFinset fun _ : Fin T ↦ Fintype.piFinset fun _ : Ω ↦
      feasibleVehicleFinset N fleetSize

@[simp, grind =] lemma mem_lcrlVehicleScheduleFinset_iff [Fintype Ω] {fleetSize : ℕ}
    {sched : (Fin N → ℕ) × (Fin T → Ω → Fin N → ℕ)} :
    sched ∈ lcrlVehicleScheduleFinset N T fleetSize ↔
      ∑ i : Fin N, sched.1 i ≤ fleetSize ∧
        ∀ (t : Fin T) (ω : Ω), ∑ i : Fin N, sched.2 t ω i ≤ fleetSize := by
  classical
  simp [lcrlVehicleScheduleFinset]

/-- Global MIQP minimum attainment for the repaired LCRL program: for any well-posed DIRP instance,
finite scenario set `Ω`, initial state `x0 ∈ stateSpace inst`, non-negative realizations `φ`, and
continuous value approximation `vHat`, `lcrlObjective inst vHat` attains its global minimum on
`{p | IsLCRLFeasible inst x0 φ p}`. -/
theorem exists_isLeast_lcrlObjective [Fintype Ω]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {vHat : (Fin (N + 1) → ℝ) → ℝ} (hv : Continuous vHat) :
    ∃ pStar : LCRLPlan N T Ω,
      IsLCRLFeasible inst x0 φ pStar ∧
        IsLeast (lcrlObjective inst vHat '' {p | IsLCRLFeasible inst x0 φ p})
          (lcrlObjective inst vHat pStar) := by
  classical
  let B : Finset ((Fin N → ℕ) × (Fin T → Ω → Fin N → ℕ)) :=
    (lcrlVehicleScheduleFinset N T inst.fleetSize).filter fun sched ↦
      {r : LCRLRealVars N T Ω | IsLCRLFeasible inst x0 φ (planOfRealVars sched.1 sched.2 r)
        }.Nonempty
  have hBne : B.Nonempty := by
    let p0 := noActionLCRLPlan x0 φ
    have hp0 := isLCRLFeasible_noActionLCRLPlan hw hx0 hφ
    refine ⟨(p0.b0, p0.b), Finset.mem_filter.mpr ⟨mem_lcrlVehicleScheduleFinset_iff.mpr
      ⟨hp0.1.1.sum_vehicles_le, hp0.1.2.2.2.1⟩, ⟨realVarsOfPlan p0, hp0⟩⟩⟩
  have hfiberMin : ∀ sched ∈ B, ∃ r : LCRLRealVars N T Ω,
      IsLCRLFeasible inst x0 φ (planOfRealVars sched.1 sched.2 r) ∧
        ∀ r' : LCRLRealVars N T Ω,
          IsLCRLFeasible inst x0 φ (planOfRealVars sched.1 sched.2 r') →
            lcrlObjective inst vHat (planOfRealVars sched.1 sched.2 r) ≤
              lcrlObjective inst vHat (planOfRealVars sched.1 sched.2 r') := by
    intro sched hsched
    obtain ⟨r, hr_mem, hr_min⟩ :=
      (isCompact_lcrlRealFiber hx0 (fun t ω ↦ hφ t ω 0) sched.1 sched.2).exists_isMinOn
        (Finset.mem_filter.mp hsched).2
        (continuous_lcrlObjective_realVars inst hv sched.1 sched.2).continuousOn
    exact ⟨r, hr_mem, fun r' hr' ↦ isMinOn_iff.mp hr_min r' hr'⟩
  choose rOpt hrOpt_feas hrOpt_min using hfiberMin
  let g : ((Fin N → ℕ) × (Fin T → Ω → Fin N → ℕ)) → ℝ := fun sched ↦
    if hs : sched ∈ B then lcrlObjective inst vHat (planOfRealVars sched.1 sched.2 (rOpt sched hs))
    else 0
  obtain ⟨sStar, hsStar, hsStar_min⟩ := B.exists_min_image g hBne
  let pStar := planOfRealVars sStar.1 sStar.2 (rOpt sStar hsStar)
  refine ⟨pStar, hrOpt_feas sStar hsStar, ⟨pStar, hrOpt_feas sStar hsStar, rfl⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  have hs' : (p'.b0, p'.b) ∈ B := Finset.mem_filter.mpr
    ⟨mem_lcrlVehicleScheduleFinset_iff.mpr ⟨hp'.1.1.sum_vehicles_le, hp'.1.2.2.2.1⟩,
      ⟨realVarsOfPlan p', hp'⟩⟩
  have h1 : lcrlObjective inst vHat pStar ≤
      lcrlObjective inst vHat (planOfRealVars p'.b0 p'.b (rOpt (p'.b0, p'.b) hs')) := by
    simpa [g, pStar, hsStar, hs'] using hsStar_min (p'.b0, p'.b) hs'
  exact h1.trans (hrOpt_min (p'.b0, p'.b) hs' (realVarsOfPlan p') hp')

/-- Under the hypotheses of `exists_isLeast_lcrlObjective`, `lcrlObjective inst vHat` is bounded
below on `{p | IsLCRLFeasible inst x0 φ p}` (contrasting directly with
`not_bddBelow_lcrlObjective_printed` for the un-repaired model). -/
theorem bddBelow_lcrlObjective [Fintype Ω]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst)
    {φ : Fin T → Ω → Fin (N + 1) → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {vHat : (Fin (N + 1) → ℝ) → ℝ} (hv : Continuous vHat) :
    BddBelow (lcrlObjective inst vHat '' {p | IsLCRLFeasible inst x0 φ p}) := by
  obtain ⟨_, _, hLeast⟩ := exists_isLeast_lcrlObjective hw hx0 hφ hv
  exact hLeast.bddBelow

end RepairedLCRL

/-! ### 5. Exact Structural Reductions (`T = 0`, `T = 1`) and Benchmark Attainment -/

section ReductionsAndBenchmarks

variable {N : ℕ} {Ω : Type*}

/-- Exact characterization of zero-horizon (`T = 0`) LCRL feasibility: `IsLCRLFeasible` reduces to
first-stage action-pair feasibility `IsFeasibleActionPair inst x0 p.a0 p.b0` together with terminal
post-decision assignment `∀ ω, p.sEnd ω = postDecisionState x0 p.a0`. -/
@[grind =] theorem lcrl_zero_horizon_iff (inst : DIRPInstance N) (x0 : Fin (N + 1) → ℝ)
    (φ : Fin 0 → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N 0 Ω) :
    IsLCRLFeasible inst x0 φ p ↔
      IsFeasibleActionPair inst x0 p.a0 p.b0 ∧
        ∀ ω : Ω, p.sEnd ω = postDecisionState x0 p.a0 := by
  simp [IsLCRLFeasible, IsPrintedLCRLFeasible]

/-- On any zero-horizon (`T = 0`) LCRL-feasible plan over a nonempty finite scenario set `Ω`,
`lcrlObjective` collapses identically to the one-step CRL objective
`actionCost inst p.a0 p.b0 + vHat (postDecisionState x0 p.a0)`. -/
theorem lcrlObjective_zero_horizon_eq [Fintype Ω] [Nonempty Ω]
    (inst : DIRPInstance N) (vHat : (Fin (N + 1) → ℝ) → ℝ)
    {x0 : Fin (N + 1) → ℝ} {φ : Fin 0 → Ω → Fin (N + 1) → ℝ}
    {p : LCRLPlan N 0 Ω} (hp : IsLCRLFeasible inst x0 φ p) :
    lcrlObjective inst vHat p = actionCost inst p.a0 p.b0 + vHat (postDecisionState x0 p.a0) := by
  have hEnd := (lcrl_zero_horizon_iff inst x0 φ p).mp hp |>.2
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [lcrlObjective_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, hEnd, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne]

/-- Exact equality of objective value sets and optimal values (`sInf`) between `T = 0` LCRL and
one-step CRL on `feasibleActionPairs inst x0`. -/
theorem sInf_lcrlObjective_zero_horizon_eq [Fintype Ω] [Nonempty Ω]
    (inst : DIRPInstance N) (vHat : (Fin (N + 1) → ℝ) → ℝ)
    (x0 : Fin (N + 1) → ℝ) (φ : Fin 0 → Ω → Fin (N + 1) → ℝ) :
    lcrlObjective inst vHat '' {p : LCRLPlan N 0 Ω | IsLCRLFeasible inst x0 φ p} =
        (fun ab ↦ actionCost inst ab.1 ab.2 + vHat (postDecisionState x0 ab.1)) ''
          feasibleActionPairs inst x0 ∧
      sInf (lcrlObjective inst vHat '' {p : LCRLPlan N 0 Ω | IsLCRLFeasible inst x0 φ p}) =
        sInf ((fun ab ↦ actionCost inst ab.1 ab.2 + vHat (postDecisionState x0 ab.1)) ''
          feasibleActionPairs inst x0) := by
  have himg : lcrlObjective inst vHat '' {p : LCRLPlan N 0 Ω | IsLCRLFeasible inst x0 φ p} =
      (fun ab ↦ actionCost inst ab.1 ab.2 + vHat (postDecisionState x0 ab.1)) ''
        feasibleActionPairs inst x0 := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [lcrlObjective_zero_horizon_eq inst vHat hp]
      exact ⟨(p.a0, p.b0), ((lcrl_zero_horizon_iff inst x0 φ p).mp hp).1, rfl⟩
    · rintro ⟨⟨a0, b0⟩, hab, rfl⟩
      let p : LCRLPlan N 0 Ω :=
        ⟨a0, b0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ ↦ postDecisionState x0 a0⟩
      have hp : IsLCRLFeasible inst x0 φ p :=
        (lcrl_zero_horizon_iff inst x0 φ p).mpr ⟨hab, fun _ ↦ rfl⟩
      exact ⟨p, hp, lcrlObjective_zero_horizon_eq inst vHat hp⟩
  exact ⟨himg, congrArg sInf himg⟩

/-- Canonical tightening of customer inventory and lost-sales variables in a one-step (`T = 1`)
lookahead plan, replacing `(x_{i, 1, ω}, η_{i, 1, ω})` with
`(posPart (s_i - φ_{i, 1, ω}), negPart (s_i - φ_{i, 1, ω}))` for `s = postDecisionState x0 p.a0`. -/
noncomputable def tightenOneStepPlan (x0 : Fin (N + 1) → ℝ)
    (φ : Fin 1 → Ω → Fin (N + 1) → ℝ) (p : LCRLPlan N 1 Ω) : LCRLPlan N 1 Ω :=
  let xTight : Ω → Fin (N + 1) → ℝ := fun ω ↦
    Fin.cons (p.x 0 ω 0)
      (fun i ↦ posPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ))
  ⟨p.a0, p.b0, p.a, p.b, fun _ ω ↦ xTight ω,
    fun _ ω i ↦ negPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ),
    fun ω ↦ postDecisionState (xTight ω) (p.a 0 ω)⟩

/-- One-step lookahead (`T = 1`) lost-sales tightness theorem: for any feasible `T = 1` plan `p`,
`tightenOneStepPlan x0 φ p` remains feasible, evaluates each epoch-`1` customer state cost to the
exact MDP customer stochasticity cost `custStochCost inst (postDecisionState x0 p.a0 i.succ)
(φ 0 ω i.succ)`, and weakly improves `lcrlObjective inst vHat` whenever marginal terminal value
decreases in customer stock do not exceed `h_c + ℓ`. -/
theorem exists_tight_lostSales_oneStep_lcrl [Fintype Ω] [Nonempty Ω]
    {inst : DIRPInstance N} {x0 : Fin (N + 1) → ℝ}
    {φ : Fin 1 → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N 1 Ω}
    (hp : IsLCRLFeasible inst x0 φ p)
    {vHat : (Fin (N + 1) → ℝ) → ℝ}
    (hv : ∀ s1 s2 : Fin (N + 1) → ℝ,
      (∀ i : Fin N, s1 i.succ ≤ s2 i.succ) → s1 0 = s2 0 →
        vHat s1 - vHat s2 ≤
          ∑ i : Fin N, (inst.custHoldCost + inst.lostSalePenalty) * (s2 i.succ - s1 i.succ)) :
    let q := tightenOneStepPlan x0 φ p
    IsLCRLFeasible inst x0 φ q ∧
      (∀ ω : Ω,
        lcrlEpochStateCost inst q 0 ω =
          inst.supplierHoldCost * p.x 0 ω 0 +
            ∑ i : Fin N, custStochCost inst (postDecisionState x0 p.a0 i.succ) (φ 0 ω i.succ)) ∧
      lcrlObjective inst vHat q ≤ lcrlObjective inst vHat p := by
  intro q
  have hqx0 : ∀ ω : Ω, q.x 0 ω 0 = p.x 0 ω 0 := fun _ ↦ rfl
  have hqxs : ∀ (ω : Ω) (i : Fin N),
      q.x 0 ω i.succ = posPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ) := fun _ _ ↦ rfl
  have hqη : ∀ (ω : Ω) (i : Fin N),
      q.η 0 ω i = negPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ) := fun _ _ ↦ rfl
  have hqs0 : ∀ ω : Ω, q.sEnd ω 0 = p.x 0 ω 0 - ∑ j : Fin (N + 1), p.a 0 ω j := fun _ ↦ rfl
  have hqss : ∀ (ω : Ω) (i : Fin N), q.sEnd ω i.succ = q.x 0 ω i.succ + p.a 0 ω i.succ :=
    fun _ _ ↦ rfl
  have hbal : ∀ (ω : Ω) (i : Fin N),
      p.x 0 ω i.succ - p.η 0 ω i = postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ := by
    intro ω i
    have heq := (hp.1.2.2.2.2.1.epoch_zero (t := (0 : Fin 1)) rfl ω).2 i
    rw [postDecisionState_succ]; linarith
  have hx_le : ∀ (ω : Ω) (i : Fin N), q.x 0 ω i.succ ≤ p.x 0 ω i.succ := by
    intro ω i
    rw [hqxs, posPart_def]
    exact max_le (by linarith [hbal ω i, hp.1.2.2.2.2.2.2.2.2 0 ω i])
      (hp.1.2.2.2.2.2.2.2.1 0 ω i).1
  have hΔ_eq : ∀ (ω : Ω) (i : Fin N),
      p.η 0 ω i - q.η 0 ω i = p.x 0 ω i.succ - q.x 0 ω i.succ := by
    intro ω i
    rw [hqxs, hqη]
    linarith [hbal ω i, posPart_sub_negPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ)]
  have hq_feas : IsLCRLFeasible inst x0 φ q := by
    refine ⟨⟨hp.1.1, ?_, hp.1.2.2.1, hp.1.2.2.2.1, ?_, ?_, hp.1.2.2.2.2.2.2.1, ?_,
      fun t ω i ↦ negPart_nonneg _⟩, ?_⟩
    · intro t ω i; obtain rfl : t = 0 := Subsingleton.elim t 0
      change q.x 0 ω i.succ + p.a 0 ω i.succ ≤ inst.cap i.succ
      linarith [hx_le ω i, hp.1.2.1 0 ω i]
    · intro t ω; obtain rfl : t = 0 := Subsingleton.elim t 0
      simp only [Fin.val_zero, ↓reduceDIte]
      refine ⟨(hp.1.2.2.2.2.1.epoch_zero (t := (0 : Fin 1)) rfl ω).1, fun i ↦ ?_⟩
      have hp_st := posPart_sub_negPart (postDecisionState x0 p.a0 i.succ - φ 0 ω i.succ)
      rw [hqxs, hqη, postDecisionState_succ]
      rw [postDecisionState_succ] at hp_st
      change _ = x0 i.succ - φ 0 ω i.succ + p.a0 i.succ + _
      linarith
    · rw [isTerminalPostState_one]; intro ω; rfl
    · intro t ω i; obtain rfl : t = 0 := Subsingleton.elim t 0
      exact ⟨by rw [hqxs ω i]; exact posPart_nonneg _,
        (hx_le ω i).trans (hp.1.2.2.2.2.2.2.2.1 0 ω i).2⟩
    · intro t ω; obtain rfl : t = 0 := Subsingleton.elim t 0; exact hp.2 0 ω
  have hq_st : ∀ ω : Ω,
      lcrlEpochStateCost inst q 0 ω =
        inst.supplierHoldCost * p.x 0 ω 0 +
          ∑ i : Fin N, custStochCost inst (postDecisionState x0 p.a0 i.succ) (φ 0 ω i.succ) := by
    intro ω
    rw [lcrlEpochStateCost_def, hqx0]
    refine congrArg (inst.supplierHoldCost * p.x 0 ω 0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hqxs, hqη, custStochCost_def]
  refine ⟨hq_feas, hq_st, ?_⟩
  rw [lcrlObjective_eq_epochCosts, lcrlObjective_eq_epochCosts]
  have ha_eq :
      ∑ t : Fin 1, ∑ ω : Ω, lcrlEpochActionCost inst q t ω =
        ∑ t : Fin 1, ∑ ω : Ω, lcrlEpochActionCost inst p t ω := rfl
  have ha0_eq : actionCost inst q.a0 q.b0 = actionCost inst p.a0 p.b0 := rfl
  rw [ha0_eq, ha_eq]
  have hω_bound : ∀ ω : Ω,
      lcrlEpochStateCost inst q 0 ω + vHat (q.sEnd ω) ≤
        lcrlEpochStateCost inst p 0 ω + vHat (p.sEnd ω) := by
    intro ω
    have hpEnd := (isTerminalPostState_one x0 p).mp hp.1.2.2.2.2.2.1 ω
    have hs_le : ∀ i : Fin N, q.sEnd ω i.succ ≤ p.sEnd ω i.succ := by
      intro i; rw [hqss, hpEnd, postDecisionState_succ]; linarith [hx_le ω i]
    have hs_zero : q.sEnd ω 0 = p.sEnd ω 0 := by
      rw [hqs0, hpEnd, postDecisionState_zero]
    have hv_diff := hv (q.sEnd ω) (p.sEnd ω) hs_le hs_zero
    have hs_diff : ∀ i : Fin N,
        p.sEnd ω i.succ - q.sEnd ω i.succ = p.x 0 ω i.succ - q.x 0 ω i.succ := by
      intro i; rw [hqss, hpEnd, postDecisionState_succ]; ring
    have hst_diff :
        lcrlEpochStateCost inst p 0 ω - lcrlEpochStateCost inst q 0 ω =
          ∑ i : Fin N, (inst.custHoldCost + inst.lostSalePenalty) *
            (p.sEnd ω i.succ - q.sEnd ω i.succ) := by
      rw [lcrlEpochStateCost_def, lcrlEpochStateCost_def, hqx0, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hs_diff i]
      have hmul_Δ := congrArg (inst.lostSalePenalty * ·) (hΔ_eq ω i)
      linarith
    linarith
  have hsum_le :
      (∑ ω : Ω, lcrlEpochStateCost inst q 0 ω) + (∑ ω : Ω, vHat (q.sEnd ω)) ≤
        (∑ ω : Ω, lcrlEpochStateCost inst p 0 ω) + (∑ ω : Ω, vHat (p.sEnd ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ ↦ hω_bound ω
  have hc_nn : 0 ≤ 1 / (Fintype.card Ω : ℝ) := by positivity
  simp only [Fin.sum_univ_one]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hc_nn
  linarith

/-- Specialization of `exists_tight_lostSales_oneStep_lcrl` to `vHat = 0` on any well-posed DIRP
instance. -/
theorem exists_tight_lostSales_oneStep_lcrl_zero_vHat [Fintype Ω] [Nonempty Ω]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) {x0 : Fin (N + 1) → ℝ}
    {φ : Fin 1 → Ω → Fin (N + 1) → ℝ} {p : LCRLPlan N 1 Ω}
    (hp : IsLCRLFeasible inst x0 φ p) :
    let q := tightenOneStepPlan x0 φ p
    IsLCRLFeasible inst x0 φ q ∧
      (∀ ω : Ω,
        lcrlEpochStateCost inst q 0 ω =
          inst.supplierHoldCost * p.x 0 ω 0 +
            ∑ i : Fin N, custStochCost inst (postDecisionState x0 p.a0 i.succ) (φ 0 ω i.succ)) ∧
      lcrlObjective inst 0 q ≤ lcrlObjective inst 0 p := by
  refine exists_tight_lostSales_oneStep_lcrl hp fun s1 s2 hs_le _ ↦ ?_
  simp only [Pi.zero_apply, sub_self]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sub_nonneg.mpr (hs_le i))
  exact add_nonneg hw.custHoldCost_nonneg hw.lostSalePenalty_nonneg

/-- Concrete global MIQP attainment on `viBenchmarkInstance` (`N = 3, q = 2, T = 1, Ω = Fin 20`)
for every state `x0 ∈ stateSpace viBenchmarkInstance`, non-negative scenario realizations `φ`, and
continuous post-decision value approximation `vHat` (with `0 ∈ stateSpace viBenchmarkInstance`
inhabiting the hypothesis bundle unconditionally). -/
theorem exists_isLeast_lcrlObjective_viBenchmark
    {x0 : Fin 4 → ℝ} (hx0 : x0 ∈ stateSpace viBenchmarkInstance)
    {φ : Fin 1 → Fin 20 → Fin 4 → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {vHat : (Fin 4 → ℝ) → ℝ} (hv : Continuous vHat) :
    ∃ pStar : LCRLPlan 3 1 (Fin 20),
      IsLCRLFeasible viBenchmarkInstance x0 φ pStar ∧
        IsLeast
          (lcrlObjective viBenchmarkInstance vHat ''
            {p | IsLCRLFeasible viBenchmarkInstance x0 φ p})
          (lcrlObjective viBenchmarkInstance vHat pStar) :=
  exists_isLeast_lcrlObjective isWellPosedDIRP_viBenchmarkInstance hx0 hφ hv

/-- Concrete global MIQP attainment on `largeBenchmarkInstance` (`N = 9, q = 5, T = 1, Ω = Fin 20`)
for every state `x0 ∈ stateSpace largeBenchmarkInstance`, non-negative scenario realizations `φ`,
and continuous post-decision value approximation `vHat`. -/
theorem exists_isLeast_lcrlObjective_largeBenchmark
    {x0 : Fin 10 → ℝ} (hx0 : x0 ∈ stateSpace largeBenchmarkInstance)
    {φ : Fin 1 → Fin 20 → Fin 10 → ℝ} (hφ : ∀ t ω j, 0 ≤ φ t ω j)
    {vHat : (Fin 10 → ℝ) → ℝ} (hv : Continuous vHat) :
    ∃ pStar : LCRLPlan 9 1 (Fin 20),
      IsLCRLFeasible largeBenchmarkInstance x0 φ pStar ∧
        IsLeast
          (lcrlObjective largeBenchmarkInstance vHat ''
            {p | IsLCRLFeasible largeBenchmarkInstance x0 φ p})
          (lcrlObjective largeBenchmarkInstance vHat pStar) :=
  exists_isLeast_lcrlObjective isWellPosedDIRP_largeBenchmarkInstance hx0 hφ hv

end ReductionsAndBenchmarks

end Papers.arxiv_2503_05276
