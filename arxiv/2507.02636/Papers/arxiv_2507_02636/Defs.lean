module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.DynamicRegret
public import PaperLib.Optimization.OnlineConvex.VirtualQueue
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Definitions for Coordinated Long-Term and Short-Term Microgrid Dispatch

This module formalizes the mathematical models, optimization formulations, online state-of-charge
(SoC) reference learning estimator, parameter schedule, and coordinated dispatch algorithm of
Ning Qi, Yousuf Baker, and Bolun Xu, *"Online Convex Optimization for Coordinated Long-Term and
Short-Term Isolated Microgrid Dispatch"* (`arXiv:2507.02636v2`), using standard Lean axioms.

## Source Mapping (`OCO.tex`)

- `MicrogridParams`, `SinglePeriodDecision`, `OedCoupledDecision`, `oedStageCost`,
  `oedObjective`, `OedFeasible`: Oracle multi-period economic dispatch (`\eqref{eq:OED}`,
  constraints `\eqref{DGpower}`–`\eqref{E-power-H}`).
- `ConvexHullSamples`, `CoupledDecision`, `reformStageCost`, `reformObjective`,
  `ReformSingleFeasible`, `ReformCoupledFeasible`, `ReformFeasible`: Inner convex hull
  reformulation of LDES electrochemical dynamics (`\eqref{eq:reformulation}`,
  `\eqref{objective1}`–`\eqref{piecewise}`).
- `sedStageCost`, `SedFeasible`: Single-period economic dispatch (`\eqref{eq:SED}`).
- `windowFeature`, `socGaussianKernel`, `socReferenceWeight`, `socReference`: Online LDES SoC
  reference learning via Gaussian kernel regression (`\eqref{refupdate}`,
  `\eqref{historicalsequence}`–`\eqref{referweight}`), linked directly to
  `ProbabilityTheory.nadarayaWatsonWeight` and `ProbabilityTheory.nadarayaWatsonEstimator`.
- `tedStageCost`, `tedObjective`: Trajectory-guided single-period economic dispatch
  (`\eqref{eq:TED}`).
- `DispatchParams`, `scheduleAlpha`, `scheduleBeta`, `scheduleGamma`, `scheduleNumExperts`,
  `scheduleSamples`, `schedulePenalty`, `scheduleScenarios`, `coordinatedDispatchInitState`,
  `coordinatedDispatchRollout`, `coordinatedDispatchDecision`, `telescopingPrior_eq_algorithm1`:
  Hyperparameter schedule (`\eqref{parameter}`) and multi-expert virtual-queue-based online convex
  optimization dispatch (`\eqref{OCO}`), wired to
  `Optimization.vqbOcoRollout`, `Optimization.vqbOcoAggregate`, and
  `Optimization.telescopingPriorPMF`.
-/

public section

namespace Papers.arxiv_2507_02636

open scoped BigOperators

/-! ### Microgrid System Parameters and Decision Variables -/

/-- Physical, economic, and operational parameters of an isolated microgrid integrating diesel
generation (DG), renewable energy sources (RES), battery energy storage (BES), long-duration
energy storage (LDES), and local load over a horizon of `T` periods. -/
@[ext]
structure MicrogridParams where
  /-- Number of dispatch time periods $T$. -/
  T : ℕ
  /-- Penalty cost of load shedding $c^{\mathrm{l}}$. -/
  cLoad : ℝ
  /-- Fuel price of diesel generation $c^{\mathrm{d}}$. -/
  cDG : ℝ
  /-- Marginal degradation cost of BES discharge $c^{\mathrm{b}}$. -/
  cBES : ℝ
  /-- Marginal degradation cost of LDES discharge $c^{\mathrm{h}}$. -/
  cLDES : ℝ
  /-- Minimum diesel generator output $\underline{D}$. -/
  dMin : ℝ
  /-- Maximum diesel generator output $\overline{D}$. -/
  dMax : ℝ
  /-- Maximum BES charge and discharge power $\overline{B}$. -/
  bMax : ℝ
  /-- Minimum BES state of charge $\underline{E}$. -/
  eMin : ℝ
  /-- Maximum BES state of charge $\overline{E}$. -/
  eMax : ℝ
  /-- BES charging efficiency $\eta^-$. -/
  etaCh : ℝ
  /-- BES discharging efficiency $\eta^+$. -/
  etaDis : ℝ
  /-- Initial BES state of charge before the first dispatch period. -/
  eInit : ℝ
  /-- Minimum LDES charging power $\underline{P}$. -/
  pMin : ℝ
  /-- Maximum LDES charge and discharge power $\overline{P}$. -/
  pMax : ℝ
  /-- Minimum LDES state of charge $\underline{H}$. -/
  hMin : ℝ
  /-- Maximum LDES state of charge $\overline{H}$. -/
  hMax : ℝ
  /-- Initial LDES state of charge before the first dispatch period. -/
  hInit : ℝ
  /-- Terminal LDES state-of-charge contract target $H_T$. -/
  hTarget : ℝ
  /-- Power-dependent LDES charging efficiency $\zeta^-(p^-)$. -/
  zetaCh : ℝ → ℝ
  /-- Power-dependent LDES discharging efficiency $\zeta^+(p^+)$. -/
  zetaDis : ℝ → ℝ
  /-- Local load demand trajectory $L_t$. -/
  load : ℕ → ℝ
  /-- Available renewable power trajectory $R_t$. -/
  res : ℕ → ℝ

/-- Single-period microgrid dispatch decision $x_t = (r_t, l_t, d_t)$ subject only to
single-period constraints. -/
@[ext]
structure SinglePeriodDecision where
  /-- Scheduled renewable generation $r_t$. -/
  resGen : ℝ
  /-- Load shedding power $l_t$. -/
  loadShed : ℝ
  /-- Diesel generator power output $d_t$. -/
  dgPower : ℝ

/-- Inter-temporally coupled BES and LDES decision variables $(b_t^+, b_t^-, e_t, p_t^+, p_t^-,
h_t)$ in the exact nonconvex multi-period economic dispatch model. -/
@[ext]
structure OedCoupledDecision where
  /-- BES discharge power $b_t^+$. -/
  besDis : ℝ
  /-- BES charge power $b_t^-$. -/
  besCh : ℝ
  /-- BES state of charge $e_t$. -/
  besSoc : ℝ
  /-- LDES discharge power $p_t^+$. -/
  ldesDis : ℝ
  /-- LDES charge power $p_t^-$. -/
  ldesCh : ℝ
  /-- LDES state of charge $h_t$. -/
  ldesSoc : ℝ

/-- Sampled vertices $(P_m^-, H_m^-)$ and $(P_m^+, H_m^+)$ on the nonconvex LDES power-hydrogen
charging and discharging curves, defining the inner convex hull approximation with `M` samples. -/
@[ext]
structure ConvexHullSamples (M : ℕ) where
  /-- Sampled LDES charging powers $P_m^-$. -/
  pCh : Fin M → ℝ
  /-- Sampled LDES hydrogen production rates $H_m^-$. -/
  hCh : Fin M → ℝ
  /-- Sampled LDES discharging powers $P_m^+$. -/
  pDis : Fin M → ℝ
  /-- Sampled LDES hydrogen consumption rates $H_m^+$. -/
  hDis : Fin M → ℝ

/-- Inter-temporally coupled decision variables $y_t = (b_t^+, b_t^-, e_t, \lambda_t^+,
\lambda_t^-, h_t)$ in the convex hull reformulation with `M` LDES curve samples. -/
@[ext]
structure CoupledDecision (M : ℕ) where
  /-- BES discharge power $b_t^+$. -/
  besDis : ℝ
  /-- BES charge power $b_t^-$. -/
  besCh : ℝ
  /-- BES state of charge $e_t$. -/
  besSoc : ℝ
  /-- Convex combination weights $\lambda_{m,t}^+$ for LDES discharging. -/
  lamDis : Fin M → ℝ
  /-- Convex combination weights $\lambda_{m,t}^-$ for LDES charging. -/
  lamCh : Fin M → ℝ
  /-- LDES state of charge $h_t$. -/
  ldesSoc : ℝ

/-- Convex-hull LDES discharge power $\sum_{m} \lambda_{m,t}^+ P_m^+$. -/
def CoupledDecision.ldesDisPower {M : ℕ} (s : ConvexHullSamples M) (y : CoupledDecision M) : ℝ :=
  ∑ m, y.lamDis m * s.pDis m
/-- Unfolding lemma for `CoupledDecision.ldesDisPower`. -/
theorem CoupledDecision.ldesDisPower_def {M : ℕ} (s : ConvexHullSamples M) :
    CoupledDecision.ldesDisPower s = fun y ↦ ∑ m, y.lamDis m * s.pDis m := by rfl
/-- Pointwise evaluation of `CoupledDecision.ldesDisPower`. -/
@[grind =] theorem CoupledDecision.ldesDisPower_apply {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : y.ldesDisPower s = ∑ m, y.lamDis m * s.pDis m := by rfl

/-- Convex-hull LDES charge power $\sum_{m} \lambda_{m,t}^- P_m^-$. -/
def CoupledDecision.ldesChPower {M : ℕ} (s : ConvexHullSamples M) (y : CoupledDecision M) : ℝ :=
  ∑ m, y.lamCh m * s.pCh m
/-- Unfolding lemma for `CoupledDecision.ldesChPower`. -/
theorem CoupledDecision.ldesChPower_def {M : ℕ} (s : ConvexHullSamples M) :
    CoupledDecision.ldesChPower s = fun y ↦ ∑ m, y.lamCh m * s.pCh m := by rfl
/-- Pointwise evaluation of `CoupledDecision.ldesChPower`. -/
@[grind =] theorem CoupledDecision.ldesChPower_apply {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : y.ldesChPower s = ∑ m, y.lamCh m * s.pCh m := by rfl

/-- Convex-hull LDES hydrogen consumption $\sum_{m} \lambda_{m,t}^+ H_m^+$. -/
def CoupledDecision.ldesDisHydrogen {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : ℝ :=
  ∑ m, y.lamDis m * s.hDis m
/-- Unfolding lemma for `CoupledDecision.ldesDisHydrogen`. -/
theorem CoupledDecision.ldesDisHydrogen_def {M : ℕ} (s : ConvexHullSamples M) :
    CoupledDecision.ldesDisHydrogen s = fun y ↦ ∑ m, y.lamDis m * s.hDis m := by rfl
/-- Pointwise evaluation of `CoupledDecision.ldesDisHydrogen`. -/
@[grind =] theorem CoupledDecision.ldesDisHydrogen_apply {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : y.ldesDisHydrogen s = ∑ m, y.lamDis m * s.hDis m := by rfl

/-- Convex-hull LDES hydrogen production $\sum_{m} \lambda_{m,t}^- H_m^-$. -/
def CoupledDecision.ldesChHydrogen {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : ℝ :=
  ∑ m, y.lamCh m * s.hCh m
/-- Unfolding lemma for `CoupledDecision.ldesChHydrogen`. -/
theorem CoupledDecision.ldesChHydrogen_def {M : ℕ} (s : ConvexHullSamples M) :
    CoupledDecision.ldesChHydrogen s = fun y ↦ ∑ m, y.lamCh m * s.hCh m := by rfl
/-- Pointwise evaluation of `CoupledDecision.ldesChHydrogen`. -/
@[grind =] theorem CoupledDecision.ldesChHydrogen_apply {M : ℕ} (s : ConvexHullSamples M)
    (y : CoupledDecision M) : y.ldesChHydrogen s = ∑ m, y.lamCh m * s.hCh m := by rfl

/-! ### Oracle Multi-Period Economic Dispatch (OED) -/

/-- Previous-period state of charge, returning `init` at period `0` and `soc (t - 1)` for
`t > 0`. -/
def prevSoc (init : ℝ) (soc : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then init else soc (t - 1)
/-- Unfolding lemma for `prevSoc`. -/
theorem prevSoc_def (init : ℝ) (soc : ℕ → ℝ) :
    prevSoc init soc = fun t ↦ if t = 0 then init else soc (t - 1) := by rfl
/-- Pointwise evaluation of `prevSoc`. -/
@[grind =] theorem prevSoc_apply (init : ℝ) (soc : ℕ → ℝ) (t : ℕ) :
    prevSoc init soc t = if t = 0 then init else soc (t - 1) := by rfl
/-- At period `0`, `prevSoc` returns the initial state of charge. -/
@[simp, grind =] theorem prevSoc_zero (init : ℝ) (soc : ℕ → ℝ) :
    prevSoc init soc 0 = init := by rfl
/-- At period `t + 1`, `prevSoc` returns `soc t`. -/
@[simp, grind =] theorem prevSoc_succ (init : ℝ) (soc : ℕ → ℝ) (t : ℕ) :
    prevSoc init soc (t + 1) = soc t := by rw [prevSoc_apply]; simp

/-- Single-period operational cost of the oracle multi-period economic dispatch problem. -/
def oedStageCost (p : MicrogridParams) (x : SinglePeriodDecision)
    (y : OedCoupledDecision) : ℝ :=
  p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis + p.cLDES * y.ldesDis
/-- Unfolding lemma for `oedStageCost`. -/
theorem oedStageCost_def (p : MicrogridParams) (x : SinglePeriodDecision) :
    oedStageCost p x = fun y ↦
      p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis + p.cLDES * y.ldesDis := by
  rfl
/-- Pointwise evaluation of `oedStageCost`. -/
@[grind =] theorem oedStageCost_apply (p : MicrogridParams) (x : SinglePeriodDecision)
    (y : OedCoupledDecision) :
    oedStageCost p x y =
      p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis + p.cLDES * y.ldesDis := by
  rfl

/-- Cumulative operational cost of the oracle multi-period economic dispatch problem over
`Finset.range p.T`. -/
def oedObjective (p : MicrogridParams) (x : ℕ → SinglePeriodDecision)
    (y : ℕ → OedCoupledDecision) : ℝ :=
  ∑ t ∈ Finset.range p.T, oedStageCost p (x t) (y t)
/-- Unfolding lemma for `oedObjective`. -/
theorem oedObjective_def (p : MicrogridParams) (x : ℕ → SinglePeriodDecision) :
    oedObjective p x = fun y ↦ ∑ t ∈ Finset.range p.T, oedStageCost p (x t) (y t) := by rfl
/-- Pointwise evaluation of `oedObjective`. -/
@[grind =] theorem oedObjective_apply (p : MicrogridParams) (x : ℕ → SinglePeriodDecision)
    (y : ℕ → OedCoupledDecision) :
    oedObjective p x y = ∑ t ∈ Finset.range p.T, oedStageCost p (x t) (y t) := by rfl

/-- Feasibility predicate for the oracle multi-period economic dispatch problem, encoding DG
bounds, BES power bounds, BES SoC dynamics and bounds, load shedding and RES bounds, power
balance, LDES power bounds, LDES SoC bounds and nonconvex dynamics over `t < p.T`, and the
terminal LDES SoC contract when `0 < p.T`. Under 0-indexing (`t < p.T`), both `besSoc` ($e_t$)
and `ldesSoc` ($h_t$) record end-of-period-`t` SoC updated from `prevSoc` (`p.eInit`/`p.hInit`),
aligning `\eqref{E-power-B}` ($e_{t+1}$ vs. $e_t$) with `\eqref{E-power-H}` ($h_t$). -/
def OedFeasible (p : MicrogridParams) (x : ℕ → SinglePeriodDecision)
    (y : ℕ → OedCoupledDecision) : Prop :=
  (∀ t < p.T,
    p.dMin ≤ (x t).dgPower ∧ (x t).dgPower ≤ p.dMax ∧
    0 ≤ (y t).besCh ∧ (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
    (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
      p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
    p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧ 0 ≤ (x t).loadShed ∧
    (x t).loadShed ≤ p.load t ∧ 0 ≤ (x t).resGen ∧ (x t).resGen ≤ p.res t ∧
    (x t).resGen + (x t).dgPower + (y t).besDis - (y t).besCh +
      (y t).ldesDis - (y t).ldesCh + (x t).loadShed = p.load t ∧
    p.pMin ≤ (y t).ldesCh ∧ (y t).ldesCh ≤ p.pMax ∧ 0 ≤ (y t).ldesDis ∧
    (y t).ldesDis ≤ p.pMax ∧ p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
    (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
      p.zetaCh (y t).ldesCh * (y t).ldesCh - (y t).ldesDis / p.zetaDis (y t).ldesDis) ∧
  (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc)
/-- Unfolding lemma for `OedFeasible`. -/
theorem oedFeasible_def (p : MicrogridParams) (x : ℕ → SinglePeriodDecision) :
    OedFeasible p x = fun y ↦
      (∀ t < p.T,
        p.dMin ≤ (x t).dgPower ∧ (x t).dgPower ≤ p.dMax ∧ 0 ≤ (y t).besCh ∧
        (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
        (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
          p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
        p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧ 0 ≤ (x t).loadShed ∧
        (x t).loadShed ≤ p.load t ∧ 0 ≤ (x t).resGen ∧ (x t).resGen ≤ p.res t ∧
        (x t).resGen + (x t).dgPower + (y t).besDis - (y t).besCh +
          (y t).ldesDis - (y t).ldesCh + (x t).loadShed = p.load t ∧
        p.pMin ≤ (y t).ldesCh ∧ (y t).ldesCh ≤ p.pMax ∧ 0 ≤ (y t).ldesDis ∧
        (y t).ldesDis ≤ p.pMax ∧ p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
        (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
          p.zetaCh (y t).ldesCh * (y t).ldesCh - (y t).ldesDis / p.zetaDis (y t).ldesDis) ∧
      (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc) := by rfl
/-- Characterization of `OedFeasible`. -/
@[grind =] theorem oedFeasible_iff (p : MicrogridParams) (x : ℕ → SinglePeriodDecision)
    (y : ℕ → OedCoupledDecision) :
    OedFeasible p x y ↔
      (∀ t < p.T,
        p.dMin ≤ (x t).dgPower ∧ (x t).dgPower ≤ p.dMax ∧ 0 ≤ (y t).besCh ∧
        (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
        (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
          p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
        p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧ 0 ≤ (x t).loadShed ∧
        (x t).loadShed ≤ p.load t ∧ 0 ≤ (x t).resGen ∧ (x t).resGen ≤ p.res t ∧
        (x t).resGen + (x t).dgPower + (y t).besDis - (y t).besCh +
          (y t).ldesDis - (y t).ldesCh + (x t).loadShed = p.load t ∧
        p.pMin ≤ (y t).ldesCh ∧ (y t).ldesCh ≤ p.pMax ∧ 0 ≤ (y t).ldesDis ∧
        (y t).ldesDis ≤ p.pMax ∧ p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
        (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
          p.zetaCh (y t).ldesCh * (y t).ldesCh - (y t).ldesDis / p.zetaDis (y t).ldesDis) ∧
      (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc) := by exact Iff.rfl

/-! ### Convex Hull Reformulation -/

/-- Single-period operational cost of the inner convex hull reformulation. -/
def reformStageCost (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : SinglePeriodDecision) (y : CoupledDecision M) : ℝ :=
  p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis + p.cLDES * y.ldesDisPower s
/-- Unfolding lemma for `reformStageCost`. -/
theorem reformStageCost_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : SinglePeriodDecision) :
    reformStageCost p s x = fun y ↦
      p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis +
        p.cLDES * y.ldesDisPower s := by rfl
/-- Pointwise evaluation of `reformStageCost`. -/
@[grind =] theorem reformStageCost_apply (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (x : SinglePeriodDecision) (y : CoupledDecision M) :
    reformStageCost p s x y =
      p.cLoad * x.loadShed + p.cDG * x.dgPower + p.cBES * y.besDis +
        p.cLDES * y.ldesDisPower s := by rfl

/-- Additive separation of `reformStageCost` into single-period and inter-temporally coupled cost
terms. -/
theorem reformStageCost_split (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : SinglePeriodDecision) (y : CoupledDecision M) :
    reformStageCost p s x y =
      (p.cLoad * x.loadShed + p.cDG * x.dgPower) +
        (p.cBES * y.besDis + p.cLDES * y.ldesDisPower s) := by
  rw [reformStageCost_apply]; ring

/-- Cumulative operational cost of the convex hull reformulation over `Finset.range p.T`. -/
def reformObjective (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : ℕ → SinglePeriodDecision) (y : ℕ → CoupledDecision M) : ℝ :=
  ∑ t ∈ Finset.range p.T, reformStageCost p s (x t) (y t)
/-- Unfolding lemma for `reformObjective`. -/
theorem reformObjective_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : ℕ → SinglePeriodDecision) :
    reformObjective p s x = fun y ↦
      ∑ t ∈ Finset.range p.T, reformStageCost p s (x t) (y t) := by rfl
/-- Pointwise evaluation of `reformObjective`. -/
@[grind =] theorem reformObjective_apply (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (x : ℕ → SinglePeriodDecision) (y : ℕ → CoupledDecision M) :
    reformObjective p s x y = ∑ t ∈ Finset.range p.T, reformStageCost p s (x t) (y t) := by rfl

/-- Single-period constraints at period `t` in the convex hull reformulation, combining DG output
bounds, load shedding and renewable dispatch bounds, and nodal power balance. -/
def ReformSingleFeasible (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (t : ℕ)
    (x : SinglePeriodDecision) (y : CoupledDecision M) : Prop :=
  p.dMin ≤ x.dgPower ∧ x.dgPower ≤ p.dMax ∧ 0 ≤ x.loadShed ∧ x.loadShed ≤ p.load t ∧
  0 ≤ x.resGen ∧ x.resGen ≤ p.res t ∧
  x.resGen + x.dgPower + y.besDis - y.besCh +
    y.ldesDisPower s - y.ldesChPower s + x.loadShed = p.load t
/-- Unfolding lemma for `ReformSingleFeasible`. -/
theorem reformSingleFeasible_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (t : ℕ) (x : SinglePeriodDecision) :
    ReformSingleFeasible p s t x = fun y ↦
      p.dMin ≤ x.dgPower ∧ x.dgPower ≤ p.dMax ∧ 0 ≤ x.loadShed ∧ x.loadShed ≤ p.load t ∧
      0 ≤ x.resGen ∧ x.resGen ≤ p.res t ∧
      x.resGen + x.dgPower + y.besDis - y.besCh +
        y.ldesDisPower s - y.ldesChPower s + x.loadShed = p.load t := by rfl
/-- Characterization of `ReformSingleFeasible`. -/
@[grind =] theorem reformSingleFeasible_iff (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (t : ℕ) (x : SinglePeriodDecision) (y : CoupledDecision M) :
    ReformSingleFeasible p s t x y ↔
      p.dMin ≤ x.dgPower ∧ x.dgPower ≤ p.dMax ∧ 0 ≤ x.loadShed ∧ x.loadShed ≤ p.load t ∧
      0 ≤ x.resGen ∧ x.resGen ≤ p.res t ∧
      x.resGen + x.dgPower + y.besDis - y.besCh +
        y.ldesDisPower s - y.ldesChPower s + x.loadShed = p.load t := by exact Iff.rfl

/-- Inter-temporally coupled constraints of the convex hull reformulation, encoding BES power
bounds, BES SoC dynamics and bounds, LDES SoC bounds and convex-hull dynamics, simplex weights,
and the terminal LDES SoC contract. -/
def ReformCoupledFeasible (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (y : ℕ → CoupledDecision M) : Prop :=
  (∀ t < p.T,
    0 ≤ (y t).besCh ∧ (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
    (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
      p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
    p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧
    p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
    (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
      (y t).ldesChHydrogen s - (y t).ldesDisHydrogen s ∧
    (∀ m : Fin M, 0 ≤ (y t).lamCh m) ∧ (∀ m : Fin M, 0 ≤ (y t).lamDis m) ∧
    (∑ m : Fin M, (y t).lamCh m) = 1 ∧ (∑ m : Fin M, (y t).lamDis m) = 1) ∧
  (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc)
/-- Unfolding lemma for `ReformCoupledFeasible`. -/
theorem reformCoupledFeasible_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) :
    ReformCoupledFeasible p s = fun y ↦
      (∀ t < p.T,
        0 ≤ (y t).besCh ∧ (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
        (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
          p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
        p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧
        p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
        (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
          (y t).ldesChHydrogen s - (y t).ldesDisHydrogen s ∧
        (∀ m : Fin M, 0 ≤ (y t).lamCh m) ∧ (∀ m : Fin M, 0 ≤ (y t).lamDis m) ∧
        (∑ m : Fin M, (y t).lamCh m) = 1 ∧ (∑ m : Fin M, (y t).lamDis m) = 1) ∧
      (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc) := by rfl
/-- Characterization of `ReformCoupledFeasible`. -/
@[grind =] theorem reformCoupledFeasible_iff (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (y : ℕ → CoupledDecision M) :
    ReformCoupledFeasible p s y ↔
      (∀ t < p.T,
        0 ≤ (y t).besCh ∧ (y t).besCh ≤ p.bMax ∧ 0 ≤ (y t).besDis ∧ (y t).besDis ≤ p.bMax ∧
        (y t).besSoc = prevSoc p.eInit (fun τ ↦ (y τ).besSoc) t +
          p.etaCh * (y t).besCh - (y t).besDis / p.etaDis ∧
        p.eMin ≤ (y t).besSoc ∧ (y t).besSoc ≤ p.eMax ∧
        p.hMin ≤ (y t).ldesSoc ∧ (y t).ldesSoc ≤ p.hMax ∧
        (y t).ldesSoc = prevSoc p.hInit (fun τ ↦ (y τ).ldesSoc) t +
          (y t).ldesChHydrogen s - (y t).ldesDisHydrogen s ∧
        (∀ m : Fin M, 0 ≤ (y t).lamCh m) ∧ (∀ m : Fin M, 0 ≤ (y t).lamDis m) ∧
        (∑ m : Fin M, (y t).lamCh m) = 1 ∧ (∑ m : Fin M, (y t).lamDis m) = 1) ∧
      (0 < p.T → p.hTarget ≤ (y (p.T - 1)).ldesSoc) := by exact Iff.rfl

/-- Joint feasibility predicate for the convex hull reformulation over the horizon `p.T`. -/
def ReformFeasible (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : ℕ → SinglePeriodDecision) (y : ℕ → CoupledDecision M) : Prop :=
  (∀ t < p.T, ReformSingleFeasible p s t (x t) (y t)) ∧ ReformCoupledFeasible p s y
/-- Unfolding lemma for `ReformFeasible`. -/
theorem reformFeasible_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : ℕ → SinglePeriodDecision) :
    ReformFeasible p s x = fun y ↦
      (∀ t < p.T, ReformSingleFeasible p s t (x t) (y t)) ∧ ReformCoupledFeasible p s y := by rfl
/-- Characterization of `ReformFeasible`. -/
@[grind =] theorem reformFeasible_iff (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (x : ℕ → SinglePeriodDecision) (y : ℕ → CoupledDecision M) :
    ReformFeasible p s x y ↔
      (∀ t < p.T, ReformSingleFeasible p s t (x t) (y t)) ∧ ReformCoupledFeasible p s y := by
  exact Iff.rfl

/-! ### Single-Period and Trajectory-Guided Economic Dispatch (SED and TED) -/

/-- Stage cost of single-period economic dispatch (SED), equal to `reformStageCost`. -/
def sedStageCost (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : SinglePeriodDecision) (y : CoupledDecision M) : ℝ :=
  reformStageCost p s x y
/-- Unfolding lemma for `sedStageCost`. -/
theorem sedStageCost_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x : SinglePeriodDecision) :
    sedStageCost p s x = fun y ↦ reformStageCost p s x y := by rfl
/-- Pointwise evaluation of `sedStageCost`. -/
@[grind =] theorem sedStageCost_apply (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (x : SinglePeriodDecision) (y : CoupledDecision M) :
    sedStageCost p s x y = reformStageCost p s x y := by rfl

/-- Feasibility of single-period decision `x` in SED at period `t` for fixed coupled decision
`y`. -/
def SedFeasible (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (t : ℕ)
    (y : CoupledDecision M) (x : SinglePeriodDecision) : Prop :=
  ReformSingleFeasible p s t x y
/-- Unfolding lemma for `SedFeasible`. -/
theorem sedFeasible_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (t : ℕ)
    (y : CoupledDecision M) :
    SedFeasible p s t y = fun x ↦ ReformSingleFeasible p s t x y := by rfl
/-- Characterization of `SedFeasible`. -/
@[simp, grind =] theorem sedFeasible_iff (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (t : ℕ) (y : CoupledDecision M) (x : SinglePeriodDecision) :
    SedFeasible p s t y x ↔ ReformSingleFeasible p s t x y := by exact Iff.rfl

/-- Stage cost of trajectory-guided single-period economic dispatch (TED), augmenting
`reformStageCost` with the quadratic LDES SoC reference-tracking penalty
$\theta (h_t - \hat{h}_t)^2$. -/
def tedStageCost (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (θ hRef : ℝ)
    (x : SinglePeriodDecision) (y : CoupledDecision M) : ℝ :=
  reformStageCost p s x y + θ * (y.ldesSoc - hRef) ^ 2
/-- Unfolding lemma for `tedStageCost`. -/
theorem tedStageCost_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (θ hRef : ℝ)
    (x : SinglePeriodDecision) :
    tedStageCost p s θ hRef x = fun y ↦
      reformStageCost p s x y + θ * (y.ldesSoc - hRef) ^ 2 := by rfl
/-- Pointwise evaluation of `tedStageCost`. -/
@[grind =] theorem tedStageCost_apply (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (θ hRef : ℝ) (x : SinglePeriodDecision) (y : CoupledDecision M) :
    tedStageCost p s θ hRef x y = reformStageCost p s x y + θ * (y.ldesSoc - hRef) ^ 2 := by rfl

/-- Cumulative TED objective over `Finset.range p.T` with reference trajectory `hRef`. -/
def tedObjective (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (θ : ℝ)
    (hRef : ℕ → ℝ) (x : ℕ → SinglePeriodDecision) (y : ℕ → CoupledDecision M) : ℝ :=
  ∑ t ∈ Finset.range p.T, tedStageCost p s θ (hRef t) (x t) (y t)
/-- Unfolding lemma for `tedObjective`. -/
theorem tedObjective_def (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M) (θ : ℝ)
    (hRef : ℕ → ℝ) (x : ℕ → SinglePeriodDecision) :
    tedObjective p s θ hRef x = fun y ↦
      ∑ t ∈ Finset.range p.T, tedStageCost p s θ (hRef t) (x t) (y t) := by rfl
/-- Pointwise evaluation of `tedObjective`. -/
@[grind =] theorem tedObjective_apply (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (θ : ℝ) (hRef : ℕ → ℝ) (x : ℕ → SinglePeriodDecision)
    (y : ℕ → CoupledDecision M) :
    tedObjective p s θ hRef x y =
      ∑ t ∈ Finset.range p.T, tedStageCost p s θ (hRef t) (x t) (y t) := by rfl

/-! ### Online SoC Reference Learning via Gaussian Kernel Regression -/

/-- Rolling window feature vector $\xi_t \in \mathbb{R}^{2W}$ interleaving normalized net load
and historical LDES SoC over the `W` preceding periods $t - W, \dots, t - 1$. -/
def windowFeature (W : ℕ) (netLoad soc : ℕ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin (2 * W)) :=
  WithLp.toLp 2 fun j : Fin (2 * W) ↦
    if j.val % 2 = 0 then netLoad (t - W + j.val / 2) else soc (t - W + j.val / 2)
/-- Unfolding lemma for `windowFeature`. -/
theorem windowFeature_def (W : ℕ) (netLoad soc : ℕ → ℝ) :
    windowFeature W netLoad soc = fun t ↦
      WithLp.toLp 2 fun j : Fin (2 * W) ↦
        if j.val % 2 = 0 then netLoad (t - W + j.val / 2) else soc (t - W + j.val / 2) := by rfl
/-- Coordinatewise evaluation of `windowFeature`. -/
@[grind =] theorem windowFeature_apply (W : ℕ) (netLoad soc : ℕ → ℝ) (t : ℕ)
    (j : Fin (2 * W)) :
    windowFeature W netLoad soc t j =
      if j.val % 2 = 0 then netLoad (t - W + j.val / 2) else soc (t - W + j.val / 2) := by rfl

/-- Window-scaled Gaussian similarity kernel
$K_t(\xi, \xi') = \exp(-\|\xi - \xi'\|_2^2 / (W \sigma^2))$. -/
noncomputable def socGaussianKernel (W : ℕ) (σ : ℝ)
    (ξ ξ' : EuclideanSpace ℝ (Fin (2 * W))) : ℝ :=
  Real.exp (-(dist ξ ξ' ^ 2) / ((W : ℝ) * σ ^ 2))
/-- Unfolding lemma for `socGaussianKernel`. -/
theorem socGaussianKernel_def (W : ℕ) (σ : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * W))) :
    socGaussianKernel W σ ξ = fun ξ' ↦ Real.exp (-(dist ξ ξ' ^ 2) / ((W : ℝ) * σ ^ 2)) := by rfl
/-- Pointwise evaluation of `socGaussianKernel`. -/
@[grind =] theorem socGaussianKernel_apply (W : ℕ) (σ : ℝ)
    (ξ ξ' : EuclideanSpace ℝ (Fin (2 * W))) :
    socGaussianKernel W σ ξ ξ' = Real.exp (-(dist ξ ξ' ^ 2) / ((W : ℝ) * σ ^ 2)) := by rfl

/-- Strict positivity of `socGaussianKernel`. -/
theorem socGaussianKernel_pos (W : ℕ) (σ : ℝ) (ξ ξ' : EuclideanSpace ℝ (Fin (2 * W))) :
    0 < socGaussianKernel W σ ξ ξ' := by
  rw [socGaussianKernel_apply]; exact Real.exp_pos _

/-- Nonnegativity of `socGaussianKernel`. -/
theorem socGaussianKernel_nonneg (W : ℕ) (σ : ℝ) (ξ ξ' : EuclideanSpace ℝ (Fin (2 * W))) :
    0 ≤ socGaussianKernel W σ ξ ξ' :=
  (socGaussianKernel_pos W σ ξ ξ').le

/-- Rewrite of `socGaussianKernel` as the standard radial Gaussian kernel
$u \mapsto \exp(-u^2)$ evaluated at the rescaled distance
$\mathrm{dist}(\xi, \xi') / (\sqrt{W} \sigma)$. -/
theorem socGaussianKernel_eq_exp_div {W : ℕ} {σ : ℝ} (hW : 0 < W) (hσ : 0 < σ)
    (ξ ξ' : EuclideanSpace ℝ (Fin (2 * W))) :
    socGaussianKernel W σ ξ ξ' =
      Real.exp (-(dist ξ ξ' / (Real.sqrt (W : ℝ) * σ)) ^ 2) := by
  rw [socGaussianKernel_apply]
  congr 1
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hden : Real.sqrt (W : ℝ) * σ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hW_pos) hσ).ne'
  have hWσ : (W : ℝ) * σ ^ 2 ≠ 0 := (mul_pos hW_pos (sq_pos_of_pos hσ)).ne'
  rw [div_pow]
  field_simp [hden, hWσ]
  rw [Real.sq_sqrt hW_pos.le]

/-- Normalized Gaussian kernel regression weight $\omega_{s,t}$ for historical scenario `s`
given online feature vector `ξObs`. -/
noncomputable def socReferenceWeight (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) (s : Fin S) : ℝ :=
  socGaussianKernel W σ ξObs (ξHist s) /
    ∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s')
/-- Unfolding lemma for `socReferenceWeight`. -/
theorem socReferenceWeight_def (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) :
    socReferenceWeight W S σ ξHist ξObs = fun s ↦
      socGaussianKernel W σ ξObs (ξHist s) /
        ∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s') := by rfl
/-- Pointwise evaluation of `socReferenceWeight`. -/
@[grind =] theorem socReferenceWeight_apply (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) (s : Fin S) :
    socReferenceWeight W S σ ξHist ξObs s =
      socGaussianKernel W σ ξObs (ξHist s) /
        ∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s') := by rfl

private theorem socReference_denom_pos {W S : ℕ} (hS : 0 < S) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) :
    0 < ∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s') := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  exact Finset.sum_pos (fun s' _ ↦ socGaussianKernel_pos W σ ξObs (ξHist s')) Finset.univ_nonempty

/-- Nonnegativity of `socReferenceWeight`. -/
theorem socReferenceWeight_nonneg (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) (s : Fin S) :
    0 ≤ socReferenceWeight W S σ ξHist ξObs s := by
  rw [socReferenceWeight_apply]
  exact div_nonneg (socGaussianKernel_nonneg W σ ξObs (ξHist s))
    (Finset.sum_nonneg fun s' _ ↦ socGaussianKernel_nonneg W σ ξObs (ξHist s'))

/-- The normalized kernel weights sum to `1` whenever at least one historical scenario is
present. -/
theorem sum_socReferenceWeight_eq_one {W S : ℕ} (hS : 0 < S) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) :
    ∑ s : Fin S, socReferenceWeight W S σ ξHist ξObs s = 1 := by
  have hden : (∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s')) ≠ 0 :=
    (socReference_denom_pos hS σ ξHist ξObs).ne'
  simp_rw [socReferenceWeight_apply, ← Finset.sum_div]
  exact div_self hden

/-- Exact identification of `socReferenceWeight` with `ProbabilityTheory.nadarayaWatsonWeight`
using the Gaussian kernel `fun u ↦ Real.exp (-u ^ 2)` and effective bandwidth
`Real.sqrt (W : ℝ) * σ`. -/
theorem socReferenceWeight_eq_nadarayaWatsonWeight {W S : ℕ} {σ : ℝ} (hW : 0 < W) (hσ : 0 < σ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (ξObs : EuclideanSpace ℝ (Fin (2 * W))) (s : Fin S) :
    socReferenceWeight W S σ ξHist ξObs s =
      ProbabilityTheory.nadarayaWatsonWeight (fun u ↦ Real.exp (-u ^ 2))
        (Real.sqrt (W : ℝ) * σ) ξHist ξObs s := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 s)
  have hden_eq :
      ProbabilityTheory.nadarayaWatsonDenom (fun u ↦ Real.exp (-u ^ 2))
        (Real.sqrt (W : ℝ) * σ) ξHist ξObs =
      ∑ s' : Fin S, socGaussianKernel W σ ξObs (ξHist s') := by
    rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
    refine Finset.sum_congr rfl fun s' _ ↦
      (socGaussianKernel_eq_exp_div hW hσ ξObs (ξHist s')).symm
  have hden_ne :
      ProbabilityTheory.nadarayaWatsonDenom (fun u ↦ Real.exp (-u ^ 2))
        (Real.sqrt (W : ℝ) * σ) ξHist ξObs ≠ 0 := by
    rw [hden_eq]; exact (socReference_denom_pos hS σ ξHist ξObs).ne'
  rw [ProbabilityTheory.nadarayaWatsonWeight_of_ne_zero hden_ne, hden_eq,
    socReferenceWeight_apply, socGaussianKernel_eq_exp_div hW hσ ξObs (ξHist s)]

/-- Online LDES SoC reference estimator
$\hat{h}_t = \sum_{s=1}^S \omega_{s,t} h_{s,t}^\star$. -/
noncomputable def socReference (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (hStar : Fin S → ℝ) (ξObs : EuclideanSpace ℝ (Fin (2 * W))) : ℝ :=
  ∑ s : Fin S, socReferenceWeight W S σ ξHist ξObs s * hStar s
/-- Unfolding lemma for `socReference`. -/
theorem socReference_def (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W))) (hStar : Fin S → ℝ) :
    socReference W S σ ξHist hStar = fun ξObs ↦
      ∑ s : Fin S, socReferenceWeight W S σ ξHist ξObs s * hStar s := by rfl
/-- Pointwise evaluation of `socReference`. -/
@[grind =] theorem socReference_apply (W S : ℕ) (σ : ℝ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (hStar : Fin S → ℝ) (ξObs : EuclideanSpace ℝ (Fin (2 * W))) :
    socReference W S σ ξHist hStar ξObs =
      ∑ s : Fin S, socReferenceWeight W S σ ξHist ξObs s * hStar s := by rfl

/-- Exact identification of `socReference` with `ProbabilityTheory.nadarayaWatsonEstimator` using
the Gaussian kernel `fun u ↦ Real.exp (-u ^ 2)` and effective bandwidth
`Real.sqrt (W : ℝ) * σ`. -/
theorem socReference_eq_nadarayaWatsonEstimator {W S : ℕ} {σ : ℝ} (hW : 0 < W) (hσ : 0 < σ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (hStar : Fin S → ℝ) (ξObs : EuclideanSpace ℝ (Fin (2 * W))) :
    socReference W S σ ξHist hStar ξObs =
      ProbabilityTheory.nadarayaWatsonEstimator (fun u ↦ Real.exp (-u ^ 2))
        (Real.sqrt (W : ℝ) * σ) ξHist hStar ξObs := by
  rw [socReference_apply, ProbabilityTheory.nadarayaWatsonEstimator_apply,
    ProbabilityTheory.linearSmoother_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [socReferenceWeight_eq_nadarayaWatsonWeight hW hσ ξHist ξObs s]

/-- Convex-hull range preservation for `socReference`: if every historical optimal SoC value
`hStar s` lies in `[a, b]`, then the online reference `socReference` lies in `[a, b]`. -/
theorem socReference_mem_Icc {W S : ℕ} {σ a b : ℝ} (hS : 0 < S) (hW : 0 < W) (hσ : 0 < σ)
    (ξHist : Fin S → EuclideanSpace ℝ (Fin (2 * W)))
    (hStar : Fin S → ℝ) (ξObs : EuclideanSpace ℝ (Fin (2 * W)))
    (hh : ∀ s : Fin S, hStar s ∈ Set.Icc a b) :
    socReference W S σ ξHist hStar ξObs ∈ Set.Icc a b := by
  rw [socReference_eq_nadarayaWatsonEstimator hW hσ ξHist hStar ξObs]
  have hden_ne :
      ProbabilityTheory.nadarayaWatsonDenom (fun u ↦ Real.exp (-u ^ 2))
        (Real.sqrt (W : ℝ) * σ) ξHist ξObs ≠ 0 := by
    rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
    have hpos :
        0 < ∑ s : Fin S, Real.exp (-(dist ξObs (ξHist s) / (Real.sqrt (W : ℝ) * σ)) ^ 2) := by
      have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      exact Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact hpos.ne'
  have hK : ∀ u : ℝ, 0 ≤ Real.exp (-u ^ 2) := fun u ↦ (Real.exp_pos (-u ^ 2)).le
  exact ⟨ProbabilityTheory.le_nadarayaWatsonEstimator hden_ne hK (fun s ↦ (hh s).1),
    ProbabilityTheory.nadarayaWatsonEstimator_le hden_ne hK (fun s ↦ (hh s).2)⟩

/-! ### Parameter Schedule and Coordinated Dispatch Algorithm -/

/-- Hyperparameter bundle for the adaptive virtual-queue-based online convex optimization
schedule and coordinated dispatch framework. -/
@[ext]
structure DispatchParams where
  /-- Base primal stepsize scale $\alpha_0$. -/
  α₀ : ℝ
  /-- Base virtual-queue stepsize scale $\beta_0$. -/
  β₀ : ℝ
  /-- Base Hedge learning-rate scale $\gamma_0$. -/
  γ₀ : ℝ
  /-- Base convex-hull sample scaling constant $M_0$. -/
  M₀ : ℝ
  /-- Base tracking-penalty scaling constant $\theta_0$. -/
  θ₀ : ℝ
  /-- Base scenario-count scaling constant $S_0$. -/
  S₀ : ℝ
  /-- Horizon scaling exponent $c \in (0, 1)$. -/
  c : ℝ
  /-- Expert-count exponent $\kappa \in [0, c]$. -/
  κ : ℝ

/-- Primal stepsize schedule $\alpha_{i,t} = \alpha_0 2^i / (t + 1)^c$ (0-indexed in expert `i`
and round `t`). -/
noncomputable def scheduleAlpha (dp : DispatchParams) (i t : ℕ) : ℝ :=
  Optimization.vqbStepAlpha dp.α₀ dp.c i t
/-- Unfolding lemma for `scheduleAlpha`. -/
theorem scheduleAlpha_def (dp : DispatchParams) (i : ℕ) :
    scheduleAlpha dp i = fun t ↦ Optimization.vqbStepAlpha dp.α₀ dp.c i t := by rfl
/-- Pointwise evaluation of `scheduleAlpha`. -/
@[grind =] theorem scheduleAlpha_apply (dp : DispatchParams) (i t : ℕ) :
    scheduleAlpha dp i t = Optimization.vqbStepAlpha dp.α₀ dp.c i t := by rfl

/-- Virtual-queue dual stepsize schedule $\beta_{i,t} = \beta_0 / \sqrt{\alpha_{i,t}}$. -/
noncomputable def scheduleBeta (dp : DispatchParams) (i t : ℕ) : ℝ :=
  Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t
/-- Unfolding lemma for `scheduleBeta`. -/
theorem scheduleBeta_def (dp : DispatchParams) (i : ℕ) :
    scheduleBeta dp i = fun t ↦ Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t := by rfl
/-- Pointwise evaluation of `scheduleBeta`. -/
@[grind =] theorem scheduleBeta_apply (dp : DispatchParams) (i t : ℕ) :
    scheduleBeta dp i t = Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t := by rfl

/-- Hedge learning-rate schedule $\gamma = \gamma_0 / T^c$. -/
noncomputable def scheduleGamma (dp : DispatchParams) (T : ℕ) : ℝ :=
  Optimization.vqbHedgeRate dp.γ₀ dp.c T
/-- Unfolding lemma for `scheduleGamma`. -/
theorem scheduleGamma_def (dp : DispatchParams) :
    scheduleGamma dp = fun T ↦ Optimization.vqbHedgeRate dp.γ₀ dp.c T := by rfl
/-- Pointwise evaluation of `scheduleGamma`. -/
@[grind =] theorem scheduleGamma_apply (dp : DispatchParams) (T : ℕ) :
    scheduleGamma dp T = Optimization.vqbHedgeRate dp.γ₀ dp.c T := by rfl

/-- Number of parallel experts $N = \lfloor \kappa \log_2(1 + T) \rfloor + 1$. Marked `@[expose]`
so `Fin (scheduleNumExperts dp T)` and `Fin (Optimization.vqbNumExperts dp.κ T)` are
definitionally equal across modules. -/
@[expose]
noncomputable def scheduleNumExperts (dp : DispatchParams) (T : ℕ) : ℕ :=
  Optimization.vqbNumExperts dp.κ T
/-- Unfolding lemma for `scheduleNumExperts`. -/
theorem scheduleNumExperts_def (dp : DispatchParams) :
    scheduleNumExperts dp = fun T ↦ Optimization.vqbNumExperts dp.κ T := by rfl
/-- Pointwise evaluation of `scheduleNumExperts`. -/
@[grind =] theorem scheduleNumExperts_apply (dp : DispatchParams) (T : ℕ) :
    scheduleNumExperts dp T = Optimization.vqbNumExperts dp.κ T := by rfl
/-- Strict positivity of the expert ensemble size `scheduleNumExperts dp T`. -/
theorem scheduleNumExperts_pos (dp : DispatchParams) (T : ℕ) :
    0 < scheduleNumExperts dp T :=
  Optimization.vqbNumExperts_pos dp.κ T

/-- Convex-hull sample scaling schedule $M = M_0 T^c$. -/
noncomputable def scheduleSamples (dp : DispatchParams) (T : ℕ) : ℝ :=
  dp.M₀ * (T : ℝ) ^ dp.c
/-- Unfolding lemma for `scheduleSamples`. -/
theorem scheduleSamples_def (dp : DispatchParams) :
    scheduleSamples dp = fun T : ℕ ↦ dp.M₀ * (T : ℝ) ^ dp.c := by rfl
/-- Pointwise evaluation of `scheduleSamples`. -/
@[grind =] theorem scheduleSamples_apply (dp : DispatchParams) (T : ℕ) :
    scheduleSamples dp T = dp.M₀ * (T : ℝ) ^ dp.c := by rfl

/-- Reference-tracking penalty schedule $\theta = \theta_0 T^c$. -/
noncomputable def schedulePenalty (dp : DispatchParams) (T : ℕ) : ℝ :=
  dp.θ₀ * (T : ℝ) ^ dp.c
/-- Unfolding lemma for `schedulePenalty`. -/
theorem schedulePenalty_def (dp : DispatchParams) :
    schedulePenalty dp = fun T : ℕ ↦ dp.θ₀ * (T : ℝ) ^ dp.c := by rfl
/-- Pointwise evaluation of `schedulePenalty`. -/
@[grind =] theorem schedulePenalty_apply (dp : DispatchParams) (T : ℕ) :
    schedulePenalty dp T = dp.θ₀ * (T : ℝ) ^ dp.c := by rfl

/-- Offline scenario-count scaling schedule $S = S_0 T^c$. -/
noncomputable def scheduleScenarios (dp : DispatchParams) (T : ℕ) : ℝ :=
  dp.S₀ * (T : ℝ) ^ dp.c
/-- Unfolding lemma for `scheduleScenarios`. -/
theorem scheduleScenarios_def (dp : DispatchParams) :
    scheduleScenarios dp = fun T : ℕ ↦ dp.S₀ * (T : ℝ) ^ dp.c := by rfl
/-- Pointwise evaluation of `scheduleScenarios`. -/
@[grind =] theorem scheduleScenarios_apply (dp : DispatchParams) (T : ℕ) :
    scheduleScenarios dp T = dp.S₀ * (T : ℝ) ^ dp.c := by rfl

/-- Initial state of the coordinated dispatch algorithm: initial expert decisions `xInit`, zero
virtual queues $Q_{i,0} = 0$, and zero cumulative Hedge losses. -/
def coordinatedDispatchInitState {E : Type*} (m : ℕ) (dp : DispatchParams) (T : ℕ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    Optimization.VqbOcoState E m (scheduleNumExperts dp T) :=
  { expert := xInit
    queue := fun _ _ ↦ 0
    cumLoss := 0 }
/-- Unfolding lemma for `coordinatedDispatchInitState`. -/
theorem coordinatedDispatchInitState_def {E : Type*} (m : ℕ) (dp : DispatchParams) (T : ℕ) :
    coordinatedDispatchInitState (E := E) m dp T = fun xInit ↦
      { expert := xInit
        queue := fun _ _ ↦ 0
        cumLoss := 0 } := by rfl
/-- Initial expert iterates of `coordinatedDispatchInitState`. -/
@[simp, grind =] theorem coordinatedDispatchInitState_expert {E : Type*} (m : ℕ)
    (dp : DispatchParams) (T : ℕ) (xInit : Fin (scheduleNumExperts dp T) → E) :
    (coordinatedDispatchInitState m dp T xInit).expert = xInit := by rfl
/-- Initial virtual queues of `coordinatedDispatchInitState` vanish identically. -/
@[simp, grind =] theorem coordinatedDispatchInitState_queue {E : Type*} (m : ℕ)
    (dp : DispatchParams) (T : ℕ) (xInit : Fin (scheduleNumExperts dp T) → E)
    (i : Fin (scheduleNumExperts dp T)) (k : Fin m) :
    (coordinatedDispatchInitState m dp T xInit).queue i k = 0 := by rfl
/-- Initial cumulative Hedge losses of `coordinatedDispatchInitState` vanish identically. -/
@[simp, grind =] theorem coordinatedDispatchInitState_cumLoss {E : Type*} (m : ℕ)
    (dp : DispatchParams) (T : ℕ) (xInit : Fin (scheduleNumExperts dp T) → E) :
    (coordinatedDispatchInitState m dp T xInit).cumLoss = 0 := by rfl

/-- State rollout of the long-short-term coordinated dispatch online optimization loop, wired
directly to `Optimization.vqbOcoRollout` with initial queues `0`, initial cumulative loss `0`,
and telescoping prior `Optimization.telescopingPriorPMF`. Each `Optimization.vqbOcoNextState`
step evaluates `max (g t xAgg k) 0` and `subgrad t xAgg` at the aggregate iterate `xAgg` (as in
`\eqref{eq:loss}` and `\eqref{reg14}`, vs. $x_{i,t-1}$ in `\eqref{eq:Q_update}` and
`\eqref{eq:x_update}`). -/
noncomputable def coordinatedDispatchRollout {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    ℕ → Optimization.VqbOcoState E m (scheduleNumExperts dp T) :=
  Optimization.vqbOcoRollout X (scheduleNumExperts_pos dp T) subgrad g dp.α₀ dp.β₀
    (scheduleGamma dp T) dp.c (coordinatedDispatchInitState m dp T xInit)
/-- Unfolding lemma for `coordinatedDispatchRollout`. -/
theorem coordinatedDispatchRollout_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    coordinatedDispatchRollout X dp T subgrad g xInit =
      Optimization.vqbOcoRollout X (scheduleNumExperts_pos dp T) subgrad g dp.α₀ dp.β₀
        (scheduleGamma dp T) dp.c (coordinatedDispatchInitState m dp T xInit) := by rfl
/-- Pointwise evaluation of `coordinatedDispatchRollout`. -/
@[grind =] theorem coordinatedDispatchRollout_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) (t : ℕ) :
    coordinatedDispatchRollout X dp T subgrad g xInit t =
      Optimization.vqbOcoRollout X (scheduleNumExperts_pos dp T) subgrad g dp.α₀ dp.β₀
        (scheduleGamma dp T) dp.c (coordinatedDispatchInitState m dp T xInit) t := by rfl

/-- Initial state of `coordinatedDispatchRollout` at round `0`. -/
theorem coordinatedDispatchRollout_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    coordinatedDispatchRollout X dp T subgrad g xInit 0 =
      coordinatedDispatchInitState m dp T xInit := by
  rw [coordinatedDispatchRollout_apply, Optimization.vqbOcoRollout_zero]

/-- One-step transition of `coordinatedDispatchRollout`. -/
theorem coordinatedDispatchRollout_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) (t : ℕ) :
    coordinatedDispatchRollout X dp T subgrad g xInit (t + 1) =
      Optimization.vqbOcoNextState X (scheduleNumExperts_pos dp T) subgrad g dp.α₀ dp.β₀
        (scheduleGamma dp T) dp.c t
        (coordinatedDispatchRollout X dp T subgrad g xInit t) := by
  rw [coordinatedDispatchRollout_apply, Optimization.vqbOcoRollout_succ,
    coordinatedDispatchRollout_apply]

/-- Aggregate dispatch decision at round `t` produced by combining all parallel experts via
`Optimization.vqbOcoAggregate`. -/
noncomputable def coordinatedDispatchDecision {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) (t : ℕ) : E :=
  Optimization.vqbOcoAggregate (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T)
    (scheduleGamma dp T) (coordinatedDispatchRollout X dp T subgrad g xInit t)
/-- Unfolding lemma for `coordinatedDispatchDecision`. -/
theorem coordinatedDispatchDecision_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    coordinatedDispatchDecision X dp T subgrad g xInit = fun t ↦
      Optimization.vqbOcoAggregate (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T)
        (scheduleGamma dp T) (coordinatedDispatchRollout X dp T subgrad g xInit t) := by rfl
/-- Pointwise evaluation of `coordinatedDispatchDecision`. -/
@[grind =] theorem coordinatedDispatchDecision_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) (t : ℕ) :
    coordinatedDispatchDecision X dp T subgrad g xInit t =
      Optimization.vqbOcoAggregate (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T)
        (scheduleGamma dp T) (coordinatedDispatchRollout X dp T subgrad g xInit t) := by rfl

/-- At the initial round `t = 0`, the aggregate coordinated dispatch decision equals the
telescoping-prior weighted average of the initial expert decisions. -/
theorem coordinatedDispatchDecision_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m : ℕ} (dp : DispatchParams) (T : ℕ)
    (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (xInit : Fin (scheduleNumExperts dp T) → E) :
    coordinatedDispatchDecision X dp T subgrad g xInit 0 =
      ∑ i : Fin (scheduleNumExperts dp T),
        (Optimization.telescopingPriorPMF (scheduleNumExperts dp T)
          (scheduleNumExperts_pos dp T) i).toReal • xInit i := by
  rw [coordinatedDispatchDecision_apply, coordinatedDispatchRollout_zero,
    Optimization.vqbOcoAggregate_def, coordinatedDispatchInitState_expert,
    coordinatedDispatchInitState_cumLoss]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Optimization.toReal_vqbOcoWeights_apply]
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one,
    Optimization.toReal_telescopingPriorPMF_apply]
  rw [Optimization.sum_telescopingPriorWeight_eq_one (scheduleNumExperts_pos dp T), div_one]

/-- Exact formula for the telescoping expert prior weight: under 0-indexing `i : Fin N`, the
weight `(N + 1) / ((i + 1)(i + 2)N)` matches the 1-indexed initial weight
$\rho_{i,1} = (N + 1) / [i(i + 1)N]$ of the coordinated dispatch algorithm. -/
theorem telescopingPrior_eq_algorithm1 {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (Optimization.telescopingPriorPMF N hN i).toReal =
      ((N : ℝ) + 1) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * (N : ℝ)) := by
  rw [Optimization.toReal_telescopingPriorPMF_apply, Optimization.telescopingPriorWeight_def]

end Papers.arxiv_2507_02636

end
