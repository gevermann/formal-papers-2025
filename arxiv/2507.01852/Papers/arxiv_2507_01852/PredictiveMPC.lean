/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Predictive Energy Management MPC Quadratic Program

General `(n, h)` model predictive control quadratic program for multi-source microgrid economic
dispatch and battery state-of-charge management, together with polyhedrality, compactness,
polytopality, unique global optimality under positive-definite quadratic costs, and first-order
KKT equivalence.

## Main declarations

- `Papers.arxiv_2507_01852.MPCParams`: pure-real specification of horizon, source count,
  battery capacity, bus voltage, time step, ramping/box/SoC bounds, initial powers, initial SoC,
  total load demand, and quadratic/linear cost coefficients.
- `Papers.arxiv_2507_01852.IsPosMPCParams`: positivity and feasibility regularity predicate on
  `MPCParams` (notably `0 < qb`, `0 < vc`, `0 < ts`, `0 ≤ ramp`).
- `Papers.arxiv_2507_01852.mpcCost`: separable quadratic-linear stage objective across sources
  and horizon steps.
- `Papers.arxiv_2507_01852.mpcPowerBalance`, `Papers.arxiv_2507_01852.mpcSoCDynamics`,
  `Papers.arxiv_2507_01852.mpcBoxConstraint`,
  `Papers.arxiv_2507_01852.mpcRampConstraint`, `Papers.arxiv_2507_01852.mpcSoCBoxConstraint`,
  `Papers.arxiv_2507_01852.IsMPCFeasible`, `Papers.arxiv_2507_01852.mpcFeasibleSet`,
  `Papers.arxiv_2507_01852.IsMPCPrimalOpt`, `Papers.arxiv_2507_01852.mpcFirstControl`:
  corrected dispatch constraints, feasible polyhedron, global optimality, and first-step receding
  horizon control extraction.
- `Papers.arxiv_2507_01852.mpcSoCFromPower`, `Papers.arxiv_2507_01852.mpcFeasiblePowerSet`:
  exact SoC affine elimination reducing the full problem to power variables `Fin n × Fin h → ℝ`.
- `Papers.arxiv_2507_01852.mpcQPA`, `Papers.arxiv_2507_01852.mpcQPb`,
  `Papers.arxiv_2507_01852.mpcQPH`, `Papers.arxiv_2507_01852.mpcQPg`,
  `Papers.arxiv_2507_01852.isMPCPrimalOpt_iff_isQPPrimalOpt`,
  `Papers.arxiv_2507_01852.isConvexPolyhedron_mpcFeasibleSet`,
  `Papers.arxiv_2507_01852.isCompactPolyhedron_mpcFeasibleSet`,
  `Papers.arxiv_2507_01852.isPolytope_mpcFeasibleSet`,
  `Papers.arxiv_2507_01852.existsUnique_isMPCPrimalOpt`,
  `Papers.arxiv_2507_01852.isMPCPrimalOpt_iff_exists_isQPKKT`: polyhedral compactness,
  polytope structure, unique global minimizer, and KKT characterization.
- `Papers.arxiv_2507_01852.mpc_literal_eq_p0_vs_pInit_mismatch`: witness that the literal
  notation mixing $\mathbf{p}_0$ with horizon-wide equality over $k = 1,\dots,h$ differs from the
  initial-step boundary condition unless the initial profile is held constant.

## Source correspondence

- `main.tex` (`arXiv:2507.01852`, Section 4
  `\label{sec:energymanagement_laa}`, lines 332–346, `\eqref{MPC_main}`).

## Formalization Notes

- In `\eqref{MPC_main}` (lines 337–343), the source notation exhibits minor index/dimension
  ambiguities: (i) the battery SoC recurrence on line 338 writes $\mathbf{s}_{k+1} = \mathbf{s}_k -
  \frac{T_s}{Q_b v_c}\mathbf{p}_i$ without selecting the battery source index among $i = 1,\dots,n$
  or distinguishing scalar step $k$ from vector $\mathbf{p}_i \in \mathbb{R}^h$; (ii) line 339
  writes $\mathbf{p}_0 = \mathbf{\hat{p}}_i$ inside a quantifier $\forall k = 1,\dots,h$; and
  (iii) line 342 writes $\mathbf{s}_{ik}$ despite a single battery SoC trajectory $\mathbf{s}$.
  The formalization uses an explicit battery index `batIdx : Fin n`, clean step indexing
  `k : Fin h`, and explicit SoC vector indexing `Fin (h + 1)`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2507_01852

/-! ### 1. General MPC Specification and Objective -/

section MPCDefinitions

/-- Pure-data specification for the `(n, h)` islanded microgrid economic-dispatch MPC problem. -/
@[ext]
structure MPCParams (n h : ℕ) where
  /-- Battery source index among the `n` power sources. -/
  batIdx : Fin n
  /-- Battery capacity `Q_b`. -/
  qb : ℝ
  /-- DC/inverter bus voltage `v_c`. -/
  vc : ℝ
  /-- Discrete prediction sample step `T_s`. -/
  ts : ℝ
  /-- Total desired load power `∑_j p̂_{L,j}` held across the horizon. -/
  pLoadTotal : ℝ
  /-- Measured initial power `p̂_i` for each source `i`. -/
  pHat : Fin n → ℝ
  /-- Initial battery state of charge `s_0`. -/
  sInit : ℝ
  /-- Lower power limit `p_min i` for each source `i`. -/
  pMin : Fin n → ℝ
  /-- Upper power limit `p_max i` for each source `i`. -/
  pMax : Fin n → ℝ
  /-- Symmetric ramping bound `r i` per step for each source `i`. -/
  ramp : Fin n → ℝ
  /-- Lower battery SoC bound `s_min`. -/
  sMin : ℝ
  /-- Upper battery SoC bound `s_max`. -/
  sMax : ℝ
  /-- Quadratic cost coefficient `a_i` in `C_i(p) = ∑_k (a_i p_{ik}^2 + b_i p_{ik} + c_i)`. -/
  costQuad : Fin n → ℝ
  /-- Linear cost coefficient `b_i`. -/
  costLin : Fin n → ℝ
  /-- Constant cost offset `c_i`. -/
  costConst : Fin n → ℝ

/-- Positivity and non-degeneracy predicate for `MPCParams`. -/
def IsPosMPCParams {n h : ℕ} (m : MPCParams n h) : Prop :=
  0 < m.qb ∧ 0 < m.vc ∧ 0 < m.ts ∧
    (∀ i : Fin n, m.pMin i ≤ m.pMax i) ∧
    (∀ i : Fin n, 0 ≤ m.ramp i) ∧
    m.sMin ≤ m.sMax ∧
    (∀ i : Fin n, 0 < m.costQuad i)

/-- Definitional unfolding of `IsPosMPCParams`. -/
theorem isPosMPCParams_def {n h : ℕ} (m : MPCParams n h) :
    IsPosMPCParams m =
      (0 < m.qb ∧ 0 < m.vc ∧ 0 < m.ts ∧
        (∀ i : Fin n, m.pMin i ≤ m.pMax i) ∧
        (∀ i : Fin n, 0 ≤ m.ramp i) ∧
        m.sMin ≤ m.sMax ∧
        (∀ i : Fin n, 0 < m.costQuad i)) := rfl

@[simp, grind =]
theorem isPosMPCParams_iff {n h : ℕ} {m : MPCParams n h} :
    IsPosMPCParams m ↔
      0 < m.qb ∧ 0 < m.vc ∧ 0 < m.ts ∧
        (∀ i : Fin n, m.pMin i ≤ m.pMax i) ∧
        (∀ i : Fin n, 0 ≤ m.ramp i) ∧
        m.sMin ≤ m.sMax ∧
        (∀ i : Fin n, 0 < m.costQuad i) := Iff.rfl

/-- Total MPC operating cost `∑_{i, k} (a_i p_{ik}^2 + b_i p_{ik} + c_i)`. -/
def mpcCost {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin h,
    (m.costQuad i * (p (i, k)) ^ 2 + m.costLin i * p (i, k) + m.costConst i)

theorem mpcCost_def {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcCost m p = ∑ i : Fin n, ∑ k : Fin h,
      (m.costQuad i * (p (i, k)) ^ 2 + m.costLin i * p (i, k) + m.costConst i) := rfl

/-- Constant objective offset `h * ∑_i c_i` separated out of `mpcCost`. -/
def mpcCostConstTerm {n h : ℕ} (m : MPCParams n h) : ℝ :=
  ∑ i : Fin n, ∑ _k : Fin h, m.costConst i

theorem mpcCostConstTerm_def {n h : ℕ} (m : MPCParams n h) :
    mpcCostConstTerm m = ∑ i : Fin n, ∑ _k : Fin h, m.costConst i := rfl

end MPCDefinitions

/-! ### 2. Feasibility Constraints and Affine SoC Elimination -/

section MPCConstraints

/-- Power balance equality at each horizon step `k`: `∑_i p_{ik} = pLoadTotal`. -/
def mpcPowerBalance {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) : Prop :=
  ∀ k : Fin h, ∑ i : Fin n, p (i, k) = m.pLoadTotal

theorem mpcPowerBalance_def {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcPowerBalance m p = (∀ k : Fin h, ∑ i : Fin n, p (i, k) = m.pLoadTotal) := rfl

@[simp, grind =]
theorem mpcPowerBalance_iff {n h : ℕ} {m : MPCParams n h} {p : Fin n × Fin h → ℝ} :
    mpcPowerBalance m p ↔ ∀ k : Fin h, ∑ i : Fin n, p (i, k) = m.pLoadTotal := Iff.rfl

/-- Battery state-of-charge recurrence along the horizon:
`s 0 = m.sInit` and `s (k + 1) = s k - (T_s / (Q_b v_c)) * p (batIdx, k)`. -/
def mpcSoCDynamics {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) : Prop :=
  s 0 = m.sInit ∧
    ∀ k : Fin h, s k.succ = s k.castSucc - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k)

theorem mpcSoCDynamics_def {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    mpcSoCDynamics m p s =
      (s 0 = m.sInit ∧
        ∀ k : Fin h, s k.succ = s k.castSucc - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k)) := rfl

@[simp, grind =]
theorem mpcSoCDynamics_iff {n h : ℕ} {m : MPCParams n h}
    {p : Fin n × Fin h → ℝ} {s : Fin (h + 1) → ℝ} :
    mpcSoCDynamics m p s ↔
      s 0 = m.sInit ∧
        ∀ k : Fin h, s k.succ = s k.castSucc - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) := Iff.rfl

/-- Box constraints on source powers: `pMin i ≤ p (i, k) ≤ pMax i`. -/
def mpcBoxConstraint {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) : Prop :=
  ∀ i : Fin n, ∀ k : Fin h, m.pMin i ≤ p (i, k) ∧ p (i, k) ≤ m.pMax i

theorem mpcBoxConstraint_def {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcBoxConstraint m p =
      (∀ i : Fin n, ∀ k : Fin h, m.pMin i ≤ p (i, k) ∧ p (i, k) ≤ m.pMax i) := rfl

@[simp, grind =]
theorem mpcBoxConstraint_iff {n h : ℕ} {m : MPCParams n h} {p : Fin n × Fin h → ℝ} :
    mpcBoxConstraint m p ↔
      ∀ i : Fin n, ∀ k : Fin h, m.pMin i ≤ p (i, k) ∧ p (i, k) ≤ m.pMax i := Iff.rfl

/-- Ramp-rate constraints across consecutive horizon steps, including step `0` relative to
measured initial power `pHat i` (`|p (i, 0) - pHat i| ≤ ramp i` and
`|p (i, k + 1) - p (i, k)| ≤ ramp i`). -/
def mpcRampConstraint {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) : Prop :=
  (∀ i : Fin n, ∀ hk : 0 < h, |p (i, ⟨0, hk⟩) - m.pHat i| ≤ m.ramp i) ∧
    (∀ i : Fin n, ∀ k : ℕ, ∀ hk : k + 1 < h,
      |p (i, ⟨k + 1, hk⟩) - p (i, ⟨k, Nat.lt_of_succ_lt hk⟩)| ≤ m.ramp i)

theorem mpcRampConstraint_def {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcRampConstraint m p =
      ((∀ i : Fin n, ∀ hk : 0 < h, |p (i, ⟨0, hk⟩) - m.pHat i| ≤ m.ramp i) ∧
        (∀ i : Fin n, ∀ k : ℕ, ∀ hk : k + 1 < h,
          |p (i, ⟨k + 1, hk⟩) - p (i, ⟨k, Nat.lt_of_succ_lt hk⟩)| ≤ m.ramp i)) := rfl

@[simp, grind =]
theorem mpcRampConstraint_iff {n h : ℕ} {m : MPCParams n h} {p : Fin n × Fin h → ℝ} :
    mpcRampConstraint m p ↔
      (∀ i : Fin n, ∀ hk : 0 < h, |p (i, ⟨0, hk⟩) - m.pHat i| ≤ m.ramp i) ∧
        (∀ i : Fin n, ∀ k : ℕ, ∀ hk : k + 1 < h,
          |p (i, ⟨k + 1, hk⟩) - p (i, ⟨k, Nat.lt_of_succ_lt hk⟩)| ≤ m.ramp i) := Iff.rfl

/-- State-of-charge box constraints `sMin ≤ s k ≤ sMax` across `k : Fin (h + 1)`. -/
def mpcSoCBoxConstraint {n h : ℕ} (m : MPCParams n h) (s : Fin (h + 1) → ℝ) : Prop :=
  ∀ k : Fin (h + 1), m.sMin ≤ s k ∧ s k ≤ m.sMax

theorem mpcSoCBoxConstraint_def {n h : ℕ} (m : MPCParams n h) (s : Fin (h + 1) → ℝ) :
    mpcSoCBoxConstraint m s = (∀ k : Fin (h + 1), m.sMin ≤ s k ∧ s k ≤ m.sMax) := rfl

@[simp, grind =]
theorem mpcSoCBoxConstraint_iff {n h : ℕ} {m : MPCParams n h} {s : Fin (h + 1) → ℝ} :
    mpcSoCBoxConstraint m s ↔ ∀ k : Fin (h + 1), m.sMin ≤ s k ∧ s k ≤ m.sMax := Iff.rfl

/-- Joint feasibility predicate for `(p, s)` in the full MPC problem. -/
def IsMPCFeasible {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) : Prop :=
  mpcPowerBalance m p ∧ mpcSoCDynamics m p s ∧ mpcBoxConstraint m p ∧
    mpcRampConstraint m p ∧ mpcSoCBoxConstraint m s

theorem isMPCFeasible_def {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    IsMPCFeasible m p s =
      (mpcPowerBalance m p ∧ mpcSoCDynamics m p s ∧ mpcBoxConstraint m p ∧
        mpcRampConstraint m p ∧ mpcSoCBoxConstraint m s) := rfl

@[simp, grind =]
theorem isMPCFeasible_iff {n h : ℕ} {m : MPCParams n h}
    {p : Fin n × Fin h → ℝ} {s : Fin (h + 1) → ℝ} :
    IsMPCFeasible m p s ↔
      mpcPowerBalance m p ∧ mpcSoCDynamics m p s ∧ mpcBoxConstraint m p ∧
        mpcRampConstraint m p ∧ mpcSoCBoxConstraint m s := Iff.rfl

/-- Explicit SoC trajectory induced affinely by power dispatch `p`:
`mpcSoCFromPower m p k = m.sInit - (T_s / (Q_b v_c)) * ∑_{j < k} p (batIdx, j)`. -/
noncomputable def mpcSoCFromPower {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (k : Fin (h + 1)) : ℝ :=
  m.sInit - (m.ts / (m.qb * m.vc)) *
    ∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0

theorem mpcSoCFromPower_def {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (k : Fin (h + 1)) :
    mpcSoCFromPower m p k =
      m.sInit - (m.ts / (m.qb * m.vc)) *
        ∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0 := rfl

@[simp]
theorem mpcSoCFromPower_zero {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcSoCFromPower m p 0 = m.sInit := by
  simp [mpcSoCFromPower_def]

@[simp]
theorem mpcSoCFromPower_succ {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (k : Fin h) :
    mpcSoCFromPower m p k.succ =
      mpcSoCFromPower m p k.castSucc - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) := by
  simp only [mpcSoCFromPower_def, Fin.val_succ, Fin.val_castSucc]
  have hsum :
      (∑ j : Fin h, if j.1 < k.1 + 1 then p (m.batIdx, j) else 0) =
        (∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0) + p (m.batIdx, k) := by
    have hsplit : ∀ j : Fin h,
        (if j.1 < k.1 + 1 then p (m.batIdx, j) else 0) =
          (if j.1 < k.1 then p (m.batIdx, j) else 0) +
            (if j = k then p (m.batIdx, j) else 0) := fun j ↦ by
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have hne : j ≠ k := fun h' ↦ absurd (congrArg Fin.val h') (ne_of_lt hlt)
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · have hjk : j = k := Fin.ext heq
        simp [hjk]
      · have hne : j ≠ k := fun h' ↦ absurd (congrArg Fin.val h') (ne_of_gt hgt)
        have hnot1 : ¬ j.1 < k.1 := not_lt.mpr hgt.le
        have hnot2 : ¬ j.1 < k.1 + 1 := not_lt.mpr (Nat.succ_le_of_lt hgt)
        simp [hnot1, hnot2, hne]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  ring

/-- `mpcSoCDynamics m p s` holds iff `s = mpcSoCFromPower m p`. -/
theorem mpcSoCDynamics_iff_eq {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    mpcSoCDynamics m p s ↔ s = mpcSoCFromPower m p := by
  constructor
  · rintro ⟨hs0, hsucc⟩
    ext ⟨k, hk⟩
    induction k with
    | zero => simpa using hs0
    | succ k ih =>
      have hk' : k < h := Nat.lt_succ_iff.mp hk
      have ih' := ih (Nat.lt_trans hk' (Nat.lt_succ_self h))
      have hk_fin : (⟨k, hk'⟩ : Fin h).succ = ⟨k + 1, hk⟩ := rfl
      have hk_cast : (⟨k, hk'⟩ : Fin h).castSucc =
          ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self h)⟩ := rfl
      rw [← hk_fin, hsucc ⟨k, hk'⟩, mpcSoCFromPower_succ, hk_cast, ih']
  · rintro rfl
    exact ⟨mpcSoCFromPower_zero m p, mpcSoCFromPower_succ m p⟩

/-- Reduced feasible power predicate eliminating `s` via `mpcSoCFromPower`. -/
def IsMPCPowerFeasible {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) : Prop :=
  mpcPowerBalance m p ∧ mpcBoxConstraint m p ∧ mpcRampConstraint m p ∧
    mpcSoCBoxConstraint m (mpcSoCFromPower m p)

theorem isMPCPowerFeasible_def {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    IsMPCPowerFeasible m p =
      (mpcPowerBalance m p ∧ mpcBoxConstraint m p ∧ mpcRampConstraint m p ∧
        mpcSoCBoxConstraint m (mpcSoCFromPower m p)) := rfl

@[simp, grind =]
theorem isMPCPowerFeasible_iff {n h : ℕ} {m : MPCParams n h} {p : Fin n × Fin h → ℝ} :
    IsMPCPowerFeasible m p ↔
      mpcPowerBalance m p ∧ mpcBoxConstraint m p ∧ mpcRampConstraint m p ∧
        mpcSoCBoxConstraint m (mpcSoCFromPower m p) := Iff.rfl

/-- Exact feasibility equivalence between `(p, s)` and power-only `p`. -/
theorem isMPCFeasible_iff_isMPCPowerFeasible {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    IsMPCFeasible m p s ↔ IsMPCPowerFeasible m p ∧ s = mpcSoCFromPower m p := by
  rw [isMPCFeasible_iff, isMPCPowerFeasible_iff, mpcSoCDynamics_iff_eq]
  constructor
  · rintro ⟨hbal, rfl, hbox, hramp, hsoc⟩
    exact ⟨⟨hbal, hbox, hramp, hsoc⟩, rfl⟩
  · rintro ⟨⟨hbal, hbox, hramp, hsoc⟩, rfl⟩
    exact ⟨hbal, rfl, hbox, hramp, hsoc⟩

/-- Feasible set in the reduced power space `Fin n × Fin h → ℝ`. -/
def mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) : Set (Fin n × Fin h → ℝ) :=
  {p | IsMPCPowerFeasible m p}

theorem mpcFeasiblePowerSet_def {n h : ℕ} (m : MPCParams n h) :
    mpcFeasiblePowerSet m = {p | IsMPCPowerFeasible m p} := rfl

@[simp, grind =]
theorem mem_mpcFeasiblePowerSet_iff {n h : ℕ} {m : MPCParams n h} {p : Fin n × Fin h → ℝ} :
    p ∈ mpcFeasiblePowerSet m ↔ IsMPCPowerFeasible m p := Iff.rfl

/-- Full feasible set in `(Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)`. -/
def mpcFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    Set ((Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)) :=
  {ps | IsMPCFeasible m ps.1 ps.2}

theorem mpcFeasibleSet_def {n h : ℕ} (m : MPCParams n h) :
    mpcFeasibleSet m = {ps | IsMPCFeasible m ps.1 ps.2} := rfl

@[simp, grind =]
theorem mem_mpcFeasibleSet_iff {n h : ℕ} {m : MPCParams n h}
    {ps : (Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)} :
    ps ∈ mpcFeasibleSet m ↔ IsMPCFeasible m ps.1 ps.2 := Iff.rfl

/-- Global primal optimality predicate for the MPC optimization problem. -/
def IsMPCPrimalOpt {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) : Prop :=
  IsMPCFeasible m p s ∧
    ∀ q t, IsMPCFeasible m q t → mpcCost m p ≤ mpcCost m q

theorem isMPCPrimalOpt_def {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    IsMPCPrimalOpt m p s =
      (IsMPCFeasible m p s ∧
        ∀ q t, IsMPCFeasible m q t → mpcCost m p ≤ mpcCost m q) := rfl

@[simp, grind =]
theorem isMPCPrimalOpt_iff {n h : ℕ} {m : MPCParams n h}
    {p : Fin n × Fin h → ℝ} {s : Fin (h + 1) → ℝ} :
    IsMPCPrimalOpt m p s ↔
      IsMPCFeasible m p s ∧
        ∀ q t, IsMPCFeasible m q t → mpcCost m p ≤ mpcCost m q := Iff.rfl

/-- Receding-horizon first-step control action `p(i, 0)` extracted from an optimal profile `p`. -/
def mpcFirstControl {n h : ℕ} (hh : 0 < h) (p : Fin n × Fin h → ℝ) (i : Fin n) : ℝ :=
  p (i, ⟨0, hh⟩)

theorem mpcFirstControl_def {n h : ℕ} (hh : 0 < h) (p : Fin n × Fin h → ℝ) (i : Fin n) :
    mpcFirstControl hh p i = p (i, ⟨0, hh⟩) := rfl

end MPCConstraints

/-! ### 3. Polyhedrality, Compactness, Polytopality, and Strict Convex QP Reduction -/

section PolyhedralQPReduction

/-- Index type for the linear inequality system encoding `IsMPCPowerFeasible`:
2 inequality rows per equality constraint (`power balance`), 2 per box bound, 2 per ramp step
(at `k = 0` and at consecutive steps), and 2 per SoC box bound. -/
abbrev MPCInqIdx (n h : ℕ) : Type :=
  (Fin h ⊕ Fin h) ⊕ ((Fin n × Fin h) ⊕ (Fin n × Fin h)) ⊕
    ((Fin n ⊕ Fin n) ⊕ ((Fin n × Fin h) ⊕ (Fin n × Fin h))) ⊕
    (Fin (h + 1) ⊕ Fin (h + 1))

/-- Inequality row data `(row, rhs)` encoding `IsMPCPowerFeasible` as `row ⬝ᵥ p ≤ rhs`. -/
noncomputable def mpcInqRow {n h : ℕ} (m : MPCParams n h) :
    MPCInqIdx n h → (Fin n × Fin h → ℝ) × ℝ
  | Sum.inl (Sum.inl k) => (fun (_, j) ↦ if j = k then 1 else 0, m.pLoadTotal)
  | Sum.inl (Sum.inr k) => (fun (_, j) ↦ if j = k then -1 else 0, -m.pLoadTotal)
  | Sum.inr (Sum.inl (Sum.inl (i, k))) =>
      (fun (i', k') ↦ if i' = i ∧ k' = k then 1 else 0, m.pMax i)
  | Sum.inr (Sum.inl (Sum.inr (i, k))) =>
      (fun (i', k') ↦ if i' = i ∧ k' = k then -1 else 0, -m.pMin i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))) =>
      (fun (i', k') ↦ if h = 0 then 0 else if i' = i ∧ k'.1 = 0 then 1 else 0,
        if h = 0 then 0 else m.ramp i + m.pHat i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))) =>
      (fun (i', k') ↦ if h = 0 then 0 else if i' = i ∧ k'.1 = 0 then -1 else 0,
        if h = 0 then 0 else m.ramp i - m.pHat i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, k))))) =>
      (fun (i', k') ↦
        if k.1 + 1 < h then
          if i' = i ∧ k'.1 = k.1 + 1 then 1
          else if i' = i ∧ k'.1 = k.1 then -1 else 0
        else 0,
        if k.1 + 1 < h then m.ramp i else 0)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, k))))) =>
      (fun (i', k') ↦
        if k.1 + 1 < h then
          if i' = i ∧ k'.1 = k.1 + 1 then -1
          else if i' = i ∧ k'.1 = k.1 then 1 else 0
        else 0,
        if k.1 + 1 < h then m.ramp i else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      (fun (i', j') ↦
        if i' = m.batIdx ∧ j'.1 < k.1 then -(m.ts / (m.qb * m.vc)) else 0,
        m.sMax - m.sInit)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      (fun (i', j') ↦
        if i' = m.batIdx ∧ j'.1 < k.1 then m.ts / (m.qb * m.vc) else 0,
        m.sInit - m.sMin)

/-- Inequality matrix `A` for the QP reduction of the MPC problem. -/
noncomputable def mpcQPA {n h : ℕ} (m : MPCParams n h) :
    Matrix (MPCInqIdx n h) (Fin n × Fin h) ℝ :=
  fun r c ↦ (mpcInqRow m r).1 c

theorem mpcQPA_def {n h : ℕ} (m : MPCParams n h) :
    mpcQPA m = fun r c ↦ (mpcInqRow m r).1 c := rfl

/-- Inequality right-hand side `b` for the QP reduction of the MPC problem. -/
noncomputable def mpcQPb {n h : ℕ} (m : MPCParams n h) : MPCInqIdx n h → ℝ :=
  fun r ↦ (mpcInqRow m r).2

theorem mpcQPb_def {n h : ℕ} (m : MPCParams n h) :
    mpcQPb m = fun r ↦ (mpcInqRow m r).2 := rfl

/-- Diagonal quadratic cost Hessian `H` (`2 * costQuad i` on the diagonal). -/
def mpcQPH {n h : ℕ} (m : MPCParams n h) : Matrix (Fin n × Fin h) (Fin n × Fin h) ℝ :=
  Matrix.diagonal fun (i, _) ↦ 2 * m.costQuad i

theorem mpcQPH_def {n h : ℕ} (m : MPCParams n h) :
    mpcQPH m = Matrix.diagonal fun (i, _) ↦ 2 * m.costQuad i := rfl

/-- Linear cost vector `g` (`costLin i` at coordinate `(i, k)`). -/
def mpcQPg {n h : ℕ} (m : MPCParams n h) : Fin n × Fin h → ℝ :=
  fun (i, _) ↦ m.costLin i

theorem mpcQPg_def {n h : ℕ} (m : MPCParams n h) :
    mpcQPg m = fun (i, _) ↦ m.costLin i := rfl

/-- Under positive quadratic cost coefficients `∀ i, 0 < m.costQuad i`, `mpcQPH m` is positive
definite. -/
theorem posDef_mpcQPH {n h : ℕ} (m : MPCParams n h) (hq : ∀ i : Fin n, 0 < m.costQuad i) :
    (mpcQPH m).PosDef := by
  rw [mpcQPH_def, Matrix.posDef_diagonal_iff]
  exact fun (i, _) ↦ by linarith [hq i]

/-- Exact objective relation `mpcCost m p = Optimization.qpObj (mpcQPH m) (mpcQPg m) p + const`. -/
theorem mpcCost_eq_qpObj_add {n h : ℕ} (m : MPCParams n h) (p : Fin n × Fin h → ℝ) :
    mpcCost m p = Optimization.qpObj (mpcQPH m) (mpcQPg m) p + mpcCostConstTerm m := by
  rw [mpcCost_def, Optimization.qpObj_def, mpcQPH_def, mpcQPg_def, mpcCostConstTerm_def]
  have hgp : (fun (i, _) ↦ m.costLin i) ⬝ᵥ p =
      ∑ i : Fin n, ∑ k : Fin h, m.costLin i * p (i, k) := by
    simp [dotProduct, Fintype.sum_prod_type]
  have hquad : p ⬝ᵥ ((Matrix.diagonal fun (i, _) ↦ 2 * m.costQuad i) *ᵥ p) =
      ∑ i : Fin n, ∑ k : Fin h, (2 * m.costQuad i) * (p (i, k)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hgp, hquad]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hhalf :
      (∑ i : Fin n, ∑ k : Fin h, (1 / 2 : ℝ) * ((2 * m.costQuad i) * p (i, k) ^ 2)) =
        ∑ i : Fin n, ∑ k : Fin h, m.costQuad i * p (i, k) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hhalf]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_prod_ite_eq_k {n h : ℕ} (k : Fin h) (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h, (if x.2 = k then (1 : ℝ) else 0) * p x) =
      ∑ i : Fin n, p (i, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma sum_prod_ite_neg_k {n h : ℕ} (k : Fin h) (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h, (if x.2 = k then (-1 : ℝ) else 0) * p x) =
      -(∑ i : Fin n, p (i, k)) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma sum_prod_ite_pair {n h : ℕ} (i : Fin n) (k : Fin h) (v : ℝ)
    (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h, (if x.1 = i ∧ x.2 = k then v else 0) * p x) = v * p (i, k) := by
  have heq : (∑ x : Fin n × Fin h, (if x.1 = i ∧ x.2 = k then v else 0) * p x) =
      ∑ x : Fin n × Fin h, if x = (i, k) then v * p x else 0 := by
    refine Finset.sum_congr rfl fun ⟨i', k'⟩ _ ↦ ?_
    by_cases h1 : i' = i <;> by_cases h2 : k' = k <;> simp [h1, h2]
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_prod_ite_zero {n h : ℕ} (i : Fin n) (hk : 0 < h) (v : ℝ)
    (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h, (if x.1 = i ∧ x.2.1 = 0 then v else 0) * p x) =
      v * p (i, ⟨0, hk⟩) := by
  have heq : ∀ x : Fin n × Fin h,
      (if x.1 = i ∧ x.2.1 = 0 then v else 0) * p x =
        (if x.1 = i ∧ x.2 = ⟨0, hk⟩ then v else 0) * p x := fun ⟨i', k'⟩ ↦ by
    have hk' : k'.1 = 0 ↔ k' = ⟨0, hk⟩ := ⟨fun h0 ↦ Fin.ext h0, fun he ↦ congrArg Fin.val he⟩
    simp [hk']
  simp_rw [heq]
  exact sum_prod_ite_pair i ⟨0, hk⟩ v p

private lemma sum_prod_ite_bat_lt {n h : ℕ} (bat : Fin n) (k : Fin (h + 1)) (c : ℝ)
    (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h, (if x.1 = bat ∧ x.2.1 < k.1 then c else 0) * p x) =
      c * ∑ j : Fin h, if j.1 < k.1 then p (bat, j) else 0 := by
  rw [Fintype.sum_prod_type]
  have hi : ∀ i : Fin n,
      (∑ j : Fin h, (if i = bat ∧ j.1 < k.1 then c else 0) * p (i, j)) =
        if i = bat then c * ∑ j : Fin h, (if j.1 < k.1 then p (bat, j) else 0) else 0 := by
    intro i
    by_cases hib : i = bat
    · subst hib
      simp only [true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · simp [hib]
  simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_prod_ramp_step {n h : ℕ} (i : Fin n) {k : ℕ} (hk : k + 1 < h) (s : ℝ)
    (p : Fin n × Fin h → ℝ) :
    (∑ x : Fin n × Fin h,
        (if x.1 = i ∧ x.2.1 = k + 1 then s
          else if x.1 = i ∧ x.2.1 = k then -s else 0) * p x) =
      s * (p (i, ⟨k + 1, hk⟩) - p (i, ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  have hstep : ∀ x : Fin n × Fin h,
      (if x.1 = i ∧ x.2.1 = k + 1 then s
        else if x.1 = i ∧ x.2.1 = k then -s else 0) * p x =
        (if x.1 = i ∧ x.2 = ⟨k + 1, hk⟩ then s else 0) * p x +
          (if x.1 = i ∧ x.2 = ⟨k, Nat.lt_of_succ_lt hk⟩ then -s else 0) * p x := by
    intro ⟨i', j'⟩
    by_cases h1 : i' = i
    · by_cases h2 : j'.1 = k + 1
      · have hj1 : j' = ⟨k + 1, hk⟩ := Fin.ext h2
        have hj0 : j' ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun he ↦ by
          have hv := congrArg Fin.val he; simp at hv; omega
        simp [h1, hj1]
      · have hj1 : j' ≠ ⟨k + 1, hk⟩ := fun he ↦ h2 (congrArg Fin.val he)
        by_cases h3 : j'.1 = k
        · have hj0 : j' = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h3
          simp [h1, hj0]
        · have hj0 : j' ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun he ↦ h3 (congrArg Fin.val he)
          simp [h1, h2, h3, hj1, hj0]
    · simp [h1]
  simp_rw [hstep, Finset.sum_add_distrib, sum_prod_ite_pair]
  ring

/-- Exact equivalence between reduced MPC feasibility `IsMPCPowerFeasible m p` and standard QP
feasibility `Optimization.IsQPFeasible (mpcQPA m) (mpcQPb m) p`. -/
theorem isMPCPowerFeasible_iff_isQPFeasible {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) :
    IsMPCPowerFeasible m p ↔ Optimization.IsQPFeasible (mpcQPA m) (mpcQPb m) p := by
  rw [isMPCPowerFeasible_iff, Optimization.isQPFeasible_iff]
  constructor
  · rintro ⟨hbal, hbox, hramp, hsoc⟩ r
    rw [mpcQPA_def, mpcQPb_def]
    rcases r with (k | k) | ((⟨i, k⟩ | ⟨i, k⟩) | ((i | i) | (⟨i, k⟩ | ⟨i, k⟩)) | (k | k))
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_eq_k]
      exact (hbal k).le
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_neg_k]
      linarith [hbal k]
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_pair]
      linarith [(hbox i k).2]
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_pair]
      linarith [(hbox i k).1]
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      by_cases hh0 : h = 0
      · simp only [hh0, ite_true, zero_mul, Finset.sum_const_zero, le_refl]
      · have hh : 0 < h := Nat.pos_of_ne_zero hh0
        simp only [hh0, ite_false]
        rw [sum_prod_ite_zero i hh]
        have hr0 := (abs_le.mp (hramp.1 i hh)).2
        linarith
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      by_cases hh0 : h = 0
      · simp only [hh0, ite_true, zero_mul, Finset.sum_const_zero, le_refl]
      · have hh : 0 < h := Nat.pos_of_ne_zero hh0
        simp only [hh0, ite_false]
        rw [sum_prod_ite_zero i hh]
        have hr0 := (abs_le.mp (hramp.1 i hh)).1
        linarith
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      by_cases hk : k.1 + 1 < h
      · simp only [hk, ite_true]
        rw [sum_prod_ramp_step i hk 1]
        have hrk := (abs_le.mp (hramp.2 i k.1 hk)).2
        linarith
      · simp only [hk, ite_false, zero_mul, Finset.sum_const_zero, le_refl]
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      by_cases hk : k.1 + 1 < h
      · simp only [hk, ite_true]
        have heq : ∀ x : Fin n × Fin h,
            (if x.1 = i ∧ x.2.1 = k.1 + 1 then (-1 : ℝ)
              else if x.1 = i ∧ x.2.1 = k.1 then (1 : ℝ) else 0) =
            if x.1 = i ∧ x.2.1 = k.1 + 1 then (-1 : ℝ)
              else if x.1 = i ∧ x.2.1 = k.1 then -(-1 : ℝ) else 0 := fun x ↦ by
          ring_nf
        simp_rw [heq, sum_prod_ramp_step i hk (-1)]
        have hrk := (abs_le.mp (hramp.2 i k.1 hk)).1
        linarith
      · simp only [hk, ite_false, zero_mul, Finset.sum_const_zero, le_refl]
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_bat_lt]
      have hs := (hsoc k).2
      rw [mpcSoCFromPower_def] at hs
      linarith
    · simp only [mpcInqRow, Matrix.mulVec, dotProduct]
      rw [sum_prod_ite_bat_lt]
      have hs := (hsoc k).1
      rw [mpcSoCFromPower_def] at hs
      linarith
  · intro hfeas
    have hbal : mpcPowerBalance m p := fun k ↦ by
      have h1 := hfeas (Sum.inl (Sum.inl k))
      have h2 := hfeas (Sum.inl (Sum.inr k))
      rw [mpcQPA_def, mpcQPb_def] at h1 h2
      simp only [mpcInqRow, Matrix.mulVec, dotProduct] at h1 h2
      rw [sum_prod_ite_eq_k] at h1
      rw [sum_prod_ite_neg_k] at h2
      linarith
    have hbox : mpcBoxConstraint m p := fun i k ↦ by
      have h1 := hfeas (Sum.inr (Sum.inl (Sum.inl (i, k))))
      have h2 := hfeas (Sum.inr (Sum.inl (Sum.inr (i, k))))
      rw [mpcQPA_def, mpcQPb_def] at h1 h2
      simp only [mpcInqRow, Matrix.mulVec, dotProduct] at h1 h2
      rw [sum_prod_ite_pair] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hramp : mpcRampConstraint m p := by
      refine ⟨fun i hh ↦ ?_, fun i k hk ↦ ?_⟩
      · have hh0 : h ≠ 0 := hh.ne'
        have h1 := hfeas (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))
        have h2 := hfeas (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))
        rw [mpcQPA_def, mpcQPb_def] at h1 h2
        simp only [mpcInqRow, Matrix.mulVec, dotProduct] at h1 h2
        simp only [hh0, ite_false] at h1 h2
        rw [sum_prod_ite_zero i hh] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · let kf : Fin h := ⟨k, Nat.lt_of_succ_lt hk⟩
        have h1 := hfeas (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, kf))))))
        have h2 := hfeas (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, kf))))))
        rw [mpcQPA_def, mpcQPb_def] at h1 h2
        simp only [mpcInqRow, Matrix.mulVec, dotProduct] at h1 h2
        have hstep1 : (∑ x : Fin n × Fin h,
            (if kf.1 + 1 < h then
              if x.1 = i ∧ x.2.1 = kf.1 + 1 then (1 : ℝ)
              else if x.1 = i ∧ x.2.1 = kf.1 then -1 else 0 else 0) * p x) =
            ∑ x : Fin n × Fin h,
              (if x.1 = i ∧ x.2.1 = k + 1 then (1 : ℝ)
                else if x.1 = i ∧ x.2.1 = k then -1 else 0) * p x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [kf, hk]
        have hstep2 : (∑ x : Fin n × Fin h,
            (if kf.1 + 1 < h then
              if x.1 = i ∧ x.2.1 = kf.1 + 1 then (-1 : ℝ)
              else if x.1 = i ∧ x.2.1 = kf.1 then 1 else 0 else 0) * p x) =
            ∑ x : Fin n × Fin h,
              (if x.1 = i ∧ x.2.1 = k + 1 then (-1 : ℝ)
                else if x.1 = i ∧ x.2.1 = k then -(-1 : ℝ) else 0) * p x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hkf : kf.1 = k := rfl
          simp [hkf, hk]
        have hrhs : (if kf.1 + 1 < h then m.ramp i else 0) = m.ramp i :=
          ite_eq_left_of_eq_true _ _ (eq_true hk)
        rw [hstep1, hrhs] at h1
        rw [hstep2, hrhs] at h2
        rw [sum_prod_ramp_step i hk 1] at h1
        rw [sum_prod_ramp_step i hk (-1)] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsoc : mpcSoCBoxConstraint m (mpcSoCFromPower m p) := fun k ↦ by
      have h1 := hfeas (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      have h2 := hfeas (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
      rw [mpcQPA_def, mpcQPb_def] at h1 h2
      simp only [mpcInqRow, Matrix.mulVec, dotProduct] at h1 h2
      rw [sum_prod_ite_bat_lt] at h1 h2
      rw [mpcSoCFromPower_def]
      exact ⟨by linarith, by linarith⟩
    exact ⟨hbal, hbox, hramp, hsoc⟩

/-- Reduced feasible power set equals the QP feasible polyhedron. -/
theorem mpcFeasiblePowerSet_eq_qpFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    mpcFeasiblePowerSet m = Optimization.qpFeasibleSet (mpcQPA m) (mpcQPb m) := by
  ext p
  rw [mem_mpcFeasiblePowerSet_iff, Optimization.mem_qpFeasibleSet_iff]
  exact isMPCPowerFeasible_iff_isQPFeasible m p

/-- The reduced feasible power set `mpcFeasiblePowerSet m` is closed, convex, and compact. -/
theorem isClosed_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) :
    IsClosed (mpcFeasiblePowerSet m) := by
  rw [mpcFeasiblePowerSet_eq_qpFeasibleSet m]
  exact Optimization.isClosed_qpFeasibleSet (mpcQPA m) (mpcQPb m)

theorem convex_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) :
    Convex ℝ (mpcFeasiblePowerSet m) := by
  rw [mpcFeasiblePowerSet_eq_qpFeasibleSet m]
  exact Optimization.convex_qpFeasibleSet (mpcQPA m) (mpcQPb m)

theorem isCompact_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) :
    IsCompact (mpcFeasiblePowerSet m) := by
  have hbox_sub : mpcFeasiblePowerSet m ⊆
      Convex.piBox (fun (ik : Fin n × Fin h) ↦ m.pMin ik.1)
        (fun (ik : Fin n × Fin h) ↦ m.pMax ik.1) := fun p hp ⟨i, k⟩ ↦
    hp.2.1 i k
  exact (Convex.isPolytope_piBox _ _).isCompact.of_isClosed_subset
    (isClosed_mpcFeasiblePowerSet m) hbox_sub

/-- Continuous affine map sending `p` to `(p, mpcSoCFromPower m p)`. -/
private noncomputable def mpcPowerToFull {n h : ℕ} (m : MPCParams n h) :
    (Fin n × Fin h → ℝ) →ᴬ[ℝ] ((Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)) where
  toFun p := (p, mpcSoCFromPower m p)
  linear :=
    { toFun := fun p ↦ (p, fun k ↦ -(m.ts / (m.qb * m.vc)) *
        ∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0)
      map_add' := fun p q ↦ by
        ext
        · rfl
        · rename_i k
          simp only [Prod.snd_add, Pi.add_apply]
          have hsum : (∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) + q (m.batIdx, j) else 0) =
              (∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0) +
                (∑ j : Fin h, if j.1 < k.1 then q (m.batIdx, j) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          rw [hsum]
          ring
      map_smul' := fun c p ↦ by
        ext
        · rfl
        · rename_i k
          simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          have hsum : (∑ j : Fin h, if j.1 < k.1 then c * p (m.batIdx, j) else 0) =
              c * ∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          rw [hsum]
          ring }
  map_vadd' p v := by
    ext
    · rfl
    · rename_i k
      simp only [vadd_eq_add, Prod.snd_add, Pi.add_apply, mpcSoCFromPower_def]
      have hsum : (∑ j : Fin h, if j.1 < k.1 then (v + p) (m.batIdx, j) else 0) =
          (∑ j : Fin h, if j.1 < k.1 then v (m.batIdx, j) else 0) +
            (∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [Pi.add_apply]
          split_ifs <;> ring
      change m.sInit - m.ts / (m.qb * m.vc) *
          (∑ j : Fin h, if j.1 < k.1 then (v + p) (m.batIdx, j) else 0) =
        -(m.ts / (m.qb * m.vc)) * (∑ j : Fin h, if j.1 < k.1 then v (m.batIdx, j) else 0) +
          (m.sInit - m.ts / (m.qb * m.vc) * (∑ j : Fin h, if j.1 < k.1 then p (m.batIdx, j) else 0))
      rw [hsum]
      ring
  cont := by
    refine continuous_id.prodMk ?_
    refine continuous_pi fun k ↦ ?_
    exact continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ by
      by_cases hjk : j.1 < k.1
      · simp only [hjk, ite_true]
        exact continuous_apply (m.batIdx, j)
      · simp only [hjk, ite_false]
        exact continuous_const))

/-- The full feasible set `mpcFeasibleSet m` is the image of `mpcFeasiblePowerSet m` under
the continuous affine embedding `p ↦ (p, mpcSoCFromPower m p)`. -/
theorem mpcFeasibleSet_eq_image_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) :
    mpcFeasibleSet m = (fun p ↦ (p, mpcSoCFromPower m p)) '' mpcFeasiblePowerSet m := by
  ext ⟨p, s⟩
  simp only [mem_mpcFeasibleSet_iff, isMPCFeasible_iff_isMPCPowerFeasible, Set.mem_image,
    mem_mpcFeasiblePowerSet_iff, Prod.ext_iff]
  constructor
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩

/-- The reduced feasible power set `mpcFeasiblePowerSet m` is a convex polyhedron. -/
theorem isConvexPolyhedron_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h) :
    TauCeti.IsConvexPolyhedron (mpcFeasiblePowerSet m) := by
  rw [mpcFeasiblePowerSet_eq_qpFeasibleSet m]
  let g : MPCInqIdx n h → ((Fin n × Fin h → ℝ) →ᴬ[ℝ] ℝ) := fun r ↦
    { toFun := fun p ↦ (mpcQPA m *ᵥ p) r - mpcQPb m r
      linear :=
        { toFun := fun p ↦ (mpcQPA m *ᵥ p) r
          map_add' := fun p q ↦ by simp [Matrix.mulVec_add]
          map_smul' := fun c p ↦ by simp [Matrix.mulVec_smul] }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        ring
      cont := by
        refine (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_apply j)).sub continuous_const }
  have heq : Optimization.qpFeasibleSet (mpcQPA m) (mpcQPb m) = {p | ∀ r, g r p ≤ 0} := by
    ext p
    simp only [Optimization.mem_qpFeasibleSet_iff, Optimization.isQPFeasible_iff, mem_ofPred_eq]
    refine forall_congr' fun r ↦ ?_
    change (mpcQPA m *ᵥ p) r ≤ mpcQPb m r ↔ (mpcQPA m *ᵥ p) r - mpcQPb m r ≤ 0
    exact sub_nonpos.symm
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Auxiliary index type for the affine equations defining `s = mpcSoCFromPower m p`. -/
private abbrev MPCSocDynIdx (h : ℕ) : Type :=
  (Unit ⊕ Fin h) ⊕ (Unit ⊕ Fin h)

private noncomputable def mpcSocDynRow {n h : ℕ} (m : MPCParams n h) :
    MPCSocDynIdx h → (((Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)) →ᴬ[ℝ] ℝ)
  | Sum.inl (Sum.inl ()) =>
      { toFun := fun ps ↦ ps.2 0 - m.sInit
        linear :=
          { toFun := fun ps ↦ ps.2 0
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_vadd' := fun ps v ↦ by
          simp only [vadd_eq_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          ring
        cont := ((continuous_apply 0).comp continuous_snd).sub continuous_const }
  | Sum.inl (Sum.inr k) =>
      { toFun := fun ps ↦
          ps.2 k.succ - ps.2 k.castSucc + (m.ts / (m.qb * m.vc)) * ps.1 (m.batIdx, k)
        linear :=
          { toFun := fun ps ↦
              ps.2 k.succ - ps.2 k.castSucc + (m.ts / (m.qb * m.vc)) * ps.1 (m.batIdx, k)
            map_add' := fun ps₁ ps₂ ↦ by simp; ring
            map_smul' := fun c ps ↦ by simp; ring }
        map_vadd' := fun ps v ↦ by
          simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          ring
        cont := (((continuous_apply k.succ).comp continuous_snd).sub
          ((continuous_apply k.castSucc).comp continuous_snd)).add
            (continuous_const.mul ((continuous_apply (m.batIdx, k)).comp continuous_fst)) }
  | Sum.inr (Sum.inl ()) =>
      { toFun := fun ps ↦ m.sInit - ps.2 0
        linear :=
          { toFun := fun ps ↦ -(ps.2 0)
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun c ps ↦ by simp }
        map_vadd' := fun ps v ↦ by
          simp only [vadd_eq_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          ring
        cont := continuous_const.sub ((continuous_apply 0).comp continuous_snd) }
  | Sum.inr (Sum.inr k) =>
      { toFun := fun ps ↦
          ps.2 k.castSucc - ps.2 k.succ - (m.ts / (m.qb * m.vc)) * ps.1 (m.batIdx, k)
        linear :=
          { toFun := fun ps ↦
              ps.2 k.castSucc - ps.2 k.succ - (m.ts / (m.qb * m.vc)) * ps.1 (m.batIdx, k)
            map_add' := fun ps₁ ps₂ ↦ by simp; ring
            map_smul' := fun c ps ↦ by simp; ring }
        map_vadd' := fun ps v ↦ by
          simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          ring
        cont := (((continuous_apply k.castSucc).comp continuous_snd).sub
          ((continuous_apply k.succ).comp continuous_snd)).sub
            (continuous_const.mul ((continuous_apply (m.batIdx, k)).comp continuous_fst)) }

/-- The full feasible set `mpcFeasibleSet m` in `(p, s)` space is a convex polyhedron. -/
theorem isConvexPolyhedron_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    TauCeti.IsConvexPolyhedron (mpcFeasibleSet m) := by
  let projFst : ((Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ)) →ᴬ[ℝ] (Fin n × Fin h → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n × Fin h → ℝ) (Fin (h + 1) → ℝ)).toContinuousAffineMap
  have hP_pre : TauCeti.IsConvexPolyhedron (projFst ⁻¹' mpcFeasiblePowerSet m) :=
    (isConvexPolyhedron_mpcFeasiblePowerSet m).preimage projFst
  have hS_poly : TauCeti.IsConvexPolyhedron {ps | ∀ r, mpcSocDynRow m r ps ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall (mpcSocDynRow m)
  have heq : mpcFeasibleSet m =
      (projFst ⁻¹' mpcFeasiblePowerSet m) ∩ {ps | ∀ r, mpcSocDynRow m r ps ≤ 0} := by
    ext ⟨p, s⟩
    simp only [mem_mpcFeasibleSet_iff, isMPCFeasible_iff_isMPCPowerFeasible, Set.mem_inter_iff,
      Set.mem_preimage, mem_mpcFeasiblePowerSet_iff, ContinuousLinearMap.coe_toContinuousAffineMap,
      projFst, mem_ofPred_eq, ← mpcSoCDynamics_iff_eq, mpcSoCDynamics_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hs0, hsucc⟩ r
      rcases r with (⟨⟩ | k) | (⟨⟩ | k)
      · change s 0 - m.sInit ≤ 0; linarith
      · change s k.succ - s k.castSucc + (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) ≤ 0
        linarith [hsucc k]
      · change m.sInit - s 0 ≤ 0; linarith
      · change s k.castSucc - s k.succ - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) ≤ 0
        linarith [hsucc k]
    · intro hrow
      refine ⟨?_, fun k ↦ ?_⟩
      · have h1 : s 0 - m.sInit ≤ 0 := hrow (Sum.inl (Sum.inl ()))
        have h2 : m.sInit - s 0 ≤ 0 := hrow (Sum.inr (Sum.inl ()))
        linarith
      · have h1 : s k.succ - s k.castSucc + (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) ≤ 0 :=
          hrow (Sum.inl (Sum.inr k))
        have h2 : s k.castSucc - s k.succ - (m.ts / (m.qb * m.vc)) * p (m.batIdx, k) ≤ 0 :=
          hrow (Sum.inr (Sum.inr k))
        linarith
  rw [heq]
  exact hP_pre.inter hS_poly

/-- The full feasible set `mpcFeasibleSet m` is closed, convex, and compact. -/
theorem isClosed_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    IsClosed (mpcFeasibleSet m) :=
  (isConvexPolyhedron_mpcFeasibleSet m).isClosed

theorem convex_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    Convex ℝ (mpcFeasibleSet m) :=
  (isConvexPolyhedron_mpcFeasibleSet m).convex

theorem isCompact_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h) :
    IsCompact (mpcFeasibleSet m) := by
  rw [mpcFeasibleSet_eq_image_mpcFeasiblePowerSet]
  have hcont : Continuous (fun p ↦ (p, mpcSoCFromPower m p)) := (mpcPowerToFull m).continuous
  exact (isCompact_mpcFeasiblePowerSet m).image hcont

/-- When feasible, `mpcFeasiblePowerSet m` is a compact convex polyhedron and a convex polytope. -/
theorem isCompactPolyhedron_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h)
    (hne : (mpcFeasiblePowerSet m).Nonempty) :
    Convex.IsCompactPolyhedron (mpcFeasiblePowerSet m) :=
  ⟨hne, isCompact_mpcFeasiblePowerSet m, isConvexPolyhedron_mpcFeasiblePowerSet m⟩

theorem isPolytope_mpcFeasiblePowerSet {n h : ℕ} (m : MPCParams n h)
    (hne : (mpcFeasiblePowerSet m).Nonempty) :
    Convex.IsPolytope (mpcFeasiblePowerSet m) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_mpcFeasiblePowerSet m hne)).2

/-- When feasible, `mpcFeasibleSet m` is a compact convex polyhedron and a convex polytope. -/
theorem isCompactPolyhedron_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h)
    (hne : (mpcFeasibleSet m).Nonempty) :
    Convex.IsCompactPolyhedron (mpcFeasibleSet m) :=
  ⟨hne, isCompact_mpcFeasibleSet m, isConvexPolyhedron_mpcFeasibleSet m⟩

theorem isPolytope_mpcFeasibleSet {n h : ℕ} (m : MPCParams n h)
    (hne : (mpcFeasibleSet m).Nonempty) :
    Convex.IsPolytope (mpcFeasibleSet m) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_mpcFeasibleSet m hne)).2

/-- Equivalence between MPC global optimality `IsMPCPrimalOpt m p s` and QP global optimality
`Optimization.IsQPPrimalOpt (mpcQPH m) (mpcQPg m) (mpcQPA m) (mpcQPb m) p` paired with
`s = mpcSoCFromPower m p`. -/
theorem isMPCPrimalOpt_iff_isQPPrimalOpt {n h : ℕ} (m : MPCParams n h)
    (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    IsMPCPrimalOpt m p s ↔
      Optimization.IsQPPrimalOpt (mpcQPH m) (mpcQPg m) (mpcQPA m) (mpcQPb m) p ∧
        s = mpcSoCFromPower m p := by
  rw [isMPCPrimalOpt_iff, Optimization.isQPPrimalOpt_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    obtain ⟨hp_red, rfl⟩ := (isMPCFeasible_iff_isMPCPowerFeasible m p s).mp hp
    refine ⟨⟨(isMPCPowerFeasible_iff_isQPFeasible m p).mp hp_red, fun q hq ↦ ?_⟩, rfl⟩
    have hq_full : IsMPCFeasible m q (mpcSoCFromPower m q) :=
      (isMPCFeasible_iff_isMPCPowerFeasible m q _).mpr
        ⟨(isMPCPowerFeasible_iff_isQPFeasible m q).mpr hq, rfl⟩
    have hle := hmin q (mpcSoCFromPower m q) hq_full
    rw [mpcCost_eq_qpObj_add, mpcCost_eq_qpObj_add] at hle
    linarith
  · rintro ⟨⟨hp_qp, hmin⟩, rfl⟩
    have hp_full : IsMPCFeasible m p (mpcSoCFromPower m p) :=
      (isMPCFeasible_iff_isMPCPowerFeasible m p _).mpr
        ⟨(isMPCPowerFeasible_iff_isQPFeasible m p).mpr hp_qp, rfl⟩
    refine ⟨hp_full, fun q t hqt ↦ ?_⟩
    obtain ⟨hq_red, _⟩ := (isMPCFeasible_iff_isMPCPowerFeasible m q t).mp hqt
    have hle := hmin q ((isMPCPowerFeasible_iff_isQPFeasible m q).mp hq_red)
    rw [mpcCost_eq_qpObj_add, mpcCost_eq_qpObj_add]
    linarith

/-- Existence and uniqueness of the optimal MPC dispatch `(p*, s*)` when `∀ i, 0 < m.costQuad i`
and the feasible set is nonempty. -/
theorem existsUnique_isMPCPrimalOpt {n h : ℕ} (m : MPCParams n h)
    (hq : ∀ i : Fin n, 0 < m.costQuad i) (hne : (mpcFeasibleSet m).Nonempty) :
    ∃! ps : (Fin n × Fin h → ℝ) × (Fin (h + 1) → ℝ), IsMPCPrimalOpt m ps.1 ps.2 := by
  obtain ⟨⟨p₀, s₀⟩, hps₀⟩ := hne
  obtain ⟨hp₀_red, _⟩ := (isMPCFeasible_iff_isMPCPowerFeasible m p₀ s₀).mp hps₀
  have hfeas_qp : ∃ p : Fin n × Fin h → ℝ, Optimization.IsQPFeasible (mpcQPA m) (mpcQPb m) p :=
    ⟨p₀, (isMPCPowerFeasible_iff_isQPFeasible m p₀).mp hp₀_red⟩
  obtain ⟨pStar, hpStar, hpUniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (posDef_mpcQPH m hq) (mpcQPg m) (mpcQPA m) (mpcQPb m) hfeas_qp
  refine ⟨(pStar, mpcSoCFromPower m pStar),
    (isMPCPrimalOpt_iff_isQPPrimalOpt m pStar _).mpr ⟨hpStar, rfl⟩, ?_⟩
  rintro ⟨q, t⟩ hqt
  obtain ⟨hq_opt, rfl⟩ := (isMPCPrimalOpt_iff_isQPPrimalOpt m q t).mp hqt
  have hqp_eq : q = pStar := hpUniq q hq_opt
  subst hqp_eq
  rfl

/-- Exact KKT characterization of global optimality for the MPC quadratic program when
`∀ i, 0 < m.costQuad i`. -/
theorem isMPCPrimalOpt_iff_exists_isQPKKT {n h : ℕ} (m : MPCParams n h)
    (hq : ∀ i : Fin n, 0 < m.costQuad i) (p : Fin n × Fin h → ℝ) (s : Fin (h + 1) → ℝ) :
    IsMPCPrimalOpt m p s ↔
      s = mpcSoCFromPower m p ∧
        ∃ lam : MPCInqIdx n h → ℝ,
          Optimization.IsQPKKT (mpcQPH m) (mpcQPg m) (mpcQPA m) (mpcQPb m) p lam := by
  rw [isMPCPrimalOpt_iff_isQPPrimalOpt,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT (posDef_mpcQPH m hq).posSemidef]
  tauto

end PolyhedralQPReduction

/-! ### 4. Source Initial-Condition Horizon Discrepancy Witness -/

section SourceDiscrepancy

/-- Witness quantifying the literal notation discrepancy in `\eqref{MPC_main}` (`main.tex`
lines 339 and 345), where $\mathbf{p}_0 = \mathbf{\hat{p}}_i$ with
$\mathbf{\hat{p}}_i = [\hat{p}_i, 0, \dots, 0]^\top \in \mathbb{R}^h$ and $\forall k = 1,\dots,h$
collapses a horizon profile $\mathbf{p}_i$ if enforced across every horizon step, whereas only
the initial-step ramp constraint `|p(i, 0) - pHat i| ≤ ramp i` allows time-varying optimal
schedules across `k = 0, ..., h - 1`. Here, for `h = 2`, a strictly positive ramp rate and a
feasible time-varying dispatch `(1, 2)` satisfy the MPC step-0 ramp bound while differing from
forcing the constant tail vector `[1, 0]`. -/
theorem mpc_literal_eq_p0_vs_pInit_mismatch :
    ∃ (pHatVec : Fin 2 → ℝ) (p : Fin 2 → ℝ),
      pHatVec 0 = 1 ∧ pHatVec 1 = 0 ∧
      |p 0 - pHatVec 0| ≤ 1 ∧ |p 1 - p 0| ≤ 1 ∧ p ≠ pHatVec := by
  refine ⟨![1, 0], ![1, 2], rfl, rfl, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro h
    have h1 := congrFun h 1
    norm_num at h1

end SourceDiscrepancy

end Papers.arxiv_2507_01852

