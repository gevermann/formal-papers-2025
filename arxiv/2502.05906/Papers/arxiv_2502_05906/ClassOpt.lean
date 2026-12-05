module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.Model
public import Papers.arxiv_2502_05906.GamblerRuin
public import Papers.arxiv_2502_05906.SemiStrategic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Kernel.Reachability

/-!
# Strategic Queues with Priority Classes: Class Optimization and Trapezoid Walk Kernel

This module formalizes the class-`A` planner optimal threshold (`\label{theo:AClassOpt}`), the
low-ratio class-`B` planner regime (`R_B / C_B < R_A / C_A`), and the two-dimensional trapezoid
random walk kernel, absorption, hitting probability `trapHitZeroProb` (`η`), expected hitting time
`trapExpectedTime` (`κ`), and full boundary-value uniqueness of Section 6
(`\label{se:class-optimization}`) of Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with
Priority Classes* (`arXiv:2502.05906v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.05906».classOptAThreshold`, `Papers.«arxiv-2502.05906».theoAClassOpt`:
  optimal threshold and uniqueness for the class-`A` planner.
* `Papers.«arxiv-2502.05906».classOptBThresholdLow`,
  `Papers.«arxiv-2502.05906».classOptBThresholdLow_le_classOptAThreshold`,
  `Papers.«arxiv-2502.05906».classOptBThresholdLow_lcfs_barrier_optimal`: low-ratio class-`B`
  planner threshold and global barrier optimality.
* `Papers.«arxiv-2502.05906».TrapState`, `Papers.«arxiv-2502.05906».trapezoidWalkKernel`,
  `Papers.«arxiv-2502.05906».trapHitZeroProb`, `Papers.«arxiv-2502.05906».trapExpectedTime`,
  `Papers.«arxiv-2502.05906».trapHitZeroProb_eq_of_system`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_eq_of_system`: 2D trapezoid walk and uniqueness.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 6):
* `\label{theo:AClassOpt}`, `\label{eq:AClassOpt}`, `\label{fig:ruin-2}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 1. Class-A Planner Optimal Threshold -/

section ClassAOptimization

/-- Socially optimal admission threshold `M_A^*` for the class-`A` planner. -/
noncomputable def classOptAThreshold (R_A C_A lamA mu : ℝ) : ℕ :=
  naorSocialOptThreshold R_A C_A lamA mu

/-- Definitional expansion of `classOptAThreshold`. -/
theorem classOptAThreshold_def (R_A C_A lamA mu : ℝ) :
    classOptAThreshold R_A C_A lamA mu = naorSocialOptThreshold R_A C_A lamA mu := (rfl)

/-- Floor representation `M_A^* = ⌊gammaThreshold (λ_A / μ) (R_A μ / C_A)⌋`. -/
theorem classOptAThreshold_eq_floor (R_A C_A lamA mu : ℝ) :
    classOptAThreshold R_A C_A lamA mu =
      Nat.floor (gammaThreshold (lamA / mu) (R_A * mu / C_A)) := by
  rw [classOptAThreshold_def, naorSocialOptThreshold_def]

/-- `classOptAThreshold` maximizes `naorSocialWelfare R_A C_A lamA mu`. -/
theorem classOptAThreshold_maximizes {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (K : ℕ) :
    naorSocialWelfare R_A C_A lamA mu K ≤
      naorSocialWelfare R_A C_A lamA mu (classOptAThreshold R_A C_A lamA mu) :=
  naorSocialOptThreshold_maximizes hRA hCA hlamA hmu K

/-- Under `C_A ≤ R_A * μ`, the class-`A` optimal threshold satisfies `1 ≤ M_A^*`. -/
theorem one_le_classOptAThreshold {R_A C_A lamA mu : ℝ} (hCA : 0 < C_A) (hlamA : 0 < lamA)
    (hmu : 0 < mu) (hRC : C_A ≤ R_A * mu) : 1 ≤ classOptAThreshold R_A C_A lamA mu :=
  one_le_naorSocialOptThreshold hCA hlamA hmu hRC

/-- The class-`A` optimal threshold never exceeds the individual equilibrium threshold. -/
theorem classOptAThreshold_le_equilibrium {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    classOptAThreshold R_A C_A lamA mu ≤ naorEquilibriumThreshold R_A mu C_A :=
  naorSocialOptThreshold_le_equilibrium hRA hCA hlamA hmu

/-- Unique nonnegative real root `n_A^*` of the class-`A` optimality equation. -/
theorem theoAClassOpt_unique_real {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧ R_A * mu / C_A =
        if lamA / mu = 1 then x * (x + 1) / 2
        else (x * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ x)) /
          (1 - lamA / mu) ^ 2 := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  have hy : 0 ≤ R_A * mu / C_A := div_nonneg (mul_nonneg hRA hmu.le) hCA.le
  obtain ⟨x, ⟨hx0, hgx⟩, huniq⟩ := existsUnique_gamma_eq hρ hy
  exact ⟨x, ⟨hx0, by rw [← hgx, gamma_def]⟩,
    fun z ⟨hz0, hgz⟩ ↦ huniq z ⟨hz0, by rw [gamma_def]; exact hgz.symm⟩⟩

/-- **Optimal strategy of the class-`A` planner.** -/
theorem theoAClassOpt {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A) (hlamA : 0 < lamA)
    (hmu : 0 < mu) :
    (∀ K : ℕ, naorSocialWelfare R_A C_A lamA mu K ≤
        naorSocialWelfare R_A C_A lamA mu (classOptAThreshold R_A C_A lamA mu)) ∧
      (∃! x : ℝ, 0 ≤ x ∧
        (R_A * mu / C_A = if lamA / mu = 1 then x * (x + 1) / 2
          else (x * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ x)) /
            (1 - lamA / mu) ^ 2) ∧ classOptAThreshold R_A C_A lamA mu = Nat.floor x) ∧
      (C_A ≤ R_A * mu → 1 ≤ classOptAThreshold R_A C_A lamA mu) := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  have hy : 0 ≤ R_A * mu / C_A := div_nonneg (mul_nonneg hRA hmu.le) hCA.le
  refine ⟨classOptAThreshold_maximizes hRA hCA hlamA hmu, ?_,
    fun hRC ↦ one_le_classOptAThreshold hCA hlamA hmu hRC⟩
  set xstar := gammaThreshold (lamA / mu) (R_A * mu / C_A)
  have hx0 : 0 ≤ xstar := gammaThreshold_nonneg _ _
  have hgx : gamma (lamA / mu) xstar = R_A * mu / C_A := gamma_gammaThreshold hρ hy
  refine ⟨xstar, ⟨hx0, ?_, classOptAThreshold_eq_floor R_A C_A lamA mu⟩, fun z ⟨hz0, hgz, _⟩ ↦ ?_⟩
  · by_cases h1 : lamA / mu = 1
    · rw [ite_eq_left h1, ← hgx, h1, gamma_one_eq]
    · rw [ite_eq_right h1, ← hgx, gamma_eq_of_ne_one h1]
  · refine (existsUnique_gamma_eq hρ hy).unique ⟨hz0, ?_⟩ ⟨hx0, hgx⟩
    by_cases h1 : lamA / mu = 1
    · rw [h1, gamma_one_eq]; rw [ite_eq_left h1] at hgz; exact hgz.symm
    · rw [gamma_eq_of_ne_one h1]; rw [ite_eq_right h1] at hgz; exact hgz.symm

end ClassAOptimization

/-! ### 2. Low-Ratio Regime `R_B / C_B < R_A / C_A` -/

section LowRatioRegime

/-- Optimal total-occupancy threshold for the class-`B` planner when `R_B / C_B < R_A / C_A`. -/
noncomputable def classOptBThresholdLow (R_B C_B lamA lamB mu : ℝ) : ℕ :=
  naorSocialOptThreshold R_B C_B (lamA + lamB) mu

/-- Definitional expansion of `classOptBThresholdLow`. -/
theorem classOptBThresholdLow_def (R_B C_B lamA lamB mu : ℝ) :
    classOptBThresholdLow R_B C_B lamA lamB mu =
      naorSocialOptThreshold R_B C_B (lamA + lamB) mu := (rfl)

/-- `classOptBThresholdLow` coincides with the semi-strategic LCFS threshold at rate `λ_A + λ_B`.
-/
theorem classOptBThresholdLow_eq_semiStrat (R_B C_B lamA lamB mu : ℝ) :
    classOptBThresholdLow R_B C_B lamA lamB mu =
      semiStratEquilibriumThreshold R_B C_B (lamA + lamB) mu :=
  (semiStratEquilibriumThreshold_eq_naorSocialOpt R_B C_B (lamA + lamB) mu).symm

/-- When `R_B / C_B ≤ R_A / C_A`, `classOptBThresholdLow ≤ classOptAThreshold`. -/
theorem classOptBThresholdLow_le_classOptAThreshold_of_le {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hRB : 0 ≤ R_B) (hCA : 0 < C_A) (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (hratio : R_B / C_B ≤ R_A / C_A) :
    classOptBThresholdLow R_B C_B lamA lamB mu ≤ classOptAThreshold R_A C_A lamA mu := by
  have hρA : 0 < lamA / mu := div_pos hlamA hmu
  have hρ : 0 < (lamA + lamB) / mu := div_pos (by linarith) hmu
  have hyB : 0 ≤ R_B * mu / C_B := div_nonneg (mul_nonneg hRB hmu.le) hCB.le
  have hRA : 0 ≤ R_A := ((div_nonneg hRB hCB.le).trans hratio |> div_nonneg_iff.mp).elim
    And.left fun h ↦ absurd h.2 hCA.not_ge
  have hyA : 0 ≤ R_A * mu / C_A := div_nonneg (mul_nonneg hRA hmu.le) hCA.le
  have hy_le : R_B * mu / C_B ≤ R_A * mu / C_A := by
    calc R_B * mu / C_B = (R_B / C_B) * mu := by ring
      _ ≤ (R_A / C_A) * mu := mul_le_mul_of_nonneg_right hratio hmu.le
      _ = R_A * mu / C_A := by ring
  set nB := classOptBThresholdLow R_B C_B lamA lamB mu
  set xB := gammaThreshold ((lamA + lamB) / mu) (R_B * mu / C_B)
  set xA := gammaThreshold (lamA / mu) (R_A * mu / C_A)
  have hxB0 : 0 ≤ xB := gammaThreshold_nonneg _ _
  have hnB_le_xB : (nB : ℝ) ≤ xB := by
    rw [show nB = Nat.floor xB by rw [show nB = classOptBThresholdLow R_B C_B lamA lamB mu from rfl,
      classOptBThresholdLow_def, naorSocialOptThreshold_def]]
    exact Nat.floor_le hxB0
  have hgam_le : gamma (lamA / mu) (nB : ℝ) ≤ gamma (lamA / mu) xA :=
    calc gamma (lamA / mu) (nB : ℝ) ≤ gamma ((lamA + lamB) / mu) (nB : ℝ) :=
          gamma_le_gamma_of_le_nat hρA.le (div_le_div_of_nonneg_right (by linarith) hmu.le) nB
      _ ≤ gamma ((lamA + lamB) / mu) xB :=
          (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg nB) hxB0 hnB_le_xB
      _ = R_B * mu / C_B := gamma_gammaThreshold hρ hyB
      _ ≤ R_A * mu / C_A := hy_le
      _ = gamma (lamA / mu) xA := (gamma_gammaThreshold hρA hyA).symm
  rw [classOptAThreshold_eq_floor]
  exact Nat.le_floor (((strictMonoOn_gamma hρA).le_iff_le (Nat.cast_nonneg nB)
    (gammaThreshold_nonneg _ _)).mp hgam_le)

/-- Strict low-ratio inequality `R_B / C_B < R_A / C_A` implies
`classOptBThresholdLow ≤ classOptAThreshold`. -/
theorem classOptBThresholdLow_le_classOptAThreshold {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hRB : 0 ≤ R_B) (hCA : 0 < C_A) (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (hratio : R_B / C_B < R_A / C_A) :
    classOptBThresholdLow R_B C_B lamA lamB mu ≤ classOptAThreshold R_A C_A lamA mu :=
  classOptBThresholdLow_le_classOptAThreshold_of_le hRB hCA hCB hlamA hlamB hmu hratio.le

/-- `classOptBThresholdLow` maximizes Naor's social welfare at arrival rate `λ_A + λ_B`. -/
theorem classOptBThresholdLow_maximizes {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlam : 0 < lamA + lamB) (hmu : 0 < mu) (K : ℕ) :
    naorSocialWelfare R_B C_B (lamA + lamB) mu K ≤
      naorSocialWelfare R_B C_B (lamA + lamB) mu (classOptBThresholdLow R_B C_B lamA lamB mu) :=
  naorSocialOptThreshold_maximizes hRB hCB hlam hmu K

/-- LCFS payoff threshold characterization at rate `λ_A + λ_B`. -/
theorem classOptBThresholdLow_lcfs_payoff_iff {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlam : 0 < lamA + lamB) (hmu : 0 < mu) (m : ℕ) :
    0 ≤ semiStratPayoff R_B C_B (lamA + lamB) mu m ↔
      m ≤ classOptBThresholdLow R_B C_B lamA lamB mu := by
  rw [classOptBThresholdLow_eq_semiStrat]; exact theoNetBenefitSemiStrat hRB hCB hlam hmu m

/-- Global barrier optimality in the LCFS queue at combined arrival rate `λ_A + λ_B`. -/
theorem classOptBThresholdLow_lcfs_barrier_optimal {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlam : 0 < lamA + lamB) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) :
    let M := classOptBThresholdLow R_B C_B lamA lamB mu
    let Bstar := if k ≤ M then M + 1 else k
    k ≤ Bstar ∧ 0 ≤ semiStratBarrierPayoff R_B C_B (lamA + lamB) mu k Bstar ∧
      ∀ B : ℕ, k ≤ B →
        semiStratBarrierPayoff R_B C_B (lamA + lamB) mu k B ≤
          semiStratBarrierPayoff R_B C_B (lamA + lamB) mu k Bstar := by
  dsimp only; rw [classOptBThresholdLow_eq_semiStrat]
  exact semiStratBarrierPayoff_optimal hRB hCB hlam hmu hk

end LowRatioRegime

/-! ### 3. Two-Dimensional Trapezoid Random Walk -/

section TrapezoidWalk

/-- Lattice coordinates `(i, j)` in the trapezoid `{ (i, j) | i ≤ M ∧ i + j ≤ n }`. -/
abbrev TrapCoord (M n : ℕ) : Type := {q : Fin (M + 1) × Fin (n + 1) // q.1.1 + q.2.1 ≤ n}

/-- Extended state space of the trapezoid walk: `exit` or a lattice coordinate `pt q`. -/
inductive TrapState (M n : ℕ) : Type
  | exit : TrapState M n | pt : TrapCoord M n → TrapState M n
  deriving DecidableEq, Fintype

instance (M n : ℕ) : MeasurableSpace (TrapState M n) := ⊤

/-- Construct a lattice coordinate in `TrapCoord M n`. -/
def trapCoord (M n i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) : TrapCoord M n :=
  ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, by omega⟩), hij⟩

/-- Definitional expansion of `trapCoord`. -/
theorem trapCoord_def (M n i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) :
    trapCoord M n i j hi hij = ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, by omega⟩), hij⟩ := (rfl)

/-- First coordinate of `trapCoord`. -/
@[simp]
theorem trapCoord_fst (M n i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) :
    (trapCoord M n i j hi hij).1.1.1 = i := (rfl)

/-- Second coordinate of `trapCoord`. -/
@[simp]
theorem trapCoord_snd (M n i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) :
    (trapCoord M n i j hi hij).1.2.1 = j := (rfl)

/-- Exiting state (`i + j > n`) of the trapezoid walk. -/
def trapExit {M n : ℕ} : TrapState M n := TrapState.exit

/-- Definitional expansion of `trapExit`. -/
theorem trapExit_def {M n : ℕ} : (trapExit : TrapState M n) = TrapState.exit := (rfl)

/-- Absorbing service-completion state `(0, 0)` of the trapezoid walk. -/
def trapServ {M n : ℕ} : TrapState M n :=
  TrapState.pt (trapCoord M n 0 0 (Nat.zero_le M) (Nat.zero_le n))

/-- Definitional expansion of `trapServ`. -/
theorem trapServ_def {M n : ℕ} :
    (trapServ : TrapState M n) =
      TrapState.pt (trapCoord M n 0 0 (Nat.zero_le M) (Nat.zero_le n)) := (rfl)

/-- Smart constructor for a lattice state `(i, j)` in `TrapState M n`. -/
def trapPt {M n : ℕ} (i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) : TrapState M n :=
  TrapState.pt (trapCoord M n i j hi hij)

/-- Definitional expansion of `trapPt`. -/
theorem trapPt_def {M n : ℕ} (i j : ℕ) (hi : i ≤ M) (hij : i + j ≤ n) :
    trapPt i j hi hij = TrapState.pt (trapCoord M n i j hi hij) := (rfl)

/-- `trapPt 0 0` coincides with `trapServ`. -/
@[simp, grind =]
theorem trapPt_zero_zero {M n : ℕ} :
    trapPt (M := M) (n := n) 0 0 (Nat.zero_le M) (Nat.zero_le n) = trapServ := (rfl)

/-- Extensionality for `trapPt`. -/
@[simp, grind =]
theorem trapPt_eq_trapPt_iff {M n : ℕ} {i₁ j₁ i₂ j₂ : ℕ}
    {hi₁ : i₁ ≤ M} {hij₁ : i₁ + j₁ ≤ n} {hi₂ : i₂ ≤ M} {hij₂ : i₂ + j₂ ≤ n} :
    trapPt i₁ j₁ hi₁ hij₁ = trapPt i₂ j₂ hi₂ hij₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h; unfold trapPt trapCoord at h; have hq := TrapState.pt.inj h
    exact ⟨congrArg (fun q : TrapCoord M n ↦ q.1.1.1) hq,
      congrArg (fun q : TrapCoord M n ↦ q.1.2.1) hq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `trapPt` never equals `trapExit`. -/
@[simp]
theorem trapPt_ne_trapExit {M n : ℕ} {i j : ℕ} {hi : i ≤ M} {hij : i + j ≤ n} :
    trapPt i j hi hij ≠ trapExit := by unfold trapPt trapExit; exact fun h ↦ by cases h

/-- `trapPt i j` equals `trapServ` iff `i = 0 ∧ j = 0`. -/
@[simp, grind =]
theorem trapPt_eq_trapServ_iff {M n : ℕ} {i j : ℕ} {hi : i ≤ M} {hij : i + j ≤ n} :
    trapPt i j hi hij = trapServ ↔ i = 0 ∧ j = 0 := by
  rw [← trapPt_zero_zero, trapPt_eq_trapPt_iff]

/-- Class-`A` arrival transition from a trapezoid coordinate `q`. -/
def trapStepA {M n : ℕ} (q : TrapCoord M n) : TrapState M n :=
  if _ : q.1.1.1 = M then TrapState.pt q
  else if _ : q.1.1.1 + q.1.2.1 < n then
    TrapState.pt ⟨(⟨q.1.1.1 + 1, by have := q.1.1.2; omega⟩, q.1.2), by dsimp; omega⟩
  else TrapState.exit

/-- Definitional expansion of `trapStepA`. -/
theorem trapStepA_def {M n : ℕ} (q : TrapCoord M n) :
    trapStepA q =
      if _ : q.1.1.1 = M then TrapState.pt q
      else if _ : q.1.1.1 + q.1.2.1 < n then
        TrapState.pt ⟨(⟨q.1.1.1 + 1, by have := q.1.1.2; omega⟩, q.1.2), by dsimp; omega⟩
      else TrapState.exit := (rfl)

/-- Class-`B` arrival transition from a trapezoid coordinate `q`. -/
def trapStepB {M n : ℕ} (q : TrapCoord M n) : TrapState M n :=
  if _ : q.1.1.1 + q.1.2.1 < n then
    TrapState.pt ⟨(q.1.1, ⟨q.1.2.1 + 1, by omega⟩), by dsimp; omega⟩
  else TrapState.exit

/-- Definitional expansion of `trapStepB`. -/
theorem trapStepB_def {M n : ℕ} (q : TrapCoord M n) :
    trapStepB q =
      if _ : q.1.1.1 + q.1.2.1 < n then
        TrapState.pt ⟨(q.1.1, ⟨q.1.2.1 + 1, by omega⟩), by dsimp; omega⟩
      else TrapState.exit := (rfl)

/-- Service-completion transition from a trapezoid coordinate `q`. -/
def trapStepS {M n : ℕ} (q : TrapCoord M n) : TrapState M n :=
  if _ : 0 < q.1.1.1 then TrapState.pt ⟨(⟨q.1.1.1 - 1, by omega⟩, q.1.2), by dsimp; omega⟩
  else TrapState.pt ⟨(q.1.1, ⟨q.1.2.1 - 1, by omega⟩), by dsimp; omega⟩

/-- Definitional expansion of `trapStepS`. -/
theorem trapStepS_def {M n : ℕ} (q : TrapCoord M n) :
    trapStepS q =
      if _ : 0 < q.1.1.1 then TrapState.pt ⟨(⟨q.1.1.1 - 1, by omega⟩, q.1.2), by dsimp; omega⟩
      else TrapState.pt ⟨(q.1.1, ⟨q.1.2.1 - 1, by omega⟩), by dsimp; omega⟩ := (rfl)

private noncomputable def trapRatePMF (lamA lamB mu : ℝ)
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) : PMF (Fin 3) :=
  let r := lamA + lamB + mu
  PMF.ofFintype (fun k : Fin 3 ↦ if k = 0 then ENNReal.ofReal (lamA / r)
    else if k = 1 then ENNReal.ofReal (lamB / r) else ENNReal.ofReal (mu / r)) (by
      have hr : 0 < r := by positivity
      simp only [Fin.sum_univ_three]; norm_num
      rw [← ENNReal.ofReal_add (div_nonneg hlamA hr.le) (div_nonneg hlamB hr.le),
        ← ENNReal.ofReal_add (add_nonneg (div_nonneg hlamA hr.le) (div_nonneg hlamB hr.le))
          (div_nonneg hmu.le hr.le),
        show lamA / r + lamB / r + mu / r = 1 by dsimp [r]; field_simp [hr.ne'],
        ENNReal.ofReal_one])

/-- Row transition PMF of the uniformized 2D trapezoid walk on `TrapState M n`. -/
noncomputable def trapezoidWalkRowPMF (M n : ℕ) (lamA lamB mu : ℝ)
    (x : TrapState M n) : PMF (TrapState M n) :=
  if h : 0 ≤ lamA ∧ 0 ≤ lamB ∧ 0 < mu then match x with
    | .exit => PMF.pure .exit
    | .pt q => if TrapState.pt q = trapServ then PMF.pure (.pt q)
      else (trapRatePMF lamA lamB mu h.1 h.2.1 h.2.2).map (fun k : Fin 3 ↦
        if k = 0 then trapStepA q else if k = 1 then trapStepB q else trapStepS q)
  else PMF.pure x

/-- Uniformized Markov transition kernel of the 2D trapezoid walk on `TrapState M n`. -/
noncomputable def trapezoidWalkKernel (M n : ℕ) (lamA lamB mu : ℝ) :
    Kernel (TrapState M n) (TrapState M n) :=
  Kernel.ofPMF (trapezoidWalkRowPMF M n lamA lamB mu)

/-- Definitional expansion of `trapezoidWalkKernel`. -/
theorem trapezoidWalkKernel_def (M n : ℕ) (lamA lamB mu : ℝ) :
    trapezoidWalkKernel M n lamA lamB mu = Kernel.ofPMF (trapezoidWalkRowPMF M n lamA lamB mu) :=
  (rfl)

instance (M n : ℕ) (lamA lamB mu : ℝ) :
    IsMarkovKernel (trapezoidWalkKernel M n lamA lamB mu) := by
  rw [trapezoidWalkKernel_def]; infer_instance

/-- At `trapExit`, `trapezoidWalkKernel` is absorbing. -/
@[simp]
theorem trapezoidWalkKernel_exit (M n : ℕ) (lamA lamB mu : ℝ) :
    trapezoidWalkKernel M n lamA lamB mu trapExit = Measure.dirac trapExit := by
  rw [trapezoidWalkKernel_def, Kernel.ofPMF_apply]
  dsimp only [trapezoidWalkRowPMF, trapExit]; split_ifs <;> simp [PMF.toMeasure_pure]

/-- At `trapServ`, `trapezoidWalkKernel` is absorbing. -/
@[simp]
theorem trapezoidWalkKernel_trapServ (M n : ℕ) (lamA lamB mu : ℝ) :
    trapezoidWalkKernel M n lamA lamB mu trapServ = Measure.dirac trapServ := by
  rw [trapezoidWalkKernel_def, Kernel.ofPMF_apply]; dsimp only [trapezoidWalkRowPMF]
  by_cases h : 0 ≤ lamA ∧ 0 ≤ lamB ∧ 0 < mu <;> simp [h, trapServ, PMF.toMeasure_pure]

/-- Singleton transition mass of `trapezoidWalkKernel` at any non-absorbing state `.pt q`. -/
theorem trapezoidWalkKernel_apply_singleton {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {q : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) (y : TrapState M n) :
    trapezoidWalkKernel M n lamA lamB mu (.pt q) {y} =
      (if y = trapStepA q then ENNReal.ofReal (lamA / (lamA + lamB + mu)) else 0) +
        (if y = trapStepB q then ENNReal.ofReal (lamB / (lamA + lamB + mu)) else 0) +
        (if y = trapStepS q then ENNReal.ofReal (mu / (lamA + lamB + mu)) else 0) := by
  classical
  rw [trapezoidWalkKernel_def, Kernel.ofPMF_apply_singleton]; dsimp only [trapezoidWalkRowPMF]
  rw [dite_eq_left ⟨hlamA, hlamB, hmu⟩, ite_eq_right hq]
  simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_three, trapRatePMF, PMF.ofFintype_apply]
  norm_num

private lemma trapezoidWalkKernel_stepS_pos {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {q : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) :
    0 < trapezoidWalkKernel M n lamA lamB mu (.pt q) {trapStepS q} := by
  rw [trapezoidWalkKernel_apply_singleton hlamA hlamB hmu hq]
  have hr : 0 < lamA + lamB + mu := by linarith
  have hpos : 0 < ENNReal.ofReal (mu / (lamA + lamB + mu)) :=
    ENNReal.ofReal_pos.mpr (div_pos hmu hr)
  simp only [↓reduceIte]; positivity

/-- One-step Bochner expectation against `trapezoidWalkKernel` at any non-absorbing state. -/
theorem trapezoidWalkKernel_integral {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {q : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) (f : TrapState M n → ℝ) :
    ∫ y, f y ∂(trapezoidWalkKernel M n lamA lamB mu (.pt q)) =
      (lamA / (lamA + lamB + mu)) * f (trapStepA q) +
        (lamB / (lamA + lamB + mu)) * f (trapStepB q) +
        (mu / (lamA + lamB + mu)) * f (trapStepS q) := by
  classical
  let stepFn : Fin 3 → TrapState M n := fun k ↦
    if k = 0 then trapStepA q else if k = 1 then trapStepB q else trapStepS q
  have hmap : trapezoidWalkKernel M n lamA lamB mu (.pt q) =
      (trapRatePMF lamA lamB mu hlamA hlamB hmu).toMeasure.map stepFn := by
    rw [trapezoidWalkKernel_def, Kernel.ofPMF_apply]; dsimp only [trapezoidWalkRowPMF]
    rw [dite_eq_left ⟨hlamA, hlamB, hmu⟩, ite_eq_right hq,
      PMF.toMeasure_map stepFn _ Measurable.of_discrete]
  rw [hmap, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype .of_finite, Fin.sum_univ_three]
  have hr : 0 < lamA + lamB + mu := by linarith
  have hw : ∀ k : Fin 3, ((trapRatePMF lamA lamB mu hlamA hlamB hmu).toMeasure).real {k} =
      (if k = 0 then lamA / (lamA + lamB + mu) else if k = 1 then lamB / (lamA + lamB + mu)
        else mu / (lamA + lamB + mu)) := fun k ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    fin_cases k <;> simp [trapRatePMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg hlamA hr.le),
      ENNReal.toReal_ofReal (div_nonneg hlamB hr.le),
      ENNReal.toReal_ofReal (div_nonneg hmu.le hr.le)]
  simp only [smul_eq_mul, hw 0, hw 1, hw 2, stepFn]; norm_num

private lemma trapStepS_sum {M n : ℕ} {q q' : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) (hs : trapStepS q = .pt q') :
    q'.1.1.1 + q'.1.2.1 + 1 = q.1.1.1 + q.1.2.1 := by
  have hne : q.1.1.1 ≠ 0 ∨ q.1.2.1 ≠ 0 := by
    by_contra! h0
    exact hq (congrArg TrapState.pt (Subtype.ext (Prod.ext (Fin.ext h0.1) (Fin.ext h0.2))))
  dsimp only [trapStepS] at hs
  by_cases hi : 0 < q.1.1.1
  · rw [dite_eq_left hi] at hs; have hq' := TrapState.pt.inj hs
    have h1 : q'.1.1.1 = q.1.1.1 - 1 := by rw [← hq']
    have h2 : q'.1.2.1 = q.1.2.1 := by rw [← hq']
    omega
  · rw [dite_eq_right hi] at hs; have hq' := TrapState.pt.inj hs
    have h1 : q'.1.1.1 = q.1.1.1 := by rw [← hq']
    have h2 : q'.1.2.1 = q.1.2.1 - 1 := by rw [← hq']
    omega

private lemma trapezoidWalk_reaches_trapServ {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (q : TrapCoord M n) :
    (trapezoidWalkKernel M n lamA lamB mu).Reaches (.pt q) trapServ := by
  have haux : ∀ k : ℕ, ∀ q : TrapCoord M n, q.1.1.1 + q.1.2.1 = k →
      (trapezoidWalkKernel M n lamA lamB mu).Reaches (.pt q) trapServ := fun k ↦ by
    induction k with
    | zero =>
      intro q hk
      have h0 : TrapState.pt q = trapServ := congrArg TrapState.pt (Subtype.ext (Prod.ext
        (Fin.ext (by simpa [trapServ, trapCoord] using (by omega : q.1.1.1 = 0)))
        (Fin.ext (by simpa [trapServ, trapCoord] using (by omega : q.1.2.1 = 0)))))
      rw [h0]; exact Kernel.Reaches.refl trapServ
    | succ m ih =>
      intro q hk
      have hq_ne : TrapState.pt q ≠ trapServ := fun h ↦ by
        have hq := TrapState.pt.inj h
        have h1 : q.1.1.1 = 0 := congrArg (fun x : TrapCoord M n ↦ x.1.1.1) hq
        have h2 : q.1.2.1 = 0 := congrArg (fun x : TrapCoord M n ↦ x.1.2.1) hq
        omega
      have hpos := trapezoidWalkKernel_stepS_pos hlamA hlamB hmu hq_ne
      obtain ⟨q', hq'⟩ : ∃ q' : TrapCoord M n, trapStepS q = .pt q' := by
        dsimp only [trapStepS]; split_ifs <;> exact ⟨_, rfl⟩
      rw [hq'] at hpos
      exact (Kernel.reaches_of_pos hpos).trans (ih q' (by have := trapStepS_sum hq_ne hq'; omega))
  exact haux (q.1.1.1 + q.1.2.1) q rfl

/-- For `0 ≤ λ_A`, `0 ≤ λ_B`, `0 < μ`, `{trapServ, trapExit}` has finite mean hitting time. -/
theorem trapezoidWalk_meanSetHittingTime_ne_top {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (x : TrapState M n) :
    (trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime {trapServ, trapExit} x ≠ ⊤ := by
  refine (trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime_ne_top_of_finite
    MeasurableSet.of_discrete (fun y ↦ ?_) x
  cases y with
  | exit =>
    refine ⟨0, ?_⟩
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply_of_mem (by simp [trapExit])]
    exact zero_lt_one
  | pt q =>
    obtain ⟨k, hk⟩ := (Kernel.reaches_def _ _).mp
      (trapezoidWalk_reaches_trapServ hlamA hlamB hmu q)
    exact ⟨k, lt_of_lt_of_le hk (measure_mono fun z hz ↦ by
      simp only [Set.mem_singleton_iff] at hz; simp [hz])⟩

/-- Almost-sure absorption into `{trapServ, trapExit}` from every state of `TrapState M n`. -/
theorem trapezoidWalk_hittingAfter_ne_top {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (x : TrapState M n) :
    markovChainLaw (Measure.dirac x) (trapezoidWalkKernel M n lamA lamB mu)
      {ω | hittingAfter (fun k w ↦ w k) ({trapServ} ∪ {trapExit}) 0 ω ≠ ⊤} = 1 := by
  rw [← Set.insert_eq]
  exact (trapezoidWalkKernel M n lamA lamB mu).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    MeasurableSet.of_discrete (trapezoidWalk_meanSetHittingTime_ne_top hlamA hlamB hmu x)

/-- Probability `η(x)` of reaching `(0, 0)` strictly before exiting the trapezoid. -/
noncomputable def trapHitZeroProb (M n : ℕ) (lamA lamB mu : ℝ) (x : TrapState M n) : ℝ :=
  (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb {trapServ} {trapExit} x

/-- Definitional expansion of `trapHitZeroProb`. -/
theorem trapHitZeroProb_def (M n : ℕ) (lamA lamB mu : ℝ) (x : TrapState M n) :
    trapHitZeroProb M n lamA lamB mu x =
      (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb {trapServ} {trapExit} x := (rfl)

/-- Expected waiting time `κ(x)` before hitting `{trapServ, trapExit}`. -/
noncomputable def trapExpectedTime (M n : ℕ) (lamA lamB mu : ℝ) (x : TrapState M n) : ℝ :=
  ((trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime
    {trapServ, trapExit} x).toReal / (lamA + lamB + mu)

/-- Definitional expansion of `trapExpectedTime`. -/
theorem trapExpectedTime_def (M n : ℕ) (lamA lamB mu : ℝ) (x : TrapState M n) :
    trapExpectedTime M n lamA lamB mu x =
      ((trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime
        {trapServ, trapExit} x).toReal / (lamA + lamB + mu) := (rfl)

/-- At `trapServ = (0, 0)`, `η(0, 0) = 1`. -/
@[simp, grind =]
theorem trapHitZeroProb_trapServ (M n : ℕ) (lamA lamB mu : ℝ) :
    trapHitZeroProb M n lamA lamB mu trapServ = 1 :=
  (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb_of_mem_left
    MeasurableSet.of_discrete MeasurableSet.of_discrete rfl (by simp [trapServ, trapExit])

/-- At `trapExit`, `η(trapExit) = 0`. -/
@[simp, grind =]
theorem trapHitZeroProb_trapExit (M n : ℕ) (lamA lamB mu : ℝ) :
    trapHitZeroProb M n lamA lamB mu trapExit = 0 :=
  (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb_of_mem_right MeasurableSet.of_discrete rfl

/-- At `trapServ = (0, 0)`, `κ(0, 0) = 0`. -/
@[simp, grind =]
theorem trapExpectedTime_trapServ (M n : ℕ) (lamA lamB mu : ℝ) :
    trapExpectedTime M n lamA lamB mu trapServ = 0 := by
  rw [trapExpectedTime_def, (trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime_eq_zero_of_mem
    MeasurableSet.of_discrete (by simp), ENNReal.toReal_zero, zero_div]

/-- At `trapExit`, `κ(trapExit) = 0`. -/
@[simp, grind =]
theorem trapExpectedTime_trapExit (M n : ℕ) (lamA lamB mu : ℝ) :
    trapExpectedTime M n lamA lamB mu trapExit = 0 := by
  rw [trapExpectedTime_def, (trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime_eq_zero_of_mem
    MeasurableSet.of_discrete (by simp), ENNReal.toReal_zero, zero_div]

/-- First-step harmonic identity for `trapHitZeroProb` at any non-absorbing state `.pt q`. -/
theorem trapHitZeroProb_eq_step {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {q : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) :
    trapHitZeroProb M n lamA lamB mu (.pt q) =
      (lamA / (lamA + lamB + mu)) * trapHitZeroProb M n lamA lamB mu (trapStepA q) +
        (lamB / (lamA + lamB + mu)) * trapHitZeroProb M n lamA lamB mu (trapStepB q) +
        (mu / (lamA + lamB + mu)) * trapHitZeroProb M n lamA lamB mu (trapStepS q) := by
  have hx : TrapState.pt q ∉ ({trapServ} ∪ {trapExit} : Set (TrapState M n)) := by
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hq, by simp [trapExit]⟩
  rw [trapHitZeroProb_def, (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb_eq_integral
    MeasurableSet.of_discrete MeasurableSet.of_discrete hx]
  exact trapezoidWalkKernel_integral hlamA hlamB hmu hq _

/-- First-step Poisson identity for `trapExpectedTime` at any non-absorbing state `.pt q`. -/
theorem trapExpectedTime_eq_step {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {q : TrapCoord M n}
    (hq : TrapState.pt q ≠ trapServ) :
    trapExpectedTime M n lamA lamB mu (.pt q) = 1 / (lamA + lamB + mu) +
      ((lamA / (lamA + lamB + mu)) * trapExpectedTime M n lamA lamB mu (trapStepA q) +
        (lamB / (lamA + lamB + mu)) * trapExpectedTime M n lamA lamB mu (trapStepB q) +
        (mu / (lamA + lamB + mu)) * trapExpectedTime M n lamA lamB mu (trapStepS q)) := by
  let κ := trapezoidWalkKernel M n lamA lamB mu; let A : Set (TrapState M n) := {trapServ, trapExit}
  have hx : TrapState.pt q ∉ A := by
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hq, by simp [trapExit]⟩
  have hfin := trapezoidWalk_meanSetHittingTime_ne_top (M := M) (n := n) hlamA hlamB hmu
  have hlint_ne : ∫⁻ y, κ.meanSetHittingTime A y ∂(κ (.pt q)) ≠ ⊤ := fun htop ↦ by
    have hq_eq := κ.meanSetHittingTime_eq_one_add_lintegral MeasurableSet.of_discrete hx
    rw [htop, add_top] at hq_eq; exact hfin (.pt q) hq_eq
  have hstep_toReal : (κ.meanSetHittingTime A (.pt q)).toReal =
      1 + ∫ y, (κ.meanSetHittingTime A y).toReal ∂(κ (.pt q)) := by
    rw [κ.meanSetHittingTime_eq_one_add_lintegral MeasurableSet.of_discrete hx,
      ENNReal.toReal_add ENNReal.one_ne_top hlint_ne, ENNReal.toReal_one,
      integral_toReal (κ.measurable_meanSetHittingTime MeasurableSet.of_discrete).aemeasurable
        (Filter.Eventually.of_forall fun y ↦ (hfin y).lt_top)]
  rw [trapExpectedTime_def, hstep_toReal, add_div,
    ← integral_div (lamA + lamB + mu) (fun y ↦ (κ.meanSetHittingTime A y).toReal)]
  exact congrArg (1 / (lamA + lamB + mu) + ·) (trapezoidWalkKernel_integral hlamA hlamB hmu hq _)

/-- Every real-valued function on `TrapState M n` is bounded. -/
lemma trap_abs_bdd {M n : ℕ} (g : TrapState M n → ℝ) : ∃ K : ℝ, ∀ z, |g z| ≤ K :=
  ⟨∑ z : TrapState M n, |g z|,
    fun z ↦ Finset.single_le_sum (fun y _ ↦ abs_nonneg (g y)) (Finset.mem_univ z)⟩

/-- Uniqueness of solutions to the full harmonic boundary-value problem for `trapHitZeroProb`. -/
theorem trapHitZeroProb_eq_of_system {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {u : TrapState M n → ℝ}
    (hu_serv : u trapServ = 1) (hu_exit : u trapExit = 0)
    (hu_harm : ∀ x : TrapState M n, x ∉ ({trapServ, trapExit} : Set (TrapState M n)) →
        u x = ∫ y, u y ∂(trapezoidWalkKernel M n lamA lamB mu x))
    (x : TrapState M n) : u x = trapHitZeroProb M n lamA lamB mu x := by
  have hdisj : Disjoint ({trapServ} : Set (TrapState M n)) {trapExit} :=
    Set.disjoint_singleton.mpr (by simp [trapServ, trapExit])
  exact (trapezoidWalkKernel M n lamA lamB mu).eq_hitBeforeProb_of_bounded
    MeasurableSet.of_discrete MeasurableSet.of_discrete hdisj
    (trapezoidWalk_hittingAfter_ne_top hlamA hlamB hmu) Measurable.of_discrete (trap_abs_bdd u)
    (fun _ hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hu_serv)
    (fun _ hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hu_exit)
    (fun z hz ↦ hu_harm z fun h ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      rcases h with rfl | rfl <;> tauto) x

/-- Uniqueness of solutions to the full repaired Poisson boundary-value problem for
`trapExpectedTime`. -/
theorem trapExpectedTime_eq_of_system {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {v : TrapState M n → ℝ}
    (hv_serv : v trapServ = 0) (hv_exit : v trapExit = 0)
    (hv_poiss : ∀ x : TrapState M n, x ∉ ({trapServ, trapExit} : Set (TrapState M n)) →
        v x = 1 / (lamA + lamB + mu) + ∫ y, v y ∂(trapezoidWalkKernel M n lamA lamB mu x))
    (x : TrapState M n) : v x = trapExpectedTime M n lamA lamB mu x := by
  let κ := trapezoidWalkKernel M n lamA lamB mu; let A : Set (TrapState M n) := {trapServ, trapExit}
  have hr : 0 < lamA + lamB + mu := by linarith
  let w : TrapState M n → ℝ := fun z ↦ (lamA + lamB + mu) * v z
  have hw := κ.eq_toReal_meanSetHittingTime_of_bounded (A := A) MeasurableSet.of_discrete
    (trapezoidWalk_meanSetHittingTime_ne_top hlamA hlamB hmu) Measurable.of_discrete
    (trap_abs_bdd w) (fun z hz ↦ by
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp only [w, hv_serv, hv_exit, mul_zero])
    (fun z hz ↦ by
      dsimp only [w]; rw [integral_const_mul, hv_poiss z hz, mul_add, mul_one_div_cancel hr.ne']) x
  rw [trapExpectedTime_def, ← hw]; dsimp only [w]; rw [mul_div_cancel_left₀ _ hr.ne']

end TrapezoidWalk

end Papers.arxiv_2502_05906
