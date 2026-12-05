module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Emilio N. M. Cirillo,
   Matteo Colangeli, Lamberto Rondoni, "Dynamics of the Kac Ring Model with switching
   scatterers", arXiv:2510.04104 (v1), https://arxiv.org/abs/2510.04104v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2510_04104.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Defs

/-!
# General Dynamics of the Generalized Kac Ring Model

Formalization of the general dynamical properties of the Generalized Kac Ring (GKR) cellular
automaton under standard Lean axioms: scatterer-location invariance, equivalence with the
initial-scatterer-magnitude update equations, particle-environment selectivity interactions,
conservation of total particle and scatterer numbers, macroscopic order parameter bounds,
invariance and time-reversibility of full-ring frozen states, eventual periodicity of all
trajectories, finiteness and non-uniqueness of periodic attractors, recovery of the classical
Kac ring in the infinite-rigidity regime, and convergence of Cesàro time averages to period
averages.

## Main declarations

* `Papers.arxiv_2510_04104.abs_scat_step`, `Papers.arxiv_2510_04104.abs_scat_iterate`:
  scatterer presence `|s_i(t)| = |s_i(0)|` is invariant at every site, identifying the autonomous
  update rule with the explicit `|s_i(0)|` formulation.
* `Papers.arxiv_2510_04104.particleCount_step`, `Papers.arxiv_2510_04104.scattererCount_step`,
  `Papers.arxiv_2510_04104.whiteCount_add_blackCount`,
  `Papers.arxiv_2510_04104.activeCount_add_passiveCount`: conservation and decomposition of
  microscopic population counts.
* `Papers.arxiv_2510_04104.orderChi_mem_Icc`, `Papers.arxiv_2510_04104.orderPhi_mem_Icc`,
  `Papers.arxiv_2510_04104.orderSigma_mem_Icc`: bounds `χ, Φ ∈ [-1, 1]` and `Σ ∈ [0, 1]`.
* `Papers.arxiv_2510_04104.IsFrozenConfig.step_eq`,
  `Papers.arxiv_2510_04104.IsFrozenConfig.reversible`,
  `Papers.arxiv_2510_04104.IsFrozenConfig.isFrozenOrbit`: invariance, clockwise/anticlockwise
  reversibility, and order-parameter characterization `(χ̄, Φ̄, Σ̄) = (-1, 1, 0)` of frozen
  states.
* `Papers.arxiv_2510_04104.eventually_periodic`: every trajectory eventually enters a periodic
  orbit with period a positive multiple `m * L` of the ring length.
* `Papers.arxiv_2510_04104.finite_periodicPts`,
  `Papers.arxiv_2510_04104.nonunique_periodic_attractors`: finiteness and non-uniqueness of
  limiting periodic states.
* `Papers.arxiv_2510_04104.ClassicalKacConfig`, `Papers.arxiv_2510_04104.classicalKacStep`,
  `Papers.arxiv_2510_04104.classicalKac_eventually_periodic`,
  `Papers.arxiv_2510_04104.classicalKac_infinite_rigidity_limit`: classical Kac ring dynamics,
  `2 * L`-periodicity, and finite-horizon agreement with the GKR model for rigidity `r > T`.
* `Papers.arxiv_2510_04104.tendsto_cesaro_periodAverage`,
  `Papers.arxiv_2510_04104.tendsto_cesaro_on_periodicOrbit`: convergence of Cesàro ergodic
  averages of arbitrary observables `O : Config L r → ℝ`.

## Source correspondence

* Section 2 (`\label{s:model}`, `arXiv:2510.04104v1`, lines 137–317):
  update equations (lines 180–198), selectivity interactions, conservation
  laws and sweeps (lines 203–223), Eqs. `\eqref{orderpam}` and `\eqref{Sigma}`, Lemma 2.1,
  Remark 2.1, Corollary 2.1, Corollary 2.2, and frozen vs.
  oscillating states (lines 307–315).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_04104

/-! ### Definitional unfolding lemmas and sweep intervals -/

private lemma negOne_ne_posOne : SignOrZero.negOne ≠ SignOrZero.posOne := by decide
private lemma posOne_ne_negOne : SignOrZero.posOne ≠ SignOrZero.negOne := by decide
private lemma zero_ne_posOne : SignOrZero.zero ≠ SignOrZero.posOne := by decide

theorem sweep_def (L k : ℕ) : sweep L k = Finset.Icc (1 + k * L) (L + k * L) := rfl
theorem particleCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    particleCount x = ∑ i : ZMod L, |(x i).occ.val| := rfl
theorem scattererCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    scattererCount x = ∑ i : ZMod L, |(x i).scat.val| := rfl
theorem whiteCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    whiteCount x = ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).occ := rfl
theorem blackCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    blackCount x = ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).occ := rfl
theorem activeCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    activeCount x = ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).scat := rfl
theorem passiveCount_def {L r : ℕ} [NeZero L] (x : Config L r) :
    passiveCount x = ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).scat := rfl
theorem reversalIndicator_def {r : ℕ} (q : SiteState r) :
    reversalIndicator q =
      if |q.occ.val| = 1 ∧ q.scat = SignOrZero.negOne then 1 else 0 := rfl

/-- Each sweep interval `{1 + k * L, ..., L + k * L}` contains exactly `L` discrete time steps. -/
@[simp]
theorem card_sweep (L k : ℕ) : (sweep L k).card = L := by
  rw [sweep_def, Nat.card_Icc]; omega

/-- Distinct sweeps are pairwise disjoint time intervals. -/
theorem disjoint_sweep {L k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (sweep L k₁) (sweep L k₂) := by
  rw [sweep_def, sweep_def, Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [Finset.mem_Icc] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hk : (k₁ + 1) * L ≤ k₂ * L := Nat.mul_le_mul_right L hlt
    linarith
  · have hk : (k₂ + 1) * L ≤ k₁ * L := Nat.mul_le_mul_right L hlt
    linarith

/-! ### Selectivity interactions, scatterer magnitude invariance, and explicit update rules -/

/-- Updating a scatterer flips at most its sign, preserving `|s.val|`. -/
theorem abs_val_nextScatterer {r : ℕ} (s o_in : SignOrZero) (c_next : Fin r) :
    |(nextScatterer s o_in c_next).val| = |s.val| := by
  induction s using SignOrZero.casesOnThree <;>
    by_cases ho : o_in = SignOrZero.posOne <;>
    by_cases hc : c_next.val = 0 <;> simp [ho, hc]

/-- Scattering flips at most particle color, preserving particle presence `|o.val|`. -/
theorem abs_val_nextOcc (s o_in : SignOrZero) :
    |(nextOcc s o_in).val| = |o_in.val| := by
  induction s using SignOrZero.casesOnThree <;>
    induction o_in using SignOrZero.casesOnThree <;> simp

/-- Selectivity for incoming white particles: an active scatterer flips white to black while
leaving both the counter and the scatterer state unchanged. -/
theorem interaction_white_active {r : ℕ} [NeZero r] (c : Fin r) :
    nextOcc SignOrZero.negOne SignOrZero.negOne = SignOrZero.posOne ∧
      nextCounter SignOrZero.negOne SignOrZero.negOne c = c ∧
      nextScatterer SignOrZero.negOne SignOrZero.negOne
        (nextCounter SignOrZero.negOne SignOrZero.negOne c) = SignOrZero.negOne := by
  refine ⟨by ext; simp, ?_, by ext; simp [negOne_ne_posOne]⟩
  ext; simp [negOne_ne_posOne, Nat.mod_eq_of_lt c.isLt]

/-- Selectivity for incoming white particles at a passive scatterer: particle color, counter, and
scatterer state all remain unchanged. -/
theorem interaction_white_passive {r : ℕ} [NeZero r] (c : Fin r) :
    nextOcc SignOrZero.posOne SignOrZero.negOne = SignOrZero.negOne ∧
      nextCounter SignOrZero.posOne SignOrZero.negOne c = c ∧
      nextScatterer SignOrZero.posOne SignOrZero.negOne
        (nextCounter SignOrZero.posOne SignOrZero.negOne c) = SignOrZero.posOne := by
  refine ⟨by ext; simp, ?_, by ext; simp [negOne_ne_posOne]⟩
  ext; simp [negOne_ne_posOne, Nat.mod_eq_of_lt c.isLt]

/-- Interaction of an incoming black particle with an active scatterer: the particle flips to
white, the counter advances by `1` modulo `r`, and the scatterer switches to passive if and only
if the updated counter vanishes. -/
theorem interaction_black_active {r : ℕ} [NeZero r] (c : Fin r) :
    nextOcc SignOrZero.negOne SignOrZero.posOne = SignOrZero.negOne ∧
      (nextCounter SignOrZero.negOne SignOrZero.posOne c).val = (c.val + 1) % r ∧
      nextScatterer SignOrZero.negOne SignOrZero.posOne
        (nextCounter SignOrZero.negOne SignOrZero.posOne c) =
        if (c.val + 1) % r = 0 then SignOrZero.posOne else SignOrZero.negOne := by
  refine ⟨by ext; simp, by simp, ?_⟩
  ext; split_ifs with h <;> simp [h]

/-- Interaction of an incoming black particle with a passive scatterer: the particle remains
black, the counter advances by `1` modulo `r`, and the scatterer switches to active if and only
if the updated counter vanishes. -/
theorem interaction_black_passive {r : ℕ} [NeZero r] (c : Fin r) :
    nextOcc SignOrZero.posOne SignOrZero.posOne = SignOrZero.posOne ∧
      (nextCounter SignOrZero.posOne SignOrZero.posOne c).val = (c.val + 1) % r ∧
      nextScatterer SignOrZero.posOne SignOrZero.posOne
        (nextCounter SignOrZero.posOne SignOrZero.posOne c) =
        if (c.val + 1) % r = 0 then SignOrZero.negOne else SignOrZero.posOne := by
  refine ⟨by ext; simp, by simp, ?_⟩
  ext; split_ifs with h <;> simp [h]

/-- Scatterer presence `|(x i).scat.val|` at each site is preserved under one clockwise step. -/
theorem abs_scat_step {L r : ℕ} [NeZero r] (x : Config L r) (i : ZMod L) :
    |(step x i).scat.val| = |(x i).scat.val| := by
  rw [step_apply, abs_val_nextScatterer]

/-- Scatterer presence `|(x i).scat.val|` at each site is preserved under one anticlockwise
step. -/
theorem abs_scat_anticlockwiseStep {L r : ℕ} [NeZero r] (x : Config L r) (i : ZMod L) :
    |(anticlockwiseStep x i).scat.val| = |(x i).scat.val| := by
  rw [anticlockwiseStep_apply, abs_val_nextScatterer]

/-- Scatterer presence `|(step^[t] x i).scat.val|` at each site equals its initial value
`|(x i).scat.val|` at all times `t`. -/
@[simp]
theorem abs_scat_iterate {L r : ℕ} [NeZero r] (x : Config L r) (t : ℕ) (i : ZMod L) :
    |(step^[t] x i).scat.val| = |(x i).scat.val| := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', abs_scat_step, ih]

/-- Explicit occupation update formula expressed in terms of the initial scatterer magnitude
`|(x i).scat.val|`. -/
theorem step_iterate_occ_val {L r : ℕ} [NeZero r] (x : Config L r) (t : ℕ) (i : ZMod L) :
    ((step^[t + 1] x) i).occ.val =
      ((step^[t] x) (i - 1)).occ.val * (1 + ((step^[t] x) i).scat.val - |(x i).scat.val|) := by
  rw [Function.iterate_succ_apply', step_apply, val_nextOcc, abs_scat_iterate]

/-- Explicit counter update formula expressed in terms of the initial scatterer magnitude
`|(x i).scat.val|`. -/
theorem step_iterate_cnt_val {L r : ℕ} [NeZero r] (x : Config L r) (t : ℕ) (i : ZMod L) :
    ((step^[t + 1] x) i).cnt.val =
      (|(x i).scat.val|.toNat *
        (((step^[t] x) i).cnt.val +
          if ((step^[t] x) (i - 1)).occ = SignOrZero.posOne then 1 else 0)) % r := by
  rw [Function.iterate_succ_apply', step_apply, val_nextCounter, abs_scat_iterate]

/-- Explicit scatterer update formula along an iterated trajectory. -/
theorem step_iterate_scat_val {L r : ℕ} [NeZero r] (x : Config L r) (t : ℕ) (i : ZMod L) :
    ((step^[t + 1] x) i).scat.val =
      ((step^[t] x) i).scat.val *
        (1 - 2 * SignOrZero.kronecker ((step^[t] x) (i - 1)).occ SignOrZero.posOne *
          if ((step^[t + 1] x) i).cnt.val = 0 then 1 else 0) := by
  rw [Function.iterate_succ_apply', step_apply, val_nextScatterer]

/-! ### Conservation laws and macroscopic order parameter bounds -/

private lemma kronecker_negOne_add_posOne (u : SignOrZero) :
    SignOrZero.kronecker SignOrZero.negOne u +
      SignOrZero.kronecker SignOrZero.posOne u = |u.val| := by
  induction u using SignOrZero.casesOnThree <;> decide

private lemma kronecker_nonneg (a b : SignOrZero) : 0 ≤ SignOrZero.kronecker a b := by
  induction a using SignOrZero.casesOnThree <;>
    induction b using SignOrZero.casesOnThree <;> decide

private lemma reversalIndicator_nonneg {r : ℕ} (q : SiteState r) : 0 ≤ reversalIndicator q := by
  rw [reversalIndicator_def]; split_ifs <;> omega

private lemma reversalIndicator_le_abs_occ {r : ℕ} (q : SiteState r) :
    reversalIndicator q ≤ |q.occ.val| := by
  rw [reversalIndicator_def]
  split_ifs with h
  · omega
  · exact abs_nonneg q.occ.val

/-- Total particle count decomposes into the sum of white and black particle counts. -/
theorem whiteCount_add_blackCount {L r : ℕ} [NeZero L] (x : Config L r) :
    whiteCount x + blackCount x = particleCount x := by
  rw [whiteCount_def, blackCount_def, particleCount_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ kronecker_negOne_add_posOne (x i).occ

/-- Total scatterer count decomposes into the sum of active and passive scatterer counts. -/
theorem activeCount_add_passiveCount {L r : ℕ} [NeZero L] (x : Config L r) :
    activeCount x + passiveCount x = scattererCount x := by
  rw [activeCount_def, passiveCount_def, scattererCount_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ kronecker_negOne_add_posOne (x i).scat

/-- White particle count is nonnegative. -/
theorem whiteCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ whiteCount x := by
  rw [whiteCount_def]; exact Finset.sum_nonneg fun _ _ ↦ kronecker_nonneg _ _

/-- Black particle count is nonnegative. -/
theorem blackCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ blackCount x := by
  rw [blackCount_def]; exact Finset.sum_nonneg fun _ _ ↦ kronecker_nonneg _ _

/-- Total particle count is nonnegative. -/
theorem particleCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ particleCount x := by
  have hw := whiteCount_nonneg x; have hb := blackCount_nonneg x
  have hsum := whiteCount_add_blackCount x; omega

/-- Active scatterer count is nonnegative. -/
theorem activeCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ activeCount x := by
  rw [activeCount_def]; exact Finset.sum_nonneg fun _ _ ↦ kronecker_nonneg _ _

/-- Passive scatterer count is nonnegative. -/
theorem passiveCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ passiveCount x := by
  rw [passiveCount_def]; exact Finset.sum_nonneg fun _ _ ↦ kronecker_nonneg _ _

/-- Total scatterer count is nonnegative. -/
theorem scattererCount_nonneg {L r : ℕ} [NeZero L] (x : Config L r) : 0 ≤ scattererCount x := by
  have ha := activeCount_nonneg x; have hp := passiveCount_nonneg x
  have hsum := activeCount_add_passiveCount x; omega

/-- One clockwise step of the GKR cellular automaton preserves total particle number `N`. -/
@[simp]
theorem particleCount_step {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    particleCount (step x) = particleCount x := by
  calc particleCount (step x)
      = ∑ i : ZMod L, |(x (i - 1)).occ.val| := by
        simp only [particleCount_def, step_apply]; simp_rw [abs_val_nextOcc]
    _ = ∑ i : ZMod L, |(x i).occ.val| :=
        Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun j ↦ |(x j).occ.val|
    _ = particleCount x := rfl

/-- One anticlockwise step of the GKR cellular automaton preserves total particle number `N`. -/
@[simp]
theorem particleCount_anticlockwiseStep {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    particleCount (anticlockwiseStep x) = particleCount x := by
  calc particleCount (anticlockwiseStep x)
      = ∑ i : ZMod L, |(x (i + 1)).occ.val| := by
        simp only [particleCount_def, anticlockwiseStep_apply]; simp_rw [abs_val_nextOcc]
    _ = ∑ i : ZMod L, |(x i).occ.val| :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun j ↦ |(x j).occ.val|
    _ = particleCount x := rfl

/-- Total particle number `N` is conserved for all times `t` along any GKR trajectory. -/
@[simp]
theorem particleCount_iterate {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) (t : ℕ) :
    particleCount (step^[t] x) = particleCount x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', particleCount_step, ih]

/-- One clockwise step of the GKR cellular automaton preserves total scatterer number `S`. -/
@[simp]
theorem scattererCount_step {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    scattererCount (step x) = scattererCount x := by
  rw [scattererCount_def, scattererCount_def]; simp_rw [abs_scat_step]

/-- One anticlockwise step of the GKR cellular automaton preserves total scatterer number `S`. -/
@[simp]
theorem scattererCount_anticlockwiseStep {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    scattererCount (anticlockwiseStep x) = scattererCount x := by
  rw [scattererCount_def, scattererCount_def]; simp_rw [abs_scat_anticlockwiseStep]

/-- Total scatterer number `S` is conserved for all times `t` along any GKR trajectory. -/
@[simp]
theorem scattererCount_iterate {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) (t : ℕ) :
    scattererCount (step^[t] x) = scattererCount x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', scattererCount_step, ih]

private lemma div_diff_mem_Icc {a b tot : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htot : b + a = tot) :
    ((a - b : ℤ) : ℝ) / (tot : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases (by omega : tot = 0 ∨ 0 < tot) with rfl | hpos
  · simp
  · have hposR : (0 : ℝ) < (tot : ℝ) := Int.cast_pos.mpr hpos
    have hlow : -(tot : ℝ) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast (by omega : -tot ≤ a - b)
    have hhigh : ((a - b : ℤ) : ℝ) ≤ (tot : ℝ) := by exact_mod_cast (by omega : a - b ≤ tot)
    exact ⟨(le_div_iff₀ hposR).mpr (by linarith), (div_le_iff₀ hposR).mpr (by linarith)⟩

/-- The particle color order parameter `χ(x)` always lies in `[-1, 1]`. -/
theorem orderChi_mem_Icc {L r : ℕ} [NeZero L] (x : Config L r) :
    orderChi x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [orderChi_def]
  exact div_diff_mem_Icc (blackCount_nonneg x) (whiteCount_nonneg x) (whiteCount_add_blackCount x)

/-- The scatterer state order parameter `Φ(x)` always lies in `[-1, 1]`. -/
theorem orderPhi_mem_Icc {L r : ℕ} [NeZero L] (x : Config L r) :
    orderPhi x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [orderPhi_def]
  exact div_diff_mem_Icc (passiveCount_nonneg x) (activeCount_nonneg x)
    (activeCount_add_passiveCount x)

/-- The normalized color-reversal observable `Σ(x)` always lies in `[0, 1]`. -/
theorem orderSigma_mem_Icc {L r : ℕ} [NeZero L] (x : Config L r) :
    orderSigma x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [orderSigma_def]
  have hsum_nonneg : 0 ≤ ∑ i : ZMod L, reversalIndicator (x i) :=
    Finset.sum_nonneg fun i _ ↦ reversalIndicator_nonneg (x i)
  have hsum_le : ∑ i : ZMod L, reversalIndicator (x i) ≤ particleCount x := by
    rw [particleCount_def]
    exact Finset.sum_le_sum fun i _ ↦ reversalIndicator_le_abs_occ (x i)
  have hN := particleCount_nonneg x
  rcases (by omega : particleCount x = 0 ∨ 0 < particleCount x) with hN0 | hNpos
  · simp [hN0]
  · have hNposR : (0 : ℝ) < (particleCount x : ℝ) := Int.cast_pos.mpr hNpos
    have hsum_nonnegR : (0 : ℝ) ≤ ((∑ i : ZMod L, reversalIndicator (x i) : ℤ) : ℝ) := by
      exact_mod_cast hsum_nonneg
    exact ⟨div_nonneg hsum_nonnegR hNposR.le, (div_le_one hNposR).mpr (Int.cast_le.mpr hsum_le)⟩

/-! ### Full-ring frozen configurations: invariance, reversibility, and order parameters -/

/-- Every full-ring frozen configuration (`o_i = -1` and `s_i = 1` at all sites) is a fixed point
of the clockwise GKR dynamics. -/
theorem IsFrozenConfig.step_eq {L r : ℕ} [NeZero r] {x : Config L r}
    (hx : IsFrozenConfig x) : step x = x := by
  funext i
  have hi := hx i; have him1 := hx (i - 1)
  ext
  · rw [step_apply, hi.2, him1.1, hi.1]; simp
  · rw [step_apply, hi.2, him1.1]; simp [negOne_ne_posOne]
  · rw [step_apply, hi.2, him1.1]; simp [negOne_ne_posOne, Nat.mod_eq_of_lt (x i).cnt.isLt]

/-- Every full-ring frozen configuration (`o_i = -1` and `s_i = 1` at all sites) is a fixed point
of the anticlockwise GKR dynamics. -/
theorem IsFrozenConfig.anticlockwiseStep_eq {L r : ℕ} [NeZero r] {x : Config L r}
    (hx : IsFrozenConfig x) : anticlockwiseStep x = x := by
  funext i
  have hi := hx i; have hip1 := hx (i + 1)
  ext
  · rw [anticlockwiseStep_apply, hi.2, hip1.1, hi.1]; simp
  · rw [anticlockwiseStep_apply, hi.2, hip1.1]; simp [negOne_ne_posOne]
  · rw [anticlockwiseStep_apply, hi.2, hip1.1]
    simp [negOne_ne_posOne, Nat.mod_eq_of_lt (x i).cnt.isLt]

/-- Every full-ring frozen configuration stays fixed at all discrete times `t`. -/
theorem IsFrozenConfig.step_iterate_eq {L r : ℕ} [NeZero r] {x : Config L r}
    (hx : IsFrozenConfig x) (t : ℕ) : step^[t] x = x :=
  (Function.IsFixedPt.iterate hx.step_eq t).eq

/-- Full-ring frozen configurations are reversible under inverting the direction of rotation on
the ring. -/
theorem IsFrozenConfig.reversible {L r : ℕ} [NeZero r] {x : Config L r}
    (hx : IsFrozenConfig x) :
    anticlockwiseStep (step x) = x ∧ step (anticlockwiseStep x) = x :=
  ⟨by rw [hx.step_eq, hx.anticlockwiseStep_eq],
    by rw [hx.anticlockwiseStep_eq, hx.step_eq]⟩

/-- A full-ring frozen configuration has particle color order parameter `χ(x) = -1`. -/
theorem IsFrozenConfig.orderChi_eq {L r : ℕ} [NeZero L] {x : Config L r}
    (hx : IsFrozenConfig x) : orderChi x = -1 := by
  have hw : whiteCount x = (L : ℤ) := by
    rw [whiteCount_def]
    have h1 : ∀ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).occ = 1 := fun i ↦ by
      rw [(hx i).1, SignOrZero.kronecker_self]
    simp [h1, ZMod.card]
  have hb : blackCount x = 0 := by
    rw [blackCount_def]
    have h0 : ∀ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).occ = 0 := fun i ↦ by
      rw [(hx i).1, SignOrZero.kronecker_of_ne posOne_ne_negOne]
    simp [h0]
  have hN : particleCount x = (L : ℤ) := by rw [← whiteCount_add_blackCount, hw, hb, add_zero]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [orderChi_def, hb, hw, hN]; push_cast; field_simp; ring

/-- A full-ring frozen configuration has scatterer order parameter `Φ(x) = 1`. -/
theorem IsFrozenConfig.orderPhi_eq {L r : ℕ} [NeZero L] {x : Config L r}
    (hx : IsFrozenConfig x) : orderPhi x = 1 := by
  have hp : passiveCount x = (L : ℤ) := by
    rw [passiveCount_def]
    have h1 : ∀ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).scat = 1 := fun i ↦ by
      rw [(hx i).2, SignOrZero.kronecker_self]
    simp [h1, ZMod.card]
  have ha : activeCount x = 0 := by
    rw [activeCount_def]
    have h0 : ∀ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).scat = 0 := fun i ↦ by
      rw [(hx i).2, SignOrZero.kronecker_of_ne negOne_ne_posOne]
    simp [h0]
  have hS : scattererCount x = (L : ℤ) := by rw [← activeCount_add_passiveCount, ha, hp, zero_add]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [orderPhi_def, hp, ha, hS]; push_cast; field_simp; ring

/-- A full-ring frozen configuration has zero color-reversal rate `Σ(x) = 0`. -/
theorem IsFrozenConfig.orderSigma_eq {L r : ℕ} [NeZero L] {x : Config L r}
    (hx : IsFrozenConfig x) : orderSigma x = 0 := by
  rw [orderSigma_def]
  have h0 : ∀ i : ZMod L, reversalIndicator (x i) = 0 := fun i ↦ by
    rw [reversalIndicator_def, (hx i).2]; simp [posOne_ne_negOne]
  simp [h0]

private lemma periodAverage_of_isFixedPt {L r : ℕ} [NeZero L] [NeZero r]
    (O : Config L r → ℝ) {x : Config L r} (hx : Function.IsFixedPt step x)
    (t₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    periodAverage O x t₀ m = O x := by
  rw [periodAverage_def]
  have hconst : ∀ t ∈ Finset.Icc (t₀ + 1) (t₀ + m * L), O (step^[t] x) = O x := fun t _ ↦ by
    rw [(hx.iterate t).eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc,
    show t₀ + m * L + 1 - (t₀ + 1) = m * L by omega, nsmul_eq_mul]
  have hP : ((m * L : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hm.ne' (NeZero.ne L))
  field_simp

/-- Every full-ring frozen configuration generates a frozen periodic orbit with asymptotic order
parameters `(χ̄, Φ̄, Σ̄) = (-1, 1, 0)`. -/
theorem IsFrozenConfig.isFrozenOrbit {L r : ℕ} [NeZero L] [NeZero r] {x : Config L r}
    (hx : IsFrozenConfig x) : IsFrozenOrbit x := by
  have hfix : Function.IsFixedPt step x := hx.step_eq
  refine ⟨0, 1, Nat.one_pos, by simpa using hfix.isPeriodicPt (1 * L), ?_, ?_, ?_⟩
  · rw [periodAverage_of_isFixedPt orderChi hfix 0 Nat.one_pos, hx.orderChi_eq]
  · rw [periodAverage_of_isFixedPt orderPhi hfix 0 Nat.one_pos, hx.orderPhi_eq]
  · rw [periodAverage_of_isFixedPt orderSigma hfix 0 Nat.one_pos, hx.orderSigma_eq]

/-! ### Eventual periodicity and finiteness / non-uniqueness of periodic attractors -/

/-- Sampling any GKR trajectory at multiples of the ring length `L` eventually hits a periodic
point whose period is a positive multiple `m * L` of `L`. -/
theorem eventually_periodic_at_sweep {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    ∃ k₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[k₀ * L] x) := by
  let N := (9 * r) ^ L
  have hcard : Fintype.card (Config L r) < Fintype.card (Fin (N + 1)) := by
    rw [card_config, Fintype.card_fin]; exact Nat.lt_succ_self N
  obtain ⟨a, b, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) ↦ step^[k.val * L] x) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · refine ⟨a.val, b.val - a.val, Nat.sub_pos_of_lt hlt, ?_⟩
    change step^[(b.val - a.val) * L] (step^[a.val * L] x) = step^[a.val * L] x
    rw [← Function.iterate_add_apply, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  · refine ⟨b.val, a.val - b.val, Nat.sub_pos_of_lt hlt, ?_⟩
    change step^[(a.val - b.val) * L] (step^[b.val * L] x) = step^[b.val * L] x
    rw [← Function.iterate_add_apply, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    exact heq

/-- For every positive ring length `L` and positive rigidity `r`, every trajectory in the GKR
model is eventually periodic with period a positive integer multiple `m * L` of `L`. -/
theorem eventually_periodic {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) := by
  obtain ⟨k₀, m, hm, hper⟩ := eventually_periodic_at_sweep x
  exact ⟨k₀ * L, m, hm, hper⟩

/-- For positive ring length `L` and positive rigidity `r`, the set of periodic configurations of
the GKR cellular automaton is finite. -/
theorem finite_periodicPts (L r : ℕ) [NeZero L] [NeZero r] :
    (Function.periodicPts (step (L := L) (r := r))).Finite :=
  Set.toFinite _

/-- The limiting periodic state of the GKR cellular automaton is not unique: for every positive
ring length `L` and positive rigidity `r`, there exist periodic configurations `x` and `y` with
zero counters, `N = L` particles, and disjoint forward trajectories. -/
theorem nonunique_periodic_attractors (L r : ℕ) [NeZero L] [NeZero r] :
    ∃ x y : Config L r, HasZeroCounters x ∧ HasZeroCounters y ∧
      particleCount x = (L : ℤ) ∧ particleCount y = (L : ℤ) ∧
      x ∈ Function.periodicPts step ∧ y ∈ Function.periodicPts step ∧
      ∀ t₁ t₂ : ℕ, step^[t₁] x ≠ step^[t₂] y := by
  let c₀ : Fin r := ⟨0, NeZero.pos r⟩
  let x : Config L r := fun _ ↦
    { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := c₀ }
  let y : Config L r := fun _ ↦
    { occ := SignOrZero.posOne, scat := SignOrZero.zero, cnt := c₀ }
  have hx_fix : Function.IsFixedPt step x :=
    (show IsFrozenConfig x from fun _ ↦ ⟨rfl, rfl⟩).step_eq
  have hy_fix : Function.IsFixedPt step y := by
    funext i; ext
    · simp [y]
    · simp [y]
    · simp [y, c₀]
  have hx_cnt : particleCount x = (L : ℤ) := by
    rw [particleCount_def]; simp [x]
  have hy_cnt : particleCount y = (L : ℤ) := by
    rw [particleCount_def]; simp [y]
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : Config L r ↦ (z 0).occ.val) h
    simp [x, y] at h0
  refine ⟨x, y, fun _ ↦ rfl, fun _ ↦ rfl, hx_cnt, hy_cnt,
    Function.mk_mem_periodicPts Nat.one_pos (hx_fix.isPeriodicPt 1),
    Function.mk_mem_periodicPts Nat.one_pos (hy_fix.isPeriodicPt 1), fun t₁ t₂ ↦ ?_⟩
  rw [(hx_fix.iterate t₁).eq, (hy_fix.iterate t₂).eq]
  exact hxy

/-! ### Classical Kac ring model and the infinite-rigidity limit -/

@[simp]
theorem classicalKacStep_iterate_scat {L : ℕ} (y : ClassicalKacConfig L) (t : ℕ) :
    (classicalKacStep^[t] y).scat = y.scat := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', classicalKacStep_scat, ih]

/-- Every embedded classical Kac configuration satisfies the standing zero-counter initial
condition. -/
theorem hasZeroCounters_embedClassicalKac {L : ℕ} (r : ℕ) [NeZero r]
    (y : ClassicalKacConfig L) : HasZeroCounters (embedClassicalKac r y) :=
  fun _ ↦ by simp

private def scatMultiplier (s : SignOrZero) : ℤ := 1 + s.val - |s.val|

private lemma scatMultiplier_sq (s : SignOrZero) : scatMultiplier s * scatMultiplier s = 1 := by
  induction s using SignOrZero.casesOnThree <;> decide

private lemma classicalKacStep_iterate_occ_val {L : ℕ} (y : ClassicalKacConfig L)
    (t : ℕ) (i : ZMod L) :
    ((classicalKacStep^[t] y).occ i).val =
      (y.occ (i - (t : ZMod L))).val *
        ∏ j ∈ Finset.range t, scatMultiplier (y.scat (i - (j : ZMod L))) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', classicalKacStep_occ, val_nextOcc,
      classicalKacStep_iterate_scat, ih (i - 1)]
    have hprod :
        ∏ j ∈ Finset.range (t + 1), scatMultiplier (y.scat (i - (j : ZMod L))) =
          (∏ j ∈ Finset.range t, scatMultiplier (y.scat (i - 1 - (j : ZMod L)))) *
            scatMultiplier (y.scat i) := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [show i - ((j + 1 : ℕ) : ZMod L) = i - 1 - (j : ZMod L) by push_cast; ring]
      · simp
    rw [hprod, show i - 1 - (t : ZMod L) = i - ((t + 1 : ℕ) : ZMod L) by push_cast; ring]
    change (y.occ (i - ((t + 1 : ℕ) : ZMod L))).val *
        (∏ j ∈ Finset.range t, scatMultiplier (y.scat (i - 1 - (j : ZMod L)))) *
        scatMultiplier (y.scat i) = _
    ring

/-- Every configuration in the classical Kac ring model is periodic with period `2 * L`. -/
theorem classicalKac_isPeriodicPt_two_mul {L : ℕ} (y : ClassicalKacConfig L) :
    Function.IsPeriodicPt classicalKacStep (2 * L) y := by
  change classicalKacStep^[2 * L] y = y
  rw [Nat.two_mul L, Function.iterate_add_apply]
  let y₁ := classicalKacStep^[L] y
  ext i
  · rw [classicalKacStep_iterate_occ_val y₁ L i, classicalKacStep_iterate_scat y L,
      ZMod.natCast_self, sub_zero]
    have hy₁_occ : (y₁.occ i).val =
        (y.occ i).val * ∏ j ∈ Finset.range L, scatMultiplier (y.scat (i - (j : ZMod L))) := by
      simpa [y₁, ZMod.natCast_self] using classicalKacStep_iterate_occ_val y L i
    rw [hy₁_occ, mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun _ _ ↦ scatMultiplier_sq _, mul_one]
  · rw [classicalKacStep_iterate_scat, classicalKacStep_iterate_scat]

/-- In the classical Kac ring model on `Λ_L`, every trajectory is eventually periodic
with period a positive integer multiple `m * L` of the ring length. -/
theorem classicalKac_eventually_periodic {L : ℕ} (y : ClassicalKacConfig L) :
    ∃ t₀ m : ℕ, 0 < m ∧
      Function.IsPeriodicPt classicalKacStep (m * L) (classicalKacStep^[t₀] y) :=
  ⟨0, 2, by omega, classicalKac_isPeriodicPt_two_mul y⟩

private lemma embedClassicalKac_step_iterate_aux {L r : ℕ} [NeZero r]
    (y : ClassicalKacConfig L) :
    ∀ t : ℕ, t < r → ∀ i : ZMod L,
      ((step^[t] (embedClassicalKac r y)) i).occ = (classicalKacStep^[t] y).occ i ∧
        ((step^[t] (embedClassicalKac r y)) i).scat = y.scat i ∧
        ((step^[t] (embedClassicalKac r y)) i).cnt.val ≤ t
  | 0, _, _ => ⟨by simp, by simp, by simp⟩
  | t + 1, htr, i => by
    have ht : t < r := Nat.lt_of_succ_lt htr
    obtain ⟨hocc_im1, _, _⟩ := embedClassicalKac_step_iterate_aux y t ht (i - 1)
    obtain ⟨_, hscat_i, hcnt_i⟩ := embedClassicalKac_step_iterate_aux y t ht i
    rw [Function.iterate_succ_apply', step_apply, hocc_im1, hscat_i]
    set s := y.scat i
    set o_in := (classicalKacStep^[t] y).occ (i - 1)
    set c := ((step^[t] (embedClassicalKac r y)) i).cnt
    have habs_le : |s.val|.toNat ≤ 1 := by
      have h1 := SignOrZero.abs_val_le_one s; omega
    have hinc_le : (if o_in = SignOrZero.posOne then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hraw_le :
        |s.val|.toNat * (c.val + if o_in = SignOrZero.posOne then 1 else 0) ≤ t + 1 := by
      calc |s.val|.toNat * (c.val + if o_in = SignOrZero.posOne then 1 else 0)
          ≤ 1 * (t + 1) := Nat.mul_le_mul habs_le (Nat.add_le_add hcnt_i hinc_le)
        _ = t + 1 := Nat.one_mul (t + 1)
    have hcnt_val :
        (nextCounter s o_in c).val =
          |s.val|.toNat * (c.val + if o_in = SignOrZero.posOne then 1 else 0) := by
      rw [val_nextCounter, Nat.mod_eq_of_lt (lt_of_le_of_lt hraw_le htr)]
    refine ⟨by rw [Function.iterate_succ_apply', classicalKacStep_occ,
        classicalKacStep_iterate_scat], ?_, hcnt_val ▸ hraw_le⟩
    ext; rw [val_nextScatterer]
    by_cases hs0 : s.val = 0
    · rw [hs0, zero_mul]
    · have habs1 : |s.val|.toNat = 1 := by
        rcases s.mem with h | h | h
        · simp [h]
        · exact absurd h hs0
        · simp [h]
      by_cases ho : o_in = SignOrZero.posOne
      · have hc_pos : (nextCounter s o_in c).val ≠ 0 := by rw [hcnt_val, habs1]; simp [ho]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc_pos]; ring
      · rw [SignOrZero.kronecker_of_ne ho]; ring

/-- Infinite-rigidity limit: for any finite time horizon `T` and any rigidity `r > T`, the GKR
trajectory starting from `embedClassicalKac r y` agrees identically in all particle occupations
and scatterer states with the classical Kac ring trajectory for all `0 ≤ t ≤ T`. -/
theorem classicalKac_infinite_rigidity_limit {L T r : ℕ} [NeZero r] (hTr : T < r)
    (y : ClassicalKacConfig L) {t : ℕ} (ht : t ≤ T) (i : ZMod L) :
    ((step^[t] (embedClassicalKac r y)) i).occ = (classicalKacStep^[t] y).occ i ∧
      ((step^[t] (embedClassicalKac r y)) i).scat = y.scat i := by
  obtain ⟨hocc, hscat, _⟩ := embedClassicalKac_step_iterate_aux y t (lt_of_le_of_lt ht hTr) i
  exact ⟨hocc, hscat⟩

/-! ### Cesàro ergodic averages of observables -/

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) :
    ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, g t = ∑ k ∈ Finset.range n, g (k + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega) g, sum_Icc_one_eq_sum_range g n, Finset.sum_range_succ]

private lemma sum_Icc_shift_eq_sum_range (g : ℕ → ℝ) (t₀ : ℕ) :
    ∀ P : ℕ, ∑ t ∈ Finset.Icc (t₀ + 1) (t₀ + P), g t =
      ∑ k ∈ Finset.range P, g (t₀ + 1 + k)
  | 0 => by simp
  | P + 1 => by
    rw [show t₀ + (P + 1) = (t₀ + P) + 1 by omega, Finset.sum_Icc_succ_top (by omega) g,
      sum_Icc_shift_eq_sum_range g t₀ P, Finset.sum_range_succ,
      show t₀ + P + 1 = t₀ + 1 + P by omega]

private lemma sum_periodic_blocks {g : ℕ → ℝ} {t₀ P : ℕ}
    (hper : ∀ q j : ℕ, g (t₀ + (q * P + j)) = g (t₀ + j)) :
    ∀ q : ℕ, ∑ k ∈ Finset.range (q * P), g (t₀ + k) =
      (q : ℝ) * ∑ j ∈ Finset.range P, g (t₀ + j)
  | 0 => by simp
  | q + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_periodic_blocks hper q,
      Finset.sum_congr rfl fun j _ ↦ hper q j]
    push_cast; ring

private lemma cesaro_error_le {g : ℕ → ℝ} {t₀ P : ℕ} {avg M : ℝ}
    (hP : 0 < P) (hM_nonneg : 0 ≤ M) (hg_le : ∀ k : ℕ, |g k| ≤ M)
    (hg_per : ∀ q j : ℕ, g (t₀ + (q * P + j)) = g (t₀ + j))
    (hB : ∑ j ∈ Finset.range P, g (t₀ + j) = (P : ℝ) * avg)
    {T : ℕ} (hT : t₀ + 1 ≤ T) :
    |(1 / (T : ℝ)) * (∑ k ∈ Finset.range T, g k) - avg| ≤
      (((t₀ + P : ℕ) : ℝ) * (M + |avg|)) / (T : ℝ) := by
  have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTR_ne : (T : ℝ) ≠ 0 := hTR_pos.ne'
  let N : ℕ := T - t₀
  let q : ℕ := N / P
  let rem : ℕ := N % P
  have hrem_lt : rem < P := Nat.mod_lt N hP
  have hN_eq : q * P + rem = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N P
  have hT_decomp : T = t₀ + (q * P + rem) := by omega
  have hsum_T :
      ∑ k ∈ Finset.range T, g k =
        (∑ k ∈ Finset.range t₀, g k) + ((q * P : ℕ) : ℝ) * avg +
          ∑ j ∈ Finset.range rem, g (t₀ + q * P + j) := by
    rw [hT_decomp, Finset.sum_range_add, Finset.sum_range_add, sum_periodic_blocks hg_per q, hB,
      show (q : ℝ) * ((P : ℝ) * avg) = ((q * P : ℕ) : ℝ) * avg by push_cast; ring, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show t₀ + (q * P + j) = t₀ + q * P + j by omega]
  have herr_eq :
      (1 / (T : ℝ)) * (∑ k ∈ Finset.range T, g k) - avg =
        ((∑ k ∈ Finset.range t₀, g k) + (∑ j ∈ Finset.range rem, g (t₀ + q * P + j)) -
          ((t₀ + rem : ℕ) : ℝ) * avg) / (T : ℝ) := by
    rw [hsum_T]
    have hTR_eq : (T : ℝ) = ((t₀ + rem : ℕ) : ℝ) + ((q * P : ℕ) : ℝ) := by
      exact_mod_cast (show T = (t₀ + rem) + q * P by omega)
    field_simp; rw [hTR_eq]; ring
  have hbnd1 : |∑ k ∈ Finset.range t₀, g k| ≤ (t₀ : ℝ) * M := by
    calc |∑ k ∈ Finset.range t₀, g k|
        ≤ ∑ k ∈ Finset.range t₀, |g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range t₀, M := Finset.sum_le_sum fun k _ ↦ hg_le k
      _ = (t₀ : ℝ) * M := by simp
  have hbnd2 : |∑ j ∈ Finset.range rem, g (t₀ + q * P + j)| ≤ (P : ℝ) * M := by
    calc |∑ j ∈ Finset.range rem, g (t₀ + q * P + j)|
        ≤ ∑ j ∈ Finset.range rem, |g (t₀ + q * P + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range rem, M := Finset.sum_le_sum fun _ _ ↦ hg_le _
      _ = (rem : ℝ) * M := by simp
      _ ≤ (P : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem_lt.le) hM_nonneg
  have hbnd3 : |((t₀ + rem : ℕ) : ℝ) * avg| ≤ ((t₀ + P : ℕ) : ℝ) * |avg| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (abs_nonneg avg)
  have hnum_le :
      |(∑ k ∈ Finset.range t₀, g k) + (∑ j ∈ Finset.range rem, g (t₀ + q * P + j)) -
          ((t₀ + rem : ℕ) : ℝ) * avg| ≤ ((t₀ + P : ℕ) : ℝ) * (M + |avg|) := by
    have htri1 := abs_sub
      ((∑ k ∈ Finset.range t₀, g k) + (∑ j ∈ Finset.range rem, g (t₀ + q * P + j)))
      (((t₀ + rem : ℕ) : ℝ) * avg)
    have htri2 := abs_add_le
      (∑ k ∈ Finset.range t₀, g k)
      (∑ j ∈ Finset.range rem, g (t₀ + q * P + j))
    have hC_eq : ((t₀ + P : ℕ) : ℝ) * (M + |avg|) =
        (t₀ : ℝ) * M + (P : ℝ) * M + ((t₀ + P : ℕ) : ℝ) * |avg| := by push_cast; ring
    linarith
  rw [herr_eq, abs_div, abs_of_pos hTR_pos]
  exact div_le_div_of_nonneg_right hnum_le hTR_pos.le

/-- For any observable `O : Config L r → ℝ` and any GKR trajectory whose state at transient time
`t₀` is periodic with period `m * L` (`m > 0`, `L > 0`), the Cesàro time average
`(1 / T) ∑_{t = 1}^T O(step^[t] x)` converges as `T → ∞` to `periodAverage O x t₀ m`. -/
theorem tendsto_cesaro_periodAverage {L r : ℕ} [NeZero L] [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) {t₀ m : ℕ} (hm : 0 < m)
    (hper : Function.IsPeriodicPt step (m * L) (step^[t₀] x)) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, O (step^[t] x))
      Filter.atTop (nhds (periodAverage O x t₀ m)) := by
  let P : ℕ := m * L
  have hP : 0 < P := Nat.mul_pos hm (NeZero.pos L)
  have hPR : ((m * L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  let avg : ℝ := periodAverage O x t₀ m
  let g : ℕ → ℝ := fun k ↦ O (step^[k + 1] x)
  have hg_per : ∀ q j : ℕ, g (t₀ + (q * P + j)) = g (t₀ + j) := fun q j ↦ by
    dsimp only [g]
    rw [show t₀ + (q * P + j) + 1 = (j + 1) + (q * P + t₀) by omega,
      Function.iterate_add_apply step (j + 1) (q * P + t₀),
      Function.iterate_add_apply step (q * P) t₀, (hper.const_mul q).eq,
      ← Function.iterate_add_apply step (j + 1) t₀, show (j + 1) + t₀ = t₀ + j + 1 by omega]
  have hB : ∑ j ∈ Finset.range P, g (t₀ + j) = (P : ℝ) * avg := by
    have hsum : ∑ j ∈ Finset.range P, g (t₀ + j) =
        ∑ t ∈ Finset.Icc (t₀ + 1) (t₀ + P), O (step^[t] x) := by
      rw [sum_Icc_shift_eq_sum_range (fun t ↦ O (step^[t] x)) t₀ P]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g]; rw [show t₀ + j + 1 = t₀ + 1 + j by omega]
    rw [hsum]; dsimp only [avg, P]; rw [periodAverage_def]; field_simp [hPR]
  let M : ℝ := ∑ y : Config L r, |O y|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun y _ ↦ abs_nonneg (O y)
  have hg_le : ∀ k : ℕ, |g k| ≤ M := fun k ↦
    Finset.single_le_sum (fun y _ ↦ abs_nonneg (O y)) (Finset.mem_univ _)
  let C : ℝ := ((t₀ + P : ℕ) : ℝ) * (M + |avg|)
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max C 0 / ε)
  refine Filter.eventually_atTop.mpr ⟨max (t₀ + 1) (N₁ + 1), fun T hT ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sum_Icc_one_eq_sum_range (fun t ↦ O (step^[t] x)) T]
  have hT1 : t₀ + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTN₁ : N₁ < T := lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_trans (le_max_right _ _) hT)
  have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr := cesaro_error_le hP hM_nonneg hg_le hg_per hB hT1
  have hC_lt : C / (T : ℝ) < ε := by
    rw [div_lt_iff₀ hTR_pos]
    have h1 : max C 0 < (N₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₁
    have h2 : (N₁ : ℝ) * ε < (T : ℝ) * ε :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hTN₁) hε
    have h3 : C ≤ max C 0 := le_max_left C 0
    linarith
  exact lt_of_le_of_lt herr hC_lt

/-- For a periodic configuration `x` of period `m * L` (`m > 0`, `L > 0`) and any observable
`O : Config L r → ℝ`, the Cesàro time average `(1 / T) ∑_{t = 1}^T O(step^[t] x)` converges as
`T → ∞` to the single-period average `(1 / (m * L)) ∑_{t = 1}^{m * L} O(step^[t] x)`. -/
theorem tendsto_cesaro_on_periodicOrbit {L r : ℕ} [NeZero L] [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) {m : ℕ} (hm : 0 < m)
    (hper : Function.IsPeriodicPt step (m * L) x) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, O (step^[t] x))
      Filter.atTop
      (nhds ((1 / ((m * L : ℕ) : ℝ)) * ∑ t ∈ Finset.Icc 1 (m * L), O (step^[t] x))) := by
  have h := tendsto_cesaro_periodAverage O x hm (t₀ := 0) (by simpa using hper)
  simpa [periodAverage_def] using h

/-- Every initial configuration in the GKR model admits an eventual period `m * L` after some
transient time `t₀` such that the Cesàro time average of any observable converges to its average
over that limiting periodic orbit. -/
theorem exists_periodAverage_tendsto {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) ∧
      ∀ O : Config L r → ℝ,
        Filter.Tendsto
          (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, O (step^[t] x))
          Filter.atTop (nhds (periodAverage O x t₀ m)) := by
  obtain ⟨t₀, m, hm, hper⟩ := eventually_periodic x
  exact ⟨t₀, m, hm, hper, fun O ↦ tendsto_cesaro_periodAverage O x hm hper⟩

/-- Frozen and oscillating trajectories are mutually exclusive: no GKR initial state can settle
simultaneously into a frozen orbit and an oscillating orbit. -/
theorem not_isFrozenOrbit_and_isOscillatingOrbit {L r : ℕ} [NeZero L] [NeZero r]
    (x : Config L r) : ¬ (IsFrozenOrbit x ∧ IsOscillatingOrbit x) := by
  rintro ⟨⟨t₁, m₁, hm₁, hper₁, _, _, hsig₁⟩, ⟨t₂, m₂, hm₂, hper₂, hsig₂⟩⟩
  let c := periodAverage orderSigma x t₂ m₂
  have hc : 0 < c := hsig₂
  have ht₁ := (Metric.nhds_basis_ball.tendsto_right_iff.mp
    (tendsto_cesaro_periodAverage orderSigma x hm₁ hper₁)) (c / 2) (by linarith)
  have ht₂ := (Metric.nhds_basis_ball.tendsto_right_iff.mp
    (tendsto_cesaro_periodAverage orderSigma x hm₂ hper₂)) (c / 2) (by linarith)
  obtain ⟨T, h₁, h₂⟩ := (ht₁.and ht₂).exists
  rw [Metric.mem_ball, Real.dist_eq, hsig₁, sub_zero] at h₁
  rw [Metric.mem_ball, Real.dist_eq] at h₂
  have htri := abs_sub_le c
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, orderSigma (step^[t] x)) 0
  rw [sub_zero, sub_zero, abs_of_pos hc,
    abs_sub_comm c ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, orderSigma (step^[t] x))] at htri
  linarith

end Papers.arxiv_2510_04104
