module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Graves, Daniel X. Guo, Ridge
   Shepherd, Alexander Young, "Modeling Tennis In-Match Momentum Using Probability Method",
   arXiv:2509.22670 (v1), https://arxiv.org/abs/2509.22670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22670.ScoringProbability
public import Papers.arxiv_2509_22670.Efficiency
public import Papers.arxiv_2509_22670.MomentumModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Player Match Trajectories and Wimbledon Match Benchmarks

This module formalizes Section 4 and Figures 1–7 of Jackson Graves, Daniel X. Guo, Ridge Shepherd,
and Alexander Young, *Modeling Tennis In-Match Momentum Using Probability Method*
(`arXiv:2509.22670v1`) under standard Lean axioms.

Given a match premise `MatchPremise` (encoding both players' pre-match serve records, historical
expected points played, and rally decay constant `r`) and a point-by-point event sequence
`events : List PointEvent`, the cumulative serve records `cumulativeServeRecordA` and
`cumulativeServeRecordB` update each player's in-match serve statistics point by point. Combining
these cumulative records with `longTermProb` yields the two-player long-term scoring probability
trajectories `playerALongTermProb` and `playerBLongTermProb`, while pairing winner and loser
rally efficiencies yields `playerAEventEfficiency`, `playerBEventEfficiency`, and the full
two-player Tennis Momentum Model trajectories `playerATrajectoryMomentum` and
`playerBTrajectoryMomentum`.

## Main declarations

* `PointEvent`, `MatchPremise`, `MatchPremise.WellFormed`, `MatchPremise.wellFormed_iff`:
  point-by-point event records and two-player match premises with well-formedness conditions.
* `stepServeRecordA`, `stepServeRecordB`, `cumulativeServeRecordA`, `cumulativeServeRecordB`,
  `cumulativeServeRecordA_pointsWon_le`, `cumulativeServeRecordB_pointsWon_le`,
  `cumulativeServeAttempts_add`: cumulative serve-record evolution and conservation laws.
* `playerALongTermProb`, `playerBLongTermProb`, `playerAEventEfficiency`,
  `playerBEventEfficiency`, `playerATrajectoryMomentum`, `playerBTrajectoryMomentum`,
  `playerAEventEfficiency_add_playerBEventEfficiency`, `playerATrajectoryMomentum_mem_unitInterval`,
  `playerBTrajectoryMomentum_mem_unitInterval`, `playerATrajectoryMomentum_ace_win`,
  `playerBTrajectoryMomentum_ace_win`: two-player long-term probability, complementary rally
  efficiency, unit-interval bounds, and ace spike / zero-dip laws.
* `wimbledonFinalPremise`, `wimbledonFinalSample`, `wimbledonFinalPremise_wellFormed`,
  `wimbledonFinal_momentum_shift`, `wimbledonSemifinalPremise`, `wimbledonSemifinalSample`,
  `wimbledonSemifinalPremise_wellFormed`, `wimbledonSemifinal_dominance_widens`: concrete
  intended-domain benchmarks for the 2023 Wimbledon Final (Alcaraz vs Djokovic) and 2023
  Wimbledon Semifinal (Alcaraz vs Medvedev).

## Source correspondence

* Section 4.1 (*Carlos Alcaraz versus Novak Djokovic*) and Figures 1–4 (`set_3.png`, `a_b.pdf`,
  `eff_alc_djo.png`, `com_alc_djo.png`): `wimbledonFinalPremise`, `wimbledonFinalSample`,
  `wimbledonFinal_momentum_shift`, `wimbledonFinal_trajectory_milestones`,
  `wimbledonFinal_no_crossing_at_10`, `wimbledonFinal_set3_efficiency_spike`, and
  `wimbledonFinal_ace_momentum_spikes`.
* Section 4.2 (*Carlos Alcaraz versus Daniil Medvedev*) and Figures 5–7 (`Med_Alc_ab.pdf`,
  `alc_med_eff.png`, `com_alc_med.png`): `wimbledonSemifinalPremise`,
  `wimbledonSemifinalSample`, `wimbledonSemifinal_dominance_widens`,
  `wimbledonSemifinal_trajectory_values`, and `wimbledonSemifinal_complete_momentum_values`.
* Figures 1, 3, 4, 6, 7 (complementary efficiency bands at `r = 3.1`, ace spikes to `1`, and
  zero-dips in opponent complete momentum on aces): `tournamentEfficiency_bands`,
  `playerAEventEfficiency_add_playerBEventEfficiency`, `playerATrajectoryMomentum_ace_win`, and
  `playerBTrajectoryMomentum_ace_win`.
-/

@[expose] public section

namespace Papers.arxiv_2509_22670

/-! ### Point Events and Match Premises -/

/-- Outcome and rally length of a single played point between Player A and Player B. -/
@[ext]
structure PointEvent where
  /-- Whether Player A served on this point (`true` = Player A serves, `false` = Player B). -/
  serverIsPlayerA : Bool
  /-- Whether Player A won this point (`true` = Player A wins, `false` = Player B). -/
  winnerIsPlayerA : Bool
  /-- Number of back-and-forth rallies in the point (`0` denotes an unreturned ace). -/
  rallyCount : ℕ
  deriving DecidableEq, Repr

/-- Pre-match statistical parameters and rally decay constant for a two-player match. -/
@[ext]
structure MatchPremise where
  /-- Historical pre-match serve record for Player A. -/
  histA : ServeRecord
  /-- Historical pre-match serve record for Player B. -/
  histB : ServeRecord
  /-- Historical expected points played by Player A in a match. -/
  expectedPtsA : ℝ
  /-- Historical expected points played by Player B in a match. -/
  expectedPtsB : ℝ
  /-- Decay base `r` governing how rally count attenuates point efficiency. -/
  rallyRate : ℝ

/-- A two-player match premise is well-formed when both historical serve records are
well-formed, combined expected match points are positive, and `rallyRate ≥ 2`. -/
def MatchPremise.WellFormed (m : MatchPremise) : Prop :=
  m.histA.WellFormed ∧ m.histB.WellFormed ∧
    0 < totalExpectedPoints m.expectedPtsA m.expectedPtsB ∧ 2 ≤ m.rallyRate

/-- Definitional characterization of `MatchPremise.WellFormed`. -/
@[simp]
theorem MatchPremise.wellFormed_iff (m : MatchPremise) :
    m.WellFormed ↔
      m.histA.WellFormed ∧ m.histB.WellFormed ∧
        0 < totalExpectedPoints m.expectedPtsA m.expectedPtsB ∧ 2 ≤ m.rallyRate :=
  Iff.rfl

theorem MatchPremise.WellFormed.histA_pointsWon_le {m : MatchPremise} (hm : m.WellFormed) :
    m.histA.pointsWon ≤ m.histA.serveAttempts :=
  ((ServeRecord.wellFormed_iff m.histA).mp hm.1).2

theorem MatchPremise.WellFormed.histB_pointsWon_le {m : MatchPremise} (hm : m.WellFormed) :
    m.histB.pointsWon ≤ m.histB.serveAttempts :=
  ((ServeRecord.wellFormed_iff m.histB).mp hm.2.1).2

theorem MatchPremise.WellFormed.totalExpectedPoints_pos {m : MatchPremise} (hm : m.WellFormed) :
    0 < totalExpectedPoints m.expectedPtsA m.expectedPtsB :=
  hm.2.2.1

theorem MatchPremise.WellFormed.two_le_rallyRate {m : MatchPremise} (hm : m.WellFormed) :
    2 ≤ m.rallyRate :=
  hm.2.2.2

theorem MatchPremise.WellFormed.one_lt_rallyRate {m : MatchPremise} (hm : m.WellFormed) :
    1 < m.rallyRate := by
  linarith [hm.2.2.2]

/-! ### Cumulative Point-by-Point Serve Records -/

/-- Update Player A's cumulative in-match serve record after observing point event `ev`. -/
def stepServeRecordA (acc : ServeRecord) (ev : PointEvent) : ServeRecord :=
  if ev.serverIsPlayerA then
    (if ev.winnerIsPlayerA then acc.winPoint else acc.losePoint)
  else acc

/-- Definitional unfolding lemma for `stepServeRecordA`. -/
theorem stepServeRecordA_def (acc : ServeRecord) (ev : PointEvent) :
    stepServeRecordA acc ev =
      if ev.serverIsPlayerA then
        (if ev.winnerIsPlayerA then acc.winPoint else acc.losePoint)
      else acc :=
  rfl

/-- Update Player B's cumulative in-match serve record after observing point event `ev`. -/
def stepServeRecordB (acc : ServeRecord) (ev : PointEvent) : ServeRecord :=
  if !ev.serverIsPlayerA then
    (if !ev.winnerIsPlayerA then acc.winPoint else acc.losePoint)
  else acc

/-- Definitional unfolding lemma for `stepServeRecordB`. -/
theorem stepServeRecordB_def (acc : ServeRecord) (ev : PointEvent) :
    stepServeRecordB acc ev =
      if !ev.serverIsPlayerA then
        (if !ev.winnerIsPlayerA then acc.winPoint else acc.losePoint)
      else acc :=
  rfl

@[simp]
theorem stepServeRecordA_pointsWon (acc : ServeRecord) (ev : PointEvent) :
    (stepServeRecordA acc ev).pointsWon =
      acc.pointsWon + if ev.serverIsPlayerA && ev.winnerIsPlayerA then 1 else 0 := by
  rw [stepServeRecordA_def]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp

@[simp]
theorem stepServeRecordA_serveAttempts (acc : ServeRecord) (ev : PointEvent) :
    (stepServeRecordA acc ev).serveAttempts =
      acc.serveAttempts + if ev.serverIsPlayerA then 1 else 0 := by
  rw [stepServeRecordA_def]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp

@[simp]
theorem stepServeRecordB_pointsWon (acc : ServeRecord) (ev : PointEvent) :
    (stepServeRecordB acc ev).pointsWon =
      acc.pointsWon + if !ev.serverIsPlayerA && !ev.winnerIsPlayerA then 1 else 0 := by
  rw [stepServeRecordB_def]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp

@[simp]
theorem stepServeRecordB_serveAttempts (acc : ServeRecord) (ev : PointEvent) :
    (stepServeRecordB acc ev).serveAttempts =
      acc.serveAttempts + if !ev.serverIsPlayerA then 1 else 0 := by
  rw [stepServeRecordB_def]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp

/-- Player A's cumulative in-match serve record after the first `t` points of `events`. -/
def cumulativeServeRecordA (events : List PointEvent) (t : ℕ) : ServeRecord :=
  (events.take t).foldl stepServeRecordA ⟨0, 0⟩

/-- Definitional unfolding lemma for `cumulativeServeRecordA`. -/
theorem cumulativeServeRecordA_def (events : List PointEvent) (t : ℕ) :
    cumulativeServeRecordA events t = (events.take t).foldl stepServeRecordA ⟨0, 0⟩ :=
  rfl

/-- Player B's cumulative in-match serve record after the first `t` points of `events`. -/
def cumulativeServeRecordB (events : List PointEvent) (t : ℕ) : ServeRecord :=
  (events.take t).foldl stepServeRecordB ⟨0, 0⟩

/-- Definitional unfolding lemma for `cumulativeServeRecordB`. -/
theorem cumulativeServeRecordB_def (events : List PointEvent) (t : ℕ) :
    cumulativeServeRecordB events t = (events.take t).foldl stepServeRecordB ⟨0, 0⟩ :=
  rfl

private theorem foldl_take_succ (f : ServeRecord → PointEvent → ServeRecord)
    (init : ServeRecord) (events : List PointEvent) (t : ℕ) :
    (events.take (t + 1)).foldl f init =
      match events[t]? with
      | none => (events.take t).foldl f init
      | some ev => f ((events.take t).foldl f init) ev := by
  induction events generalizing init t with
  | nil => simp
  | cons ev rest ih =>
    cases t with
    | zero => rfl
    | succ k => exact ih (f init ev) k

/-- At the start of a match (`t = 0`), Player A's cumulative serve record is `⟨0, 0⟩`. -/
@[simp]
theorem cumulativeServeRecordA_zero (events : List PointEvent) :
    cumulativeServeRecordA events 0 = ⟨0, 0⟩ :=
  rfl

/-- At the start of a match (`t = 0`), Player B's cumulative serve record is `⟨0, 0⟩`. -/
@[simp]
theorem cumulativeServeRecordB_zero (events : List PointEvent) :
    cumulativeServeRecordB events 0 = ⟨0, 0⟩ :=
  rfl

/-- One-step transition of Player A's cumulative serve record at point index `t`. -/
@[simp]
theorem cumulativeServeRecordA_succ (events : List PointEvent) (t : ℕ) :
    cumulativeServeRecordA events (t + 1) =
      match events[t]? with
      | none => cumulativeServeRecordA events t
      | some ev => stepServeRecordA (cumulativeServeRecordA events t) ev := by
  rw [cumulativeServeRecordA_def, cumulativeServeRecordA_def]
  exact foldl_take_succ stepServeRecordA ⟨0, 0⟩ events t

/-- One-step transition of Player B's cumulative serve record at point index `t`. -/
@[simp]
theorem cumulativeServeRecordB_succ (events : List PointEvent) (t : ℕ) :
    cumulativeServeRecordB events (t + 1) =
      match events[t]? with
      | none => cumulativeServeRecordB events t
      | some ev => stepServeRecordB (cumulativeServeRecordB events t) ev := by
  rw [cumulativeServeRecordB_def, cumulativeServeRecordB_def]
  exact foldl_take_succ stepServeRecordB ⟨0, 0⟩ events t

private theorem foldl_stepServeRecordA_pointsWon
    (init : ServeRecord) (events : List PointEvent) :
    (events.foldl stepServeRecordA init).pointsWon =
      init.pointsWon +
        (events.map fun ev =>
          if ev.serverIsPlayerA && ev.winnerIsPlayerA then 1 else 0).sum := by
  induction events generalizing init with
  | nil => simp
  | cons ev rest ih =>
    simp [ih, stepServeRecordA_pointsWon, Nat.add_assoc]

private theorem foldl_stepServeRecordA_serveAttempts
    (init : ServeRecord) (events : List PointEvent) :
    (events.foldl stepServeRecordA init).serveAttempts =
      init.serveAttempts +
        (events.map fun ev => if ev.serverIsPlayerA then 1 else 0).sum := by
  induction events generalizing init with
  | nil => simp
  | cons ev rest ih =>
    simp [ih, stepServeRecordA_serveAttempts, Nat.add_assoc]

private theorem foldl_stepServeRecordB_pointsWon
    (init : ServeRecord) (events : List PointEvent) :
    (events.foldl stepServeRecordB init).pointsWon =
      init.pointsWon +
        (events.map fun ev =>
          if !ev.serverIsPlayerA && !ev.winnerIsPlayerA then 1 else 0).sum := by
  induction events generalizing init with
  | nil => simp
  | cons ev rest ih =>
    simp [ih, stepServeRecordB_pointsWon, Nat.add_assoc]

private theorem foldl_stepServeRecordB_serveAttempts
    (init : ServeRecord) (events : List PointEvent) :
    (events.foldl stepServeRecordB init).serveAttempts =
      init.serveAttempts +
        (events.map fun ev => if !ev.serverIsPlayerA then 1 else 0).sum := by
  induction events generalizing init with
  | nil => simp
  | cons ev rest ih =>
    simp [ih, stepServeRecordB_serveAttempts, Nat.add_assoc]

/-- Express Player A's cumulative points won on serve as a list sum over `events.take t`. -/
theorem cumulativeServeRecordA_pointsWon_eq_sum (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordA events t).pointsWon =
      ((events.take t).map fun ev =>
        if ev.serverIsPlayerA && ev.winnerIsPlayerA then 1 else 0).sum := by
  rw [cumulativeServeRecordA_def, foldl_stepServeRecordA_pointsWon]
  simp

/-- Express Player A's cumulative serve attempts as a list sum over `events.take t`. -/
theorem cumulativeServeRecordA_serveAttempts_eq_sum (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordA events t).serveAttempts =
      ((events.take t).map fun ev => if ev.serverIsPlayerA then 1 else 0).sum := by
  rw [cumulativeServeRecordA_def, foldl_stepServeRecordA_serveAttempts]
  simp

/-- Express Player B's cumulative points won on serve as a list sum over `events.take t`. -/
theorem cumulativeServeRecordB_pointsWon_eq_sum (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordB events t).pointsWon =
      ((events.take t).map fun ev =>
        if !ev.serverIsPlayerA && !ev.winnerIsPlayerA then 1 else 0).sum := by
  rw [cumulativeServeRecordB_def, foldl_stepServeRecordB_pointsWon]
  simp

/-- Express Player B's cumulative serve attempts as a list sum over `events.take t`. -/
theorem cumulativeServeRecordB_serveAttempts_eq_sum (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordB events t).serveAttempts =
      ((events.take t).map fun ev => if !ev.serverIsPlayerA then 1 else 0).sum := by
  rw [cumulativeServeRecordB_def, foldl_stepServeRecordB_serveAttempts]
  simp

private theorem stepServeRecordA_pointsWon_le {acc : ServeRecord}
    (h : acc.pointsWon ≤ acc.serveAttempts) (ev : PointEvent) :
    (stepServeRecordA acc ev).pointsWon ≤ (stepServeRecordA acc ev).serveAttempts := by
  simp only [stepServeRecordA_pointsWon, stepServeRecordA_serveAttempts]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp <;> omega

private theorem stepServeRecordB_pointsWon_le {acc : ServeRecord}
    (h : acc.pointsWon ≤ acc.serveAttempts) (ev : PointEvent) :
    (stepServeRecordB acc ev).pointsWon ≤ (stepServeRecordB acc ev).serveAttempts := by
  simp only [stepServeRecordB_pointsWon, stepServeRecordB_serveAttempts]
  cases ev.serverIsPlayerA <;> cases ev.winnerIsPlayerA <;> simp <;> omega

/-- At every point count `t`, Player A's cumulative points won on serve never exceed Player A's
cumulative serve attempts. -/
theorem cumulativeServeRecordA_pointsWon_le (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordA events t).pointsWon ≤
      (cumulativeServeRecordA events t).serveAttempts := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cumulativeServeRecordA_succ]
    cases events[k]? with
    | none => exact ih
    | some ev => exact stepServeRecordA_pointsWon_le ih ev

/-- At every point count `t`, Player B's cumulative points won on serve never exceed Player B's
cumulative serve attempts. -/
theorem cumulativeServeRecordB_pointsWon_le (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordB events t).pointsWon ≤
      (cumulativeServeRecordB events t).serveAttempts := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cumulativeServeRecordB_succ]
    cases events[k]? with
    | none => exact ih
    | some ev => exact stepServeRecordB_pointsWon_le ih ev

private theorem stepServeAttempts_add (accA accB : ServeRecord) (ev : PointEvent) :
    (stepServeRecordA accA ev).serveAttempts + (stepServeRecordB accB ev).serveAttempts =
      accA.serveAttempts + accB.serveAttempts + 1 := by
  simp only [stepServeRecordA_serveAttempts, stepServeRecordB_serveAttempts]
  cases ev.serverIsPlayerA <;> simp <;> omega

/-- Conservation of serve attempts: at every point count `t`, the sum of Player A's and
Player B's cumulative serve attempts equals the total number of points observed,
`min t events.length`. -/
theorem cumulativeServeAttempts_add (events : List PointEvent) (t : ℕ) :
    (cumulativeServeRecordA events t).serveAttempts +
      (cumulativeServeRecordB events t).serveAttempts = min t events.length := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cumulativeServeRecordA_succ, cumulativeServeRecordB_succ]
    cases h : events[k]? with
    | none =>
      have hk : events.length ≤ k := List.getElem?_eq_none_iff.mp h
      have hmin1 : min (k + 1) events.length = events.length := min_eq_right (by omega)
      have hmin2 : min k events.length = events.length := min_eq_right hk
      rw [hmin1, ← hmin2]
      exact ih
    | some ev =>
      have hk : k < events.length := List.getElem?_eq_some_iff.mp h |>.1
      have hmin1 : min (k + 1) events.length = k + 1 := min_eq_left hk
      have hmin2 : min k events.length = k := min_eq_left hk.le
      rw [stepServeAttempts_add, ih, hmin1, hmin2]

/-! ### Two-Player Long-Term Probabilities, Point Efficiencies, and Complete TMM Trajectories -/

/-- Player A's long-term scoring probability after `t` points of `events` under premise `m`. -/
noncomputable def playerALongTermProb (m : MatchPremise) (events : List PointEvent) (t : ℕ) : ℝ :=
  longTermProb (historicalServeProb m.histA)
    (instantServeProb (cumulativeServeRecordA events t))
    (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t

/-- Definitional unfolding lemma for `playerALongTermProb`. -/
theorem playerALongTermProb_def (m : MatchPremise) (events : List PointEvent) (t : ℕ) :
    playerALongTermProb m events t =
      longTermProb (historicalServeProb m.histA)
        (instantServeProb (cumulativeServeRecordA events t))
        (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t :=
  rfl

/-- Player B's long-term scoring probability after `t` points of `events` under premise `m`. -/
noncomputable def playerBLongTermProb (m : MatchPremise) (events : List PointEvent) (t : ℕ) : ℝ :=
  longTermProb (historicalServeProb m.histB)
    (instantServeProb (cumulativeServeRecordB events t))
    (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t

/-- Definitional unfolding lemma for `playerBLongTermProb`. -/
theorem playerBLongTermProb_def (m : MatchPremise) (events : List PointEvent) (t : ℕ) :
    playerBLongTermProb m events t =
      longTermProb (historicalServeProb m.histB)
        (instantServeProb (cumulativeServeRecordB events t))
        (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t :=
  rfl

/-- Player A's point efficiency on event `ev` with decay base `r`. -/
noncomputable def playerAEventEfficiency (r : ℝ) (ev : PointEvent) : ℝ :=
  if ev.winnerIsPlayerA then efficiency r ev.rallyCount else loserEfficiency r ev.rallyCount

/-- Definitional unfolding lemma for `playerAEventEfficiency`. -/
theorem playerAEventEfficiency_def (r : ℝ) (ev : PointEvent) :
    playerAEventEfficiency r ev =
      if ev.winnerIsPlayerA then efficiency r ev.rallyCount else loserEfficiency r ev.rallyCount :=
  rfl

/-- Player B's point efficiency on event `ev` with decay base `r`. -/
noncomputable def playerBEventEfficiency (r : ℝ) (ev : PointEvent) : ℝ :=
  if !ev.winnerIsPlayerA then efficiency r ev.rallyCount else loserEfficiency r ev.rallyCount

/-- Definitional unfolding lemma for `playerBEventEfficiency`. -/
theorem playerBEventEfficiency_def (r : ℝ) (ev : PointEvent) :
    playerBEventEfficiency r ev =
      if !ev.winnerIsPlayerA then efficiency r ev.rallyCount
      else loserEfficiency r ev.rallyCount :=
  rfl

/-- Player A's complete Tennis Momentum Model (`TMM`) trajectory value at point count `t` and
point event `ev`. -/
noncomputable def playerATrajectoryMomentum
    (m : MatchPremise) (events : List PointEvent) (t : ℕ) (ev : PointEvent) : ℝ :=
  playerALongTermProb m events t * playerAEventEfficiency m.rallyRate ev

/-- Definitional unfolding lemma for `playerATrajectoryMomentum`. -/
theorem playerATrajectoryMomentum_def
    (m : MatchPremise) (events : List PointEvent) (t : ℕ) (ev : PointEvent) :
    playerATrajectoryMomentum m events t ev =
      playerALongTermProb m events t * playerAEventEfficiency m.rallyRate ev :=
  rfl

/-- Player B's complete Tennis Momentum Model (`TMM`) trajectory value at point count `t` and
point event `ev`. -/
noncomputable def playerBTrajectoryMomentum
    (m : MatchPremise) (events : List PointEvent) (t : ℕ) (ev : PointEvent) : ℝ :=
  playerBLongTermProb m events t * playerBEventEfficiency m.rallyRate ev

/-- Definitional unfolding lemma for `playerBTrajectoryMomentum`. -/
theorem playerBTrajectoryMomentum_def
    (m : MatchPremise) (events : List PointEvent) (t : ℕ) (ev : PointEvent) :
    playerBTrajectoryMomentum m events t ev =
      playerBLongTermProb m events t * playerBEventEfficiency m.rallyRate ev :=
  rfl

/-- At `t = 0`, Player A's long-term scoring probability equals `historicalServeProb m.histA`. -/
@[simp]
theorem playerALongTermProb_zero (m : MatchPremise) (events : List PointEvent) :
    playerALongTermProb m events 0 = historicalServeProb m.histA := by
  rw [playerALongTermProb_def, longTermProb_zero]

/-- At `t = 0`, Player B's long-term scoring probability equals `historicalServeProb m.histB`. -/
@[simp]
theorem playerBLongTermProb_zero (m : MatchPremise) (events : List PointEvent) :
    playerBLongTermProb m events 0 = historicalServeProb m.histB := by
  rw [playerBLongTermProb_def, longTermProb_zero]

theorem playerAEventEfficiency_eq_efficiency (r : ℝ) {ev : PointEvent}
    (h : ev.winnerIsPlayerA = true) :
    playerAEventEfficiency r ev = efficiency r ev.rallyCount := by
  rw [playerAEventEfficiency_def, h]
  rfl

theorem playerAEventEfficiency_eq_loserEfficiency (r : ℝ) {ev : PointEvent}
    (h : ev.winnerIsPlayerA = false) :
    playerAEventEfficiency r ev = loserEfficiency r ev.rallyCount := by
  rw [playerAEventEfficiency_def, h]
  rfl

theorem playerBEventEfficiency_eq_efficiency (r : ℝ) {ev : PointEvent}
    (h : ev.winnerIsPlayerA = false) :
    playerBEventEfficiency r ev = efficiency r ev.rallyCount := by
  rw [playerBEventEfficiency_def, h]
  rfl

theorem playerBEventEfficiency_eq_loserEfficiency (r : ℝ) {ev : PointEvent}
    (h : ev.winnerIsPlayerA = true) :
    playerBEventEfficiency r ev = loserEfficiency r ev.rallyCount := by
  rw [playerBEventEfficiency_def, h]
  rfl

/-- On every point event, Player A's and Player B's efficiencies sum to `1`. -/
@[simp]
theorem playerAEventEfficiency_add_playerBEventEfficiency (r : ℝ) (ev : PointEvent) :
    playerAEventEfficiency r ev + playerBEventEfficiency r ev = 1 := by
  rw [playerAEventEfficiency_def, playerBEventEfficiency_def]
  cases ev.winnerIsPlayerA
  · simp [add_comm]
  · simp

/-- When `2 ≤ r`, Player A's event efficiency lies in the closed unit interval `[0, 1]`. -/
theorem playerAEventEfficiency_mem_unitInterval {r : ℝ} (hr : 2 ≤ r) (ev : PointEvent) :
    playerAEventEfficiency r ev ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerAEventEfficiency_def]
  split_ifs
  · exact efficiency_mem_unitInterval hr ev.rallyCount
  · exact loserEfficiency_mem_unitInterval hr ev.rallyCount

/-- When `2 ≤ r`, Player B's event efficiency lies in the closed unit interval `[0, 1]`. -/
theorem playerBEventEfficiency_mem_unitInterval {r : ℝ} (hr : 2 ≤ r) (ev : PointEvent) :
    playerBEventEfficiency r ev ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerBEventEfficiency_def]
  split_ifs
  · exact efficiency_mem_unitInterval hr ev.rallyCount
  · exact loserEfficiency_mem_unitInterval hr ev.rallyCount

/-- While `(t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB` under a well-formed
premise `m`, Player A's long-term scoring probability lies in `[0, 1]`. -/
theorem playerALongTermProb_mem_unitInterval {m : MatchPremise} (hm : m.WellFormed)
    (events : List PointEvent) {t : ℕ}
    (ht : (t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB) :
    playerALongTermProb m events t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerALongTermProb_def]
  exact longTermProb_mem_unitInterval
    (historicalServeProb_mem_unitInterval hm.histA_pointsWon_le)
    (instantServeProb_mem_unitInterval (cumulativeServeRecordA_pointsWon_le events t))
    hm.totalExpectedPoints_pos ht

/-- While `(t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB` under a well-formed
premise `m`, Player B's long-term scoring probability lies in `[0, 1]`. -/
theorem playerBLongTermProb_mem_unitInterval {m : MatchPremise} (hm : m.WellFormed)
    (events : List PointEvent) {t : ℕ}
    (ht : (t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB) :
    playerBLongTermProb m events t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerBLongTermProb_def]
  exact longTermProb_mem_unitInterval
    (historicalServeProb_mem_unitInterval hm.histB_pointsWon_le)
    (instantServeProb_mem_unitInterval (cumulativeServeRecordB_pointsWon_le events t))
    hm.totalExpectedPoints_pos ht

/-- While `(t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB` under a well-formed
premise `m`, Player A's complete TMM trajectory value lies in `[0, 1]`. -/
theorem playerATrajectoryMomentum_mem_unitInterval {m : MatchPremise} (hm : m.WellFormed)
    (events : List PointEvent) {t : ℕ}
    (ht : (t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB) (ev : PointEvent) :
    playerATrajectoryMomentum m events t ev ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerATrajectoryMomentum_def]
  have hltm := playerALongTermProb_mem_unitInterval hm events ht
  have heff := playerAEventEfficiency_mem_unitInterval hm.two_le_rallyRate ev
  exact ⟨mul_nonneg hltm.1 heff.1,
    (mul_le_mul hltm.2 heff.2 heff.1 zero_le_one).trans_eq (mul_one 1)⟩

/-- While `(t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB` under a well-formed
premise `m`, Player B's complete TMM trajectory value lies in `[0, 1]`. -/
theorem playerBTrajectoryMomentum_mem_unitInterval {m : MatchPremise} (hm : m.WellFormed)
    (events : List PointEvent) {t : ℕ}
    (ht : (t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB) (ev : PointEvent) :
    playerBTrajectoryMomentum m events t ev ∈ Set.Icc (0 : ℝ) 1 := by
  rw [playerBTrajectoryMomentum_def]
  have hltm := playerBLongTermProb_mem_unitInterval hm events ht
  have heff := playerBEventEfficiency_mem_unitInterval hm.two_le_rallyRate ev
  exact ⟨mul_nonneg hltm.1 heff.1,
    (mul_le_mul hltm.2 heff.2 heff.1 zero_le_one).trans_eq (mul_one 1)⟩

/-- When Player A wins a point, `playerATrajectoryMomentum` reduces to `tennisMomentum`. -/
theorem playerATrajectoryMomentum_eq_tennisMomentum (m : MatchPremise)
    (events : List PointEvent) (t : ℕ) {ev : PointEvent} (hwin : ev.winnerIsPlayerA = true) :
    playerATrajectoryMomentum m events t ev =
      tennisMomentum (historicalServeProb m.histA)
        (instantServeProb (cumulativeServeRecordA events t))
        (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t m.rallyRate ev.rallyCount := by
  rw [playerATrajectoryMomentum_def, playerALongTermProb_def,
    playerAEventEfficiency_eq_efficiency m.rallyRate hwin, tennisMomentum_def]

/-- When Player B wins a point, `playerBTrajectoryMomentum` reduces to `tennisMomentum`. -/
theorem playerBTrajectoryMomentum_eq_tennisMomentum (m : MatchPremise)
    (events : List PointEvent) (t : ℕ) {ev : PointEvent} (hwin : ev.winnerIsPlayerA = false) :
    playerBTrajectoryMomentum m events t ev =
      tennisMomentum (historicalServeProb m.histB)
        (instantServeProb (cumulativeServeRecordB events t))
        (totalExpectedPoints m.expectedPtsA m.expectedPtsB) t m.rallyRate ev.rallyCount := by
  rw [playerBTrajectoryMomentum_def, playerBLongTermProb_def,
    playerBEventEfficiency_eq_efficiency m.rallyRate hwin, tennisMomentum_def]

/-- Ace spike and zero-dip law for Player A: when Player A wins an ace (`rallyCount = 0`),
Player A's complete momentum attains `playerALongTermProb` while Player B's drops to `0`. -/
theorem playerATrajectoryMomentum_ace_win (m : MatchPremise) (events : List PointEvent)
    (t : ℕ) {ev : PointEvent} (hwin : ev.winnerIsPlayerA = true) (hrally : ev.rallyCount = 0) :
    playerATrajectoryMomentum m events t ev = playerALongTermProb m events t ∧
      playerBTrajectoryMomentum m events t ev = 0 := by
  rw [playerATrajectoryMomentum_def, playerBTrajectoryMomentum_def,
    playerAEventEfficiency_eq_efficiency m.rallyRate hwin,
    playerBEventEfficiency_eq_loserEfficiency m.rallyRate hwin, hrally]
  simp

/-- Ace spike and zero-dip law for Player B: when Player B wins an ace (`rallyCount = 0`),
Player B's complete momentum attains `playerBLongTermProb` while Player A's drops to `0`. -/
theorem playerBTrajectoryMomentum_ace_win (m : MatchPremise) (events : List PointEvent)
    (t : ℕ) {ev : PointEvent} (hwin : ev.winnerIsPlayerA = false) (hrally : ev.rallyCount = 0) :
    playerBTrajectoryMomentum m events t ev = playerBLongTermProb m events t ∧
      playerATrajectoryMomentum m events t ev = 0 := by
  rw [playerATrajectoryMomentum_def, playerBTrajectoryMomentum_def,
    playerBEventEfficiency_eq_efficiency m.rallyRate hwin,
    playerAEventEfficiency_eq_loserEfficiency m.rallyRate hwin, hrally]
  simp

/-- Exact rally-count efficiency bands at `r = 31 / 10` (`3.1`) for `k = 0, 1, 2, 3` rallies
and their complementary loser efficiencies. -/
theorem tournamentEfficiency_bands :
    (efficiency (31 / 10) 0 = 1 ∧ loserEfficiency (31 / 10) 0 = 0) ∧
    (efficiency (31 / 10) 1 = 21 / 31 ∧ loserEfficiency (31 / 10) 1 = 10 / 31) ∧
    (efficiency (31 / 10) 2 = 551 / 961 ∧ loserEfficiency (31 / 10) 2 = 410 / 961) ∧
    (efficiency (31 / 10) 3 = 16081 / 29791 ∧
      loserEfficiency (31 / 10) 3 = 13710 / 29791) := by
  rw [efficiency_zero, loserEfficiency_zero,
    loserEfficiency_def, loserEfficiency_def, loserEfficiency_def,
    efficiency_one, efficiency_two, efficiency_three]
  norm_num

/-! ### Concrete Intended-Domain Wimbledon Match Instantiations -/

/-- Match premise for the 2023 Wimbledon Final benchmark (Alcaraz vs Djokovic), with initial
historical serve probabilities `74 / 100` and `78 / 100`, expected match points `160 + 160 = 320`,
and decay constant `r = 31 / 10`. -/
noncomputable def wimbledonFinalPremise : MatchPremise :=
  { histA := ⟨74, 100⟩
    histB := ⟨78, 100⟩
    expectedPtsA := 160
    expectedPtsB := 160
    rallyRate := 31 / 10 }

@[simp]
theorem wimbledonFinalPremise_histA :
    wimbledonFinalPremise.histA = ⟨74, 100⟩ :=
  rfl

@[simp]
theorem wimbledonFinalPremise_histB :
    wimbledonFinalPremise.histB = ⟨78, 100⟩ :=
  rfl

@[simp]
theorem wimbledonFinalPremise_expectedPtsA :
    wimbledonFinalPremise.expectedPtsA = 160 :=
  rfl

@[simp]
theorem wimbledonFinalPremise_expectedPtsB :
    wimbledonFinalPremise.expectedPtsB = 160 :=
  rfl

@[simp]
theorem wimbledonFinalPremise_rallyRate :
    wimbledonFinalPremise.rallyRate = 31 / 10 :=
  rfl

/-- The 2023 Wimbledon Final match premise is well-formed. -/
theorem wimbledonFinalPremise_wellFormed : wimbledonFinalPremise.WellFormed := by
  rw [MatchPremise.wellFormed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [totalExpectedPoints_def]
    simp only [wimbledonFinalPremise_expectedPtsA, wimbledonFinalPremise_expectedPtsB]
    norm_num
  · simp only [wimbledonFinalPremise_rallyRate]
    norm_num

/-- Ten-point multi-rally and ace block in which Alcaraz wins all 5 of his serve points
(including an ace) and wins 3 of 5 return points against Djokovic. -/
def wimbledonFinalTenPointBlock : List PointEvent :=
  [ ⟨true, true, 0⟩
  , ⟨true, true, 2⟩
  , ⟨true, true, 1⟩
  , ⟨true, true, 3⟩
  , ⟨true, true, 2⟩
  , ⟨false, true, 4⟩
  , ⟨false, false, 0⟩
  , ⟨false, true, 2⟩
  , ⟨false, false, 1⟩
  , ⟨false, true, 3⟩ ]

/-- Thirty-point Wimbledon Final trajectory witness composed of three ten-point blocks (`15 / 15`
serve points won by Alcaraz and `9 / 15` return points won against Djokovic). -/
def wimbledonFinalSample : List PointEvent :=
  wimbledonFinalTenPointBlock ++ wimbledonFinalTenPointBlock ++ wimbledonFinalTenPointBlock

private theorem wimbledonFinalSample_cumulative_30 :
    (cumulativeServeRecordA wimbledonFinalSample 30).pointsWon = 15 ∧
    (cumulativeServeRecordA wimbledonFinalSample 30).serveAttempts = 15 ∧
    (cumulativeServeRecordB wimbledonFinalSample 30).pointsWon = 6 ∧
    (cumulativeServeRecordB wimbledonFinalSample 30).serveAttempts = 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cumulativeServeRecordA_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordA_serveAttempts_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_serveAttempts_eq_sum]
    rfl

private theorem wimbledonFinalSample_cumulative_10 :
    (cumulativeServeRecordA wimbledonFinalSample 10).pointsWon = 5 ∧
    (cumulativeServeRecordA wimbledonFinalSample 10).serveAttempts = 5 ∧
    (cumulativeServeRecordB wimbledonFinalSample 10).pointsWon = 2 ∧
    (cumulativeServeRecordB wimbledonFinalSample 10).serveAttempts = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cumulativeServeRecordA_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordA_serveAttempts_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_serveAttempts_eq_sum]
    rfl

private theorem wimbledonFinalSample_cumulative_20 :
    (cumulativeServeRecordA wimbledonFinalSample 20).pointsWon = 10 ∧
    (cumulativeServeRecordA wimbledonFinalSample 20).serveAttempts = 10 ∧
    (cumulativeServeRecordB wimbledonFinalSample 20).pointsWon = 4 ∧
    (cumulativeServeRecordB wimbledonFinalSample 20).serveAttempts = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cumulativeServeRecordA_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordA_serveAttempts_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_serveAttempts_eq_sum]
    rfl

/-- Exact long-term probability milestones along `wimbledonFinalSample` at `t = 0`, `t = 10`
(deficit halved), `t = 20` (exact trajectory crossing at `121 / 160`), and `t = 30` (Alcaraz
overtakes Djokovic). -/
theorem wimbledonFinal_trajectory_milestones :
    (playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 0 = 74 / 100 ∧
      playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 0 = 78 / 100) ∧
    (playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 10 = 1197 / 1600 ∧
      playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 10 = 1229 / 1600) ∧
    (playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 20 = 121 / 160 ∧
      playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 20 = 121 / 160) ∧
    (playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 30 = 1223 / 1600 ∧
      playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 30 = 1191 / 1600) := by
  rcases wimbledonFinalSample_cumulative_10 with ⟨hA10w, hA10a, hB10w, hB10a⟩
  rcases wimbledonFinalSample_cumulative_20 with ⟨hA20w, hA20a, hB20w, hB20a⟩
  rcases wimbledonFinalSample_cumulative_30 with ⟨hA30w, hA30a, hB30w, hB30a⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [playerALongTermProb_zero, historicalServeProb_def]
    simp only [wimbledonFinalPremise_histA]
    norm_num
  · rw [playerBLongTermProb_zero, historicalServeProb_def]
    simp only [wimbledonFinalPremise_histB]
    norm_num
  · rw [playerALongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hA10w, hA10a]
    simp only [wimbledonFinalPremise_histA, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num
  · rw [playerBLongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hB10w, hB10a]
    simp only [wimbledonFinalPremise_histB, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num
  · rw [playerALongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hA20w, hA20a]
    simp only [wimbledonFinalPremise_histA, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num
  · rw [playerBLongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hB20w, hB20a]
    simp only [wimbledonFinalPremise_histB, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num
  · rw [playerALongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hA30w, hA30a]
    simp only [wimbledonFinalPremise_histA, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num
  · rw [playerBLongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hB30w, hB30a]
    simp only [wimbledonFinalPremise_histB, wimbledonFinalPremise_expectedPtsA,
      wimbledonFinalPremise_expectedPtsB]
    norm_num

/-- Wimbledon Final momentum shift: Djokovic begins with a higher initial long-term scoring
probability (`78 / 100 > 74 / 100`), and after the 30-point shift (`15 / 15` on serve and
`9 / 15` on return for Alcaraz) Alcaraz strictly overtakes Djokovic
(`1223 / 1600 > 1191 / 1600`). -/
theorem wimbledonFinal_momentum_shift :
    playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 0 <
      playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 0 ∧
    playerBLongTermProb wimbledonFinalPremise wimbledonFinalSample 30 <
      playerALongTermProb wimbledonFinalPremise wimbledonFinalSample 30 := by
  rcases wimbledonFinal_trajectory_milestones with ⟨⟨hA0, hB0⟩, _, _, ⟨hA30, hB30⟩⟩
  rw [hA0, hB0, hA30, hB30]
  constructor <;> norm_num

/-- Complete TMM ace spike and opponent zero-dip evaluations at `t = 30` in the Wimbledon Final
benchmark. -/
theorem wimbledonFinal_ace_momentum_spikes :
    (playerATrajectoryMomentum wimbledonFinalPremise wimbledonFinalSample 30
        ⟨true, true, 0⟩ = 1223 / 1600 ∧
      playerBTrajectoryMomentum wimbledonFinalPremise wimbledonFinalSample 30
        ⟨true, true, 0⟩ = 0) ∧
    (playerBTrajectoryMomentum wimbledonFinalPremise wimbledonFinalSample 30
        ⟨false, false, 0⟩ = 1191 / 1600 ∧
      playerATrajectoryMomentum wimbledonFinalPremise wimbledonFinalSample 30
        ⟨false, false, 0⟩ = 0) := by
  rcases wimbledonFinal_trajectory_milestones with ⟨_, _, _, ⟨hA30, hB30⟩⟩
  have hAceA := playerATrajectoryMomentum_ace_win
    wimbledonFinalPremise wimbledonFinalSample 30 (ev := ⟨true, true, 0⟩) rfl rfl
  have hAceB := playerBTrajectoryMomentum_ace_win
    wimbledonFinalPremise wimbledonFinalSample 30 (ev := ⟨false, false, 0⟩) rfl rfl
  rw [hA30] at hAceA
  rw [hB30] at hAceB
  exact ⟨hAceA, hAceB⟩

/-- Under `wimbledonFinalPremise` (`expectedPtsA + expectedPtsB = 320`, initial serve probabilities
`74 / 100` vs `78 / 100`), no event sequence can overturn Djokovic's lead at `t = 10` (`10 / 320 =
1 / 32` interpolation weight gives at most `2394 / 3200 < 2418 / 3200`), so crossing requires
`t > 12` (and `t > 20` along `wimbledonFinalSample`). -/
theorem wimbledonFinal_no_crossing_at_10 (events : List PointEvent) :
    playerALongTermProb wimbledonFinalPremise events 10 <
      playerBLongTermProb wimbledonFinalPremise events 10 := by
  have hA := instantServeProb_mem_unitInterval (cumulativeServeRecordA_pointsWon_le events 10)
  have hB := instantServeProb_mem_unitInterval (cumulativeServeRecordB_pointsWon_le events 10)
  rw [playerALongTermProb_def, playerBLongTermProb_def, longTermProb_def, longTermProb_def,
    historicalServeProb_def, historicalServeProb_def, totalExpectedPoints_def]
  simp only [wimbledonFinalPremise_histA, wimbledonFinalPremise_histB,
    wimbledonFinalPremise_expectedPtsA, wimbledonFinalPremise_expectedPtsB]
  linarith [hA.1, hA.2, hB.1, hB.2]

/-- Set 3 efficiency spike witness at `r = 31 / 10`: an Alcaraz ace (`rallyCount = 0`) produces
the complementary efficiency pair `(1, 0)` while surrounding 1-rally and 2-rally points produce
`(21 / 31, 10 / 31)` and `(551 / 961, 410 / 961)`. -/
theorem wimbledonFinal_set3_efficiency_spike :
    (playerAEventEfficiency (31 / 10) ⟨true, true, 0⟩ = 1 ∧
      playerBEventEfficiency (31 / 10) ⟨true, true, 0⟩ = 0) ∧
    (playerAEventEfficiency (31 / 10) ⟨true, true, 1⟩ = 21 / 31 ∧
      playerBEventEfficiency (31 / 10) ⟨true, true, 1⟩ = 10 / 31) ∧
    (playerAEventEfficiency (31 / 10) ⟨false, false, 2⟩ = 410 / 961 ∧
      playerBEventEfficiency (31 / 10) ⟨false, false, 2⟩ = 551 / 961) := by
  rw [playerAEventEfficiency_eq_efficiency (31 / 10) rfl,
    playerBEventEfficiency_eq_loserEfficiency (31 / 10) rfl,
    playerAEventEfficiency_eq_efficiency (31 / 10) rfl,
    playerBEventEfficiency_eq_loserEfficiency (31 / 10) rfl,
    playerAEventEfficiency_eq_loserEfficiency (31 / 10) rfl,
    playerBEventEfficiency_eq_efficiency (31 / 10) rfl]
  rcases tournamentEfficiency_bands with ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, _⟩
  exact ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2', h2⟩⟩

/-- Match premise for the 2023 Wimbledon Semifinal benchmark (Alcaraz vs Medvedev), with
historical serve probabilities `75 / 100` and `74 / 100`, expected match points `95 + 85 = 180`,
and decay constant `r = 31 / 10`. -/
noncomputable def wimbledonSemifinalPremise : MatchPremise :=
  { histA := ⟨75, 100⟩
    histB := ⟨74, 100⟩
    expectedPtsA := 95
    expectedPtsB := 85
    rallyRate := 31 / 10 }

@[simp]
theorem wimbledonSemifinalPremise_histA :
    wimbledonSemifinalPremise.histA = ⟨75, 100⟩ :=
  rfl

@[simp]
theorem wimbledonSemifinalPremise_histB :
    wimbledonSemifinalPremise.histB = ⟨74, 100⟩ :=
  rfl

@[simp]
theorem wimbledonSemifinalPremise_expectedPtsA :
    wimbledonSemifinalPremise.expectedPtsA = 95 :=
  rfl

@[simp]
theorem wimbledonSemifinalPremise_expectedPtsB :
    wimbledonSemifinalPremise.expectedPtsB = 85 :=
  rfl

@[simp]
theorem wimbledonSemifinalPremise_rallyRate :
    wimbledonSemifinalPremise.rallyRate = 31 / 10 :=
  rfl

/-- The 2023 Wimbledon Semifinal match premise is well-formed. -/
theorem wimbledonSemifinalPremise_wellFormed : wimbledonSemifinalPremise.WellFormed := by
  rw [MatchPremise.wellFormed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [totalExpectedPoints_def]
    simp only [wimbledonSemifinalPremise_expectedPtsA, wimbledonSemifinalPremise_expectedPtsB]
    norm_num
  · simp only [wimbledonSemifinalPremise_rallyRate]
    norm_num

/-- Six-point multi-rally and ace trajectory witness for the Wimbledon Semifinal in which Alcaraz
wins all 3 of his serve points (including an ace) and 2 of 3 return points against Medvedev. -/
def wimbledonSemifinalSample : List PointEvent :=
  [ ⟨true, true, 0⟩
  , ⟨true, true, 2⟩
  , ⟨true, true, 1⟩
  , ⟨false, true, 3⟩
  , ⟨false, false, 1⟩
  , ⟨false, true, 2⟩ ]

private theorem wimbledonSemifinalSample_cumulative_6 :
    (cumulativeServeRecordA wimbledonSemifinalSample 6).pointsWon = 3 ∧
    (cumulativeServeRecordA wimbledonSemifinalSample 6).serveAttempts = 3 ∧
    (cumulativeServeRecordB wimbledonSemifinalSample 6).pointsWon = 1 ∧
    (cumulativeServeRecordB wimbledonSemifinalSample 6).serveAttempts = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cumulativeServeRecordA_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordA_serveAttempts_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_pointsWon_eq_sum]
    rfl
  · rw [cumulativeServeRecordB_serveAttempts_eq_sum]
    rfl

/-- Exact long-term probability values at `t = 0` and `t = 6` in the Wimbledon Semifinal
benchmark. -/
theorem wimbledonSemifinal_trajectory_values :
    (playerALongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 = 3 / 4 ∧
      playerBLongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 = 37 / 50) ∧
    (playerALongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 6 = 91 / 120 ∧
      playerBLongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 6 = 6538 / 9000) := by
  rcases wimbledonSemifinalSample_cumulative_6 with ⟨hA6w, hA6a, hB6w, hB6a⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [playerALongTermProb_zero, historicalServeProb_def]
    simp only [wimbledonSemifinalPremise_histA]
    norm_num
  · rw [playerBLongTermProb_zero, historicalServeProb_def]
    simp only [wimbledonSemifinalPremise_histB]
    norm_num
  · rw [playerALongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hA6w, hA6a]
    simp only [wimbledonSemifinalPremise_histA, wimbledonSemifinalPremise_expectedPtsA,
      wimbledonSemifinalPremise_expectedPtsB]
    norm_num
  · rw [playerBLongTermProb_def, longTermProb_def, historicalServeProb_def,
      instantServeProb_def, totalExpectedPoints_def, hB6w, hB6a]
    simp only [wimbledonSemifinalPremise_histB, wimbledonSemifinalPremise_expectedPtsA,
      wimbledonSemifinalPremise_expectedPtsB]
    norm_num

/-- Wimbledon Semifinal dominance: Alcaraz begins ahead of Medvedev (`75 / 100 > 74 / 100`, margin
`1 / 100`) and strictly widens his long-term probability margin after 6 points (`287 / 9000`). -/
theorem wimbledonSemifinal_dominance_widens :
    0 < playerALongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 -
      playerBLongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 ∧
    playerALongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 -
      playerBLongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 0 <
      playerALongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 6 -
        playerBLongTermProb wimbledonSemifinalPremise wimbledonSemifinalSample 6 := by
  rcases wimbledonSemifinal_trajectory_values with ⟨⟨hA0, hB0⟩, ⟨hA6, hB6⟩⟩
  rw [hA0, hB0, hA6, hB6]
  constructor <;> norm_num

/-- Complete TMM trajectory evaluation at `t = 6` in the Wimbledon Semifinal benchmark on an
Alcaraz ace (`91 / 120` vs `0`) and a 1-rally Alcaraz win (`1911 / 3720` vs `32690 / 139500`). -/
theorem wimbledonSemifinal_complete_momentum_values :
    (playerATrajectoryMomentum wimbledonSemifinalPremise wimbledonSemifinalSample 6
        ⟨true, true, 0⟩ = 91 / 120 ∧
      playerBTrajectoryMomentum wimbledonSemifinalPremise wimbledonSemifinalSample 6
        ⟨true, true, 0⟩ = 0) ∧
    (playerATrajectoryMomentum wimbledonSemifinalPremise wimbledonSemifinalSample 6
        ⟨true, true, 1⟩ = 1911 / 3720 ∧
      playerBTrajectoryMomentum wimbledonSemifinalPremise wimbledonSemifinalSample 6
        ⟨true, true, 1⟩ = 32690 / 139500) := by
  rcases wimbledonSemifinal_trajectory_values with ⟨_, ⟨hA6, hB6⟩⟩
  have hAce := playerATrajectoryMomentum_ace_win
    wimbledonSemifinalPremise wimbledonSemifinalSample 6 (ev := ⟨true, true, 0⟩) rfl rfl
  rw [hA6] at hAce
  refine ⟨hAce, ?_, ?_⟩
  · rw [playerATrajectoryMomentum_def,
      playerAEventEfficiency_eq_efficiency wimbledonSemifinalPremise.rallyRate rfl,
      wimbledonSemifinalPremise_rallyRate, efficiency_one, hA6]
    norm_num
  · rw [playerBTrajectoryMomentum_def,
      playerBEventEfficiency_eq_loserEfficiency wimbledonSemifinalPremise.rallyRate rfl,
      wimbledonSemifinalPremise_rallyRate, loserEfficiency_def, efficiency_one, hB6]
    norm_num

end Papers.arxiv_2509_22670
