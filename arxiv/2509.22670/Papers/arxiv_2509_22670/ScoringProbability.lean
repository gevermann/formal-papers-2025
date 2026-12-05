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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Historical and Instantaneous Scoring Probabilities

This module formalizes Sections 2.1 and 2.2 of Jackson Graves, Daniel X. Guo, Ridge Shepherd,
and Alexander Young, *Modeling Tennis In-Match Momentum Using Probability Method*
(`arXiv:2509.22670v1`).

## Main declarations

* `Papers.arxiv_2509_22670.ServeRecord`: Serve statistics `(pointsWon, serveAttempts)` with
  well-formedness predicate `ServeRecord.WellFormed` and point-update transitions
  `ServeRecord.winPoint` and `ServeRecord.losePoint`.
* `Papers.arxiv_2509_22670.historicalServeProb`,
  `Papers.arxiv_2509_22670.historicalReturnProb`, and
  `Papers.arxiv_2509_22670.historicalPointProb`: Baseline i.i.d. serve, return, and unified
  point-scoring probabilities from prior match history.
* `Papers.arxiv_2509_22670.serveWinUnit`, `Papers.arxiv_2509_22670.returnWinUnit`, and
  `Papers.arxiv_2509_22670.rallyBernoulliPMF`: Canonical unit-interval embeddings and
  `PMF Bool` / `ProbabilityTheory.bernoulliMeasure` realizations for rally outcomes.
* `Papers.arxiv_2509_22670.instantServeProb`,
  `Papers.arxiv_2509_22670.instantReturnProb`, and
  `Papers.arxiv_2509_22670.instantPointProb`: Cumulative in-match empirical Bayes serve,
  return, and unified point-scoring probabilities, together with point-update monotonicity
  theorems for both server and receiver.

## Source correspondence

* Section 2.1 (*Historical Scoring Probability*), Equation (1): formalized as
  `historicalServeProb`, `historicalReturnProb` (`p_hist = 1 - q_hist`), and
  `historicalPointProb`, along with their unit-interval and Bernoulli distribution realizations.
* Section 2.2 (*Instant Scoring Probability*), Equation (2): formalized as `instantServeProb`,
  `instantReturnProb`, and `instantPointProb`, together with dynamic update bounds under
  `ServeRecord.winPoint` and `ServeRecord.losePoint`.

## Formalization Notes

None in Sections 2.1–2.2; routine domain hypotheses (positive serve attempts and
`pointsWon ≤ serveAttempts` for non-degenerate ratios) are stated explicitly in
`ServeRecord.WellFormed` and theorem signatures.
-/

@[expose] public section

namespace Papers.arxiv_2509_22670

/-! ### Serve Records and Point Transitions -/

/-- Cumulative serve statistics for a player, recording points won on serve and total serve
attempts. -/
@[ext]
structure ServeRecord where
  /-- Total number of points won by the player while serving. -/
  pointsWon : ℕ
  /-- Total number of serve attempts by the player. -/
  serveAttempts : ℕ
  deriving DecidableEq, Repr

/-- A serve record is well-formed when at least one serve attempt has occurred and points won on
serve do not exceed total serve attempts. -/
def ServeRecord.WellFormed (s : ServeRecord) : Prop :=
  0 < s.serveAttempts ∧ s.pointsWon ≤ s.serveAttempts

@[simp]
theorem ServeRecord.wellFormed_iff (s : ServeRecord) :
    s.WellFormed ↔ 0 < s.serveAttempts ∧ s.pointsWon ≤ s.serveAttempts :=
  Iff.rfl

/-- Update a player's serve record after winning a point on serve. -/
def ServeRecord.winPoint (s : ServeRecord) : ServeRecord :=
  ⟨s.pointsWon + 1, s.serveAttempts + 1⟩

/-- Update a player's serve record after losing a point on serve. -/
def ServeRecord.losePoint (s : ServeRecord) : ServeRecord :=
  ⟨s.pointsWon, s.serveAttempts + 1⟩

@[simp]
theorem ServeRecord.winPoint_pointsWon (s : ServeRecord) :
    s.winPoint.pointsWon = s.pointsWon + 1 :=
  rfl

@[simp]
theorem ServeRecord.winPoint_serveAttempts (s : ServeRecord) :
    s.winPoint.serveAttempts = s.serveAttempts + 1 :=
  rfl

@[simp]
theorem ServeRecord.losePoint_pointsWon (s : ServeRecord) :
    s.losePoint.pointsWon = s.pointsWon :=
  rfl

@[simp]
theorem ServeRecord.losePoint_serveAttempts (s : ServeRecord) :
    s.losePoint.serveAttempts = s.serveAttempts + 1 :=
  rfl

/-- Winning a point on serve produces a well-formed record whenever `pointsWon ≤ serveAttempts`. -/
theorem ServeRecord.winPoint_wellFormed {s : ServeRecord} (h : s.pointsWon ≤ s.serveAttempts) :
    s.winPoint.WellFormed :=
  ⟨Nat.succ_pos _, Nat.succ_le_succ h⟩

/-- Losing a point on serve produces a well-formed record whenever `pointsWon ≤ serveAttempts`. -/
theorem ServeRecord.losePoint_wellFormed {s : ServeRecord} (h : s.pointsWon ≤ s.serveAttempts) :
    s.losePoint.WellFormed :=
  ⟨Nat.succ_pos _, Nat.le_succ_of_le h⟩

/-- Winning a point on serve preserves well-formedness. -/
theorem ServeRecord.WellFormed.winPoint {s : ServeRecord} (hs : s.WellFormed) :
    s.winPoint.WellFormed :=
  ServeRecord.winPoint_wellFormed hs.2

/-- Losing a point on serve preserves well-formedness. -/
theorem ServeRecord.WellFormed.losePoint {s : ServeRecord} (hs : s.WellFormed) :
    s.losePoint.WellFormed :=
  ServeRecord.losePoint_wellFormed hs.2

/-! ### Section 2.1: Historical Scoring Probability -/

/-- Historical probability of winning a point while serving, defined as the ratio of historical
points won on serve to historical serve attempts. -/
noncomputable def historicalServeProb (s : ServeRecord) : ℝ :=
  (s.pointsWon : ℝ) / (s.serveAttempts : ℝ)

theorem historicalServeProb_def (s : ServeRecord) :
    historicalServeProb s = (s.pointsWon : ℝ) / (s.serveAttempts : ℝ) :=
  rfl

@[simp]
theorem historicalServeProb_mk (won attempts : ℕ) :
    historicalServeProb ⟨won, attempts⟩ = (won : ℝ) / (attempts : ℝ) :=
  rfl

theorem historicalServeProb_nonneg (s : ServeRecord) :
    0 ≤ historicalServeProb s := by
  rw [historicalServeProb_def]
  positivity

theorem historicalServeProb_le_one {s : ServeRecord} (h : s.pointsWon ≤ s.serveAttempts) :
    historicalServeProb s ≤ 1 := by
  rw [historicalServeProb_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem historicalServeProb_mem_unitInterval {s : ServeRecord}
    (h : s.pointsWon ≤ s.serveAttempts) :
    historicalServeProb s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨historicalServeProb_nonneg s, historicalServeProb_le_one h⟩

theorem historicalServeProb_pos {s : ServeRecord}
    (hw : 0 < s.pointsWon) (ha : 0 < s.serveAttempts) :
    0 < historicalServeProb s := by
  rw [historicalServeProb_def]
  exact div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr ha)

theorem historicalServeProb_mono_won {s₁ s₂ : ServeRecord}
    (ha : s₁.serveAttempts = s₂.serveAttempts) (hw : s₁.pointsWon ≤ s₂.pointsWon) :
    historicalServeProb s₁ ≤ historicalServeProb s₂ := by
  rw [historicalServeProb_def, historicalServeProb_def, ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) (Nat.cast_nonneg _)

theorem historicalServeProb_anti_attempts {s₁ s₂ : ServeRecord}
    (hw : s₁.pointsWon = s₂.pointsWon) (ha₁ : 0 < s₁.serveAttempts)
    (ha : s₁.serveAttempts ≤ s₂.serveAttempts) :
    historicalServeProb s₂ ≤ historicalServeProb s₁ := by
  rw [historicalServeProb_def, historicalServeProb_def, hw]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ha₁)
    (Nat.cast_le.mpr ha)

/-- Historical probability of winning a point when returning serve against an opponent whose
historical serve record is `opp`, given by `1 - historicalServeProb opp`. -/
noncomputable def historicalReturnProb (opp : ServeRecord) : ℝ :=
  1 - historicalServeProb opp

theorem historicalReturnProb_def (opp : ServeRecord) :
    historicalReturnProb opp = 1 - historicalServeProb opp :=
  rfl

@[simp]
theorem historicalReturnProb_add_serveProb (opp : ServeRecord) :
    historicalReturnProb opp + historicalServeProb opp = 1 := by
  rw [historicalReturnProb_def, sub_add_cancel]

@[simp]
theorem historicalServeProb_add_returnProb (opp : ServeRecord) :
    historicalServeProb opp + historicalReturnProb opp = 1 := by
  rw [historicalReturnProb_def, add_sub_cancel]

theorem historicalReturnProb_eq_sub_div {opp : ServeRecord} (ha : 0 < opp.serveAttempts) :
    historicalReturnProb opp =
      ((opp.serveAttempts : ℝ) - (opp.pointsWon : ℝ)) / (opp.serveAttempts : ℝ) := by
  rw [historicalReturnProb_def, historicalServeProb_def,
    one_sub_div (Nat.cast_ne_zero.mpr ha.ne')]

theorem historicalReturnProb_nonneg {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    0 ≤ historicalReturnProb opp :=
  sub_nonneg.mpr (historicalServeProb_le_one h)

theorem historicalReturnProb_le_one (opp : ServeRecord) :
    historicalReturnProb opp ≤ 1 :=
  sub_le_self _ (historicalServeProb_nonneg opp)

theorem historicalReturnProb_mem_unitInterval {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    historicalReturnProb opp ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨historicalReturnProb_nonneg h, historicalReturnProb_le_one opp⟩

theorem historicalReturnProb_anti_won {opp₁ opp₂ : ServeRecord}
    (ha : opp₁.serveAttempts = opp₂.serveAttempts) (hw : opp₁.pointsWon ≤ opp₂.pointsWon) :
    historicalReturnProb opp₂ ≤ historicalReturnProb opp₁ := by
  rw [historicalReturnProb_def, historicalReturnProb_def]
  exact sub_le_sub_left (historicalServeProb_mono_won ha hw) 1

/-- Unified historical point-scoring probability for a player with serve record `self` facing an
opponent with serve record `opp`, parameterized by whether the player is currently `serving`. -/
noncomputable def historicalPointProb (serving : Bool) (self opp : ServeRecord) : ℝ :=
  if serving then historicalServeProb self else historicalReturnProb opp

theorem historicalPointProb_def (serving : Bool) (self opp : ServeRecord) :
    historicalPointProb serving self opp =
      if serving then historicalServeProb self else historicalReturnProb opp :=
  rfl

@[simp]
theorem historicalPointProb_true (self opp : ServeRecord) :
    historicalPointProb true self opp = historicalServeProb self :=
  rfl

@[simp]
theorem historicalPointProb_false (self opp : ServeRecord) :
    historicalPointProb false self opp = historicalReturnProb opp :=
  rfl

theorem historicalPointProb_add_opp (serving : Bool) (self opp : ServeRecord) :
    historicalPointProb serving self opp + historicalPointProb (!serving) opp self = 1 := by
  cases serving <;> simp

theorem historicalPointProb_mem_unitInterval (serving : Bool) {self opp : ServeRecord}
    (hself : self.pointsWon ≤ self.serveAttempts)
    (hopp : opp.pointsWon ≤ opp.serveAttempts) :
    historicalPointProb serving self opp ∈ Set.Icc (0 : ℝ) 1 := by
  cases serving
  · simp [historicalReturnProb_mem_unitInterval hopp]
  · simp [historicalServeProb_mem_unitInterval hself]

/-! #### Canonical Bernoulli Realization of Rally Scoring Probabilities -/

/-- Embed the historical serve scoring probability of `s` into `Set.Icc (0 : ℝ) 1`. -/
noncomputable def serveWinUnit (s : ServeRecord) (h : s.pointsWon ≤ s.serveAttempts) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨historicalServeProb s, historicalServeProb_mem_unitInterval h⟩

@[simp]
theorem coe_serveWinUnit (s : ServeRecord) (h : s.pointsWon ≤ s.serveAttempts) :
    ((serveWinUnit s h : Set.Icc (0 : ℝ) 1) : ℝ) = historicalServeProb s :=
  rfl

/-- Embed the historical return scoring probability against `opp` into `Set.Icc (0 : ℝ) 1`. -/
noncomputable def returnWinUnit (opp : ServeRecord) (h : opp.pointsWon ≤ opp.serveAttempts) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨historicalReturnProb opp, historicalReturnProb_mem_unitInterval h⟩

@[simp]
theorem coe_returnWinUnit (opp : ServeRecord) (h : opp.pointsWon ≤ opp.serveAttempts) :
    ((returnWinUnit opp h : Set.Icc (0 : ℝ) 1) : ℝ) = historicalReturnProb opp :=
  rfl

theorem returnWinUnit_eq_symm_serveWinUnit (opp : ServeRecord)
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    returnWinUnit opp h = unitInterval.symm (serveWinUnit opp h) := by
  ext
  simp [historicalReturnProb_def]

/-- Bernoulli probability mass function on `Bool` (`true` = server wins rally, `false` = receiver
wins rally) parameterized by a success probability `p` in the unit interval `[0, 1]`. -/
noncomputable def rallyBernoulliPMF (p : Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype
    (fun b => if b then (unitInterval.toNNReal p : ENNReal) else
      (unitInterval.toNNReal (unitInterval.symm p) : ENNReal))
    (by
      rw [Fintype.sum_bool]
      simp [← ENNReal.coe_add])

private theorem coe_toNNReal_eq_ofReal (x : Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal x : ENNReal) = ENNReal.ofReal (x : ℝ) := by
  have hx : 0 ≤ (x : ℝ) := x.2.1
  rw [ENNReal.ofReal_eq_coe_nnreal hx]
  rfl

@[simp]
theorem rallyBernoulliPMF_apply_true (p : Set.Icc (0 : ℝ) 1) :
    rallyBernoulliPMF p true = ENNReal.ofReal (p : ℝ) := by
  simp [rallyBernoulliPMF, coe_toNNReal_eq_ofReal]

@[simp]
theorem rallyBernoulliPMF_apply_false (p : Set.Icc (0 : ℝ) 1) :
    rallyBernoulliPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by
  simp [rallyBernoulliPMF, coe_toNNReal_eq_ofReal]

theorem rallyBernoulliPMF_serveWinUnit_true (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    rallyBernoulliPMF (serveWinUnit s h) true = ENNReal.ofReal (historicalServeProb s) := by
  simp

theorem rallyBernoulliPMF_serveWinUnit_false (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    rallyBernoulliPMF (serveWinUnit s h) false = ENNReal.ofReal (historicalReturnProb s) := by
  simp [historicalReturnProb_def]

theorem rallyBernoulliPMF_returnWinUnit_true (opp : ServeRecord)
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    rallyBernoulliPMF (returnWinUnit opp h) true = ENNReal.ofReal (historicalReturnProb opp) := by
  simp

theorem rallyBernoulliPMF_returnWinUnit_false (opp : ServeRecord)
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    rallyBernoulliPMF (returnWinUnit opp h) false = ENNReal.ofReal (historicalServeProb opp) := by
  simp [historicalReturnProb_def]

/-- The measure induced by `rallyBernoulliPMF p` coincides with
`ProbabilityTheory.bernoulliMeasure true false p`. -/
theorem rallyBernoulliPMF_toMeasure_eq_bernoulliMeasure (p : Set.Icc (0 : ℝ) 1) :
    (rallyBernoulliPMF p).toMeasure = ProbabilityTheory.bernoulliMeasure true false p := by
  refine ProbabilityTheory.eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf
    have hs : s = Set.univ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [hs, MeasureTheory.measure_univ]
  · intro s _ ht hf
    have hs : s = {true} := by
      ext b
      cases b <;> simp [ht, hf]
    simp [hs, rallyBernoulliPMF]
  · intro s _ ht hf
    have hs : s = {false} := by
      ext b
      cases b <;> simp [ht, hf]
    simp [hs, rallyBernoulliPMF]
  · intro s _ ht hf
    have hs : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf]
    simp [hs]

theorem bernoulliMeasure_serveWinUnit_singleton_true (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    ProbabilityTheory.bernoulliMeasure true false (serveWinUnit s h) {true} =
      ENNReal.ofReal (historicalServeProb s) := by
  simp [coe_toNNReal_eq_ofReal]

theorem bernoulliMeasure_serveWinUnit_singleton_false (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    ProbabilityTheory.bernoulliMeasure true false (serveWinUnit s h) {false} =
      ENNReal.ofReal (historicalReturnProb s) := by
  simp [coe_toNNReal_eq_ofReal, historicalReturnProb_def]

theorem bernoulliMeasure_serveWinUnit_real_singleton_true (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    (ProbabilityTheory.bernoulliMeasure true false (serveWinUnit s h)).real {true} =
      historicalServeProb s := by
  simp

theorem bernoulliMeasure_serveWinUnit_real_singleton_false (s : ServeRecord)
    (h : s.pointsWon ≤ s.serveAttempts) :
    (ProbabilityTheory.bernoulliMeasure true false (serveWinUnit s h)).real {false} =
      historicalReturnProb s := by
  simp [historicalReturnProb_def]

/-! ### Section 2.2: Instantaneous In-Match Scoring Probability -/

/-- Instantaneous in-match probability of winning a point on serve, defined as the empirical
in-match ratio of points won on serve to total serve attempts so far. -/
noncomputable def instantServeProb (m : ServeRecord) : ℝ :=
  (m.pointsWon : ℝ) / (m.serveAttempts : ℝ)

theorem instantServeProb_def (m : ServeRecord) :
    instantServeProb m = (m.pointsWon : ℝ) / (m.serveAttempts : ℝ) :=
  rfl

@[simp]
theorem instantServeProb_mk (won attempts : ℕ) :
    instantServeProb ⟨won, attempts⟩ = (won : ℝ) / (attempts : ℝ) :=
  rfl

theorem instantServeProb_nonneg (m : ServeRecord) :
    0 ≤ instantServeProb m := by
  rw [instantServeProb_def]
  positivity

theorem instantServeProb_le_one {m : ServeRecord} (h : m.pointsWon ≤ m.serveAttempts) :
    instantServeProb m ≤ 1 := by
  rw [instantServeProb_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem instantServeProb_mem_unitInterval {m : ServeRecord}
    (h : m.pointsWon ≤ m.serveAttempts) :
    instantServeProb m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨instantServeProb_nonneg m, instantServeProb_le_one h⟩

theorem instantServeProb_pos {m : ServeRecord}
    (hw : 0 < m.pointsWon) (ha : 0 < m.serveAttempts) :
    0 < instantServeProb m := by
  rw [instantServeProb_def]
  exact div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr ha)

theorem instantServeProb_mono_won {m₁ m₂ : ServeRecord}
    (ha : m₁.serveAttempts = m₂.serveAttempts) (hw : m₁.pointsWon ≤ m₂.pointsWon) :
    instantServeProb m₁ ≤ instantServeProb m₂ := by
  rw [instantServeProb_def, instantServeProb_def, ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) (Nat.cast_nonneg _)

theorem instantServeProb_anti_attempts {m₁ m₂ : ServeRecord}
    (hw : m₁.pointsWon = m₂.pointsWon) (ha₁ : 0 < m₁.serveAttempts)
    (ha : m₁.serveAttempts ≤ m₂.serveAttempts) :
    instantServeProb m₂ ≤ instantServeProb m₁ := by
  rw [instantServeProb_def, instantServeProb_def, hw]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ha₁)
    (Nat.cast_le.mpr ha)

/-- Instantaneous in-match probability of winning a point when returning against an opponent
whose in-match serve record is `opp`, given by `1 - instantServeProb opp`. -/
noncomputable def instantReturnProb (opp : ServeRecord) : ℝ :=
  1 - instantServeProb opp

theorem instantReturnProb_def (opp : ServeRecord) :
    instantReturnProb opp = 1 - instantServeProb opp :=
  rfl

@[simp]
theorem instantReturnProb_add_serveProb (opp : ServeRecord) :
    instantReturnProb opp + instantServeProb opp = 1 := by
  rw [instantReturnProb_def, sub_add_cancel]

@[simp]
theorem instantServeProb_add_returnProb (opp : ServeRecord) :
    instantServeProb opp + instantReturnProb opp = 1 := by
  rw [instantReturnProb_def, add_sub_cancel]

theorem instantReturnProb_eq_sub_div {opp : ServeRecord} (ha : 0 < opp.serveAttempts) :
    instantReturnProb opp =
      ((opp.serveAttempts : ℝ) - (opp.pointsWon : ℝ)) / (opp.serveAttempts : ℝ) := by
  rw [instantReturnProb_def, instantServeProb_def,
    one_sub_div (Nat.cast_ne_zero.mpr ha.ne')]

theorem instantReturnProb_nonneg {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    0 ≤ instantReturnProb opp :=
  sub_nonneg.mpr (instantServeProb_le_one h)

theorem instantReturnProb_le_one (opp : ServeRecord) :
    instantReturnProb opp ≤ 1 :=
  sub_le_self _ (instantServeProb_nonneg opp)

theorem instantReturnProb_mem_unitInterval {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    instantReturnProb opp ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨instantReturnProb_nonneg h, instantReturnProb_le_one opp⟩

theorem instantReturnProb_anti_won {opp₁ opp₂ : ServeRecord}
    (ha : opp₁.serveAttempts = opp₂.serveAttempts) (hw : opp₁.pointsWon ≤ opp₂.pointsWon) :
    instantReturnProb opp₂ ≤ instantReturnProb opp₁ := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_le_sub_left (instantServeProb_mono_won ha hw) 1

/-- Unified instantaneous in-match point-scoring probability for a player with in-match serve
record `self` facing an opponent with in-match serve record `opp`. -/
noncomputable def instantPointProb (serving : Bool) (self opp : ServeRecord) : ℝ :=
  if serving then instantServeProb self else instantReturnProb opp

theorem instantPointProb_def (serving : Bool) (self opp : ServeRecord) :
    instantPointProb serving self opp =
      if serving then instantServeProb self else instantReturnProb opp :=
  rfl

@[simp]
theorem instantPointProb_true (self opp : ServeRecord) :
    instantPointProb true self opp = instantServeProb self :=
  rfl

@[simp]
theorem instantPointProb_false (self opp : ServeRecord) :
    instantPointProb false self opp = instantReturnProb opp :=
  rfl

theorem instantPointProb_add_opp (serving : Bool) (self opp : ServeRecord) :
    instantPointProb serving self opp + instantPointProb (!serving) opp self = 1 := by
  cases serving <;> simp

theorem instantPointProb_mem_unitInterval (serving : Bool) {self opp : ServeRecord}
    (hself : self.pointsWon ≤ self.serveAttempts)
    (hopp : opp.pointsWon ≤ opp.serveAttempts) :
    instantPointProb serving self opp ∈ Set.Icc (0 : ℝ) 1 := by
  cases serving
  · simp [instantReturnProb_mem_unitInterval hopp]
  · simp [instantServeProb_mem_unitInterval hself]

/-- Embed the instantaneous serve scoring probability of `m` into `Set.Icc (0 : ℝ) 1`. -/
noncomputable def instantServeWinUnit (m : ServeRecord) (h : m.pointsWon ≤ m.serveAttempts) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨instantServeProb m, instantServeProb_mem_unitInterval h⟩

@[simp]
theorem coe_instantServeWinUnit (m : ServeRecord) (h : m.pointsWon ≤ m.serveAttempts) :
    ((instantServeWinUnit m h : Set.Icc (0 : ℝ) 1) : ℝ) = instantServeProb m :=
  rfl

/-- Embed the instantaneous return scoring probability against `opp` into
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def instantReturnWinUnit (opp : ServeRecord)
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨instantReturnProb opp, instantReturnProb_mem_unitInterval h⟩

@[simp]
theorem coe_instantReturnWinUnit (opp : ServeRecord) (h : opp.pointsWon ≤ opp.serveAttempts) :
    ((instantReturnWinUnit opp h : Set.Icc (0 : ℝ) 1) : ℝ) = instantReturnProb opp :=
  rfl

theorem rallyBernoulliPMF_instantServeWinUnit_true (m : ServeRecord)
    (h : m.pointsWon ≤ m.serveAttempts) :
    rallyBernoulliPMF (instantServeWinUnit m h) true = ENNReal.ofReal (instantServeProb m) := by
  simp

theorem rallyBernoulliPMF_instantServeWinUnit_false (m : ServeRecord)
    (h : m.pointsWon ≤ m.serveAttempts) :
    rallyBernoulliPMF (instantServeWinUnit m h) false = ENNReal.ofReal (instantReturnProb m) := by
  simp [instantReturnProb_def]

/-! #### Dynamic Point-Update Monotonicity -/

/-- Winning a serve point weakly increases the server's instantaneous serve probability
whenever `pointsWon ≤ serveAttempts`. -/
theorem instantServeProb_winPoint_ge {m : ServeRecord}
    (h : m.pointsWon ≤ m.serveAttempts) :
    instantServeProb m ≤ instantServeProb m.winPoint := by
  rcases Nat.eq_zero_or_pos m.serveAttempts with ha | ha
  · have hw : m.pointsWon = 0 := Nat.le_zero.mp (ha ▸ h)
    simp [instantServeProb_def, ha, hw]
  · rw [instantServeProb_def, instantServeProb_def, ServeRecord.winPoint_pointsWon,
      ServeRecord.winPoint_serveAttempts]
    push_cast
    have ha_pos : (0 : ℝ) < m.serveAttempts := Nat.cast_pos.mpr ha
    have ha1_pos : (0 : ℝ) < (m.serveAttempts : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ ha_pos ha1_pos]
    have hw_le : (m.pointsWon : ℝ) ≤ m.serveAttempts := Nat.cast_le.mpr h
    linarith

/-- Winning a serve point strictly increases the server's instantaneous serve probability
when `0 < serveAttempts` and `pointsWon < serveAttempts`. -/
theorem instantServeProb_winPoint_gt {m : ServeRecord}
    (ha : 0 < m.serveAttempts) (hlt : m.pointsWon < m.serveAttempts) :
    instantServeProb m < instantServeProb m.winPoint := by
  rw [instantServeProb_def, instantServeProb_def, ServeRecord.winPoint_pointsWon,
    ServeRecord.winPoint_serveAttempts]
  push_cast
  have ha_pos : (0 : ℝ) < m.serveAttempts := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < (m.serveAttempts : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ ha_pos ha1_pos]
  have hw_lt : (m.pointsWon : ℝ) < m.serveAttempts := Nat.cast_lt.mpr hlt
  linarith

/-- Losing a serve point weakly decreases the server's instantaneous serve probability
whenever `pointsWon ≤ serveAttempts`. -/
theorem instantServeProb_losePoint_le {m : ServeRecord}
    (h : m.pointsWon ≤ m.serveAttempts) :
    instantServeProb m.losePoint ≤ instantServeProb m := by
  rcases Nat.eq_zero_or_pos m.serveAttempts with ha | ha
  · have hw : m.pointsWon = 0 := Nat.le_zero.mp (ha ▸ h)
    simp [instantServeProb_def, ha, hw]
  · rw [instantServeProb_def, instantServeProb_def, ServeRecord.losePoint_pointsWon,
      ServeRecord.losePoint_serveAttempts]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ha)
      (by exact_mod_cast Nat.le_succ m.serveAttempts)

/-- Losing a serve point weakly decreases the server's instantaneous serve probability
whenever `0 < serveAttempts`. -/
theorem instantServeProb_losePoint_le_of_pos {m : ServeRecord}
    (ha : 0 < m.serveAttempts) :
    instantServeProb m.losePoint ≤ instantServeProb m := by
  rw [instantServeProb_def, instantServeProb_def, ServeRecord.losePoint_pointsWon,
    ServeRecord.losePoint_serveAttempts]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ha)
    (by exact_mod_cast Nat.le_succ m.serveAttempts)

/-- Losing a serve point strictly decreases the server's instantaneous serve probability
when `0 < pointsWon` and `pointsWon ≤ serveAttempts`. -/
theorem instantServeProb_losePoint_lt {m : ServeRecord}
    (hw : 0 < m.pointsWon) (hle : m.pointsWon ≤ m.serveAttempts) :
    instantServeProb m.losePoint < instantServeProb m := by
  have ha : 0 < m.serveAttempts := lt_of_lt_of_le hw hle
  rw [instantServeProb_def, instantServeProb_def, ServeRecord.losePoint_pointsWon,
    ServeRecord.losePoint_serveAttempts]
  exact div_lt_div_of_pos_left (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr ha)
    (by exact_mod_cast Nat.lt_succ_self m.serveAttempts)

/-- When the opponent wins a serve point, the receiver's instantaneous return probability
weakly decreases whenever `opp.pointsWon ≤ opp.serveAttempts`. -/
theorem instantReturnProb_winPoint_le {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    instantReturnProb opp.winPoint ≤ instantReturnProb opp := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_le_sub_left (instantServeProb_winPoint_ge h) 1

/-- When the opponent wins a serve point, the receiver's instantaneous return probability
strictly decreases when `0 < opp.serveAttempts` and `opp.pointsWon < opp.serveAttempts`. -/
theorem instantReturnProb_winPoint_lt {opp : ServeRecord}
    (ha : 0 < opp.serveAttempts) (hlt : opp.pointsWon < opp.serveAttempts) :
    instantReturnProb opp.winPoint < instantReturnProb opp := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_lt_sub_left (instantServeProb_winPoint_gt ha hlt) 1

/-- When the opponent loses a serve point, the receiver's instantaneous return probability
weakly increases whenever `opp.pointsWon ≤ opp.serveAttempts`. -/
theorem instantReturnProb_losePoint_ge {opp : ServeRecord}
    (h : opp.pointsWon ≤ opp.serveAttempts) :
    instantReturnProb opp ≤ instantReturnProb opp.losePoint := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_le_sub_left (instantServeProb_losePoint_le h) 1

/-- When the opponent loses a serve point, the receiver's instantaneous return probability
weakly increases whenever `0 < opp.serveAttempts`. -/
theorem instantReturnProb_losePoint_ge_of_pos {opp : ServeRecord}
    (ha : 0 < opp.serveAttempts) :
    instantReturnProb opp ≤ instantReturnProb opp.losePoint := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_le_sub_left (instantServeProb_losePoint_le_of_pos ha) 1

/-- When the opponent loses a serve point, the receiver's instantaneous return probability
strictly increases when `0 < opp.pointsWon` and `opp.pointsWon ≤ opp.serveAttempts`. -/
theorem instantReturnProb_losePoint_gt {opp : ServeRecord}
    (hw : 0 < opp.pointsWon) (hle : opp.pointsWon ≤ opp.serveAttempts) :
    instantReturnProb opp < instantReturnProb opp.losePoint := by
  rw [instantReturnProb_def, instantReturnProb_def]
  exact sub_lt_sub_left (instantServeProb_losePoint_lt hw hle) 1

/-! #### Benchmark Sanity Checks -/

private theorem benchmark_serveRecord_wellFormed :
    ({ pointsWon := 12, serveAttempts := 20 } : ServeRecord).WellFormed := by
  simp

private theorem benchmark_historicalServeProb_value :
    historicalServeProb ⟨12, 20⟩ = 3 / 5 ∧ historicalReturnProb ⟨12, 20⟩ = 2 / 5 := by
  simp only [historicalServeProb_def, historicalReturnProb_def]
  norm_num

private theorem benchmark_instantServeProb_update :
    instantServeProb ⟨12, 20⟩ < instantServeProb (ServeRecord.winPoint ⟨12, 20⟩) ∧
      instantServeProb (ServeRecord.losePoint ⟨12, 20⟩) < instantServeProb ⟨12, 20⟩ := by
  constructor
  · exact instantServeProb_winPoint_gt (by norm_num) (by norm_num)
  · exact instantServeProb_losePoint_lt (by norm_num) (by norm_num)

end Papers.arxiv_2509_22670
